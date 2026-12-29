#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Full read-only offline verifier with upfront fail-closed CLI validation, companion asset
checking, and optional live Lean 4.37.0 builds, --fresh replays, refusal probes, and mutations.

Usage:
    python3 -I -B verify.py
    python3 -I -B verify.py --assets DIR
    python3 -I -B verify.py --with-lean [--pkg p4|p3|p6|pr3|p1|pr5|all] [--toolchain DIR] [--assets DIR] [--out FILE]

Exit codes:
    0 = PASS
    1 = verification FAIL
    2 = usage error, missing/non-executable toolchain, missing assets, or invalid --out path
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True

_spec = importlib.util.spec_from_file_location("verify_all", Path(__file__).resolve().with_name("verify_all.py"))
va = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(va)
ROOT, need, Failed, Missing = va.ROOT, va.need, va.Failed, va.Missing

LEAN_COMMIT = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
PLANTED_FALSE = """import Lean
open Lean Elab Command
run_cmd liftCoreM <| withOptions (debug.skipKernelTC.set · true) <|
  addDecl (.thmDecl { name := `planted, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
"""

PKG_SPECS = {
    "p4": {
        "dir": "p4_transactions",
        "fresh_root": "Live",
        "sample_olean": "ProofWeight.olean",
        "targets": ["ProofWeight", "Admission", "Live"],
    },
    "p3": {
        "dir": "p3_direct",
        "fresh_root": "Audit",
        "sample_olean": "Gate.olean",
        "targets": ["Gate", "Compare", "LRAT", "DTT", "Latch", "Emit", "Audit"],
    },
    "p6": {
        "dir": "p6_search",
        "fresh_root": "Emitted",
        "sample_olean": "Emitted.olean",
        "targets": ["Sound", "Emitted"],
    },
    "pr3": {
        "dir": "pr3_batch",
        "fresh_root": "All",
        "sample_olean": "Batch.olean",
        "targets": ["Batch", "Closure", "Emitted", "All"],
    },
    "p1": {
        "dir": "p1_wire",
        "fresh_root": "Laws",
        "sample_olean": "Kernel.olean",
        "targets": ["Kernel", "Codec", "Rup", "Wire", "Main", "Weak", "Increment", "Laws"],
    },
    "pr5": {
        "dir": "pr5_service",
        "fresh_root": "Readout",
        "sample_olean": "Gate.olean",
        "targets": [
            "Gate", "Compare", "LRAT", "DTT", "Latch", "Parser", "Independent",
            "Format", "Checker", "Interface", "Witness", "Full", "Rup", "Port",
            "Image", "Stack", "Join", "Main", "Bridge", "Physical", "Readout",
        ],
    },
}


def say(line: str) -> None:
    print("  " + line, flush=True)


def _clean_rmtree(path: Path) -> None:
    if not path.exists():
        return
    for cur, dirs, files in os.walk(path):
        try:
            os.chmod(cur, 0o700)
        except OSError:
            pass
        for f in files:
            try:
                os.chmod(os.path.join(cur, f), 0o600)
            except OSError:
                pass
    shutil.rmtree(path, ignore_errors=True)


def _apply_safe_rlimits() -> None:
    """Wrap resource.setrlimit safely without crashing in constrained containers."""
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        target = min(4096, hard) if hard != resource.RLIM_INFINITY else 4096
        if soft < target:
            resource.setrlimit(resource.RLIMIT_NOFILE, (target, hard))
    except (ValueError, OSError):
        pass


def _parse_assets_manifest() -> dict[str, str]:
    out: dict[str, str] = {}
    for ln in (ROOT / "assets.sha256").read_text(encoding="utf-8").splitlines():
        s = ln.strip()
        if not s:
            continue
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", s)
        need(m is not None, f"malformed assets.sha256 line: {s[:80]}", Failed)
        out[m.group(2)] = m.group(1)
    return out


def validate_out_upfront(out_arg: str | None) -> Path | None:
    if not out_arg:
        return None
    p = Path(out_arg).expanduser()
    need(not p.is_dir(), f"--out path is an existing directory: {p}", Missing)
    need(p.parent.is_dir(), f"--out parent directory does not exist: {p.parent}", Missing)
    return p.resolve()


def validate_assets_upfront(assets_arg: str | None) -> tuple[Path | None, dict[str, str]]:
    if not assets_arg:
        return None, {}
    adir = Path(assets_arg).expanduser().resolve()
    need(adir.is_dir(), f"--assets directory not found: {adir}", Missing)
    expected = _parse_assets_manifest()
    for name in sorted(expected):
        fp = adir / name
        need(fp.is_file(), f"missing companion asset in --assets: {fp}", Missing)
    return adir, expected


def verify_assets_hashes(adir: Path, expected: dict[str, str]) -> list[str]:
    total_bytes = 0
    for name, want in sorted(expected.items()):
        fp = adir / name
        h = hashlib.sha256()
        with fp.open("rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
        got = h.hexdigest()
        need(got == want, f"companion asset SHA-256 mismatch for {name}: got {got[:12]}, want {want[:12]}", Failed)
        total_bytes += fp.stat().st_size
    return [f"Companion assets verified: {len(expected)}/{len(expected)} .tar.xz files ({total_bytes / 1e6:.2f} MB) match assets.sha256"]


def _clean_lean_env(threads: int) -> dict[str, str]:
    drop = ("ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH", "LEAN", "LAKE", "LAKE_HOME")
    env = {k: v for k, v in os.environ.items() if k not in drop}
    env.update(
        NO_COLOR="1",
        PYTHONDONTWRITEBYTECODE="1",
        LEAN_NUM_THREADS=str(threads),
    )
    return env


def validate_toolchain_upfront(toolchain_arg: str | None, threads: int) -> tuple[Path, str, Path, dict[str, str]]:
    """Fail closed in <0.5 s with exit 2 if Lean 4.37.0 / lake is missing, non-executable, or wrong version."""
    env = _clean_lean_env(threads)
    probe_cwd = ROOT / "lean/p4_transactions"
    need((probe_cwd / "lean-toolchain").is_file(), f"missing lean-toolchain in {probe_cwd}", Failed)

    if toolchain_arg is not None:
        tc = Path(toolchain_arg).expanduser().resolve()
        need(tc.is_dir(), f"--toolchain directory not found: {tc}", Missing)
        tc_bin = (tc / "bin") if (tc / "bin").is_dir() else tc
        lean_exe = tc_bin / "lean"
        lake_exe = tc_bin / "lake"
        need(lean_exe.is_file() and os.access(lean_exe, os.X_OK), f"executable 'lean' not found in --toolchain: {tc_bin}", Missing)
        need(lake_exe.is_file() and os.access(lake_exe, os.X_OK), f"executable 'lake' not found in --toolchain: {tc_bin}", Missing)
        env["PATH"] = str(tc_bin) + os.pathsep + env.get("PATH", "")
    else:
        found_lean = shutil.which("lean", path=env.get("PATH", ""))
        found_lake = shutil.which("lake", path=env.get("PATH", ""))
        need(bool(found_lean) and os.access(found_lean, os.X_OK), "executable 'lean' not found on PATH; pass --toolchain DIR", Missing)
        need(bool(found_lake) and os.access(found_lake, os.X_OK), "executable 'lake' not found on PATH; pass --toolchain DIR", Missing)
        tc_bin = Path(found_lean).resolve().parent
        lean_exe = Path(found_lean)

    try:
        ver = subprocess.run(
            [str(lean_exe), "--version"],
            cwd=str(probe_cwd),
            env=env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=15,
        )
    except (OSError, subprocess.SubprocessError) as e:
        raise Missing(f"failed to execute lean --version: {e}")

    ver_out = (ver.stdout + ver.stderr).strip()
    need(ver.returncode == 0 and "version 4.37.0," in ver_out and LEAN_COMMIT in ver_out,
         f"requires Lean 4.37.0 ({LEAN_COMMIT[:12]}); got rc={ver.returncode}: {ver_out[:220]}", Missing)

    try:
        pref = subprocess.run(
            [str(lean_exe), "--print-prefix"],
            cwd=str(probe_cwd),
            env=env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=15,
        )
    except (OSError, subprocess.SubprocessError) as e:
        raise Missing(f"failed to execute lean --print-prefix: {e}")

    pref_line = pref.stdout.strip().splitlines()[-1] if pref.stdout.strip() else ""
    pref_dir = Path(pref_line) if pref_line else Path("/nonexistent")
    need(pref.returncode == 0 and pref_dir.is_dir(),
         f"lean --print-prefix failed inside lean-toolchain directory: {(pref.stdout + pref.stderr).strip()[:220]}", Missing)

    lc_in_pref = pref_dir / "bin/leanchecker"
    lc_in_tc = tc_bin / "leanchecker"
    need(
        (lc_in_pref.is_file() and os.access(lc_in_pref, os.X_OK)) or (lc_in_tc.is_file() and os.access(lc_in_tc, os.X_OK)),
        f"executable 'leanchecker' not found in {pref_dir / 'bin'} or {tc_bin}",
        Missing,
    )
    return tc_bin, ver_out.splitlines()[0], pref_dir, env


def _parse_axioms(text: str) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for m in re.finditer(
        r"'([^'\s]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        text,
    ):
        ax = sorted(a.strip() for a in (m.group(2) or "").split(",") if a.strip())
        out[m.group(1)] = ax
    return out


class LeanPkgVerifier:
    def __init__(self, pkg_key: str, work: Path, tc_bin: Path, base_env: dict[str, str], assets_dir: Path | None):
        self.key = pkg_key
        self.spec = PKG_SPECS[pkg_key]
        self.dir_name = self.spec["dir"]
        self.work = work
        self.assets_dir = assets_dir
        self.tc_bin = tc_bin
        self.env = dict(base_env)
        self.env["LAKE_CACHE_DIR"] = str(work / f"cache_{pkg_key}")
        self.pkg = va.writable_copy(ROOT / "lean" / self.dir_name, work / f"lean_{pkg_key}")
        self.timings: dict[str, float] = {}

    def run(self, cmd: list[str], cwd: Path | None = None, env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
        try:
            return subprocess.run(
                cmd,
                cwd=str(cwd or self.pkg),
                env=env or self.env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
        except OSError as e:
            raise Missing(f"failed to run {cmd[0]}: {e}")

    def timed(self, label: str, cmd: list[str], cwd: Path | None = None) -> str:
        t0 = time.monotonic()
        p = self.run(cmd, cwd=cwd)
        self.timings[label] = round(time.monotonic() - t0, 2)
        need(p.returncode == 0, f"{self.dir_name} {label} exited {p.returncode}: {(p.stdout + p.stderr)[-1500:]}")
        return p.stdout + p.stderr

    def verify(self, receipt: dict) -> dict:
        lake = str(self.tc_bin / "lake")
        targets = list(self.spec["targets"])
        fresh_root = self.spec["fresh_root"]

        # Optional: if p1 with --assets, unpack all 60 generated Term*/Refute* shards and replay full Study
        if self.key == "p1" and self.assets_dir is not None:
            shard_tar = self.assets_dir / "p1-generated-lean.tar.xz"
            extra_libs: list[str] = []
            with tarfile.open(shard_tar, "r:xz") as tf:
                for m in tf.getmembers():
                    if m.isfile() and m.name.endswith(".lean"):
                        fn = Path(m.name).name
                        (self.pkg / fn).write_bytes(tf.extractfile(m).read())
                        extra_libs.append(Path(fn).stem)
            if extra_libs:
                lf = self.pkg / "lakefile.toml"
                add = "\n\n".join(f'[[lean_lib]]\nname = "{m}"' for m in sorted(extra_libs))
                lf.write_text(lf.read_text(encoding="utf-8") + "\n" + add + "\n", encoding="utf-8")
                targets.append("Study")
                fresh_root = "Study"

        out = self.timed("build", [lake, "--wfail", "build", *targets])
        need("warning:" not in out.lower(), f"{self.dir_name}: build emitted warnings: {out[-600:]}")

        # Verify #print axioms
        pmeta = receipt["packages"][self.dir_name]
        want_ax = pmeta.get("axioms_by_theorem", {})
        if self.key == "p3":
            ax_out = self.timed("axioms", [lake, "env", "lean", "-DwarningAsError=true", "Audit.lean"])
            got_ax = _parse_axioms(ax_out)
            need(got_ax == want_ax, f"p3_direct axioms mismatch ({len(got_ax)} vs {len(want_ax)})")
        elif self.key == "p4":
            got_ax = _parse_axioms(out)
            need(got_ax == want_ax, f"p4_transactions axioms mismatch ({len(got_ax)} vs {len(want_ax)})")
            # Exhaustively audit ALL 25 public theorems in p4_transactions via temporary AuditAll.lean
            all_thms: list[str] = []
            for mod in ("ProofWeight.lean", "Admission.lean", "Live.lean"):
                all_thms.extend(va.extract_lean_theorems((self.pkg / mod).read_text(encoding="utf-8")))
            need(len(all_thms) == 25, f"expected 25 public theorems in p4_transactions, got {len(all_thms)}")
            audit_tmp = self.pkg / "AuditAll25.lean"
            audit_tmp.write_text(
                "import Live\n" + "".join(f"#print axioms {n}\n" for n in all_thms),
                encoding="utf-8",
            )
            ax25_out = self.timed("axioms_all25", [lake, "env", "lean", "-DwarningAsError=true", "AuditAll25.lean"])
            audit_tmp.unlink(missing_ok=True)
            got25 = _parse_axioms(ax25_out)
            need(len(got25) == 25, f"expected 25 audited axiom lines, got {len(got25)}")
            for nm, axs in got25.items():
                need(set(axs) <= va.ALLOWED_AXIOMS, f"nonstandard axiom on {nm}: {axs}")
        elif self.key == "pr3":
            got_ax = _parse_axioms(out)
            need(len(got_ax) >= 54 and all(set(v) <= va.ALLOWED_AXIOMS for v in got_ax.values()), "pr3_batch axioms check failed")
        else:
            got_ax = _parse_axioms(out)
            for nm, axs in got_ax.items():
                need(set(axs) <= va.ALLOWED_AXIOMS, f"nonstandard axiom on {nm}: {axs}")

        say(f"lean/{self.dir_name}: lake --wfail build OK ({self.timings['build']:.1f} s); axioms verified (standard only)")

        # Replay leanchecker -v --fresh
        fr_out = self.timed("leanchecker_fresh", [lake, "env", "leanchecker", "-v", "--fresh", fresh_root])
        need(f"replaying {fresh_root} with --fresh" in fr_out, f"{self.dir_name}: missing --fresh banner: {fr_out[-300:]}")
        say(f"lean/{self.dir_name}: lake env leanchecker -v --fresh {fresh_root} PASS ({self.timings['leanchecker_fresh']:.1f} s)")

        # Refusal probe 1: planted False using debug.skipKernelTC
        lib = self.pkg / ".lake/build/lib/lean"
        planted_src = self.pkg / "Planted.lean"
        planted_ol = lib / "Planted.olean"
        planted_src.write_text(PLANTED_FALSE, encoding="utf-8")
        self.timed("compile_planted", [lake, "env", "lean", "-o", str(planted_ol), "Planted.lean"])
        p_pl = self.run([lake, "env", "leanchecker", "Planted"])
        planted_src.unlink(missing_ok=True)
        planted_ol.unlink(missing_ok=True)
        need(p_pl.returncode != 0 and "planted" in (p_pl.stdout + p_pl.stderr),
             f"{self.dir_name}: leanchecker accepted planted False: {(p_pl.stdout + p_pl.stderr)[-400:]}")

        # Refusal probe 2: corrupted .olean header
        sample_ol = lib / self.spec["sample_olean"]
        need(sample_ol.is_file(), f"{self.dir_name}: missing {self.spec['sample_olean']}")
        orig = sample_ol.read_bytes()
        sample_ol.write_bytes(b"\x00" * 16 + orig[16:])
        p_dmg = self.run([lake, "env", "leanchecker", "-v", "--fresh", fresh_root])
        sample_ol.write_bytes(orig)
        need(p_dmg.returncode != 0, f"{self.dir_name}: leanchecker accepted corrupted {self.spec['sample_olean']}")
        say(f"lean/{self.dir_name}: planted False & corrupted {self.spec['sample_olean']} refused")

        # Package-specific localized mutation / negative-control suite
        mut_count = self._run_mutations(lib)
        say(f"lean/{self.dir_name}: localized negative-control suite PASS ({mut_count} controls, {self.timings.get('mutations', 0.0):.1f} s)")

        return {
            "package": self.dir_name,
            "fresh_root": fresh_root,
            "planted_false_refused": True,
            "corrupted_olean_refused": True,
            "controls_passed": mut_count,
            "timings_s": self.timings,
        }

    def _run_mutations(self, lib: Path) -> int:
        t0 = time.monotonic()
        m_env = dict(self.env, LEAN_PATH=str(lib), LEAN_NUM_THREADS="1")
        if self.key == "p4":
            mscript = self.work / "p4_mutants.py"
            shutil.copy2(ROOT / "tracks/p4_transactions/lean_mutants.py", mscript)
            p = self.run([sys.executable, "-I", "-B", str(mscript)], cwd=self.pkg, env=m_env)
            need(p.returncode == 0 and "PASS 80 false by decision at lines 6 through 85" in p.stdout,
                 f"p4_transactions 80-control suite failed: {(p.stdout + p.stderr)[-600:]}")
            want_bad = (ROOT / "tracks/p4_transactions/checks/Bad.lean.txt").read_bytes()
            need((self.pkg / "Bad.lean").read_bytes() == want_bad, "p4_transactions Bad.lean differs from pinned Bad.lean.txt")
            self.timings["mutations"] = round(time.monotonic() - t0, 2)
            return 80

        if self.key == "pr3":
            mscript = self.work / "pr3_lean_nc.py"
            shutil.copy2(ROOT / "tracks/pr3_batch/lean_nc.py", mscript)
            p = self.run([sys.executable, "-I", "-B", str(mscript)], cwd=self.pkg, env=m_env)
            need(p.returncode == 0 and "Lean NC PASS 30" in p.stdout,
                 f"pr3_batch 30-mutant suite failed: {(p.stdout + p.stderr)[-600:]}")
            self.timings["mutations"] = round(time.monotonic() - t0, 2)
            return 30

        if self.key == "p3":
            # Stage temporary parent/receipts directory for upstream mutations.py
            wrap = self.work / "p3_mut_wrap"
            (wrap / "lean").mkdir(parents=True, exist_ok=True)
            (wrap / "receipts").mkdir(parents=True, exist_ok=True)
            for lf in self.pkg.glob("*.lean"):
                shutil.copy2(lf, wrap / "lean" / lf.name)
            mtxt = (ROOT / "tracks/p3_direct/src/mutations.py").read_text(encoding="utf-8")
            mtxt = mtxt.replace("ThreadPoolExecutor(4)", "ThreadPoolExecutor(1)")
            mscript = wrap / "single_mut.py"
            mscript.write_text(mtxt, encoding="utf-8")
            p = self.run([sys.executable, "-I", "-B", str(mscript)], cwd=wrap / "lean", env=m_env)
            need(p.returncode == 0 and "44 localized Lean rejections" in p.stdout,
                 f"p3_direct 44-mutant suite failed: {(p.stdout + p.stderr)[-600:]}")
            self.timings["mutations"] = round(time.monotonic() - t0, 2)
            return 44

        if self.key == "p6":
            wrap = self.work / "p6_mut_wrap"
            shutil.copytree(ROOT / "tracks/p6_search", wrap)
            shutil.copytree(self.pkg, wrap / "lean", dirs_exist_ok=True)
            for cur, _, files in os.walk(wrap):
                os.chmod(cur, 0o700)
                for f in files:
                    os.chmod(os.path.join(cur, f), 0o600)
            p = self.run([sys.executable, "-B", "src/mutants.py"], cwd=wrap, env=m_env)
            need(p.returncode == 0 and "Lean rejected 88 of 88 individually located mutants" in p.stdout,
                 f"p6_search 88-mutant suite failed: {(p.stdout + p.stderr)[-600:]}")
            self.timings["mutations"] = round(time.monotonic() - t0, 2)
            return 88

        if self.key == "p1":
            wrap = self.work / "p1_mut_wrap"
            (wrap / "lean").mkdir(parents=True, exist_ok=True)
            (wrap / "src").mkdir(parents=True, exist_ok=True)
            (wrap / "mut").mkdir(parents=True, exist_ok=True)
            shutil.copy2(self.pkg / "Laws.lean", wrap / "lean/Laws.lean")
            shutil.copy2(self.pkg / "Rup.lean", wrap / "lean/Rup.lean")
            shutil.copy2(ROOT / "tracks/p1_wire/src/mutations.json", wrap / "src/mutations.json")
            mtxt = (ROOT / "tracks/p1_wire/src/mutate.py").read_text(encoding="utf-8").replace("max_workers=4", "max_workers=1")
            (wrap / "single.py").write_text(mtxt, encoding="utf-8")
            p = self.run([sys.executable, "-I", "-B", "single.py", "mut"], cwd=wrap, env=m_env)
            need(p.returncode == 0, f"p1_wire 48-mutant suite failed: {(p.stdout + p.stderr)[-600:]}")
            got = json.loads(p.stdout)
            need(len(got) == 48, f"p1_wire expected 48 mutants, got {len(got)}")
            self.timings["mutations"] = round(time.monotonic() - t0, 2)
            return 48

        if self.key == "pr5":
            # Verify paired false-claim controls against built Readout/Main modules
            wrap = self.work / "pr5_mut_wrap"
            (wrap / "tmp").mkdir(parents=True, exist_ok=True)
            (wrap / "results").mkdir(parents=True, exist_ok=True)
            mtxt = (ROOT / "tracks/pr5_service/src/mutations.py").read_text(encoding="utf-8")
            mtxt = mtxt.replace("'import All'", "'import Main', 'import Readout'")
            (wrap / "mut_pr5.py").write_text(mtxt, encoding="utf-8")
            m_env_r5 = dict(m_env, W=str(wrap))
            p = self.run([sys.executable, "-I", "-B", "mut_pr5.py"], cwd=wrap, env=m_env_r5)
            need(p.returncode == 0 and "bad 103 103" in (p.stdout + p.stderr),
                 f"pr5_service 103-control suite failed: {(p.stdout + p.stderr)[-600:]}")
            self.timings["mutations"] = round(time.monotonic() - t0, 2)
            return 103

        raise Failed(f"unknown pkg key: {self.key}")


def main() -> int:
    _apply_safe_rlimits()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--assets", metavar="DIR", help="directory containing the 7 pinned companion .tar.xz release assets")
    ap.add_argument("--with-lean", action="store_true", help="build and verify Lean 4.37.0 package(s), --fresh replay, refusals, and controls")
    ap.add_argument("--pkg", choices=("p4", "p3", "p6", "pr3", "p1", "pr5", "all"), default="p4",
                    help="Lean package to verify when --with-lean is enabled (default: p4)")
    ap.add_argument("--toolchain", metavar="DIR", help="Lean 4.37.0 release directory (or DIR/bin) or offline elan shim directory")
    ap.add_argument("--threads", type=int, default=2, help="LEAN_NUM_THREADS for build (default: 2)")
    ap.add_argument("--out", metavar="FILE", help="optional path to write a JSON verification summary")
    args = ap.parse_args()

    t0 = time.monotonic()
    with_lean = bool(args.with_lean or args.toolchain is not None)
    threads = max(1, min(8, args.threads))

    # --- UPFRONT FAIL-CLOSED VALIDATION (< 0.5 s, exit 2 BEFORE running verify_all!) ---
    try:
        out_path = validate_out_upfront(args.out)
        assets_dir, expected_assets = validate_assets_upfront(args.assets)
        tc_info = None
        if with_lean:
            tc_info = validate_toolchain_upfront(args.toolchain, threads)
    except Missing as e:
        print(f"ERROR: {e}", file=sys.stderr)
        return 2
    except Failed as e:
        print(f"FAIL: {e}", file=sys.stderr)
        return 1

    # --- MAIN VERIFICATION ---
    summary: dict = {
        "verdict": "FAIL",
        "with_lean": with_lean,
        "pkg": args.pkg if with_lean else None,
        "assets_verified": False,
        "lean_results": [],
    }
    tmp = Path(tempfile.mkdtemp(prefix="proof-circuits-verify-"))
    try:
        for line in va.everything():
            say(line)
        if assets_dir is not None:
            for line in verify_assets_hashes(assets_dir, expected_assets):
                say(line)
            summary["assets_verified"] = True
        if with_lean and tc_info is not None:
            tc_bin, ver_str, pref_dir, base_env = tc_info
            say(f"Lean toolchain verified inside lean-toolchain dir: {ver_str} (prefix {pref_dir})")
            receipt = va.VirtualTree(ROOT).read_json("lean_verification_receipt.json")
            pkg_keys = ["p4", "p3", "pr3", "p6", "p1", "pr5"] if args.pkg == "all" else [args.pkg]
            for pk in pkg_keys:
                runner = LeanPkgVerifier(pk, tmp, tc_bin, base_env, assets_dir)
                res = runner.verify(receipt)
                summary["lean_results"].append(res)
                _clean_rmtree(runner.pkg)
    except Failed as e:
        print(f"FAIL: {e}", file=sys.stderr)
        return 1
    except Missing as e:
        print(f"ERROR: {e}", file=sys.stderr)
        return 2
    finally:
        _clean_rmtree(tmp)

    wall = round(time.monotonic() - t0, 2)
    summary["verdict"] = "PASS"
    summary["wall_s"] = wall
    if out_path is not None:
        out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    stages = ["verify_all"]
    if summary["assets_verified"]:
        stages.append("7 companion assets")
    if with_lean:
        stages.append(f"Lean 4.37.0 ({args.pkg})")
    print(f"PASS verify: {', '.join(stages)} ({wall:.2f} s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

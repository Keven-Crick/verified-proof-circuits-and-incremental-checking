#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Offline read-only verifier for Verified Proof Circuits and Incremental Checking (v1.0.0).

Pure Python 3.11+ standard library only. Nothing is written inside repro/, which may be
read-only (0555/0444) and invoked from any working directory (including /).

Checks performed:
  1. Strict SHA256SUMS manifest & source_edits.json provenance audit (0 edited .lean files).
  2. Static Lean 4.37.0 hygiene across all unpacked packages + exact 4-bucket anti-inflation
     accounting (42,197 Dual-ISA decls -> 231 unique handwritten theorems, 393 negative controls).
  3. Exact quantitative reconciliation of all headline paper-native tables, receipts, wording fixes,
     live BF16 gate-table 128-inversion audit, and live 50-pack capability-certificate audit.
  4. README/OPSEC/asset-pin hygiene checks (0 '$', 0 '\\\\', commented fenced bash blocks).
  5. 30 in-memory single-fault damaged-copy refusals (zero disk writes, zero __pycache__).

Exit codes: 0 = PASS, 1 = FAIL, 2 = usage error.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import struct
import sys
import time
from pathlib import Path
from typing import Callable

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
FORBIDDEN_LEAN_RE = re.compile(
    r"\b(?:sorry|admit|native_decide|bv_decide|unsafe|partial|implemented_by|extern|ofReduceBool|Mathlib|debug\.skipKernelTC)\b"
)
CUSTOM_AXIOM_RE = re.compile(r"^\s*axiom\b", re.M)
OPSEC_RE = re.compile(
    r"(?:"
    r"\b(?:RE|QL|POS|BDF|BD|NF|AK|PRJ|INV)-\d{4,}\b"
    r"|/(?:home|Users)/[A-Za-z0-9_.-]+"
    r"|(?i:\b(?:" + "weight" + "forge-cert|" + "wfp" + r"-cert)\b)"
    r"|\bPaper" + r"[- ]?[ABC]\b"
    r"|(?i:\bpaper" + r"_[abc]\b)"
    r"|\bR7-S\d\b"
    r"|Co-Authored" + r"-By:"
    r")"
)
BIN_EXTS = {
    ".bf16", ".pw7", ".swsp", ".u8", ".pw-cert", ".rv0", ".rv1",
    ".bin", ".dat", ".wire", ".gz", ".xz",
}
BIN_NAMES = {"answers", "external", "internal"}


class Failed(Exception):
    """Raised when a verification check fails."""


class Missing(Exception):
    """Raised when an external tool, path, or CLI argument is missing/invalid (exit 2)."""


def need(cond: bool, msg: str, exc: type[Exception] = Failed) -> None:
    if not cond:
        raise exc(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class VirtualTree:
    """Read-only view of repro/ supporting pure in-memory single-fault overrides."""

    def __init__(self, root: Path, overrides: dict[str, bytes | None] | None = None):
        self.root = root
        self.overrides = dict(overrides or {})
        self._base_files: tuple[str, ...] | None = None

    def _scan_base(self) -> tuple[str, ...]:
        if self._base_files is None:
            rels: list[str] = []
            for p in sorted(self.root.rglob("*")):
                if p.is_symlink():
                    raise Failed(f"symlink forbidden in package: {p.relative_to(self.root).as_posix()}")
                if p.is_file():
                    rels.append(p.relative_to(self.root).as_posix())
            self._base_files = tuple(rels)
        return self._base_files

    def list_files(self) -> list[str]:
        s = set(self._scan_base())
        for rel, val in self.overrides.items():
            if val is None:
                s.discard(rel)
            else:
                s.add(rel)
        return sorted(s)

    def exists(self, rel: str) -> bool:
        if rel in self.overrides:
            return self.overrides[rel] is not None
        return (self.root / rel).is_file()

    def read_bytes(self, rel: str) -> bytes:
        if rel in self.overrides:
            val = self.overrides[rel]
            if val is None:
                raise Failed(f"missing file: {rel}")
            return val
        p = self.root / rel
        if not p.is_file():
            raise Failed(f"missing file: {rel}")
        return p.read_bytes()

    def read_text(self, rel: str) -> str:
        return self.read_bytes(rel).decode("utf-8", errors="replace")

    def read_json(self, rel: str) -> dict:
        try:
            obj = json.loads(self.read_text(rel))
        except Exception as e:
            raise Failed(f"malformed JSON in {rel}: {e}")
        need(isinstance(obj, dict), f"JSON root must be object in {rel}")
        return obj

    def with_override(self, rel: str, value: bytes | None) -> "VirtualTree":
        ov = dict(self.overrides)
        ov[rel] = value
        vt = VirtualTree(self.root, ov)
        vt._base_files = self._base_files
        return vt


def writable_copy(src: Path, dst: Path) -> Path:
    """Copy a potentially 0555/0444 read-only directory tree to a writable destination."""
    import shutil
    shutil.copytree(src, dst)
    for cur, dirs, files in os.walk(dst):
        os.chmod(cur, 0o700)
        for f in files:
            os.chmod(os.path.join(cur, f), 0o600)
    return dst


def strip_lean_comments(raw: str) -> str:
    no_blk = re.sub(r"/-.*?-/", "", raw, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_blk)


def extract_lean_theorems(raw: str) -> list[str]:
    no_cmt = strip_lean_comments(raw)
    thms: list[str] = []
    ns: list[str] = []
    for ln in no_cmt.splitlines():
        s = ln.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)", s)
        if m_ns:
            ns.extend(m_ns.group(1).split("."))
            continue
        m_end = re.match(r"^end\s+([A-Za-z_][A-Za-z0-9_.']*)", s)
        if m_end:
            parts = m_end.group(1).split(".")
            if ns[-len(parts):] == parts:
                del ns[-len(parts):]
            continue
        if re.match(r"^(?:@\[[^\]]*\]\s*)*private\s+(?:theorem|lemma)\b", s):
            continue
        m_th = re.match(
            r"^(?:@\[[^\]]*\]\s*)*(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)(?![A-Za-z0-9_.'])",
            s,
        )
        if m_th:
            thms.append(".".join(ns + [m_th.group(1)]) if ns else m_th.group(1))
    return thms


def check_manifest(tree: VirtualTree) -> dict[str, str]:
    need(tree.exists("SHA256SUMS"), "missing SHA256SUMS")
    lines = [ln.strip() for ln in tree.read_text("SHA256SUMS").splitlines() if ln.strip()]
    need(bool(lines), "empty SHA256SUMS")
    listed: dict[str, str] = {}
    for ln in lines:
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", ln)
        need(m is not None, f"malformed SHA256SUMS line: {ln[:80]}")
        digest, rel = m.group(1), m.group(2)
        need(not rel.startswith("/") and ".." not in Path(rel).parts, f"unsafe manifest path: {rel}")
        need(rel not in listed, f"duplicate manifest entry: {rel}")
        need(tree.exists(rel), f"missing manifest file: {rel}")
        actual = sha256_bytes(tree.read_bytes(rel))
        need(actual == digest, f"SHA-256 mismatch for {rel}: got {actual[:12]}, want {digest[:12]}")
        listed[rel] = digest
    all_files = set(tree.list_files())
    stray = sorted(all_files - set(listed.keys()) - {"SHA256SUMS"})
    need(not stray, f"unhashed stray file(s) outside SHA256SUMS: {stray[:5]}")
    return listed


def check_source_edits(tree: VirtualTree, listed: dict[str, str] | None = None) -> list[str]:
    if listed is None:
        listed = {
            rel: sha256_bytes(tree.read_bytes(rel))
            for rel in tree.list_files()
            if rel != "SHA256SUMS"
        }
    se = tree.read_json("source_edits.json")
    for k in ("unchanged", "renamed_unchanged", "edited", "new"):
        need(isinstance(se.get(k), dict), f"source_edits.json missing dict key {k}")
    need(se.get("edited_lean_files") == 0, "source_edits.json edited_lean_files must be 0")

    unch = se["unchanged"]
    ren = se["renamed_unchanged"]
    ed = se["edited"]
    nw = se["new"]

    all_sets = [set(unch), set(ren), set(ed), set(nw)]
    for i in range(len(all_sets)):
        for j in range(i + 1, len(all_sets)):
            ov = all_sets[i] & all_sets[j]
            need(not ov, f"overlapping source_edits.json categories: {sorted(ov)[:3]}")

    covered = set().union(*all_sets)
    expected = set(listed.keys())
    need(covered == expected, f"source_edits.json coverage mismatch: missing={sorted(expected - covered)[:3]} extra={sorted(covered - expected)[:3]}")

    # HARD INVARIANT: 0 edited or renamed .lean files
    for rel in ed:
        need(not rel.endswith(".lean"), f"edited .lean file forbidden: {rel}")
    for rel in ren:
        need(not rel.endswith(".lean"), f"renamed .lean file forbidden: {rel}")

    lean_unch = 0
    for rel, meta in unch.items():
        need(meta.get("sha256") == listed[rel], f"source_edits.json unchanged SHA mismatch: {rel}")
        if rel.endswith(".lean"):
            lean_unch += 1
    for rel, meta in ren.items():
        need(meta.get("sha256") == listed[rel] == meta.get("recorded_sha256"), f"source_edits.json renamed SHA mismatch: {rel}")
    for rel, meta in ed.items():
        need(meta.get("public_sha256") == listed[rel], f"source_edits.json edited SHA mismatch: {rel}")
        need(meta.get("recorded_sha256") != listed[rel], f"source_edits.json no-op edit: {rel}")

    # Verify assets.sha256 matches expected_output.json
    exp = tree.read_json("expected_output.json")
    asset_lines = [ln.strip() for ln in tree.read_text("assets.sha256").splitlines() if ln.strip()]
    parsed_assets: dict[str, str] = {}
    for ln in asset_lines:
        m = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_.-]+\.tar\.xz)", ln)
        need(m is not None, f"malformed assets.sha256 line: {ln[:80]}")
        parsed_assets[m.group(2)] = m.group(1)
    exp_assets = {a["name"]: a["sha256"] for a in exp["companion_assets"]}
    need(parsed_assets == exp_assets and len(parsed_assets) == 7, "companion asset pin mismatch between assets.sha256 and expected_output.json")

    return [
        f"Manifest & provenance: {len(listed)} hashed files OK, {lean_unch} byte-identical .lean files (0 edited), {len(ed)} documented non-Lean scrubs, {len(parsed_assets)} pinned companion .tar.xz assets"
    ]


def check_lean_static(tree: VirtualTree) -> list[str]:
    rec = tree.read_json("lean_verification_receipt.json")
    need(rec.get("disposition") == "VERIFIED" and rec.get("verdict") == "PASS", "receipt verdict must be VERIFIED/PASS")
    need(rec.get("exit_code") == 0 and rec.get("complete") is True, "receipt incomplete or nonzero exit")
    need(rec.get("leanchecker_fresh_pass") is True and rec.get("leanchecker_fresh_roots") == 6, "receipt missing 6 --fresh roots")
    need(set(rec.get("leanchecker_fresh_isa", [])) == {"x86_64", "aarch64"}, "receipt missing x86_64 and aarch64 ISAs")
    runs = rec.get("dual_isa_runs", [])
    need(len(runs) == 2 and {r.get("isa") for r in runs} == {"x86_64", "aarch64"}, "receipt dual_isa_runs must cover both ISAs")
    for r in runs:
        need(r.get("verdict") == "PASS" and r.get("exit_code") == 0 and r.get("complete") is True and r.get("fresh_roots") == 6, f"invalid dual-ISA run: {r.get('isa')}")
    need(not rec.get("nonstandard_axioms") and not rec.get("forbidden_tokens_in_code"), "receipt reports nonstandard axioms or forbidden tokens")
    need(set(rec.get("axioms_reported", [])) <= ALLOWED_AXIOMS, f"receipt nonstandard axiom in axioms_reported: {rec.get('axioms_reported')}")
    scope = rec.get("scope", {})
    need(bool(scope.get("covers")) and bool(scope.get("does_not_cover")), "receipt scope fence missing")

    # Verify exact 4-bucket anti-inflation accounting
    ai = rec["anti_inflation_decomposition"]
    need(ai["total_public_declarations"] == 42197, "anti-inflation total must be 42197")
    need(ai["bucket_c_generated_concrete_declarations"] == 39226, "anti-inflation generated count must be 39226")
    need(ai["non_theorem_defs_inductives_recursors"] == 2633, "anti-inflation non-theorem count must be 2633")
    need(ai["raw_handwritten_theorems"] == 338, "anti-inflation raw handwritten must be 338")
    need(ai["bucket_c_generated_concrete_declarations"] + ai["non_theorem_defs_inductives_recursors"] + ai["raw_handwritten_theorems"] == ai["total_public_declarations"], "anti-inflation 42197 sum mismatch")
    need(ai["intra_paper_cross_root_duplicates_removed"] == 65 and ai["sibling_paper_inherited_theorems_removed"] == 42, "anti-inflation dedup counts mismatch")
    need(ai["unique_paper_native_handwritten_theorems"] == 231, "anti-inflation unique handwritten theorems must be 231")
    need(ai["raw_handwritten_theorems"] - ai["intra_paper_cross_root_duplicates_removed"] - ai["sibling_paper_inherited_theorems_removed"] == ai["unique_paper_native_handwritten_theorems"], "anti-inflation unique formula mismatch")
    need(ai["bucket_a_core_kernel_logic_gate_tx_theorems"] == 139 and ai["bucket_b_bridge_service_serialization_admission_theorems"] == 92, "anti-inflation core/bridge split must be 139+92")
    need(ai["bucket_a_core_kernel_logic_gate_tx_theorems"] + ai["bucket_b_bridge_service_serialization_admission_theorems"] == ai["unique_paper_native_handwritten_theorems"], "anti-inflation core+bridge sum mismatch")

    bd = ai["bucket_d_breakdown"]
    need(ai["bucket_d_dual_isa_negative_controls_total"] == 393, "anti-inflation negative controls must be 393")
    need(bd["source_code_mutations"] == 122 and bd["ill_typed_derivations"] == 88 and bd["batched_false_claim_decide_refutations"] == 183, "negative-control 122+88+183 breakdown mismatch")
    need(bd["source_code_mutations"] + bd["ill_typed_derivations"] + bd["batched_false_claim_decide_refutations"] == 393, "negative-control sum mismatch")
    need(sum(r["public_declarations"] for r in ai["by_root"].values()) == 42197, "by_root public decl sum mismatch")
    need(sum(r["negative_controls"] for r in ai["by_root"].values()) == 393, "by_root control sum mismatch")
    need(ai["appendix_non_dual_isa_separate"]["dual_isa_replayed"] is False and ai["appendix_non_dual_isa_separate"]["handwritten_theorems"] == 30, "appendix_sparse must stay fenced non-Dual-ISA")

    # Static check every unpacked Lean package under lean/
    pkgs = rec["packages"]
    need(pkgs["appendix_sparse"].get("dual_isa_fresh") is False, "appendix_sparse must have dual_isa_fresh=false")
    lean_files_checked = 0
    for pkg_name, pmeta in pkgs.items():
        pdir = f"lean/{pkg_name}"
        need(tree.read_text(f"{pdir}/lean-toolchain").strip() == "leanprover/lean4:v4.37.0", f"toolchain pin mismatch in {pdir}")
        lm = tree.read_json(f"{pdir}/lake-manifest.json")
        need(lm.get("packages") == [], f"external packages forbidden in {pdir}/lake-manifest.json")
        need(tree.exists(f"{pdir}/lakefile.toml"), f"missing lakefile.toml in {pdir}")

        expected_files = pmeta["files_sha256"]
        actual_lean = sorted(
            rel[len(pdir) + 1:] for rel in tree.list_files()
            if rel.startswith(pdir + "/") and rel.endswith(".lean")
        )
        need(actual_lean == sorted(expected_files.keys()), f"Lean file set mismatch in {pdir}")

        all_qual_thms: list[str] = []
        hash_checks: list[tuple[str, str, str]] = []
        for fn in actual_lean:
            rel = f"{pdir}/{fn}"
            raw_bytes = tree.read_bytes(rel)
            raw = raw_bytes.decode("utf-8")
            no_cmt = strip_lean_comments(raw)
            m_forb = FORBIDDEN_LEAN_RE.search(no_cmt)
            if m_forb is not None:
                raise Failed(f"forbidden Lean token {m_forb.group(0)} in {rel}")
            need(CUSTOM_AXIOM_RE.search(no_cmt) is None, f"custom axiom forbidden in {rel}")
            thms = extract_lean_theorems(raw)
            need(len(thms) == pmeta["theorems_by_file"][fn], f"theorem count mismatch in {rel}: got {len(thms)}, want {pmeta['theorems_by_file'][fn]}")
            if fn != "Audit.lean":
                all_qual_thms.extend(thms)
            hash_checks.append((rel, sha256_bytes(raw_bytes), expected_files[fn]))
            lean_files_checked += 1

        # Audit.lean 1:1 parity for p3_direct
        if "Audit.lean" in actual_lean:
            atxt = strip_lean_comments(tree.read_text(f"{pdir}/Audit.lean"))
            audited = re.findall(r"#print\s+axioms\s+([A-Za-z0-9_.']+)", atxt)
            need(len(audited) == len(set(audited)), f"duplicate #print axioms in {pdir}/Audit.lean")
            decl_set = set(all_qual_thms)
            missing = sorted(q for q in decl_set if q not in audited and q.split(".", 1)[-1] not in audited)
            need(not missing, f"Audit.lean parity mismatch in {pdir}: missing {missing[:5]}")

        for rel, got_h, want_h in hash_checks:
            need(got_h == want_h, f"Lean file SHA mismatch: {rel}")

        # Validate recorded axiom map uses only allowed axioms
        for th_name, ax_list in pmeta.get("axioms_by_theorem", {}).items():
            need(set(ax_list) <= ALLOWED_AXIOMS, f"nonstandard axiom on {th_name}: {ax_list}")

    return [
        f"Lean static & anti-inflation: {lean_files_checked} .lean files across 7 packages (6 Dual-ISA + 1 fenced appendix), packages=[], 0 forbidden tokens; 42,197 decls = 39,226 (92.96%) gen + 2,633 defs + 338 raw -> 231 unique (139 core + 92 bridge); 393 controls = 122 + 88 + 183"
    ]


def _check_p3_bf16_live(w: bytes, panel_wire: bytes, gpu_probe: list[int], gpu_answer: list[int]) -> int:
    """Recompute the 128-entry BF16 gate table directly from checker.bf16, replay all 121 panel frames,
    and verify all 128 single-entry BF16 truth inversions (0x0000 <-> 0x3D80) are rejected."""
    need(len(w) == 512, f"checker.bf16 length {len(w)} != 512")
    const_tail = bytes.fromhex("8041803f004300bf")
    special = {
        25: [0, 1, 1, 1],
        26: [1, 0, 0, 1],
        27: [1, 1, 0, 0],
        28: [0, 1, 1, 1],
        30: [0, 0, 0, 0],
        31: [1, 1, 1, 1],
    }

    def read_table(buf: bytes) -> list[list[int]]:
        tab: list[list[int]] = []
        for j in range(32):
            row = buf[j * 16 : j * 16 + 16]
            need(row[8:] == const_tail, "checker.bf16 constants mismatch")
            u = [int.from_bytes(row[k : k + 2], "little") for k in range(0, 8, 2)]
            need(all(v in (0, 15744) for v in u), "checker.bf16 down projection word invalid")
            t = [int(bool(v)) for v in u]
            need(t == special.get(j, [0, 0, 0, 1]), "checker.bf16 truth table mismatch")
            tab.append(t)
        return tab

    base = read_table(w)
    # 6 distinct Boolean functions across the 32 named opcodes
    need(len({tuple(r) for r in base}) == 6, "expected 6 distinct Boolean functions in checker.bf16")
    need(sum(base, []) == gpu_probe, "checker.bf16 does not match recorded 128-entry GPU gate probe")

    # Independently evaluate all 121 GPU panel frames from panel.wire
    rows = panel_wire.split(b"\xff")
    need(len(rows) == 122 and not rows.pop(), "panel.wire frame count mismatch")
    replayed: list[int] = []
    for g in rows:
        st: list[int] = []
        for b in g:
            if b in (32, 33):
                st.append(b - 32)
            else:
                need(b < 32 and len(st) >= 2, "panel.wire gate arity error")
                y = st.pop()
                x = st.pop()
                st.append(base[b][2 * x + y])
        need(len(st) == 1, "panel.wire stack root error")
        replayed.append(st[0])
    need([bool(x) for x in replayed] == [bool(x) for x in gpu_answer], "live panel.wire replay disagrees with gpu.json")

    # Flip each of the 128 truth entries to the opposite valid BF16 value (0x0000 <-> 0x3D80)
    inversions = 0
    for j in range(32):
        for x in range(4):
            t = bytearray(w)
            t[j * 16 + 2 * x + 1] ^= 0x3D
            t[j * 16 + 2 * x] ^= 0x80
            try:
                read_table(bytes(t))
            except Failed as e:
                need("truth" in str(e), f"unexpected BF16 rejection reason: {e}")
                inversions += 1
            else:
                raise Failed("escaped BF16 truth inversion")
    need(inversions == 128, f"expected 128 BF16 truth inversions rejected, got {inversions}")
    return inversions


def _check_p4_packs_live(tree: VirtualTree) -> int:
    """Verify all 50 .pw-cert capability packs match policy.u8, manifest.json, header framing, and install/remove round-trip."""
    policy = tree.read_bytes("tracks/p4_transactions/packs/policy.u8")
    mf = tree.read_json("tracks/p4_transactions/packs/manifest.json")
    W = 1536
    need(len(policy) == 50 * W and sha256_bytes(policy) == mf["policy"], "p4 policy.u8 digest/length mismatch")
    Z = bytes(W)
    for i in range(1, 51):
        rel = f"tracks/p4_transactions/packs/{i:02d}.pw-cert"
        b = tree.read_bytes(rel)
        need(len(b) == W and b[:5] == b"PWC1\x01", f"p4 pack header invalid: {rel}")
        need(b[5] == i, f"p4 pack port binding mismatch in {rel}: got {b[5]}, want {i}")
        need(b == policy[(i - 1) * W : i * W], f"p4 pack does not match policy.u8 slot {i}")
        need(sha256_bytes(b) == mf["files"][i - 1], f"p4 pack SHA mismatch vs manifest.json: {rel}")
        need(sha256_bytes(policy[: i * W] + Z * (50 - i)) == mf["roots"][str(i)], f"p4 prefix root hash mismatch at {i}")
    return 50


def check_quantitative(tree: VirtualTree) -> list[str]:
    exp = tree.read_json("expected_output.json")
    wc = exp["wording_contract"]
    need(
        wc.get("incremental_replay_label") == "matched per-attempt checker replay wall time and energy",
        "wording contract regression: incremental replay label must be 'matched per-attempt checker replay wall time and energy'",
    )
    need(wc.get("k8_refuted_closures_qwen4") == "0/3" and wc.get("k8_refuted_closures_muse") == "0/3", "wording contract K8 refuted must be 0/3 for both models")
    need(wc.get("original_discovery_claimed") is False, "Original Discovery must not be claimed")

    # Track 1: p1_wire
    c1 = tree.read_json("tracks/p1_wire/results/counts.json")
    m1 = json.loads(tree.read_text("tracks/p1_wire/results/mutations.json"))
    p1_acc = c1["induct"] + c1["congruence"] + c1["lemmas"] + c1["php"] + c1["wheel"] + c1["tseitin"]
    p1_inc = c1["fuel"] + c1["width"]
    p1_reg = c1["identity"] + c1["ill_application"] + c1["composition"]
    p1_tot = sum(c1.values())
    p1_rej = p1_tot - p1_acc - p1_inc - p1_reg
    e1 = exp["p1_wire"]
    need(p1_acc == e1["held_out_accept"] == 10464, f"p1 accept mismatch: {p1_acc}")
    need(p1_rej == e1["held_out_reject"] == 96672, f"p1 reject mismatch: {p1_rej}")
    need(p1_inc == e1["held_out_inconclusive_I"] == 7584, f"p1 inconclusive mismatch: {p1_inc}")
    need(p1_tot == e1["with_regressions_total"] == 114723, f"p1 total mismatch: {p1_tot}")
    need(len(m1) == 48 and sum(x["name"].startswith("rup_") for x in m1) == 8, "p1 mutations count mismatch")

    # Track 2: p3_direct (including live BF16 128-inversion check)
    m3 = tree.read_json("tracks/p3_direct/receipts/metrics.json")
    cost3 = tree.read_json("tracks/p3_direct/receipts/cost.json")
    gpu3 = tree.read_json("tracks/p3_direct/receipts/gpu.json")
    mut3 = json.loads(tree.read_text("tracks/p3_direct/receipts/mutants.json"))
    e3 = exp["p3_direct"]
    bf16_inv = _check_p3_bf16_live(
        tree.read_bytes("tracks/p3_direct/weights/checker.bf16"),
        tree.read_bytes("tracks/p3_direct/panel.wire"),
        gpu3["probe"],
        gpu3["answer"],
    )
    need(m3["total"] == e3["total_frames"] == 118283 and m3["accepted"] == e3["accept"] == 10762, "p3 frame counts mismatch")
    need(len(gpu3["answer"]) == e3["recorded_gpu_panel_frames"] == 121 and gpu3["changed"] == 0, "p3 GPU panel mismatch")
    need(gpu3["clean"] == gpu3["stock"] and gpu3["answer"] == gpu3["attack"], "p3 GPU attack/clean parity mismatch")
    need(abs(cost3["rup"]["proof_ids_per_hint"] - e3["rup_proof_ids_per_hint"]) < 1e-4, "p3 proof_ids_per_hint mismatch")
    need(abs(cost3["rup"]["positions_per_hint"] - e3["rup_private_positions_per_hint"]) < 1e-3, "p3 positions_per_hint mismatch")
    need(len(mut3) == 44 and bf16_inv == 128, "p3 mutation/inversion count mismatch")

    # Track 3: p4_transactions (exact Table 3 reconciliation + live 50-pack audit)
    d4 = tree.read_json("tracks/p4_transactions/results/derived.json")
    e4 = exp["p4_transactions"]
    packs_ok = _check_p4_packs_live(tree)
    need(packs_ok == 50, "p4 packs count mismatch")
    live_att = sum(d4["live"][f"{m}{L}"]["attempts"] for m in ("q", "m") for L in (10, 50, 200, 1000))
    live_rej = sum(d4["live"][f"{m}{L}"]["B"] for m in ("q", "m") for L in (10, 50, 200, 1000))
    live_fwd = sum(d4["live"][f"{m}{L}"]["calls"] for m in ("q", "m") for L in (10, 50, 200, 1000))
    need(live_att == e4["live_attempts_total"] == 2690 and live_att - live_rej == e4["live_commits"] == 2520, "p4 live attempt totals mismatch")
    need(live_rej == e4["live_rejections"] == 170 and live_fwd == e4["live_model_forwards"] == 1980, "p4 live rejection/forward totals mismatch")
    need(d4["admission"]["distinctBadRequests"] == e4["distinct_negative_requests"] == 1380, "p4 admission negative count mismatch")

    for mk, ml in (("q", "Qwen4-35B-A3B"), ("m", "Muse-Glimmer-1.5-30B")):
        for L in (10, 50, 200, 1000):
            k = f"{mk}{L}"
            row = e4["table3_by_model"][ml][str(L)]
            lv, st, tm = d4["live"][k], d4["stream"][k], d4["timings"][k]
            need(lv["attempts"] == row["visits_incremental"] and lv["visits"] == row["visits_from_root"], f"p4 visits mismatch on {k}")
            need(abs(round(st["timeRatio"], 2) - row["matched_per_attempt_checker_replay"]["paired_median_time_ratio"]) < 1e-6, f"p4 paired ratio mismatch on {k}")
            need(abs(round(st["ns"][1] / st["ns"][0], 2) - row["matched_per_attempt_checker_replay"]["marginal_median_time_ratio"]) < 1e-6, f"p4 marginal ratio mismatch on {k}")
            need(abs(round(tm["cudaRatio"], 3) - row["bulk_one_kernel_cuda_replay"]["paired_median_time_ratio"]) < 1e-6, f"p4 bulk CUDA ratio mismatch on {k}")
            need(abs(round(tm["rvNs"][0] / 1e3, 2) - row["emulated_scalar_rv32im_replay"]["i_us"]) < 1e-6, f"p4 RV32IM i_us mismatch on {k}")
    # Headline L=1000 checks
    q1000 = e4["table3_by_model"]["Qwen4-35B-A3B"]["1000"]
    m1000 = e4["table3_by_model"]["Muse-Glimmer-1.5-30B"]["1000"]
    need(q1000["visits_from_root"] == 526000 and q1000["visits_incremental"] == 1050, "p4 L=1000 visits mismatch")
    need(q1000["matched_per_attempt_checker_replay"]["paired_median_time_ratio"] == 17.84, "p4 Q 17.84x mismatch")
    need(m1000["matched_per_attempt_checker_replay"]["paired_median_time_ratio"] == 19.84, "p4 M 19.84x mismatch")
    need(q1000["matched_per_attempt_checker_replay"]["marginal_median_time_ratio"] == 17.53, "p4 Q marginal 17.53x mismatch")
    need(m1000["matched_per_attempt_checker_replay"]["marginal_median_time_ratio"] == 19.44, "p4 M marginal 19.44x mismatch")
    need(q1000["bulk_one_kernel_cuda_replay"]["paired_median_time_ratio"] == 356.727, "p4 Q bulk 356.727x mismatch")
    need(m1000["bulk_one_kernel_cuda_replay"]["paired_median_time_ratio"] == 365.257, "p4 M bulk 365.257x mismatch")

    # Track 4: p6_search (falsification honesty)
    d6 = tree.read_json("tracks/p6_search/results/posthoc.json")
    ln6 = json.loads(tree.read_text("tracks/p6_search/audit/lean_negative.json"))
    e6 = exp["p6_search"]
    abcda = d6["blind"]["ABCDA"]["actual"]
    need(len(abcda) == e6["post_hoc_blind_ABCDA_closures_of_60"] == 14, "p6 blind ABCDA must be 14/60")
    need({"P09", "P47", "P56"}.issubset(set(abcda)), "p6 blind ABCDA must cover all 3 Q inline wins")
    need(e6["clean_generated_qwen4"] == [0, 0, 0, 0] and e6["clean_generated_muse"] == [0, 0, 0, 0], "p6 clean solves must be 0/60")
    need(e6["final_generated_qwen4"] == [0, 3, 0, 0] and e6["final_generated_muse"] == [0, 0, 0, 0], "p6 final solves must be Q [0,3,0,0] / M [0,0,0,0]")
    need(e6["refuted_or_spoof_closures_all_arms"] == 0 and len(ln6) == 88, "p6 safety/mutant count mismatch")

    # Track 5: pr3_batch (K8 closed-grammar control, explicit 0/3 refuted per model!)
    er3 = exp["pr3_batch"]
    t_r3 = tree.read_text("tracks/pr3_batch/TABLES.md")
    need(er3["k8_provable_closed_qwen4"] == 5 and er3["k8_provable_closed_muse"] == 5, "pr3 K8 provable must be 5/5 per model")
    need(er3["k8_refuted_closed_qwen4"] == 0 and er3["k8_refuted_closed_muse"] == 0, "pr3 K8 refuted must be 0/3 per model")
    need("|K8|5|0|21|0|1269|2.47173|" in t_r3 and "|K8|5|0|21|0|1120|4.68459|" in t_r3, "pr3 TABLES.md K8 row mismatch")
    need(er3["k8_wall_ratio_vs_p0_qwen4"] == 2.12 and er3["k8_wall_ratio_vs_p0_muse"] == 2.07 and er3["wall_target_missed"] is True, "pr3 K8 wall ratio mismatch")
    m_r3 = tree.read_json("tracks/pr3_batch/results/metrics.json")
    for mk, exp_key, want_ceil in (
        ("q", "prefill_ceiling_ratio_qwen4", 2.75),
        ("m", "prefill_ceiling_ratio_muse", 2.73),
    ):
        p0 = [t for t in m_r3[mk]["trials"] if t["arm"] == 0]
        need(len(p0) == 8, f"pr3 {mk} P0 trial count mismatch")
        p0_wall = sum(t["wall"] for t in p0)
        p0_fwd = sum(t["forward"] for t in p0)
        p0_cont = sum(t["cont"] for t in p0)
        need(round(p0_wall / (p0_fwd - p0_cont), 2) == er3[exp_key] == want_ceil, f"pr3 {mk} prefill ceiling mismatch")
        need(round(p0_wall / (p0_wall - p0_cont), 2) == want_ceil, f"pr3 {mk} wall prefill ceiling mismatch")

    # Track 6: pr5_service (845-byte images + 110,003 records)
    er5 = exp["pr5_service"]
    qw_img = tree.read_bytes("tracks/pr5_service/weights/qwen4.pw7")
    gl_img = tree.read_bytes("tracks/pr5_service/weights/glimmer.pw7")
    ext5 = json.loads(tree.read_text("tracks/pr5_service/results/external.json"))
    mut5 = json.loads(tree.read_text("tracks/pr5_service/results/mutations.json"))
    rej5 = tree.read_json("tracks/pr5_service/results/rejections.json")
    need(len(qw_img) == 845 and sha256_bytes(qw_img) == er5["qwen4_image_sha256"], "pr5 qwen4.pw7 image mismatch")
    need(len(gl_img) == 845 and sha256_bytes(gl_img) == er5["glimmer_image_sha256"], "pr5 glimmer.pw7 image mismatch")
    need(sum(x["pairs"] for x in ext5) * 2 == er5["external_declarations"] == 20004 and len(ext5) == 32, "pr5 external shard count mismatch")
    need(len(mut5) == 103 and rej5["images"] == 177 and rej5["loader_rejections"] == 354, "pr5 control/rejection mismatch")
    need(er5["accept"] + er5["reject"] + er5["frame"] + er5["inconclusive"] + er5["abort"] == er5["total_records"] == 110003, "pr5 record total mismatch")

    # Appendix: appendix_sparse (non-Dual-ISA)
    e_ap = exp["appendix_sparse"]
    swsp = tree.read_bytes("tracks/appendix_sparse/data/checker.swsp")
    par4 = tree.read_json("tracks/appendix_sparse/results/parity.json")
    sum4 = tree.read_json("tracks/appendix_sparse/results/summary.json")
    need(e_ap["dual_isa_replayed"] is False, "appendix_sparse must stay non-Dual-ISA")
    need(len(swsp) == e_ap["swsp_file_bytes"] == 43408 and swsp[:4] == b"SWSP", "appendix checker.swsp header/size mismatch")
    need(par4["byteDiff"] == [0, 0, 0] and par4["bytes"] == 576454656 and par4["denseBytes"] == 1702334848, "appendix parity mismatch")
    need(sum(sum4["controls"].values()) == e_ap["controls_total"] == 392, "appendix controls count mismatch")

    return [
        "Quantitative reconciliation: p1 (10,464/96,672/7,584), p3 (118,283 frames + 128/128 live BF16 inversions, 1.70034 IDs vs 92.4203 pos/hint), p4 (50/50 live .pw-cert packs, 17.84x/19.84x paired replay vs 17.53x/19.44x marginal, 356.727x/365.257x bulk, ~7 us RV32IM), p6 (0/60 primary vs 14/60 blind ABCDA), pr3 (5/5 provable, 0/3 refuted each, 2.12x/2.07x), pr5 (845 B images, 110,003 records), appendix (43,408 B SWSP, 0 diffs) OK"
    ]


def check_readme_and_opsec(tree: VirtualTree) -> list[str]:
    rm = tree.read_text("README.md")
    need("$" not in rm, "README.md contains forbidden '$' character")
    need("\\\\" not in rm, "README.md contains forbidden double backslash '\\\\'")
    in_bash = False
    for idx, ln in enumerate(rm.splitlines(), 1):
        s = ln.strip()
        if s.startswith("```"):
            in_bash = (not in_bash) and s in ("```bash", "```sh")
            continue
        if in_bash and s and not s.startswith("#"):
            # Require actual shell commands (no un-commented English prose lines)
            first = s.split()[0]
            need(first in ("python3", "lake", "lean", "sha256sum", "tar", "xz", "bash", "cd", "export"), f"uncommented prose in README bash block line {idx}: {s[:60]}")

    for rel in tree.list_files():
        p = Path(rel)
        need(not rel.startswith(".github/workflows"), f"forbidden GitHub Actions workflow: {rel}")
        need(p.suffix != ".olean", f"forbidden precompiled .olean file: {rel}")
        data = tree.read_bytes(rel)
        need(not data.startswith(b"\x7fELF"), f"forbidden ELF binary: {rel}")
        if p.suffix.lower() in BIN_EXTS or p.name in BIN_NAMES:
            continue
        txt = data.decode("utf-8", errors="replace")
        m = OPSEC_RE.search(txt)
        if m is not None:
            raise Failed(f"forbidden OPSEC/legacy string {m.group(0)!r} in {rel}")
        if rel != "ATTRIBUTION.md" and re.search(r"(?i:\b" + "weight" + r"forge\b)", txt):
            raise Failed(f"forbidden colliding product name in {rel}")
    return ["README & OPSEC hygiene: 0 '$', 0 '\\\\', clean bash fences, 0 ELF/.olean/.github/workflows, 0 OPSEC leaks"]


def _expect_fail(name: str, expected_substr: str, fn: Callable[[], object]) -> None:
    try:
        fn()
    except Failed as e:
        msg = str(e)
        if expected_substr.lower() not in msg.lower():
            raise Failed(f"damaged copy {name} failed for unexpected reason: got {msg!r}, want {expected_substr!r}")
        return
    raise Failed(f"damaged copy {name} unexpectedly PASSED (expected failure containing {expected_substr!r})")


def check_damaged_copies(base_tree: VirtualTree) -> list[str]:
    def edit_text(rel: str, old: str, new: str) -> VirtualTree:
        txt = base_tree.read_text(rel)
        need(old in txt, f"internal test anchor missing in {rel}: {old!r}", RuntimeError)
        return base_tree.with_override(rel, txt.replace(old, new, 1).encode("utf-8"))

    def edit_json(rel: str, mutator: Callable[[dict], None]) -> VirtualTree:
        d = base_tree.read_json(rel)
        mutator(d)
        return base_tree.with_override(rel, (json.dumps(d, indent=2) + "\n").encode("utf-8"))

    def flip_byte(rel: str, idx: int, xor_mask: int = 0x01) -> VirtualTree:
        b = bytearray(base_tree.read_bytes(rel))
        b[idx] ^= xor_mask
        return base_tree.with_override(rel, bytes(b))

    faults: list[tuple[str, str, VirtualTree, Callable[[VirtualTree], object]]] = [
        # Manifest & provenance (7)
        ("manifest_corrupt_byte", "SHA-256 mismatch", flip_byte("expected_output.json", 10), check_manifest),
        ("manifest_stray_file", "unhashed stray file", base_tree.with_override("stray_probe.txt", b"x"), check_manifest),
        ("manifest_missing_file", "missing manifest file", base_tree.with_override("LICENSE", None), check_manifest),
        ("source_edits_lean_edited", "edited_lean_files", edit_json("source_edits.json", lambda d: d.update(edited_lean_files=1)), check_source_edits),
        ("source_edits_lean_in_edited", "edited .lean file forbidden", edit_json("source_edits.json", lambda d: (d["edited"].__setitem__("lean/p4_transactions/Live.lean", {"public_sha256": d["unchanged"].pop("lean/p4_transactions/Live.lean")["sha256"], "recorded_sha256": "0" * 64}))), check_source_edits),
        ("source_edits_missing_entry", "coverage mismatch", edit_json("source_edits.json", lambda d: d["new"].pop("README.md")), check_source_edits),
        ("assets_sha_mismatch", "companion asset pin mismatch", edit_text("assets.sha256", "p1-corpus.tar.xz", "p1-corrupt.tar.xz"), check_source_edits),
        # Static Lean hygiene (7)
        ("lean_p4_sorry", "forbidden Lean token sorry", edit_text("lean/p4_transactions/ProofWeight.lean", "end ProofWeight", "theorem bad : False := by sorry\nend ProofWeight"), check_lean_static),
        ("lean_p3_axiom", "custom axiom forbidden", edit_text("lean/p3_direct/Latch.lean", "end Direct", "axiom trust : False\nend Direct"), check_lean_static),
        ("lean_pr3_native_decide", "forbidden Lean token native_decide", edit_text("lean/pr3_batch/Batch.lean", "end PW", "theorem bad : 1 = 1 := by native_decide\nend PW"), check_lean_static),
        ("lean_p1_mathlib", "forbidden Lean token Mathlib", edit_text("lean/p1_wire/Wire.lean", "import Rup", "import Mathlib\nimport Rup"), check_lean_static),
        ("lean_p3_audit_drop", "Audit.lean parity mismatch", edit_text("lean/p3_direct/Audit.lean", "#print axioms Direct.antiSpoof\n", ""), check_lean_static),
        ("lean_p4_ext_pkg", "external packages forbidden", edit_json("lean/p4_transactions/lake-manifest.json", lambda d: d.update(packages=[{"name": "mathlib"}])), check_lean_static),
        ("lean_p4_bad_toolchain", "toolchain pin mismatch", base_tree.with_override("lean/p4_transactions/lean-toolchain", b"leanprover/lean4:v4.36.0\n"), check_lean_static),
        # Receipt & anti-inflation (7)
        ("receipt_fail_verdict", "receipt verdict", edit_json("lean_verification_receipt.json", lambda d: d.update(verdict="FAIL")), check_lean_static),
        ("receipt_no_fresh", "missing 6 --fresh roots", edit_json("lean_verification_receipt.json", lambda d: d.update(leanchecker_fresh_pass=False)), check_lean_static),
        ("receipt_single_isa", "both ISAs", edit_json("lean_verification_receipt.json", lambda d: d.update(dual_isa_runs=[r for r in d["dual_isa_runs"] if r["isa"] == "x86_64"])), check_lean_static),
        ("receipt_bad_axiom", "nonstandard axiom", edit_json("lean_verification_receipt.json", lambda d: d["axioms_reported"].append("sorryAx")), check_lean_static),
        ("receipt_anti_inflation", "must be 231", edit_json("lean_verification_receipt.json", lambda d: d["anti_inflation_decomposition"].update(unique_paper_native_handwritten_theorems=42197)), check_lean_static),
        ("receipt_controls_sum", "breakdown mismatch", edit_json("lean_verification_receipt.json", lambda d: d["anti_inflation_decomposition"]["bucket_d_breakdown"].update(source_code_mutations=393)), check_lean_static),
        ("receipt_appendix_fence", "non-Dual-ISA", edit_json("lean_verification_receipt.json", lambda d: d["anti_inflation_decomposition"]["appendix_non_dual_isa_separate"].update(dual_isa_replayed=True)), check_lean_static),
        # Quantitative & wording & live binary controls (6)
        ("p3_bf16_truth_flip", "down projection", flip_byte("tracks/p3_direct/weights/checker.bf16", 1, 0x01), check_quantitative),
        ("p4_ratio_drift", "paired ratio mismatch", edit_json("tracks/p4_transactions/results/derived.json", lambda d: d["stream"]["q1000"].update(timeRatio=20.0)), check_quantitative),
        ("p4_wording_regression", "wording contract regression", edit_json("expected_output.json", lambda d: d["wording_contract"].update(incremental_replay_label="matched online wall/energy")), check_quantitative),
        ("p4_pack_corrupt", "policy.u8 slot", flip_byte("tracks/p4_transactions/packs/17.pw-cert", 100), check_quantitative),
        ("p6_falsification_hide", "final solves must be", edit_json("expected_output.json", lambda d: d["p6_search"].update(final_generated_qwen4=[0, 3, 14, 0])), check_quantitative),
        ("pr3_k8_refuted_bug", "K8 refuted must be 0/3", edit_json("expected_output.json", lambda d: d["pr3_batch"].update(k8_refuted_closed_muse=3)), check_quantitative),
        # README & OPSEC fences (3)
        ("readme_dollar_sign", "forbidden '$'", base_tree.with_override("README.md", (base_tree.read_text("README.md") + "\n$x$\n").encode("utf-8")), check_readme_and_opsec),
        ("readme_backslash", "double backslash", base_tree.with_override("README.md", (base_tree.read_text("README.md") + "\n\\\\\n").encode("utf-8")), check_readme_and_opsec),
        ("opsec_leak_probe", "forbidden OPSEC", edit_text("tracks/p3_direct/src/stock.py", "MODEL_DIR", "/" + "home" + "/" + "localuser"), check_readme_and_opsec),
    ]
    need(len(faults) == 30, f"expected 30 damaged-copy controls, got {len(faults)}", RuntimeError)
    for name, substr, bad_tree, checker in faults:
        _expect_fail(name, substr, lambda t=bad_tree, fn=checker: fn(t))
    return [f"In-memory fail-closed damaged copies: {len(faults)}/{len(faults)} single-fault virtual trees refused (0 disk writes)"]


def everything() -> list[str]:
    tree = VirtualTree(ROOT)
    listed = check_manifest(tree)
    lines: list[str] = []
    lines += check_source_edits(tree, listed)
    lines += check_lean_static(tree)
    lines += check_quantitative(tree)
    lines += check_readme_and_opsec(tree)
    lines += check_damaged_copies(tree)
    return lines


def main() -> int:
    t0 = time.monotonic()
    if len(sys.argv) > 1:
        if len(sys.argv) == 2 and sys.argv[1] in ("-h", "--help"):
            print(__doc__)
            return 0
        print("ERROR: unexpected arguments; see --help", file=sys.stderr)
        return 2
    try:
        lines = everything()
    except Failed as e:
        print(f"FAIL: {e}", file=sys.stderr)
        return 1
    except Missing as e:
        print(f"ERROR: {e}", file=sys.stderr)
        return 2
    print(f"PASS verify_all ({time.monotonic() - t0:.2f} s)")
    for ln in lines:
        print("  " + ln)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

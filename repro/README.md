# Verified Proof Circuits and Incremental Checking in Language-Model Inference

Keven Crick, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205). Repository slug: `verified-proof-circuits-and-incremental-checking`. Version `1.0.0` (2026-12-29). Version DOI: `10.5281/zenodo.25762553` | Concept DOI: `10.5281/zenodo.25762552`. License: Apache-2.0 (see `LICENSE` and `ATTRIBUTION.md`).

Target models: `Qwen/Qwen4-35B-A3B` (`Q`) and `meta-models/Muse-Glimmer-1.5-30B` (`M`). No pretrained model weights are included. No GitHub Actions workflows are shipped; all builds and replays run offline locally.

## Contribution Badges and Scope

* **Contribution badges:** **Formalization**, **Rediscovery + Extension**, and **Independent Verification**. **Original Discovery is not claimed** for any artifact in this release. Whole in-weight proof checkers already exist as compiled RV32IM firmware (`QLean`, 2026-11-23; `Leanify/1`, 2026-12-06), alongside verified LRAT/DTT checkers (`TinyLRAT`, `cake_lpr`, `MetaCoq`, `con-leche`, `con-agua`) and weight-space arithmetic circuits (Huang 2026). See `ATTRIBUTION.md`.
* **Compounding leverage:** Separating untrusted proposal generation (language model, heuristic policy, or blind tape) from deterministic acceptance authority (checked circuit or serialized service with explicit transaction rollback and a non-spoofable verdict channel) lets any downstream proposer or verifier upgrade consume a certified proof state without trusting generated text or modifying pretrained weights.
* **Non-exhaustiveness disclosure (2026-12-29 UTC):** Prior-art checks covered arXiv, Zenodo, Crossref, DataCite, GitHub, and Hugging Face. MathSciNet, zbMATH, paywalled proceedings outside Crossref/DataCite, institutional reports, patents, and unindexed repositories were not exhaustively covered, and no global priority claim is made.

## Four-Bucket Anti-Inflation Lean Accounting

All `.lean` source files across all six Dual-ISA verified packages (`lean/p1_wire`, `lean/p3_direct`, `lean/p4_transactions`, `lean/p6_search`, `lean/pr3_batch`, `lean/pr5_service`) are **100% byte-identical** to the Dual-ISA Lean `4.37.0` (`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, pure `Init`, `packages = []`, zero `sorry`/`axiom`/`native_decide`/`unsafe`) verification archive. Both `x86_64` and `aarch64` replays passed `leanchecker --fresh -v JointAudit` with bit-identical sorted axiom inventories across all 6 roots (standard axioms `propext`, `Classical.choice`, `Quot.sound` only).

The raw `42,197` Dual-ISA public environment declarations are **never** described as handwritten theorems. Their exact zero-remainder decomposition is:

| Accounting Bucket | `p1_wire` | `p3_direct` | `p4_transactions` | `p6_search` | `pr3_batch` | `pr5_service` | **6-Root Total** | **Share** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Bucket (c): Generated concrete recheck decls** | 17,314 | 0 | 0 | 1,771 | 137 | 20,004 | **39,226** | **92.96%** |
| Non-theorem `def`/`inductive`/recursors | 414 | 554 | 154 | 30 | 66 | 1,415 | **2,633** | **6.24%** |
| Raw handwritten theorems (incl. duplicates) | 67 | 50 | 25 | 5 | 11 | 180 | **338** | **0.80%** |
| **Dual-ISA Public Inventory** | **17,795** | **604** | **179** | **1,806** | **214** | **21,599** | **42,197** | **100.00%** |
| Minus intra-package copies (`p1`/`p3` in `pr5`) | 0 | 0 | 0 | 0 | 0 | -65 | **-65** | — |
| Minus sibling-inherited shared modules | 0 | 0 | 0 | 0 | 0 | -42 | **-42** | — |
| **Unique Paper-Native Handwritten Theorems** | **67** | **50** | **25** | **5** | **11** | **73** | **231** | — |
| -> **Bucket (a): Core kernel/logic/gate/tx** | 64 | 43 | 10 | 5 | 11 | 6 | **139** | — |
| -> **Bucket (b): Bridge/service/admission** | 3 | 7 | 15 | 0 | 0 | 67 | **92** | — |

**Bucket (d) — 393 Dual-ISA Localized Negative Controls (external to `42,197`):**
* **122 source-code mutations:** `48` single-line proof corruptions in `p1_wire`, `44` definition/specification mutations in `p3_direct`, and `30` isolated-namespace mutations in `pr3_batch`.
* **88 per-task ill-typed derivations:** `88` task corruptions in `p6_search`.
* **183 batched concrete false-claim `decide` refutations:** `80` concrete false assertions in `p4_transactions` and `103` paired false-partner assertions in `pr5_service` (disclosed explicitly as false-claim checks rather than theorem source mutations).

**Separate non-Dual-ISA Appendix (`lean/appendix_sparse`):** `30` handwritten theorems (`Sparse.lean`: 18, `Registers.lean`: 6, `Tape.lean`: 6) plus `95` single-host controls (`60` numerical false examples + `35` statement perturbations). Strictly excluded from the `42,197` Dual-ISA declaration count and `393` Dual-ISA control count.

**Preserved Lean namespace note:** Unmodified file `lean/pr5_service/Interface.lean` declares `namespace S5` (referenced as `S5.Route`/`S5.route_iff` by unmodified `Bridge.lean` and `Join.lean`) solely to maintain 100% byte-identity with the settled Dual-ISA Lean `4.37.0` verification receipts.

## Summary of Verified Quantitative Results

* **Track 1 (`p1_wire` — bounded DTT + RUP-with-deletion wire format, `PW.wireSound`):** `10,464` accepted, `96,672` rejected, and `7,584` inconclusive (`I`) on the `114,720`-item held-out corpus (`114,723` including 3 regressions), `128` semantic control pairs, `56` envelope corruptions rejected, `124`-byte rows.
* **Track 2 (`p3_direct` — direct-gate neural evaluation in an added width-2048 `Q` layer, `Direct.exactKernel`, `refSound`, `antiSpoof`):** `10,762` accept and `107,521` reject across `118,283` frames (`32` named opcodes implementing `6` distinct Boolean functions; `512`-byte BF16 gate table; `128` BF16 truth inversions rejected; `121` recorded GPU panel frames; `128` gate probes; byte-identical across `496,640` clean logits). Cost honesty: `1.70034` proof IDs per RUP hint (`4.50024` including CNF/framing) versus `92.4203` private decoder positions per valid RUP hint; identity uses `7` IDs / `10` positions and composition `23` IDs / `50` positions. No refinement is proved from `p1_wire` to `p3_direct`.
* **Track 3 (`pr5_service` — serialized 845-byte dual-plane BF16/NVFP4 proof service, `Unified.service`, `endToEnd`, `bytesToJudgments`):** `10,002` accept, `60,001` reject, `20,000` frame, `10,000` inconclusive, and `10,000` abort (`110,003` distinct records, `0` Lean-vs-C++ diffs; `20,004` external Lean declarations; `13,520` bit mutations and `128` damaged records rejected; `15,748` shifted operand slots in `65,536` state bytes = `4.16x`). Never executed inside a pretrained checkpoint; `Unified.retention` is definitional `rfl` on a disjoint pair.
* **Track 4 (`p4_transactions` — incremental common-divisor proof head with rollback, `ProofWeight.bisimulation`, `certified`, `Live.online`):** `2,690` live attempts (`2,520` commits, `170` rejections, `1,980` model forwards) across `50` proof-carrying parameter ports (`1,380` distinct bad requests rejected). At proof length `1,000`, visits drop from `526,000` (from-root) to `1,050` (incremental, `500.95x`). On **matched per-attempt checker replay wall time and energy** (model-free replay of recorded trajectories, zero additional model forwards — NOT online A/B decoder acceleration), paired-median ratios are **`17.84x`** for `Q` (`16.499 ms` vs `289.286 ms`; marginal median ratio `17.53x`) and **`19.84x`** for `M` (`15.478 ms` vs `300.906 ms`; marginal ratio `19.44x`). Separate bulk one-kernel CUDA replay gives `356.727x` (`Q`) and `365.257x` (`M`), while emulated scalar `RV32IM` (`6.98 us` `Q` / `6.93 us` `M`) beats single-lane GPU checking by over `50x` bulk and `2,200x` per-attempt sync. Rollback cancels only an unpublished proof step, not model KV or recurrent state.
* **Track 5 (`p6_search` — falsification of autonomous 5-proposal solving, `Backwards.closed`, `noFalse`):** Primary tool-framed and stock arms closed **`0/60`** clean generated tasks on both `Q` and `M` (`Q` final `[S=0, R=3, T=0, E=0]`; `M` final `[0, 0, 0, 0]`; `0/40` refuted/spoofed closures in checked arms). A post-hoc blind five-letter tape (`ABCDA`) closed **`14/60`** (including the same three `Q` inline goal IDs) under rollback, showing the accepted certificate alone cannot establish reasoning attribution.
* **Track 6 (`pr3_batch` — separate closed-grammar `K8` control, `PW.equivalent`, `rollback`, `certified`):** On a separate closed 8-request / 4-rule panel (`5` distinct provable goals, `3` refuted), `K8` closed `5/5` provable and **`0/3` refuted** per model (`Q` and `M` both `0/3`), achieving `2.12x` (`Q`) and `2.07x` (`M`) aggregate wall ratio vs `P0` — missing the `5x` target due to fixed initial prefill (`1.906 s` / `3.553 s`, theoretical ceiling `2.75x` / `2.73x`). This closed-grammar control does not rescue `p6_search`.
* **Appendix (`appendix_sparse`, non-Dual-ISA supplement):** Compacts `p3_direct`'s `1,702,334,848`-byte dense private layer (`10,819` nonzeros) into a `43,408`-byte SWSP file / `43,536`-byte resident bank (`39,101.77x` bank reduction) with `0/118,283` verdict diffs and `0/576,454,656` GPU panel byte diffs.

## Two-Tier Package Layout and Companion Assets

Git `repro/` holds all unpacked Lean sources (except the 60 large generated shards of `p1_wire`), all sanitized replay/mutation harnesses, small weight images (`checker.bf16`, `qwen4.pw7`, `glimmer.pw7`, `checker.swsp`), JSON tables, and receipts (`< 3 MB` total, zero ELF/`.olean` binaries). Heavy corpora, generated Lean shards, and raw traces are pinned in `assets.sha256` as seven deterministic `.tar.xz` companion release assets (`10.34 MB` combined):

* `p1-generated-lean.tar.xz` (60 generated `Term*`/`Refute*` Lean shards for `p1_wire`)
* `p1-corpus.tar.xz` (held-out wire corpus and controls for `p1_wire`)
* `p3-graphs.tar.xz` (deduplicated `graphs.gz` shared by `p3_direct` and `appendix_sparse`)
* `p4-binary-packs.tar.xz` (`trials.bin`, `grammar.i16`, and raw trajectory/power logs for `p4_transactions`)
* `p6-traces-and-demo.tar.xz` (sanitized falsification trace JSONs, token tables, and offline HTML viewer)
* `pr5-replay-bins.tar.xz` (deduplicated primary and crossover 110,003-record verdict streams + `external.log`)
* `appendix-sparse-traces.tar.xz` (appendix single-core CPU sweep JSONL and paired benchmark JSONs)

## Offline Verification Commands

Requirements: Python `3.11+` (standard library only; no network, no model download). Nothing is written inside `repro/`, which may be read-only (`0555`/`0444`) and invoked from `/`.

```bash
# Fast offline audit (< 15 s): strict SHA256SUMS & source_edits.json (0 edited .lean files),
# static Lean hygiene & 4-bucket anti-inflation accounting, full quantitative table reconciliation,
# and 30 in-memory single-fault damaged-copy refusals.
python3 -I -B verify_all.py

# Same plus optional companion release-asset SHA-256 verification:
python3 -I -B verify.py --assets /path/to/release-assets

# Full live Lean 4.37.0 verification of the default fast package (p4_transactions: lake --wfail build,
# #print axioms, lake env leanchecker -v --fresh, planted-False & damaged-.olean refusals, 80 controls):
python3 -I -B verify.py --assets /path/to/release-assets --with-lean --pkg p4 --toolchain /path/to/lean-4.37.0

# Select another package (p3, p4, p6, pr3, p1, pr5, or all) and optionally save a JSON summary:
python3 -I -B verify.py --assets /path/to/release-assets --with-lean --pkg p3 --toolchain /path/to/lean-4.37.0 --out /tmp/verify_p3.json
```

`verify.py` validates `--toolchain`, `--assets`, and `--out` upfront (exiting with status `2` in under `0.5 s` before running `verify_all.py` on missing or non-executable tools), strips `ELAN_TOOLCHAIN`, `LEAN_PATH`, `LEAN_SYSROOT`, and `LEAN_SRC_PATH`, and runs `lean --version` and `lean --print-prefix` inside a directory containing `lean-toolchain` so offline `elan` shims resolve Lean `4.37.0` cleanly without network access.

Exit codes for both `verify_all.py` and `verify.py`: `0` = PASS, `1` = verification failure, `2` = CLI usage error or missing/invalid toolchain, companion assets, or output parent directory. Sizes in this package use SI decimal `MB`/`GB` (for example, `10.34 MB` = `9.86 MiB` for the seven companion assets) and IEC binary `GiB` for Linux RSS (`1.73 GiB` / `1.72 GiB`).

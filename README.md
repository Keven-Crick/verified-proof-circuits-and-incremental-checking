# Verified Proof Circuits and Incremental Checking in Language-Model Inference

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205), Independent Researcher)
**Version:** 1.0.0 (December 29, 2026) | **License:** Apache-2.0
**Version DOI:** [10.5281/zenodo.25762553](https://doi.org/10.5281/zenodo.25762553) | **Concept DOI:** [10.5281/zenodo.25762552](https://doi.org/10.5281/zenodo.25762552)
**Repository:** [https://github.com/Keven-Crick/verified-proof-circuits-and-incremental-checking](https://github.com/Keven-Crick/verified-proof-circuits-and-incremental-checking)

This repository contains the camera-ready manuscript (`latex/main.tex`, `latex/references.bib`, `latex/main.pdf`, 23 pages, 63 live-verified references in exact 1:1 BibTeX parity, 3 inline vector TikZ figures, zero embedded rasters) and Tier-1 offline reproducibility package (`repro/`: 298 manifest-listed files plus `repro/SHA256SUMS`, `< 3 MB` total, zero pretrained model weights, zero precompiled ELF/`.olean` binaries, and zero `.github/workflows/` CI files), paired with seven SHA-256-pinned Tier-2 companion `.tar.xz` release assets (`10.34 MB` / `9.86 MiB` combined) hosted on GitHub Releases and Zenodo.

Target models: `Qwen/Qwen4-35B-A3B` (`Q`, Apache-2.0) and `meta-models/Muse-Glimmer-1.5-30B` (`M`, Apache-2.0).

## Contribution Badges, Compounding Leverage, and Search-Boundary Disclosure

- **Contribution Badges:** **Formalization** | **Rediscovery + Extension** | **Independent Verification**. **Original Discovery is not claimed for any artifact in this release.** Whole in-weight proof checkers already exist as compiled RV32IM firmware (`QLean`, Aslanoglu 2026-11-23; `Leanify/1`, Dunn 2026-12-06), alongside verified external LRAT/DTT checkers (`TinyLRAT`, `cake_lpr`, `MetaCoq`, `con-leche`, `con-agua`, `doppio`, `soulgem`), digital-circuit neural compilation (Gavier et al. 2023), weight-space arithmetic grafting (Huang 2026), MoE router-sensitivity audits (Valeev 2026, Marosi 2026, Stapleton 2026), and distinct third-party prefill-routing work (Beveridge 2026, `10.5281/zenodo.24963068`). See `repro/ATTRIBUTION.md`.
- **Compounding Leverage:** Separating untrusted proposal generation (language model, heuristic policy, or blind tape) from deterministic acceptance authority (checked circuit or serialized service with explicit host-side proof-state rollback and a non-spoofable verdict channel) lets downstream proposers or verifier upgrades consume certified proof state without trusting generated text or altering pretrained weights.
- **Prior-Art Search Boundary (2026-12-29 UTC):** Live searches on 2026-12-29 UTC covered arXiv, Zenodo, Crossref, DataCite, GitHub, and Hugging Face. MathSciNet, zbMATH, paywalled proceedings outside Crossref/DataCite, institutional reports, patents, and unindexed repositories were not exhaustively covered, and no global priority claim is made.

## Four-Bucket Anti-Inflation Lean 4.37.0 Accounting

All 50 `.lean` files across the six Dual-ISA packages in `repro/lean/` (`p1_wire`, `p3_direct`, `p4_transactions`, `p6_search`, `pr3_batch`, `pr5_service`) are **100% byte-identical** to the Dual-ISA Lean `4.37.0` (`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, pure `Init`, `packages = []`, zero `sorry`/`axiom`/`native_decide`/`unsafe`) source archive (`edited_lean_files = 0`), and the 3 separate `appendix_sparse` `.lean` files (`Registers.lean`, `Sparse.lean`, `Tape.lean`) are byte-identical to the single-host appendix archive (plus `tracks/p3_direct/supplement/Independent.lean`, 54 `.lean` files total). Clean-slate `leanchecker --fresh -v JointAudit` runs on `x86_64` (`1,418.24 s`, `1.73 GiB` peak RSS) and `aarch64` (`2,140.85 s` wall / `641.81 s` active, `1.72 GiB` peak RSS) produced bit-identical sorted axiom inventories across all 6 roots (standard axioms `propext`, `Classical.choice`, `Quot.sound` only).

The raw `42,197` Dual-ISA public environment declarations are never described as handwritten theorems. Their exact zero-remainder decomposition is:

| Accounting Bucket | `p1_wire` | `p3_direct` | `p4_transactions` | `p6_search` | `pr3_batch` | `pr5_service` | **6-Root Total** | **Share** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Bucket (c): Generated concrete recheck decls** | 17,314 | 0 | 0 | 1,771 | 137 | 20,004 | **39,226** | **92.96%** |
| Non-theorem `def`/`inductive`/recursors | 414 | 554 | 154 | 30 | 66 | 1,415 | **2,633** | **6.24%** |
| Raw handwritten theorems (incl. copies) | 67 | 50 | 25 | 5 | 11 | 180 | **338** | **0.80%** |
| **Dual-ISA Public Inventory** | **17,795** | **604** | **179** | **1,806** | **214** | **21,599** | **42,197** | **100.00%** |
| Minus intra-paper cross-root copies | 0 | 0 | 0 | 0 | 0 | -65 | **-65** | -- |
| Minus shared-library inherited modules | 0 | 0 | 0 | 0 | 0 | -42 | **-42** | -- |
| **Unique Paper-Native Handwritten Theorems** | **67** | **50** | **25** | **5** | **11** | **73** | **231** | -- |
| Bucket (a): Core kernel/logic/gate/tx | 64 | 43 | 10 | 5 | 11 | 6 | **139** | -- |
| Bucket (b): Bridge/service/admission | 3 | 7 | 15 | 0 | 0 | 67 | **92** | -- |

For full transparency, `31` of the `231` unique handwritten theorems are proved by `rfl` (`23` `@[simp]` gate-unfolding lemmas in `p3_direct/{DTT,Gate}.lean`, `6` ground checks in `p1_wire/Laws.lean:37-42`, plus `Direct.isolate` and `Unified.retention`), and `28` entries in `p1_wire/Laws.lean:5-36` are one-line constructor/delegation wrappers serving as the 40-site mutation target in `src/mutate.py`.

**Bucket (d) -- 393 Dual-ISA Localized Negative Controls (external to `42,197`):**
- **122 source-code mutations:** `48` single-line proof corruptions in `p1_wire`, `44` definition/specification mutations in `p3_direct`, and `30` isolated-namespace mutations in `pr3_batch`.
- **88 per-task ill-typed derivations:** `88` task corruptions in `p6_search`.
- **183 batched concrete false-claim `decide` refutations:** `80` concrete false assertions in `p4_transactions` and `103` paired false-partner assertions in `pr5_service` (explicitly disclosed as concrete false-claim refutations rather than theorem source mutations).

**Separate non-Dual-ISA Appendix (`repro/lean/appendix_sparse`):** `30` handwritten theorems (`Sparse.lean`: 18, `Registers.lean`: 6, `Tape.lean`: 6) and `95` single-host controls (`60` numerical false examples, `35` statement perturbations), strictly excluded from both `42,197` and `393`.

**Preserved Lean namespace note:** Unmodified `repro/lean/pr5_service/Interface.lean` declares `namespace S5` (referenced as `S5.Route`/`S5.route_iff` by unmodified `Bridge.lean` and `Join.lean`) solely to preserve 100% byte-identity with the settled Dual-ISA Lean `4.37.0` verification receipts.

## Summary of Verified Results and Mandatory Scope Fences

- **Track 1 (`p1_wire`, Theorem T1 -- `PW.wireSound`):** Binary `124`-byte row wire format for a bounded dependent type theory (De Bruijn `Pi`/`Lam`/`App`/`NatRec`/`EqSubst`, beta/delta/iota conversion) and bounded RUP with clause deletion (no RAT, no full Lean). Held-out corpus: `10,464` Accept, `96,672` Reject, `7,584` Inconclusive (`I`) (`114,720` held-out; `114,723` with 3 regressions), `128` semantic pairs, `56` envelope corruptions rejected, `0` diffs across Lean/C++20/Python.
- **Track 2A (`p3_direct`, Theorem T2 -- `Direct.exactKernel`, `Direct.refSound`, `Direct.antiSpoof`):** Host lowers bounded simply-typed/indexed-tag (`Direct.D` -- no dependent Pi-types, substitution, or beta-reduction) and RUP-with-deletion requests into binary gate trees over `32` named opcodes (`6` distinct Boolean functions) packed into a `512`-byte BF16 gate table (`checker.bf16`). Evaluated across `118,283` CPU frames (`10,762` accept, `107,521` reject, `128` BF16 truth inversions rejected) and embedded in an added width-2048 `Q` decoder layer (`1.70 GB` dense, `10,819` nonzeros; `121` NVIDIA GB10 frames, `128` gate probes, byte-identical across `496,640` clean logits). Cost honesty: `1.70034` proof-section IDs (`4.50024` total IDs) versus `92.4203` private decoder positions per valid RUP hint. No refinement is proved from `p1_wire` to `p3_direct`; `Direct.isolate` is `rfl` on a disjoint pair.
- **Track 2B (`pr5_service`, Theorem T3 -- `Unified.service`, `Unified.endToEnd`, `Unified.bytesToJudgments`):** Canonical `845`-byte dual-plane (`BF16` + `NVFP4`) service image (`qwen4.pw7`, `glimmer.pw7`) with explicit nearest-even rounding and a shifted `1..256` recurrent operand stack (`15,748` payload slots in `65,536` private state bytes = `4.16x`, state only) proving paired `LRAT_Unsat` and `DTT_HasType` (`Direct.D.HasType`). `110,003` CPU records (`10,002` Accept, `60,001` Reject, `20,000` Frame, `10,000` Inconclusive, `10,000` Abort; `0` Lean-vs-C++ diffs; `20,004` external Lean decls). **Never executed inside a pretrained model checkpoint**; `Unified.retention` is `rfl` on a disjoint pair.
- **Track 3A (`p4_transactions`, Theorem T4 -- `ProofWeight.bisimulation`, `ProofWeight.certified`, `Live.online`):** Incremental common-divisor integer-shear proof head with host-side proof-state rollback only (not model KV or DeltaNet state rollback) across `50` parameter-variant `.pw-cert` ports (`proof-cert` CLI; `Admission.lean` models the external `NatRec` page check as an uninterpreted `checker : Pkg -> Bool` predicate). Live sessions (`2,690` attempts = `2,520` commits + `170` rejections across `1,980` 1-token forwards) ran incremental mode only; GPU admission across `1,650` requests (`admitNs`) took `0.20-0.46 ms` (`199.67-458.81 us`), while 6-permutation 50-pack install/uninstall readback verification (`undoNs[2]`) took `8.84-10.21 ms`. On model-free **matched per-attempt checker replay wall time and energy** at length `1,000`, visits drop from `526,000` to `1,050` (`500.95x`), with paired-median ratios **`17.84x`** (`Q`, marginal `17.53x`) and **`19.84x`** (`M`, marginal `19.44x`). Separate bulk one-kernel CUDA replay gives `356.73x` / `365.26x`, while emulated scalar RV32IM (`6.98` / `6.93 us`) beats single-lane GPU checking by `> 50x` bulk and `> 2,200x` per-attempt sync.
- **Track 3B (`p6_search`, Theorem T5 -- `Backwards.closed`, `Backwards.noFalse`):** Primary autonomous 5-proposal solving is **falsified**: both `Q` and `M` closed **`0/60`** clean generated tasks (final `Q` `[S=0, R=3, T=0, E=0]`, `M` `[0, 0, 0, 0]`; checked safety controls `0/40` per arm = `0/120` per model, `0/240` combined vs `97/108` `Q` and `21/108` `M` bare stock false claims). A post-hoc blind five-letter tape (`ABCDA`) closed **`14/60`** including the same three `Q`-`R` goal IDs (`P09`, `P47`, `P56`), showing the accepted certificate alone cannot establish reasoning attribution.
- **Track 3C (`pr3_batch`, `K8` control):** On a separate closed 8-request / 4-rule panel (`5` provable, `3` refuted), `K8` closed `5/5` provable and **`0/3` refuted** on both `Q` and `M`, reaching `2.12x` (`Q`) and `2.07x` (`M`) wall gain vs `P0` -- missing the `5.0x` target due to fixed initial prefill (ceilings `2.75x` / `2.73x`). Does not rescue `p6_search`.
- **Separate Appendix (`appendix_sparse`, non-Dual-ISA):** Compacts `p3_direct`'s `1.70 GB` dense layer to a `43,408`-byte `SWSP/1` file / `43,536`-byte resident bank (`39,101.77x` bank reduction) with `0/118,283` verdict diffs and `[0, 0, 0]` diffs across `576,454,656` GPU panel bytes.

## Downloading Companion Release Assets and Running Offline Verification

Seven deterministic `.tar.xz` companion assets (`10.34 MB` / `9.86 MiB` combined, pinned in `repro/assets.sha256`) are published alongside this release on GitHub Releases (`v1.0.0`) and Zenodo (`10.5281/zenodo.25762553`):
- `p1-generated-lean.tar.xz` (`329,436 B`, 60 generated `Term`/`Refute` Lean shards)
- `p1-corpus.tar.xz` (`5,399,260 B`, held-out wire corpus, labels, controls, envelopes)
- `p3-graphs.tar.xz` (`2,614,892 B`, deduplicated `118,283`-frame lowered gate graphs)
- `p4-binary-packs.tar.xz` (`186,940 B`, admission trials, grammar weights, trajectory/power logs)
- `p6-traces-and-demo.tar.xz` (`549,928 B`, sanitized falsification traces, token tables, HTML viewer)
- `pr5-replay-bins.tar.xz` (`36,332 B`, primary and crossover `110,003`-record streams + shard log)
- `appendix-sparse-traces.tar.xz` (`1,222,648 B`, non-Dual-ISA CPU sweep JSONL and benchmark JSONs)

```bash
# 1. Verify root and repro SHA-256 manifests (strict)
sha256sum -c --strict SHA256SUMS
(cd repro && sha256sum -c --strict SHA256SUMS)

# 2. Fast offline audit (< 15 s; Python 3.11+ stdlib only, read-only safe from /):
#    strict manifests, 0 edited .lean files, 4-bucket anti-inflation accounting,
#    full table/binary reconciliation, and 30 in-memory single-fault damaged-copy refusals
python3 -I -B repro/verify_all.py

# 3. Verify all 7 downloaded companion .tar.xz release assets against repro/assets.sha256
python3 -I -B repro/verify.py --assets /path/to/release-assets

# 4. Full live Lean 4.37.0 build, axiom audit, lake env leanchecker -v --fresh,
#    planted-False & corrupted-.olean refusals, and localized negative controls
python3 -I -B repro/verify.py --assets /path/to/release-assets --with-lean --pkg p4 --toolchain /path/to/lean-4.37.0
```

Both verifiers write nothing inside the repository tree (safe on `0555`/`0444` read-only copies invoked from `/`). Exit codes: `0` = PASS, `1` = verification failure, `2` = CLI usage error or missing/invalid `--toolchain`, `--assets`, or `--out` path. File/archive sizes use SI decimal `MB`/`GB`; Linux process RSS uses IEC binary `GiB`.

## Repository Layout

- `latex/main.tex`, `latex/references.bib`, `latex/main.pdf`: camera-ready LaTeX source, 63-entry bibliography (`1:1` parity), and compiled 23-page PDF.
- `repro/`: Tier-1 offline verification artifact (`lean/`, `tracks/`, `verify_all.py`, `verify.py`, `assets.sha256`, `expected_output.json`, `lean_verification_receipt.json`, `source_edits.json`, `README.md`, `ATTRIBUTION.md`, `LICENSE`, `SHA256SUMS`).
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `SHA256SUMS`: release metadata, Apache-2.0 license, and root SHA-256 manifest.

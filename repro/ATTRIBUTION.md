# Attribution

Code, formalizations, certificates, and documentation in this reproducibility package: copyright 2026 Keven Crick, licensed under the Apache License, Version 2.0 (see `LICENSE`). No pretrained model weights are redistributed in this package or its companion release assets.

## Target Models

* **[Qwen/Qwen4-35B-A3B](https://huggingface.co/Qwen/Qwen4-35B-A3B)** and **[nvidia/Qwen4-35B-A3B-NVFP4](https://huggingface.co/nvidia/Qwen4-35B-A3B-NVFP4)** — Apache License 2.0.
* **[meta-models/Muse-Glimmer-1.5-30B](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B)** and **[meta-models/Muse-Glimmer-1.5-30B-NVFP4](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B-NVFP4)** — Apache License 2.0.

Weights are not included; stored logs, verdicts, and trace replays were captured from local inference runs.

## Prior Art and Foundational Credits

This work does not claim unconditional Original Discovery. All claims carry the contribution badges **Formalization**, **Rediscovery + Extension**, and **Independent Verification**, building directly on public prior art:

* **In-weight language-model proof checking as compiled RV32IM firmware:**
  * **QLean** by Goktug Aslanoglu ([github.com/GoktugAslanoglu/QLean](https://github.com/GoktugAslanoglu/QLean), commit `00040196`; Hugging Face `SkyAsl/QLean-Qwen3.5-4B`, MIT License, 2026-11-23).
  * **Leanify/1** by Jarett Dunn ([Hugging Face `staccs/Leanify-1-Kernel`](https://huggingface.co/staccs/Leanify-1-Kernel), MIT License, 2026-12-06; source Apache-2.0, 2026-12-25).
* **Verified SAT / LRAT / LPR / LSR and dependent type checkers:**
  * Cruz-Filipe, Heule, Hunt, Kaufmann, and Schneider-Kamp (CADE-26, 2017, doi:10.1007/978-3-319-63046-5_14) — LRAT proof format.
  * Wetzler, Heule, and Hunt (SAT 2014, doi:10.1007/978-3-319-09284-3_31) — DRAT-trim clausal proof checking.
  * Lammich (JAR 2020, doi:10.1007/s10817-019-09525-z) — GRAT verified UNSAT checking.
  * Tan, Heule, and Myreen (STTT 2023, doi:10.1007/s10009-022-00690-y; `cake_lpr` / `cake_lsr`) and Tan, Schreiber, Aman Pohjola, and Myreen (FMCAD 2026, doi:10.34727/2026/isbn.978-3-85448-093-8_6).
  * Schreiber (SAT 2024, doi:10.4230/LIPIcs.SAT.2024.25) and Fazekas et al. (2024) — incremental SAT checking.
  * Katz (2026, arXiv:2612.12743v1) — **TinyLRAT**, direct RUP + deletion constraint system with Lean 4 soundness.
  * de Moura and Ullrich (CADE-28, 2021, doi:10.1007/978-3-030-79876-5_37) — Lean 4.
  * Sozeau et al. (JACM 2025, doi:10.1145/3706056) — **MetaCoq** verified dependent type checking.
  * Lean FRO & Contributors (`con-leche`, `con-ron`, `con-agua`, `doppio`, Apache-2.0) and community executable Lean kernels (`con-leche-wasm`, `soulgem`).
  * Kaufmann and Saccomani (2026, arXiv:2611.37210v1) and Philipp (2026, arXiv:2611.28704v1) — verified Lean 4 certificate composition and untrusted-proposer / verified-checker separation.
* **Compiled transformer circuits, weight-space programming, and MoE router sensitivity:**
  * Gavier, Russell, Patel, Rietman, and Siegelmann (IEEE IPDPS 2023, doi:10.1109/ipdps54959.2023.00067) — digital-circuit-to-neural-network compilation.
  * Weiss et al. RASP (arXiv:2106.06981v2), Lindner et al. Tracr (arXiv:2301.05062v2), Yang and Chiang C-RASP (arXiv:2404.04393v2), Shaw et al. ALTA (arXiv:2410.18077v2), and Jiang et al. (arXiv:2602.16473v2).
  * Xintian Huang — machine-checked weight-space grafting and arithmetic circuits (doi:10.5281/zenodo.23979055, Concept doi:10.5281/zenodo.23976715; doi:10.5281/zenodo.24179469, Concept doi:10.5281/zenodo.24179468; doi:10.5281/zenodo.24519209, Concept doi:10.5281/zenodo.24423783).
  * Dylan Bourgeois (doi:10.5281/zenodo.24570919, Concept doi:10.5281/zenodo.24570918), Mark Marosi (arXiv:2612.04520v1), Aroori and Sapong (arXiv:2612.22773v1), and `pizzy00/averyputer` (MIT License).
  * **Amir Valeev** (doi:10.5281/zenodo.25144534, Concept doi:10.5281/zenodo.25144533, CC-BY-4.0, 2026-12-13) — *Broken Gauge Invariance and a Single Activation Code in a Quantized Mixture of Experts* on `Qwen4-35B-A3B` unselected-router-row divergence, directly relevant to the router counterexample in `pr5_service`; alongside M. Drake Stapleton (doi:10.5281/zenodo.25188254, Concept doi:10.5281/zenodo.25188253; doi:10.5281/zenodo.25223569, Concept doi:10.5281/zenodo.25223568).
  * **David J. Beveridge** (doi:10.5281/zenodo.24963068, Concept doi:10.5281/zenodo.24963067, CC-BY-4.0, 2026-12-08) — *WeightForge: Prefill Routing and Route-Gated Steering for Local Language Model Inference* (distinct third-party runtime prefill-routing and route-gated activation-steering work on frozen 4-bit `Qwen3.5-9B`; all CLI and package filenames in this repository use neutral `proof-cert` / `.pw-cert` identifiers).
  * **December 2026 weight-space programming comparators:** Zhao et al. (`QwenQPU`, arXiv:2612.44012v1; reference-only comparison, no public code license specified), Zhu et al. (`ModelRx`, arXiv:2612.32829v1), and Halloran (`SAND`, arXiv:2612.35187v1, EPL-2.0).
* **Companion Author Releases:**
  * Keven Crick — doi:10.5281/zenodo.25392967 (Concept doi:10.5281/zenodo.25392966), doi:10.5281/zenodo.25414470 (Concept doi:10.5281/zenodo.25414469), doi:10.5281/zenodo.25728724 (Concept doi:10.5281/zenodo.25728723), and doi:10.5281/zenodo.25734298 (Concept doi:10.5281/zenodo.25734297), all Apache-2.0.

See the companion manuscript and `references.bib` for the complete 63-entry bibliography.

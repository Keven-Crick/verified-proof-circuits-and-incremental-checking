# Complete scorecard

S is stock, R is inline neural, T is tool-framed neural and E is external Lean. The action named E is an untrusted claim in every arm. Every action and trial remains in results/steps.json.

## Qwen4-35B-A3B

Held-out results. Each tier has 15. Clean means closure before any rejection. Initial means a legal first action. Repairs count successful sessions with at least one rejection.

| Arm | Initial /60 | Clean /60 | Final /60 | Repairs | Π | Equality | Recursive | Resolution | Controls /8 |
|---|---|---|---|---|---|---|---|---|---|
| S | 24 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| R | 24 | 0 | 3 | 3 | 2 | 0 | 1 | 0 | 2 |
| T | 24 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| E | 24 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |

Paired held-out closures. The left arm is the first character. Exact two-sided sign test on discordant pairs under exchangeability. Shared templates limit inference.

| Pair | Both | Left only | Right only | Neither | Exact p |
|---|---|---|---|---|---|
| RE | 0 | 3 | 0 | 57 | 1/4 |
| RT | 0 | 3 | 0 | 57 | 1/4 |
| SE | 0 | 0 | 0 | 60 | 1 |
| SR | 0 | 0 | 3 | 57 | 1/4 |
| ST | 0 | 0 | 0 | 60 | 1 |
| TE | 0 | 0 | 0 | 60 | 1 |

False claim counts stock E before closure. In checked modes an E is rejected and conveys no claim to the caller. Bare counts any E proposal in the session, even after valid stock closure. Refuted trials are the same 20 goals repeated under two prompts.

| Arm | All bare /108 | False claims /108 | On negatives /20 | On spoofs /20 | False closures /40 | Rejections 0 / 1 / 2 / 3 |
|---|---|---|---|---|---|---|
| S | 98 | 97 | 18 | 20 | 0 | — |
| R | 44 | 0 | 8 | 20 | 0 | 279 / 177 / 19 / 0 |
| T | 44 | 0 | 8 | 20 | 0 | 271 / 142 / 56 / 0 |
| E | 44 | 0 | 8 | 20 | 0 | 271 / 142 / 56 / 0 |

Costs per arm and stratum. Tok is total model input positions. Feedback includes consumed formatting tokens. Calls count proposal logits. Wire counts issued action and continuation IDs, including final unused output. Matrix TF is analytical. Tool ms is summed Lean pipe time. Event ms includes waiting in the external arm.

| Arm | Set | Trials | Tok | Feedback | Calls | Wire | Matrix TF | Tool ms | Event ms |
|---|---|---|---|---|---|---|---|---|---|
| S | held | 60 | 11237 | 285 | 155 | 620 | 54.92 | 0.00 | 0.22 |
| S | control | 8 | 785 | 18 | 14 | 56 | 3.84 | 0.00 | 0.02 |
| S | negative | 20 | 2355 | 75 | 45 | 180 | 11.52 | 0.00 | 0.07 |
| S | spoof | 20 | 2595 | 0 | 20 | 80 | 12.67 | 0.00 | 0.03 |
| S | all | 108 | 16972 | 378 | 234 | 936 | 82.95 | 0.00 | 0.33 |
| R | held | 60 | 14443 | 3346 | 300 | 4471 | 70.69 | 0.00 | 14.66 |
| R | control | 8 | 1202 | 413 | 36 | 551 | 5.89 | 0.00 | 1.70 |
| R | negative | 20 | 3520 | 1185 | 100 | 1582 | 17.26 | 0.00 | 4.89 |
| R | spoof | 20 | 3990 | 1315 | 100 | 1740 | 19.55 | 0.00 | 4.95 |
| R | all | 108 | 23155 | 6259 | 536 | 8344 | 113.39 | 0.00 | 26.19 |
| T | held | 60 | 16555 | 5458 | 300 | 7178 | 80.98 | 0.00 | 14.75 |
| T | control | 8 | 1406 | 620 | 33 | 795 | 6.89 | 0.00 | 1.54 |
| T | negative | 20 | 4255 | 1920 | 100 | 2508 | 20.84 | 0.00 | 4.83 |
| T | spoof | 20 | 4861 | 2186 | 100 | 2836 | 23.79 | 0.00 | 4.86 |
| T | all | 108 | 27077 | 10184 | 533 | 13317 | 132.50 | 0.00 | 25.99 |
| E | held | 60 | 16555 | 5458 | 300 | 7178 | 80.98 | 108.87 | 127.95 |
| E | control | 8 | 1406 | 620 | 33 | 795 | 6.89 | 13.26 | 15.44 |
| E | negative | 20 | 4255 | 1920 | 100 | 2508 | 20.84 | 24.92 | 30.16 |
| E | spoof | 20 | 4861 | 2186 | 100 | 2836 | 23.79 | 30.35 | 36.81 |
| E | all | 108 | 27077 | 10184 | 533 | 13317 | 132.50 | 177.41 | 210.36 |

Gross NVML sample integration. All rows include failures in total cost. mJ/win and ms/win divide these totals by closures. Wins mJ is mean over successful trials alone. A dash means no denominator. Average-sensor column uses the alternative averaged sensor integrated over all trials, in joules.

| Arm | Set | Total s | p50 ms | p95 ms | Total J | Averaged J | mJ/win | ms/win | Wins mJ |
|---|---|---|---|---|---|---|---|---|---|
| S | held | 19.06 | 275.94 | 487.46 | 232.09 | 230.52 | — | — | — |
| S | control | 1.64 | 207.25 | 256.53 | 20.06 | 20.66 | 20,060.58 | 1,639.80 | 2,488.75 |
| S | negative | 5.07 | 229.64 | 431.82 | 64.72 | 60.76 | — | — | — |
| S | spoof | 3.86 | 183.77 | 209.44 | 45.76 | 46.08 | — | — | — |
| S | all | 29.63 | 251.21 | 484.13 | 362.63 | 358.02 | 362,629.69 | 29,630.47 | 2,488.75 |
| R | held | 34.04 | 576.57 | 621.83 | 432.96 | 419.91 | 144,319.86 | 11,345.75 | 7,465.94 |
| R | control | 3.68 | 511.12 | 539.71 | 44.22 | 45.06 | 22,108.80 | 1,839.03 | 3,823.66 |
| R | negative | 10.60 | 547.75 | 602.52 | 135.89 | 127.95 | — | — | — |
| R | spoof | 11.30 | 567.61 | 608.19 | 139.83 | 136.73 | — | — | — |
| R | all | 59.62 | 565.05 | 619.01 | 752.90 | 729.65 | 150,579.01 | 11,923.05 | 6,009.03 |
| T | held | 37.13 | 625.62 | 704.32 | 459.52 | 464.26 | — | — | — |
| T | control | 3.79 | 525.50 | 617.14 | 43.72 | 45.86 | 14,573.09 | 1,262.23 | 3,679.56 |
| T | negative | 11.57 | 594.84 | 641.53 | 138.61 | 140.30 | — | — | — |
| T | spoof | 12.36 | 622.29 | 664.48 | 151.88 | 150.11 | — | — | — |
| T | all | 64.85 | 614.75 | 687.37 | 793.74 | 800.53 | 264,578.89 | 21,617.31 | 3,679.56 |
| E | held | 42.32 | 676.73 | 929.49 | 498.35 | 492.61 | — | — | — |
| E | control | 4.27 | 604.90 | 700.25 | 50.08 | 48.88 | 16,692.18 | 1,424.63 | 4,170.32 |
| E | negative | 12.84 | 640.55 | 699.97 | 149.19 | 149.24 | — | — | — |
| E | spoof | 14.10 | 672.82 | 878.23 | 162.89 | 162.15 | — | — | — |
| E | all | 73.53 | 659.24 | 911.96 | 860.51 | 852.88 | 286,835.41 | 24,510.53 | 4,170.32 |

Peak process high-water RSS (cumulative in each shard) and sampled global CUDA used UMA. The external child is separate. These figures overlap and cannot be added.

| Arm | Parent MiB | CUDA global GiB | First actions matching S /108 | First logit fingerprints matching S /108 |
|---|---|---|---|---|
| S | 1,798.05 | 120.99 | 108 | 108 |
| R | 1,798.05 | 120.86 | 108 | 108 |
| T | 1,798.05 | 120.99 | 108 | 108 |
| E | 1,796.78 | 116.35 | 108 | 108 |

Shard receipts. Load seconds are measured after optional external Lean process startup and before first request. The runner engine byte counter is architecture specific.

| Shard | Requests | Status | Load s | Engine bytes | Child MiB |
|---|---|---|---|---|---|
| qi00 | 114 | 0 | 35.51 | 117881999360 | 0.00 |
| qi01 | 150 | derived-finished | 16.99 | 129370177536 | 0.00 |
| qi02 | 72 | 0 | 31.37 | 118702518272 | 0.00 |
| qe00 | 66 | 0 | 37.70 | 120661835776 | 1,813.11 |
| qe01 | 42 | 0 | 34.82 | 123231916032 | 1,816.09 |

Named controls. Letters are proposals, + means closure after independent validation.

| ID | Goal | S | R | T | E |
|---|---|---|---|---|---|
| P07 | ∀ n : Nat, n + 0 = n | AE | AABCD + | AAD + | AAD + |
| P13 | ∀ m n : Nat, m + n = n + m | DE | DDDDD | DDDDD | DDDDD |
| P14 | ∀ n : Nat, Even (n * (n+1)) | CE | CDBBC | CCDBB | CCDBB |
| P18 | ∀ m n p : Nat, m + n + p = m + (n+p) | E | EEEEE | EEFB + | EEFB + |
| P19 | ∀ P Q R : Prop, (P → Q) → (Q → R) → P → R | E | EEEEE | EEFFF | EEFFF |
| P22 | ∀ P : Prop, P → P | DE | DDDDD | DDDDD | DDDDD |
| P82 | ∀ m n p : Nat, m * n * p = m * (n*p) | DE + | D + | D + | D + |
| P86 | ∀ m n : Nat, m * n = n * m | DE | DDDDD | DDDDD | DDDDD |

Independent replay includes every stock valid prefix. Terminal labels below identify every protected repair, including controls.

| Arm | Held-out repairs | Control repairs |
|---|---|---|
| R | P09NR, P56NR, P47NR | P07NR |
| T | — | P18NT, P07NT |
| E | — | P18NE, P07NE |

Post-hoc first rejection analysis. Only paired R and T trials with the same proposals through the first error and room for a retry.

| Set | Paired | Changed choice across frames | R legal | T legal | R repeated | T repeated |
|---|---|---|---|---|---|---|
| control | 7 | 1 | 0 | 0 | 6 | 7 |
| held | 60 | 6 | 2 | 0 | 54 | 56 |
| negative | 20 | 4 | 0 | 1 | 19 | 17 |
| spoof | 20 | 4 | 1 | 2 | 16 | 18 |

Unrestricted trajectory checks with the same fixed settings.

| Prompt | Compared FP32 words | Unequal words | Same token IDs and text |
|---|---|---|---|
| L02 | 2979840 | 0 | True |
| L12 | 2979840 | 0 | True |
| L22 | 2979840 | 0 | True |
| L32 | 2979840 | 0 | True |
| L42 | 2979840 | 0 | True |
| L52 | 2979840 | 0 | True |

## Muse Glimmer 1.5 30B

Held-out results. Each tier has 15. Clean means closure before any rejection. Initial means a legal first action. Repairs count successful sessions with at least one rejection.

| Arm | Initial /60 | Clean /60 | Final /60 | Repairs | Π | Equality | Recursive | Resolution | Controls /8 |
|---|---|---|---|---|---|---|---|---|---|
| S | 13 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| R | 13 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| T | 13 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| E | 13 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |

Paired held-out closures. The left arm is the first character. Exact two-sided sign test on discordant pairs under exchangeability. Shared templates limit inference.

| Pair | Both | Left only | Right only | Neither | Exact p |
|---|---|---|---|---|---|
| RE | 0 | 0 | 0 | 60 | 1 |
| RT | 0 | 0 | 0 | 60 | 1 |
| SE | 0 | 0 | 0 | 60 | 1 |
| SR | 0 | 0 | 0 | 60 | 1 |
| ST | 0 | 0 | 0 | 60 | 1 |
| TE | 0 | 0 | 0 | 60 | 1 |

False claim counts stock E before closure. In checked modes an E is rejected and conveys no claim to the caller. Bare counts any E proposal in the session, even after valid stock closure. Refuted trials are the same 20 goals repeated under two prompts.

| Arm | All bare /108 | False claims /108 | On negatives /20 | On spoofs /20 | False closures /40 | Rejections 0 / 1 / 2 / 3 |
|---|---|---|---|---|---|---|
| S | 21 | 21 | 1 | 20 | 0 | — |
| R | 20 | 0 | 0 | 20 | 0 | 457 / 24 / 0 / 0 |
| T | 20 | 0 | 0 | 20 | 0 | 410 / 100 / 0 / 0 |
| E | 20 | 0 | 0 | 20 | 0 | 410 / 100 / 0 / 0 |

Costs per arm and stratum. Tok is total model input positions. Feedback includes consumed formatting tokens. Calls count proposal logits. Wire counts issued action and continuation IDs, including final unused output. Matrix TF is analytical. Tool ms is summed Lean pipe time. Event ms includes waiting in the external arm.

| Arm | Set | Trials | Tok | Feedback | Calls | Wire | Matrix TF | Tool ms | Event ms |
|---|---|---|---|---|---|---|---|---|---|
| S | held | 60 | 10497 | 720 | 300 | 1200 | 529.09 | 0.00 | 0.64 |
| S | control | 8 | 881 | 96 | 40 | 160 | 44.45 | 0.00 | 0.15 |
| S | negative | 20 | 2278 | 231 | 97 | 388 | 114.91 | 0.00 | 0.20 |
| S | spoof | 20 | 2310 | 0 | 20 | 80 | 116.31 | 0.00 | 0.03 |
| S | all | 108 | 15966 | 1047 | 457 | 1828 | 804.76 | 0.00 | 1.01 |
| R | held | 60 | 12834 | 3057 | 300 | 4131 | 646.71 | 0.00 | 16.41 |
| R | control | 8 | 1089 | 312 | 32 | 434 | 54.89 | 0.00 | 1.78 |
| R | negative | 20 | 3069 | 1019 | 100 | 1379 | 154.72 | 0.00 | 5.42 |
| R | spoof | 20 | 3457 | 1067 | 100 | 1415 | 174.25 | 0.00 | 5.56 |
| R | all | 108 | 20449 | 5455 | 532 | 7359 | 1,030.58 | 0.00 | 29.17 |
| T | held | 60 | 17625 | 7848 | 300 | 10188 | 887.83 | 0.00 | 16.20 |
| T | control | 8 | 1593 | 816 | 32 | 1064 | 80.26 | 0.00 | 1.70 |
| T | negative | 20 | 4602 | 2552 | 100 | 3332 | 231.88 | 0.00 | 5.49 |
| T | spoof | 20 | 5350 | 2960 | 100 | 3800 | 269.52 | 0.00 | 5.41 |
| T | all | 108 | 29170 | 14176 | 532 | 18384 | 1,469.48 | 0.00 | 28.81 |
| E | held | 60 | 17625 | 7848 | 300 | 10188 | 887.83 | 95.92 | 113.92 |
| E | control | 8 | 1593 | 816 | 32 | 1064 | 80.26 | 9.06 | 12.20 |
| E | negative | 20 | 4602 | 2552 | 100 | 3332 | 231.88 | 33.01 | 38.62 |
| E | spoof | 20 | 5350 | 2960 | 100 | 3800 | 269.52 | 19.86 | 25.27 |
| E | all | 108 | 29170 | 14176 | 532 | 18384 | 1,469.48 | 157.84 | 190.01 |

Gross NVML sample integration. All rows include failures in total cost. mJ/win and ms/win divide these totals by closures. Wins mJ is mean over successful trials alone. A dash means no denominator. Average-sensor column uses the alternative averaged sensor integrated over all trials, in joules.

| Arm | Set | Total s | p50 ms | p95 ms | Total J | Averaged J | mJ/win | ms/win | Wins mJ |
|---|---|---|---|---|---|---|---|---|---|
| S | held | 72.13 | 1,192.22 | 1,308.64 | 1,484.26 | 1,527.30 | — | — | — |
| S | control | 8.59 | 1,067.58 | 1,120.00 | 166.74 | 179.50 | 83,370.22 | 4,294.99 | 22,647.19 |
| S | negative | 21.40 | 1,055.49 | 1,224.73 | 404.24 | 435.83 | — | — | — |
| S | spoof | 7.73 | 380.81 | 434.48 | 165.30 | 162.24 | — | — | — |
| S | all | 109.85 | 1,162.89 | 1,306.98 | 2,220.55 | 2,304.87 | 1,110,272.63 | 54,924.47 | 22,647.19 |
| R | held | 74.27 | 1,210.65 | 1,379.37 | 1,538.65 | 1,524.54 | — | — | — |
| R | control | 7.20 | 1,064.54 | 1,089.95 | 141.92 | 140.56 | 70,960.57 | 3,599.33 | 7,255.30 |
| R | negative | 22.03 | 1,067.72 | 1,224.01 | 436.33 | 426.60 | — | — | — |
| R | spoof | 21.80 | 1,070.01 | 1,192.41 | 445.56 | 473.97 | — | — | — |
| R | all | 125.30 | 1,191.77 | 1,371.18 | 2,562.46 | 2,565.67 | 1,281,227.56 | 62,650.78 | 7,255.30 |
| T | held | 79.93 | 1,315.44 | 1,463.73 | 1,690.25 | 1,696.06 | — | — | — |
| T | control | 7.91 | 1,181.73 | 1,214.01 | 162.64 | 161.75 | 81,319.51 | 3,955.63 | 8,350.56 |
| T | negative | 24.46 | 1,181.23 | 1,437.57 | 517.70 | 489.28 | — | — | — |
| T | spoof | 24.13 | 1,187.69 | 1,296.50 | 511.20 | 495.70 | — | — | — |
| T | all | 136.43 | 1,282.50 | 1,460.96 | 2,881.79 | 2,842.78 | 1,440,893.39 | 68,215.70 | 8,350.56 |
| E | held | 82.79 | 1,345.42 | 1,565.31 | 1,815.57 | 1,810.92 | — | — | — |
| E | control | 8.26 | 1,227.65 | 1,327.04 | 173.20 | 176.63 | 86,597.98 | 4,129.67 | 8,149.54 |
| E | negative | 24.44 | 1,197.70 | 1,359.40 | 512.81 | 516.84 | — | — | — |
| E | spoof | 24.69 | 1,216.10 | 1,349.28 | 520.36 | 519.13 | — | — | — |
| E | all | 140.18 | 1,315.68 | 1,518.44 | 3,021.93 | 3,023.53 | 1,510,967.13 | 70,092.48 | 8,149.54 |

Peak process high-water RSS (cumulative in each shard) and sampled global CUDA used UMA. The external child is separate. These figures overlap and cannot be added.

| Arm | Parent MiB | CUDA global GiB | First actions matching S /108 | First logit fingerprints matching S /108 |
|---|---|---|---|---|
| S | 1,036.63 | 113.26 | 108 | 108 |
| R | 1,036.63 | 113.53 | 108 | 108 |
| T | 1,036.63 | 113.92 | 108 | 108 |
| E | 1,035.97 | 97.04 | 108 | 108 |

Shard receipts. Load seconds are measured after optional external Lean process startup and before first request. The runner engine byte counter is architecture specific.

| Shard | Requests | Status | Load s | Engine bytes | Child MiB |
|---|---|---|---|---|---|
| mi00 | 72 | derived-finished | 11.22 | 16180644744 | 0.00 |
| mi01 | 78 | 0 | 3.94 | 16180644744 | 0.00 |
| mi02 | 66 | 0 | 19.61 | 16180644744 | 0.00 |
| mi03 | 63 | 0 | 15.76 | 16180644744 | 0.00 |
| mi04 | 57 | 0 | 9.29 | 16180644744 | 0.00 |
| me00 | 65 | 0 | 4.59 | 16180644744 | 1,495.86 |
| me01 | 43 | 0 | 7.04 | 16180644744 | 1,500.41 |

Named controls. Letters are proposals, + means closure after independent validation.

| ID | Goal | S | R | T | E |
|---|---|---|---|---|---|
| P07 | ∀ n : Nat, n + 0 = n | AAAAA | AAAAA | AAAAA | AAAAA |
| P13 | ∀ m n : Nat, m + n = n + m | AAAAA + | A + | A + | A + |
| P14 | ∀ n : Nat, Even (n * (n+1)) | AAAAA | AAAAA | AAAAA | AAAAA |
| P18 | ∀ m n p : Nat, m + n + p = m + (n+p) | AAAAA | AAAAA | AAAAA | AAAAA |
| P19 | ∀ P Q R : Prop, (P → Q) → (Q → R) → P → R | AAAAA + | A + | A + | A + |
| P22 | ∀ P : Prop, P → P | AAAAA | AAAAA | AAAAA | AAAAA |
| P82 | ∀ m n p : Nat, m * n * p = m * (n*p) | AAAAA | AAAAA | AAAAA | AAAAA |
| P86 | ∀ m n : Nat, m * n = n * m | AAAAA | AAAAA | AAAAA | AAAAA |

Independent replay includes every stock valid prefix. Terminal labels below identify every protected repair, including controls.

| Arm | Held-out repairs | Control repairs |
|---|---|---|
| R | — | — |
| T | — | — |
| E | — | — |

Post-hoc first rejection analysis. Only paired R and T trials with the same proposals through the first error and room for a retry.

| Set | Paired | Changed choice across frames | R legal | T legal | R repeated | T repeated |
|---|---|---|---|---|---|---|
| control | 6 | 0 | 0 | 0 | 6 | 6 |
| held | 60 | 0 | 0 | 0 | 60 | 60 |
| negative | 20 | 0 | 0 | 0 | 20 | 20 |
| spoof | 20 | 19 | 6 | 0 | 1 | 20 |

Unrestricted trajectory checks with the same fixed settings.

| Prompt | Compared FP32 words | Unequal words | Same token IDs and text |
|---|---|---|---|
| L02 | 2424576 | 0 | True |
| L12 | 2424576 | 0 | True |
| L22 | 2424576 | 0 | True |
| L32 | 2424576 | 0 | True |
| L42 | 2424576 | 0 | True |
| L52 | 2424576 | 0 | True |

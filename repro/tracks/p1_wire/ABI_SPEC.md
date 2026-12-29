# PW-KERNEL-ABI v1

## Physical stream

A ProofStream is a nonempty sequence of fixed 124-byte rows. Each row is a little-endian u32 count followed by fifteen 8-byte instruction slots. Counts are 15 except on the last row, which carries 1 through 15 words. Zero the unused suffix. The 65,536-row ceiling is checked first (I7). Empty or fractional rows give R40, counts or padding R41. The proof stream ends at the trusted frame boundary. The corpus container adds a u32 byte length before each stream. A broken container is fatal to the batch. In the token view replace each byte in order by logical octet token 0 through 255. No text parsing.

Exactly 21 valid opcodes use IDs 0 through 20. The first word selects a single kernel. Opcode 15 selects LRAT, all other first bytes enter the DTT header checks. No opcode sets the final verdict directly. The result is a triple (tag,code,step) with A 0 0, R error index, or I budget 0. A binary result word uses byte tag 0/1/2, byte code, little-endian u16 step and four zeros. A marks final packet success only. Store tentative state separately until EOF.

## DTT words

A packet has 1 to 16 declaration transactions. The header is [14,87,1,fuel,count,0,0,0], followed by count words. Depth 1 through 96 and count 3 through 255. Each word has eight bytes [opcode,imm,a,b,c,d,e,0]. References are the first k of a through e. Require the exact last k stack roots in oldest-first order. Every reference is a 1-based local word index strictly earlier than the current word. Pop k and push the new root. Zero unused references and immediates. Commit requires exactly two roots and ends the page.

| ID | Meaning | Operands |
|---|---|---|
| 0 | Sort | immediate level 0, 1 or 2. Level 3 is a classifier |
| 1 | Var | immediate De Bruijn index, innermost 0 |
| 2 | Pi | domain, range |
| 3 | Lam | domain, body |
| 4 | App | function, argument |
| 5 | Nat | none |
| 6 | Zero | none |
| 7 | Succ | argument |
| 8 | NatRec | motive, base, step, major |
| 9 | Eq | type, left, right |
| 10 | Refl | type, value |
| 11 | EqSubst | motive, source, destination, equality, source inhabitant |
| 12 | Const | immediate index of earlier declaration, oldest 0 |
| 13 | Commit | type, body |
| 14 | Begin declaration | header above |

Parse the entire packet before typing. A successful declaration appends (type,term) and preserves every earlier index. A failed install leaves the environment unchanged. Error locations are 256 times the zero-based page plus the header or word offset. Attribute typing failures to commit.

| Codes | Meaning in order |
|---|---|
| R1–5 | free variable, invisible constant, expected sort, expected Pi, invalid universe |
| R6–11 | app domain, successor, recursion domain, base, step, major |
| R12–17 | equality endpoint, reflexivity, substitution endpoint, equality witness, fiber, target conversion |
| R20–27 | truncation, header, commit placement, reserved 254, noncanonical fields, stack, forward/zero link, wrong prior root |
| I1–5 | depth, work, nodes, unsupported version or word, page or byte limit |

The DTT payload ceiling is 32,768 bytes. Work resets to 100,000 per page. Each entry to infer or WHNF needs positive depth and work, and at most 4,096 nodes. Spend one work unit and decrease depth for subcalls. NF uses WHNF at its own depth, visits children left to right one level down and caps the normalized output at 4,096 nodes. DefEq tries syntactic equality before normalizing left then right. Allocation between checkpoints is an implementation cost. See lean/Codec.lean and lean/Kernel.lean for precedence.

## LRAT words

All multibyte fields are unsigned little-endian. Header [15,87,1,0,n16,m16] precedes n input clauses then m proof actions. Every other SAT word has shape [op,flag,x16,y16,0,0]. Unspecified fields are zero.

| ID | Fields | Following words |
|---|---|---|
| 15 | n clauses and m actions | records in order |
| 16 | x width | x literals |
| 17 | x width, y hint count | x literals then y hints |
| 18 | flag 1 positive or 0 negative, x variable | none |
| 19 | x zero-based clause slot | none |
| 20 | x live slot to delete | none |

Each of n and m is at most 2,048. Clause width is at most 32 and each addition uses at most 256 hints. Capacity failure is I6. Initial slots are 0 through n−1. Append successful additions, never recycle deleted slots. Each 17 group or 20 word is one transaction. Start the trail with the candidate literals assumed false. Remove all occurrences of known false literals from each hinted clause. A singleton forces the opposite literal onto the false trail. Require an empty residual on exactly the last hint. Count duplicate residual literals separately. Unmentioned clauses require no scan. This strict RUP subset omits RAT and SAT model certification.

R42–45 mean malformed SAT header, short record, illegal fields or payload, and trailing words. Structural faults have index zero. Semantic R30–33 mean failed RUP (including missing or deleted hint), dead deletion, no final empty addition, and actions after a verified empty addition. Count actions from zero, or use m for the missing terminator. The inner transaction result A authorizes one append or deletion only. Rejection and exhaustion preserve the entire previous database. Only the last empty derivation proves UNSAT.

## Capability envelope and incremental packets

The optional host certificate is CertHeader || ProofStream || TargetDigest. A header is exactly one 124-byte metadata row using the following offsets. These bytes are outside the opcode stream.

| Offset | Data |
|---|---|
| 0 | ASCII PWCC |
| 4, 5, 6 | version 1, kernel 14/15, u16 zero |
| 8, 12, 16 | u32 proof row count, prior committed action count, total action count |
| 20 | u64 application capability ID |
| 28 | 32-byte scope identifier supplied by policy |
| 60 | 32-byte prior-state digest |
| 92 | 32-byte stream digest |

The last 32 bytes are the target digest. For each field use SHA-256 over ASCII PW-KERNEL-ABI/v1/ followed by its tag, one zero byte and the data. Tag stream covers all physical proof rows. Tag prefix covers the first prior declarations in logical DTT bytes, or the SAT header with adjusted m, input CNF and first prior actions. Tag target covers the SAT input with m=0, or the entire preceding DTT environment followed by the last type paired with a fixed Zero placeholder at depth 96. This placeholder is an encoding device only. All lengths, links and headers use the same canonical encoder. DTT tags commit to the claimed type including its dependencies, independent of the last proof body.

Require 0 ≤ prior < total. An incremental packet carries the complete ordered stream so the host can recompute the prefix and apply the remaining transactions without trusting a cache. The request independently supplies kernel, both counts, capability, scope, prior digest and target digest. Check equality, stream digest and full wire acceptance, then recompute prefix and target. Never take the expected request from the certificate itself. A successful match proves a mathematical statement within the chosen calculus. Any authorization still requires an external policy that gives that statement meaning. The format supplies no identity or signature. See src/certificate.py and the four length-prefixed inert examples in corpus/envelopes.bin. Host checks lie outside the Lean implication.

## Architecture contract

For Qwen4-35B-A3B route opcode i to expert indices 8i through 8i+7. Reserve groups 21 through 31. Eight byte embeddings occupy coordinates 256j + byte[j] of a 2,048-wide one-hot word. Use four logical Hyper-Connection lanes for fetch, live state, temporary work and verdict. Under the supplied 40-layer profile, 30 Gated DeltaNet layers with 16K/32V × 128 × 128 state and 10 attention layers provide candidate state and gather operations. Each 124-byte record carries 992 bits including its count. This pins the requested row size without inferring a measured 4.16× gain. The same logical slots on Muse Glimmer 1.5 30B require an indexed gather and a checked byte adapter.

A proposed two-token trigger for opcode i uses IDs (248077,248077+i), within the supplied reserved range ending at 248319 and vocabulary size 248320. Backend use requires checking these pairs against the actual Layer-2 PLE table of 41,010 reported triggers. No assignment to a physical PLE slot or learned route is asserted. These optional triggers do not change the canonical octets. The report's ideal direct-circuit count assumes eight byte slices supplied together per logical word and one terminal result. That cost excludes internal propagation, reduction, packet unpacking, memory scheduling and capability checks.

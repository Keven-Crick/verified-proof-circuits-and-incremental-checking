# PW-KERNEL-ABI v1

Integer interface for Qwen4-35B-A3B and Muse Glimmer 1.5 30B. All fields are unsigned. The input is one finite vector of octets and a trusted end-of-input event. End of a page alone does not commit the packet. The test vessel prefixes a little-endian uint32 byte count outside the packet. Batch framing errors stop the batch. No text, tokenizer, float, native address or answer token participates in the machine semantics.

A packet consists of 1..16 pages. Each page has an eight-byte header [80,87,1,fuel,count,0,0,0], 1 ≤ fuel ≤ 96, 3 ≤ count ≤ 255. Follow with exactly count eight-byte words. Header is row 0. Row j (1-based) is [op,imm,a,b,c,d,e,0]. Operand fields are first k explicit local row addresses ordered from deepest to top of the last k stack entries. Each must be nonzero and < j. Pop k then push this row. Unused fields and immediate are zero except as listed. Commit consumes the entire two-item stack [type,value] in that order, is mandatory and is last. Each declaration adds one zero-based constant to an initially empty append-only environment. No forward visibility, cross-page raw references, arbitrary sharing or dead rows. This is a canonical postfix tree with explicit links and sharing via checked constants. Canonicality fixes fuel and the ordered syntax, without identifying definitionally equal syntax.

|op|inputs|meaning|
|---|---|---|
|0|–|Sort imm, user levels 0 through 2|
|1|–|Var imm, 0 innermost|
|2|A B|Pi, B binds one|
|3|A b|Lam, b binds one|
|4|f x|App|
|5|–|Nat|
|6|–|Zero|
|7|x|Succ|
|8|P z f n|NatRec|
|9|A x y|Eq|
|10|A x|Refl|
|11|P x y h px|EqSubst|
|12|–|Const imm|
|13|type value|commit|

Decoder scans all structure before any typing. First error wins. Header step = 256 × zero-based page. Word step adds j. Semantic error is attributed to the page commit. Rejections have the following codes.

|codes|in order|
|---|---|
|1..5|free variable, invisible constant, expected sort, expected Pi, universe outside profile|
|6..11|application domain, successor input, recursor domain, base, step, scrutinee|
|12..17|Eq endpoint, Refl payload, transport domain, equality witness, source fiber, final conversion|
|20..27|truncated or empty, header, misplaced commit, reserved spoof opcode 254, noncanonical fields, stack, forward/zero, wrong backward address|

Inconclusive codes 1..5 respectively mean fuel outside profile or exhausted, work exhausted, tree size, version/unknown opcode, page or total-byte capacity. Check 32768 bytes up front. Exact priority in lean/Codec.lean. Work resets to 100000 per page. Each incoming infer and WHNF call, including tail steps, first needs positive depth, then positive work and ≤4096 syntax nodes, then spends one work unit. Depth decreases by one for subcalls. NF calls WHNF with unchanged depth, visits resulting children left-to-right with depth reduced by one and checks output size ≤4096. Syntactic equality shortcuts NF. DefEq compares normal forms left before right. These are semantic guards at specified checkpoints, not a hardware guarantee on temporary allocation.

## Packing contract for the other seats

An exact integer token lane uses eight one-hot slices of length 256, coordinate 256j+b for field j with byte b. A 2048-dimensional slot carries precisely one word. Alternatively feed eight octet IDs with fixed field phase. Map these logical IDs to model-specific token IDs only with a checked injective adapter. No claim about native text tokenization. For row j of page p use bank 2p+floor(j/128), row j mod 128. One 128×128 binary plane per bank holds little-endian field bits 8j'+s at columns 0..63 for field j' and bit s, live bit 64, stack-link byte at 65..72 and reserved zero tail. At 16 pages that is 32 logical planes, 65536 bytes if bit-packed, plus control, environments and reduction scratch. The stack link is the previous live top after pops. Header/commit roles are determined by row and opcode. No writing a prior constant after commit.

For the supplied Qwen4 profile assign four logical Hyper-Connection lanes to wire/stack, context/environment, reduction scratch and fault/result. The 256-way expert address can dispatch a byte, with all unsupported paths explicitly terminal. Treat the supplied 30 DeltaNet and 10 full-attention layers as scheduled read/write and gather opportunities. Time-multiplex banks across heads or ticks. For Muse use the same logical planes and an indexed attention gather with separate scratch lanes. This is a logical integer interface, without an assumption that noisy learned routing implements it. Recursion needs an explicit work stack, lifted temporary expressions, fresh state, overflow checks and recurrent ticks. The row store alone cannot represent all reductions. A backend with less scratch must abstain on resource failure and report that divergence from the reference. A prefill scan or incremental decoder needs pending state until trusted EOF. Only final internal output (tag,code,step) is authoritative. Suggested tags 0/1/2 for A/R/I, step 12 bits, code 5 bits. No opcode may set the acceptance latch. Physical head allocation, exact arithmetic in model precision, scratch bounds and compilation into weights are open.

# SWSP/1 Sparse Circuit C and CUDA ABI

Private, host-native little endian. `src/core.hpp` fixes the representation. `src/gpu.cu` provides the C symbols in `out/gpu.so`. Build against an optional external CUDA inference backend header with the existing CUDA driver. No stock tensor grows, no weight file is rewritten and this library has no global mutable model state.

## Image and binding

The 43,408-byte file is one contiguous object. Multi-byte integers are unsigned little endian. All offsets below are bytes unless specified otherwise.

|Offset|Bytes|Contents|
|---:|---:|---|
|0|64|16 uint32 words, magic SWSP, version, length, hidden width, HC streams, experts, inner width, top k, groups, active neurons, nnz, end of norms, router start, gate/up start, downward start, output column|
|64|66|33 uint16 absolute word indices into the nonzero array, delimiting group down-rows|
|130|2|Zero|
|132|43,276|10,819 pairs (uint16 index, BF16 bits)|

Words [0,8192) store the increment to MLP HC norm, indexed by flattened column. [8192,8195) are the three inject rows at column 6180. [8195,8451) are the router entries in expert order. [8451,10499) are eight columns per expert in row order 0,1,2,3,512,513,514,515. Remaining words are CSR group records with column 4e+j, where e is the expert number within the group, j is the neuron. The downstream output row is 41. All other parameters are zero. No transposed shadow or full dense allocation is required. The resident Device object appends 128 one-byte truth values, with no alignment gap. Payload and resident counts exclude per-request tapes, buffers, thread stacks, runtime and code.

The validator is intentionally tied to this one sealed compiler target. It rederives fixed geometry, offsets and every required value at its canonical position. It never follows an unvalidated offset. Wrong length is status 1, bad header or offsets 2, bad nonzero 3, and failure of numerical specialization 4. Only a completed successful load may be used. On rejection, the old output bytes stay unchanged. Callers must honor the status even when an older valid bank is still present. The validator does not require an authentication key. It rejects even a mathematically equivalent foreign image.

## C calling convention

```c
int sw_load(const void *src, int pitch, const unsigned *lengths,
            Device *dst, int *status, int count, cudaStream_t stream);
int sw_run(const Device *d, const uint8_t *wire, const int *offsets,
           int bytes, int batch, uint8_t *answers, int fold, cudaStream_t stream);
int sw_rows(const Device *d, uint16_t *hc, int *errors,
            int positions, cudaStream_t stream);
int sw_backend_probe(const char *library, const Device *d, uint16_t *hc, int *errors,
             int positions, cudaStream_t stream);
```

All data and status pointers except the library path are same-device CUDA pointers. Provide valid disjoint extents, natural alignment, capacity and lifetimes through stream completion. Return zero means launch submitted, −1 means invalid launch arguments, and 1000 plus a CUDA status denotes an API failure. Check the stream completion code and output status separately. Bind a bank to a particular verified compiler and keep it read-only until all its consumer streams have finished. For updates allocate a second bank, complete validation, then publish a pointer under the caller's synchronization protocol.

* `sw_load` checks 1..512 slots. Each physical staging slot has at least 43,408 bytes with four-byte aligned pitch. Logical lengths are per slot. Short input files must first be staged safely, retaining their true length. Never read a full struct from truncated host input. Only initialization copies the validated image and fills the specialization.
* `sw_run` processes 1..512 already resident candidate tapes. Provide batch+1 signed 32-bit offsets into the same buffer. Each interval includes one final byte 255, with 1..8192 preceding bytes. Literals 32 and 33 push bits. Codes 0..31 pop right then left. A single root and at most 64 live stack entries are required. Per-candidate output is 0 or 1. Invalid geometry or syntax writes 255. Compare strictly with 1. An untrusted sender can construct a one-literal true graph. Authenticate or replay the lowering from the proof before trusting the answer.
* `fold=0` executes indexed numerical paths at each gate. `fold=1` uses the domain table derived by executing the projection at enrollment. One CUDA thread processes a candidate. Blocks contain 32 threads. These are independent candidates, with divergence and possible local-memory traffic.
* `sw_rows` consumes 1..65,536 contiguous BF16 private rows of four streams of 2,048 coordinates each. The first three streams must be bitwise +0. In stream four, columns [0,2), [2,4) and [4,36) each have one BF16 one, all others zero. Columns 36..40 are ones, all remaining coordinates zero. Only coordinate 41 can change. Invalid rows set a nonzero flag and are untouched. Treat them as rejected. A row with true output must have its answer lane cleared before reuse.
* `sw_backend_probe` is a synchronous integration probe. It opens the unmodified shared object, resolves the v1 create, destroy and forward entry points, creates a non-mock single-device backend, runs `sw_rows` on the caller's original private tensor address and stream while the backend is alive, synchronizes and destroys the backend. It returns 1 or 2 for loader errors or 100 plus the backend status for creation failure. It does not run a language-model forward through the opaque handle. The caller owns the dispatch seam. A serving application may keep its normal backend and call `sw_rows` or `sw_run` directly on the same stream at its proof branch. In the pinned v1.12 CUDA header the public layer hooks cover GDN, QSA and PLE. GDN and QSA have float inputs and outputs. None of those signatures exposes this private four-stream BF16 layer. No undocumented internal tensor access is assumed.

Zero-copy refers to the in-place row ABI or resident graph I/O. The caller allocates a separate private row when stock activations must survive. The parity harness clones a control input intentionally so both implementations see the same input and copies output for audit. No zero-copy claim includes those test transfers. This is a sidecar extension, with no hot patch of the original engine or use of a learned logit as a proof.

The separately frozen `src/bitstack.cu` exports `sw_stack(d,wire,offsets,bytes,batch,answers,stream)` with the `sw_run` signature minus fold. It takes exactly the same resident Device. A warp forms four 32-bit masks from its 128 numerical entries by ballot. It validates and reduces the tape in one pass with a 64-bit stack. It returns a CUDA error number directly on launch failure. All other dispatch and trust constraints still apply.

## Calling from C and C++

Include `src/swsp.h`. Define `SWSP_HOST_ONLY` before inclusion for CPU-only clients. The opaque Device requires 43,536 bytes aligned to four bytes. Its representation is fixed by `src/core.hpp`. `abi.sh` compiles a C11 consumer and rechecks the declarations against both CUDA translation units and the C++ host implementation. It also checks the eight exported symbols. This is a supplementary compile-time check.

The host calls use ordinary host addresses. `host_load(bank, source, bytes)` returns the admission status. `host_run(bank, tape, offsets, bytes, B, answers, fold, repetitions)` returns the elapsed nanoseconds across all repetitions, −1 on invalid top-level arguments or −2 for an invalid interval or tape. Discard **all** outputs on an error. Host fold must be 0 or 1. `host_row(bank, opcode, x, y, destination)` writes one canonical 8,192-word output from scratch. It expects a valid bank, opcode 0..31 and bits x,y, and returns 0 for success or 1 on invalid arguments.

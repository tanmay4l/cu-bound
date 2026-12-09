# cu-bound

The most compute a Solana program can use, read off its bytecode.

`cu-bound` loads a deployed sBPF program and works out the most compute units any run from its entry point can spend,
syscall charges included, or says exactly why it cannot. Programs request a compute limit for every transaction: too
high wastes block space the scheduler reserves for it, too low fails the transaction. Today that limit is a guess from
a few measured runs; this tool computes it from the code.

It is built on [asymmetric-research/lean-svm](https://github.com/asymmetric-research/lean-svm), a Lean 4 model of the
Solana runtime checked against Firedancer's conformance fixtures. The ELF loader, the instruction decoder, the compute
metering and the syscall charges are the model's, so the analysis sees exactly the instructions the VM executes and
charges them as the VM does.

## Status: v0.4, whole-program bounds; first Rust and Anchor programs (analysis; the proof is next)

The program runs on an abstract machine where each register is a known value, a range, a pointer (into the stack frame
or into memory a caller passed, at a known offset or somewhere in that region), or unknown. Known values are computed
with the model's own `aluEval` and `Cond.eval`. A branch whose condition is decided goes one way; otherwise both sides
are explored, each with what the condition implies for both operands. The worst case is the longest path over
(instruction, abstract state), each call adding its callee's worst case for the arguments it gets.

- **Loops** with known counters or checked limits run exactly their trip count; a loop whose limit is unknown is
  reported with its address.
- **Copies.** Registers and stack slots known to hold the same value form a class; a check on one narrows them all.
  Two registers compared once are not assumed to compare differently later.
- **Memory across calls.** A callee sees what its caller knows in the memory it can reach, including pointers stored
  there (argument structs, arrays of pointers). Its summary says what it writes there: where, which values on every
  successful path, which pointers it stores. Summaries are split by outcome (success, error), since callers branch on it.
- **Syscall charges** are counted from the model's cost rules, with their size arguments bounded by the analysis:
  memory operations, hashes (per slice), logging, sysvars, return data, program addresses, `secp256k1_recover`. A CPI
  is listed separately: its cost is the called program's.
- **Derived values.** A register computed from another by constants (`r4 = (r3 - 48) / 48`) stays linked to it: a
  check on `r3` narrows `r4`. Compiled slice loops count this way.
- **Read-only data and indirect calls.** Loads from known addresses in the read-only region are known (vtables,
  constants); a `callx` through a known address is an ordinary call.
- **Pruning.** Values that cannot influence a later decision are forgotten (backward relevance and liveness), and where
  states pile up, wide ranges are widened. Both only lose precision.

Two numbers are reported:

- **every run**: the most compute any run spends, failing ones included;
- **runs that succeed**: the most compute a run that ends with `exit` and `r0 = 0` spends. A run that fails (a fault, a
  panic, `abort`, an error code, or running out of compute) fails under any compute limit, so this is the limit a
  transaction needs. Calls to functions that can never return (panic handlers, which format their message through
  indirect calls) end the path unexplored, and an indirect call whose target is not known is gone past at an unknown
  cost: if a run through it can still succeed, there is no bound.

Assumptions, both about the runtime rather than the program:

- the input holds at most 255 accounts (`maxInstrAccounts`), or fewer with `--max-accounts`;
- address arithmetic stays in the memory region it starts in (a pointer into one stack frame or one argument buffer is
  never moved into another). Compiled code indexes within its buffers; a program that relies on reaching past one is
  outside the model.

### Checked against a proof

Toly's lean-svm proves, in Lean, the exact compute of every path through its certified counter example (the shipped
1,160-byte ELF, `prodElfBytes` in `equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionFaultFreedom.lean`): 4 CU with no
account, and at most 51 CU with one. cu-bound, on the same ELF (`scripts/check.sh counter.so` checks this):

| Input | Proof | cu-bound |
| --- | ---: | ---: |
| no account | 4 | 4 (and no run succeeds) |
| one account, worst path | 51 | 51 (51 for runs that succeed) |
| up to 255 accounts | | 2,591 |

### On real programs

From falcon-lean, a Falcon-512 verifier and guard written in Lean (its repository is private; the same programs are
deployed on Devnet, verifier `6Sq8H75LVtFwJRx7Ahf8JX8rAf9kwpp6Uo3ZNGvK5Gbq`, guard `4mFX3xLwiEb8jCj7ZSfm3KoVukB9L2wxrSwrdDa5WxJs`):

| Program | Size | Bound | Time |
| --- | --- | --- | --- |
| Falcon-512 verifier, one account | 2,952 instructions | 485,613 CU, all charges included | 3 s |
| Falcon-512 verifier, any input | | 488,153 CU plus one CPI (the stage path) | 12 s |
| Falcon guard, any input | 3,472 instructions | 194,069 CU plus its CPIs and two hash charges | 3 s |

Measured verifies use up to about 204,000 CU. The gap is real: hash-to-point may squeeze up to 32 Keccak blocks
(9 is typical). The guard's worst case is an 8-instruction batch, whose duplicate-account checks are quadratic.

Runs that succeed: the same three numbers (the worst runs succeed).

### On compiled Rust programs

Seven compiled Rust programs (native and Anchor, 1,800 to 185,000 instructions) were run through the analysis. None is
bounded yet; each now stops at a specific, named gap, mostly past Rust's panic and error machinery:

| Gap | Programs | What is needed |
| --- | --- | --- |
| A loop whose count is a length read from the instruction data or from account data (borsh `Vec<T>`, records in an account) | 3 | the input region's layout: where each account's data length and the instruction data are, and their runtime limits (10 MiB per account) |
| 128-bit division (`u128 / u128` from compiler-builtins, a shift-and-subtract loop) | 1 | a summary of the routine: its loop ends because the leading-zero count difference shrinks, which ranges cannot see |
| A search loop whose length the analysis lost on the way (`invoke` matching an instruction's accounts; a count passed through two stack slots) | 2 | following a length through memory to where it was set; not yet traced to its origin |
| Rejection sampling (Falcon's hash-to-point) | 1 | nothing: it has no worst case; the tool is right to refuse |

### Not done yet

- **Hashes over arrays a loop fills.** The guard's digests (`sol_sha256` at two sites) hash an array whose length
  depends on a checked count: the analysis knows the count is at most 32 but not that the loop wrote exactly that many
  entries, nor how long the instruction's payload is. They are reported, not counted.
- **The input region's layout, 128-bit division, lengths kept in memory** (above): the gaps that keep Rust and Anchor
  programs unbounded.
- **Indirect calls and recursion** are reported, not analysed (for runs that succeed, an unresolved indirect call only
  matters if a successful run goes through it).
- **The proof.** The goal is a Lean theorem per program that no run from the entry point spends more than the bound,
  against the model's `Svm.step`, checked from a certificate the analysis emits. Until then the numbers are an
  analysis, not a guarantee.

## Use

```sh
lake build
.lake/build/bin/cu-bound program.so                    # every function, then the whole program
.lake/build/bin/cu-bound --max-accounts 1 program.so   # assume at most one input account
.lake/build/bin/cu-bound --disasm program.so 0 40      # decoded instructions and their flow
scripts/counter.sh counter.so                          # fetch the proven counter ELF (pinned, hash-checked)
scripts/check.sh counter.so tests/fixtures             # regression: the counter, then the Falcon programs
```

```
falcon_verifier_lean.so: sBPF v3, 2952 words, entry pc 0, 37 functions
whole program, from the entry point: at most 488153 compute units, plus what these syscalls charge beyond what this
program determines: sol_invoke_signed_c (pc 980), sol_invoke_signed_c (pc 897)
runs that succeed: at most 488153 compute units, plus what these syscalls charge beyond what this program determines:
sol_invoke_signed_c (pc 980), sol_invoke_signed_c (pc 897)
```

When there is no bound, the output names the reason (a loop and its address, an indirect call, recursion) and the
chain of calls that led there.

Diagnosis, through the environment: `CU_BOUND_TRACE` (worst path of the entry function), `CU_BOUND_STATS` (states per
function), `CU_BOUND_ESCAPES` (regions functions let escape), `CU_BOUND_DEBUG_FN=pc` / `CU_BOUND_DEBUG_PC=pc` (abstract
states at a function entry or an instruction), `CU_BOUND_BUDGET=n` (states to explore before giving up, default 20M).

## Layout

```
CuBound/Program.lean   loading and decoding, with the model's loader and decoder
CuBound/Flow.lean      where execution goes after each instruction, from the model's exec
CuBound/Analysis.lean  per-function worst cases for loop-free functions (the quick structural view)
CuBound/Relevance.lean which values can still influence a decision (backward, per function)
CuBound/Exec.lean      abstract execution: the whole-program worst case
Main.lean              the cu-bound command
scripts/check.sh       regression against the proven counter and the Falcon programs
scripts/counter.sh     fetches the proven counter ELF from lean-svm
tests/fixtures/        the Falcon programs the regression expects fixed bounds for
.github/workflows/     CI: build, fetch the counter, run the regression
PINS                   the model's commit
```

## License

AGPL-3.0, as the model it builds on. The programs it analyses are not affected.

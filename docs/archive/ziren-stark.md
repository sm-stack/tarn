# Ziren compressed STARK verification on Adder

Stage f-2 fits the verifier for one compression key and proof shape in a
single EVM runtime. **The code fits EIP-170, but the call exceeds the
Ethereum transaction gas cap.** Replaying the proof requires a high-gas
execution environment. The design trades calldata and execution cost for
code size by sending a fixed, hash-checked arithmetic program with the proof.

| Measurement on the valid fixture | Result |
|---|---:|
| Deployed runtime | 11,460 B |
| Space left under EIP-170 | 13,116 B |
| Native compressed proof | 270,481 B |
| ABI calldata | 1,230,628 B |
| Direct revm execution | 559,314,695 gas |
| Warm Foundry static call | 559,432,303 gas |
| Rust and EVM decisions | 22/22 agree |
| Foundry tests for this runtime | 30/30 pass |

The earlier 3,546 B and 4,075 B runtimes exercise parts of the input
checks. Neither is used by the final contract. The Solidity constructor
returns the complete Adder runtime, so there is no forwarding contract
or linked library.

## Scope and encoding

This is the single-shard, non-ZK compression shape of
[ProjectZKM/Ziren at 7d69506](https://github.com/ProjectZKM/Ziren/tree/7d69506d931dd64bfa534d32cc3346c7c39ec21d).
The read-only checkout, fixtures, Lean project, generated certificates,
Solidity and measurement tools live in `.context/heldout/ziren/`.
The upstream entry is `StarkVerifier::verify` in
`crates/verifier/src/stark/mod.rs`. It deserializes a compressed proof
and program VK, checks the public input digest and calls
`verify_stark_compressed_proof` in `stark/verify.rs`.

The Solidity ABI is `verify(bytes,bytes,bytes32)` (`0xc4d06258`). The
arguments are the extended proof, the exact public input bytes and the
expected program VK digest. The caller must supply its own trusted
program digest. Success returns the 32-byte encoding of true. Rejection
reverts with empty data. Both byte strings use canonical offsets and
zero padding. The public input length is capped at 65,535 bytes.

| Input | Bytes |
|---|---:|
| Ziren tagged bincode proof | 270,481 |
| Canonical proof fields and numeric metadata | 257,848 |
| Replayed challenges (964 words) | 3,856 |
| VK leaf index and 19 siblings | 612 |
| Transcript schedule (1,206 instructions) | 4,824 |
| Fixed arithmetic program (120,411 instructions) | 963,288 |
| First ABI argument | 1,230,428 |
| Public input, bincode string `hello world` | 19 |
| Complete valid call including selector and padding | 1,230,628 |

`driver/src/codec.rs` traverses the static schema, converts Montgomery
residues to canonical big-endian u32 and emits `vectors/layout.tsv`.
The decoder fixes array lengths, chip names and variants by position.
The on-chain input omits bincode structure. Shape changes require a new
specialization. The 248 public fields occur twice and must agree. The
first 32 low bytes bind SHA-256 of the supplied public input, matching
Rust's byte cast. Poseidon2 hashes the first 240 fields into the last
eight. The verifier checks completion, program identity, the compression
key and its path against the fixed recursion root.

| Identity | Hex |
|---|---|
| Program VK digest of this fixture | `0a229332635802412b15813d13ef91bc3fea57b7537dbe9c462d67793ac0c986` |
| Compression VK digest | `0806579f3657e29c5ebf60e3218a7ba109615c8f5745f627646a728d154a4435` |
| Recursion root | `3477b6f702d012f8358bb4ea04e3767a0fc852f426fac1fc6aaa0e12584edfd2` |
| Native proof SHA-256 | `6bfc347153d4b1f2e84883951454a3933e201030af4af0a939ad96280f94c86d` |

## Protocol checks

KoalaBear has modulus 2,130,706,433. The extension uses
`X^5 + X^2 − 1`. Poseidon2 has width 16, rate 8, eight digest elements,
a cubic S-box, eight external rounds and 20 internal rounds. The Lean
code packs four base-field lanes in a word for the permutation and five
32-bit coefficients for extension arithmetic.

* The duplex challenger replays absorptions, squeezes, grinding and
  sampled points. The initial GKR grind uses 22 bits. All 964 auxiliary
  field words (649 WHIR and 315 other samples) must match the replay.
  Reduction messages stored at 0, 1 and 2 are interpolated before absorption.
* The LogUp check rejects zero denominators and sums 256 fractions by
  cross multiplication. All lookups for this machine are local. The
  verifier checks the 19 GKR sumchecks, sampled lines and final reduced
  point, reconstructing 78 signed interactions padded to 128.
* The degree-three RecursionAir has nine chips. The verifier batches
  main and preprocessed openings, evaluates 286 constraint expressions,
  subtracts the zero-row contribution with the height mask, and checks
  the terminal random linear combination. The first four variables use
  a degree-60 polynomial over the order-16 subgroup, followed by 16
  binary rounds. The fixed heights are all divisible by 16.
* Jagged packing has 541 columns across two areas of 2²⁵ elements each.
  The verifier ties the column claims to the chip openings, batches at
  ten sampled coordinates and checks the 26-round reduction. A carry
  and comparison calculation over each offset pair reconstructs the
  weight, including the low-digit Lagrange weights. The separate
  54-round jagged evaluation transcript also gets a sumcheck chain check.
* WHIR uses 32 stripes of height 2²¹, MSB folds, initial log inverse
  rate 5 and a 27-bit batch grind. It checks 154 Merkle paths, STIR
  queries, two out-of-domain claims per nonterminal round, fold
  sumchecks and the 128-coefficient final polynomial. WHIR supplies
  the folding and proximity checks here. There is no additional standalone
  FRI verifier for this shape.

| Round | Fold bits | Queries | Leaves | Path depth | Fields per leaf | Fold grind bits | Query grind bits |
|---|---:|---:|---:|---:|---:|---|---:|
| 0 | 2 | 45 | 90 | 24 | 64 | 15, 14 | 26 |
| 1 | 4 | 28 | 28 | 23 | 80 | 20, 19, 18, 17 | 26 |
| 2 | 4 | 20 | 20 | 22 | 80 | 24, 23, 22, 21 | 26 |
| Final | 4 | 16 | 16 | 21 | 80 | 27, 26, 25, 24 | 26 |

### Specialization and trust boundary

`driver/src/air.rs` exports the Rust machine's symbolic base constraints
and affine lookup columns. It asserts that there are no extension
constraints or global lookups. `circuit.rb`, `jagged.rb` and
`metadata.rb` construct a shared arithmetic graph. The constants include
the selected VK, its original preprocessed commitment, dimensions,
padding, offsets, local cumulative sums, and the fixed chip ordering.
The main commitment remains a proof input. Its geometry hash starts
with the precomputed capacity after absorbing the fixed dimensions.
The code checks the supplied degree bits against the specialized heights.

The program travels with the proof to fit EIP-170. It accounts for
968,112 bytes of calldata, about 79% of the valid call. The Lean source
pins Keccak-256 of the complete schedule and program to
`671c699109d798e0cddf2cec4a8a0e2b189301c0cd46a6826e8dd4f2cbe3f7f6`.
Each eight-byte instruction has an opcode, a 24-bit right operand
and a 32-bit immediate or left operand. Instructions load constants,
base fields and quintics, add, subtract, multiply or assert equality.
The EVM computes the intermediate values in memory. There are 75,089
quintic multiplications and 1,938 equality instructions in the program.
All complete calls carry the same schedule and arithmetic instructions.
`validate.rb` checks their digest, input spans and reference order.

| File under `vectors/` | SHA-256 |
|---|---|
| `program.bin` | `b9798901d2443ec594cbbc3ab0a6fdd43a6ed66309598d90e5519ccfa8c3eecb` |
| `valid.full` | `61b7f21264915c29b7efac43dda025b86bceb37eac2fac4b2cbf314721c61c81` |

## What the theorem establishes

The production compiler is `target/release/adder`. The only change to EVM
code generation is the opt-in `--bounded-joins 1`. At a structured join with more
than seven stack slots it tries deterministic cleanup and direct swaps,
then hands the join back to the existing restack path if needed. This
avoids exploring permutations of a wide frame. The loop backedge supplies
its target order even with no spill places when this option is enabled.
The default is off. The run used 32 spill places, a beam of one and 200
optimizer runs. The lowered graph has 254 nodes from 378 at export.

The untrusted generator in `formal/Adder/GenArr.lean` now shares large
plain join continuations in split proofs for fixed arrays too. On this
plan 11 such joins reduce the size of the generated term by about 76%
before step annotations. Sharing alone hit the 8 GB process limit.
`adder_step%` asks Lean to synthesize outstanding goals at loop bodies,
exits and function transfers before abstracting over enclosing binders.
The kernel still checks the resulting terms and every certificate decision.
No execution rule or EVM instruction changes in this step.

`adder verify` generated and checked the split array certificate and
`whir/.adder/Statements.lean` with Lean 4.33.0. The public theorem is

```lean
∀ cd : Adder.Call, Adder.Runs cd Verified.code (Adder.Outcome.of (zirenVerify cd))
```

It covers every call in Adder's EVM model, including rejection. It links
the code through the lowered graph and the source kernel to the Lean
entry. The checker sees the exact bytes, including embedded data. The
trusted files `Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean` are
unchanged.

Lean reported exactly `[propext, Quot.sound]` for both
`Verified.bytecode` and `zirenVerify.outcome`. The 61 artifact modules
contain 5,390 theorem declarations and 5,068 `decide +kernel` checks.
The entry, export, artifact and statement sources passed a scan for
`sorry`, `axiom` and `native_decide`.

**All 146 negative checks passed.** The instruction table refused an
empty runtime and one with its first opcode replaced by INVALID.
`Adder.Kernel.GenArr` also generated 144 certificate mutations in
`Refusal.lean`. Lean checked each refusal with `decide +kernel`.
These covered symbolic execution, jumps and loop states, array bounds,
slices, call arguments, return status, refinement and required checks.
They test certificate validation independently of the malformed proofs
passed to the contract.

| Object | SHA-256 |
|---|---|
| Composed `whir/src/Main.lean` | `7740dff5e828e106fae62b6f35e9f9c3e9d26252c79e62d3fe41cb00e7a53782` |
| Runtime bytes | `8360e4183a537d61a04e50e4b98b9ea3c55abd2ffcf2f9df0864a675c748e3e8` |

`package-full.rb` compares the decoded compiler output with the length
and integer in `ArtifactPart0.lean`, the literal in `Statements.lean`
and the Solidity constructor literal. Foundry separately checks the
length and SHA-256 of the deployed code and reconstructs the entire
valid call using `abi.encodeCall`.

The theorem assumes Adder's gas-free semantics, unbounded model memory
and the chain's hash and precompile behavior. It gives no gas guarantee.
Equivalence to Ziren Rust, the codec, the extracted AIR and arithmetic
program, transcript schedule generation, correctness of the cryptography,
security of the proof system and Solidity deployment are outside the
proof. Other keys, layouts and variants require separate validation.
The expected program digest is a caller input. Passing a digest chosen
by the prover would lose the caller's program identity check.

## Differential and contract tests

The Rust driver calls `StarkVerifier::verify` on tagged proof bytes, the
public input and the 326-byte program VK. It also calls `verify_proof`
on the original and checks the round trip through the canonical layout.
The EVM receives the corresponding extended ABI call. The driver replays
the challenger for each well-formed case. For truncation, each side gets
an incomplete encoding in its own format.

`vectors/cases.json` has **22 cases**. The other files include multiple
encodings per case, auxiliary data and reports. The strict revm harness
requires one word equal to 1 for success and an empty revert for failure.
It rejects exceptional halts. Agreement here means the same decision,
regardless of which check rejected first.

| Inputs | Outcome | Cases |
|---|---|---:|
| Original proof and public input | Accepted | 1 |
| Empty public input, truncation | Rejected | 2 |
| Public digest, root, program, completion, committed byte, disallowed compression VK | Rejected | 6 |
| Main transcript commitment, LogUp witness, numerator, denominator | Rejected | 4 |
| AIR opening, zerocheck, reduction | Rejected | 3 |
| Out-of-domain answer, leaf, Merkle sibling, fold, grinding nonce, final polynomial | Rejected | 6 |

In `sol/test/Stark.t.sol`, all 30 tests passed. Foundry deployed the
constructor and repeated the 22 manifest cases. Eight more cases changed
the program, VK path, field encoding, GKR trace point, replay challenge,
caller digest, proof padding or public input padding. The trace point
test also checks that rejection occurs after 500 million gas, exercising
the arithmetic program. The two binding and four envelope tests bring
the full Forge run to **36 passed, 0 failed, 0 skipped**.

## Execution cost

Direct execution uses revm 43.0.3 with Osaka rules and transaction and block
limits raised to 1.5 billion gas. The call contains 342,665 zero bytes
and 887,963 nonzero bytes. Its intrinsic charge is 15,599,068 gas. The
EIP-7623 floor alone is 38,966,170 gas, above the 16,777,216 gas
EIP-7825 transaction limit. Execution plus intrinsic costs 574,913,763
gas. Foundry uses solc 0.8.34, Cancun, 200 optimizer runs and a 4 billion
gas test limit. Its meter times the second successful static call with
`gasleft()`, including caller-side copying and return handling. It excludes
setup, deployment, the first call and transaction intrinsic gas.

The held-out `highgas/` copy of `evmrun` reads binary calldata for
`prof` and accumulates the stack accounting for `split` as it runs.
Keeping a full instruction trace would exceed the memory budget. The
five categories matched stock `split` on the 4,075 B intermediate
runtime. The full split must sum to revm execution gas. Precompile
cost uses the actual gas debit after unused forwarded gas returns.

| How the gas was used (`split`) | Gas | Share |
|---|---:|---:|
| Computation including memory and hashing | 249,047,721 | 44.53% |
| Necessary copies | 173,127,085 | 30.95% |
| SWAP, POP and other copies | 74,885,229 | 13.39% |
| Branches and loops | 23,324,908 | 4.17% |
| Internal calls and returns | 38,929,752 | 6.96% |

The opcode profile counts 157,207,814 instructions. The two
`CALLDATACOPY` charges include memory expansion. The arithmetic interpreter
reserves 131,072 words for intermediate results. The single `STATICCALL`
invokes SHA-256. Internal jumps account for the calls in `split`.

The runner groups shifts and masks such as `SHR` and `AND`, as well as
`CALLDATACOPY`, under Other. The Memory group covers `MLOAD`, `MSTORE`,
`CODECOPY` and `MCOPY`.

| Opcode group (`prof`) | Executions | Gas | Share |
|---|---:|---:|---:|
| Stack shuffling | 47,327,583 | 138,571,642 | 24.78% |
| Other | 26,036,079 | 129,700,044 | 23.19% |
| Push | 42,311,215 | 124,363,854 | 22.24% |
| Arithmetic | 30,339,311 | 114,743,673 | 20.52% |
| Control | 10,050,102 | 47,331,478 | 8.46% |
| Memory | 1,143,524 | 4,604,004 | 0.82% |

<details>
<summary>Gas and execution count for each opcode</summary>

| Opcode | Executions | Gas |
|---|---:|---:|
| `CALLDATACOPY` | 2 | 51,410,099 |
| `PUSH1` | 16,041,144 | 48,123,432 |
| `ADD` | 13,773,238 | 41,319,714 |
| `MUL` | 7,202,338 | 36,011,690 |
| `AND` | 11,264,251 | 33,792,753 |
| `SHR` | 11,163,036 | 33,489,108 |
| `JUMP` | 3,744,085 | 29,952,680 |
| `PUSH8` | 9,242,341 | 27,727,023 |
| `SWAP1` | 8,356,689 | 25,070,067 |
| `MOD` | 4,660,532 | 23,302,660 |
| `PUSH2` | 6,257,187 | 18,771,561 |
| `DUP1` | 5,789,371 | 17,368,113 |
| `PUSH4` | 5,379,358 | 16,138,074 |
| `SWAP2` | 5,232,329 | 15,696,987 |
| `SHL` | 4,703,203 | 14,109,609 |
| `DUP2` | 4,447,183 | 13,341,549 |
| `JUMPI` | 1,230,309 | 12,303,090 |
| `DUP5` | 3,831,470 | 11,494,410 |
| `DUP4` | 3,154,605 | 9,463,815 |
| `DUP3` | 2,867,470 | 8,602,410 |
| `SWAP3` | 2,781,848 | 8,345,544 |
| `POP` | 3,411,107 | 6,822,214 |
| `DUP6` | 2,241,364 | 6,724,092 |
| `PUSH0` | 2,569,791 | 5,139,582 |
| `JUMPDEST` | 5,075,708 | 5,075,708 |
| `SWAP4` | 1,333,498 | 4,000,494 |
| `SUB` | 1,154,959 | 3,464,877 |
| `EQ` | 902,297 | 2,706,891 |
| `DUP7` | 880,144 | 2,640,432 |
| `SWAP5` | 792,626 | 2,377,878 |
| `SWAP6` | 792,391 | 2,377,173 |
| `CODECOPY` | 391,144 | 2,346,864 |
| `LT` | 678,088 | 2,034,264 |
| `MLOAD` | 631,967 | 1,895,901 |
| `PUSH32` | 539,678 | 1,619,034 |
| `PUSH20` | 509,835 | 1,529,505 |
| `PUSH9` | 497,164 | 1,491,492 |
| `DUP10` | 482,235 | 1,446,705 |
| `PUSH28` | 451,322 | 1,353,966 |
| `PUSH25` | 428,754 | 1,286,262 |
| `PUSH3` | 386,443 | 1,159,329 |
| `DUP8` | 379,076 | 1,137,228 |
| `CALLDATALOAD` | 346,204 | 1,038,612 |
| `OR` | 290,856 | 872,568 |
| `ISZERO` | 236,378 | 709,134 |
| `DUP11` | 229,154 | 687,462 |
| `DUP9` | 146,368 | 439,104 |
| `MSTORE` | 120,413 | 361,239 |
| `SWAP9` | 65,324 | 195,972 |
| `KECCAK256` | 1 | 181,554 |
| `DUP14` | 41,833 | 125,499 |
| `SWAP8` | 24,544 | 73,632 |
| `DUP13` | 21,030 | 63,090 |
| `SWAP10` | 20,924 | 62,772 |
| `PUSH31` | 8,198 | 24,594 |
| `SWAP7` | 4,632 | 13,896 |
| `DUP12` | 343 | 1,029 |
| `STATICCALL` | 1 | 172 |
| `DUP15` | 19 | 57 |
| `SWAP11` | 3 | 9 |
| `SWAP12` | 3 | 9 |
| `NOT` | 2 | 6 |
| `CALLDATASIZE` | 2 | 4 |
| `CALLVALUE` | 1 | 2 |
| `RETURN` | 1 | 0 |

</details>

## Reproduction in the prepared workspace

The verifier, its inputs and the high-gas tools stay in the private
held-out directory. A fresh clone of Adder alone cannot recreate the
benchmark. With the pinned upstream checkout, sizing files, prepared
Lake project and local dependencies, run the following from the repo root.

```sh
cd .context/heldout/ziren
zsh reproduce.sh
```

The script builds the release binaries, runs the Rust oracle and
regenerates the program and calls. It then runs these stages under
`/tmp/adder-dx/f2/build.pl`. Each label has a log in that directory.

| Script | Outputs and checks |
|---|---|
| `run.sh` | Compose `whir/src/Main.lean`, validate inputs and program, export and compile with `compile.sh`, run `ziren-bench ... full --strict` |
| `verify.sh` | Run production `adder verify` in `whir/` |
| `measure.sh` | Compare runtime literals, package Solidity, run `forge test --offline -j 1 -vv`, `evmrun prof` and `evmrun split` |
| `audit.sh` | Print theorem and dependencies, scan for proof escapes, generate and kernel-check certificate refusals |

The final run logs and literal comparisons are in `results/`.
The compiled code is `whir/.adder/out/whir.hex`. Use
`sol/IZirenStarkVerifier.sol` to call a deployed
`sol/ZirenStarkVerifier.sol`. The benchmark input is
`vectors/valid.full`. The per-opcode counters, profile and cost split
are in `vectors/full.tsv`, `vectors/profile.txt` and `vectors/split.txt`.

## Regression gates and resources

With `LEAN_NUM_THREADS=3` and `CHECK_JOBS=2`, the watched
`make test` passed 177 tests with one ignored project integration test.
After the proof generator change, `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3`
passed the workspace tests, opcode comparison, six kernel test directories
and four examples. The default EVM code generation path is unchanged,
so the conditional `make rerun` gate was skipped.

| Successful run | Seconds | Peak process (MiB) | Peak job group (MiB) |
|---|---:|---:|---:|
| Rust driver | 14.7 | 389 | 428 |
| Export, compile and differential run | 90.5 | 6160 | 6225 |
| Production verification | 290.7 | 3325 | 3407 |
| Axiom and refusal checks | 10.3 | 1779 | 1838 |
| Solidity and gas profiles | 19.2 | 51 | 54 |
| `make test` | 24.2 | 635 | 764 |
| `make check` | 153.9 | 1574 | 3051 |

The watcher limited each process to 8 GB and the group to 12 GB.
The successful proof required no 12 GB retry. Timings exclude time
queued for the watcher. They reflect the existing build caches.

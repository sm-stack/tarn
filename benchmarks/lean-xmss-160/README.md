# leanXMSS-160 on Tarn

[Lean verifier](src/Main.lean) · [Foundry tests](test/LeanXmss.t.sol) · [Build settings](Tarn.toml.in) · [Level 2 bridge](bridge/Bridge.lean) · [Proof inventory](bridge/Verification.md)

The Lean specification, Python vectors and Geas runtime all come from
[ethereum/lean-xmss at 3b90ffe0](https://github.com/ethereum/lean-xmss/tree/3b90ffe0b12ca3686240cb4024d1c30a3e7bc345)
([license](LICENSE-UPSTREAM)). The pinned revision describes the scheme as
under audit. It uses a height-32 tree, 20-byte nodes, FIPS 205 compressed
addresses and WOTS+C with 80 base-4 digits and target sum 160.

## Osaka measurements

Tarn uses **14,785 gas** on `key0_0`, 4,850 less than Geas (24.70%).
The optimizer used rows 0 and 2. Tarn saves 29,437 gas (24.97%) across
all six accepted calls. Forge reports callee execution through `vm.lastCallGas()`,
excluding transaction, calldata and caller overhead. Upstream's [roughly 19.8k gas](https://github.com/ethereum/lean-xmss/tree/3b90ffe0b12ca3686240cb4024d1c30a3e7bc345#readme)
is a warm call on Prague, including caller overhead.

| Upstream vector | Tarn gas | Geas gas |
| --- | ---: | ---: |
| `key0_0` | 14,785 | 19,635 |
| `key0_1` | 14,772 | 19,637 |
| `key1_2` | 14,692 | 19,657 |
| `key1_3` | 14,706 | 19,632 |
| `key2_4` | 14,774 | 19,678 |
| `second_randomizer` | 14,706 | 19,633 |
| **Total** | **88,435** | **117,872** |

| Runtime | Bytes | CREATE gas | SHA-256 of runtime bytes |
| --- | ---: | ---: | --- |
| Tarn | 8,653 | 1,764,927 | `fd5127abd44d341169d37439ea311185cd3d609d4727441f5ab1eeb67a2b891c` |
| Geas | 780 | 188,217 | `2ec3a8ce3312f84dc8423cda392df95d0b92a5129d6b686b343648a8a626883d` |

The verifier shifts the leaf index and complements the digest once.
Each two-bit digit now gives the remaining chain length directly.
Inlining `endpoint` specializes all 80 shifts and address suffixes.
Passing the start offsets to `leaf` and `climb` keeps calldata reads
near their uses and avoids spilling the authentication path to memory.
`tarn profile` reports 80 stride-16 switches and 15,923 bytes of EIP-170
headroom. The larger runtime raises deployment cost.

Both deployments use the same 10-byte init program. The harness checks
the deployed code hash and the Osaka CREATE formula, including initcode
metering, copying, memory expansion and code deposit. It subtracts 15 gas
for the surrounding instructions emitted by solc 0.8.38.

[Fixture extraction](fixtures.rb) preserves all 33 upstream expectations
(6 true and 27 false). The harness also flips one bit at each of the
2,344 payload byte positions of row 0 in isolation. Both runtimes return
false on every mutation and revert without data on 16 malformed calls.
For each accepted vector the suite requires Tarn to beat both the
corresponding Geas measurement and 19,635 gas.

## Canonical Solidity ABI

Use the upstream [ILeanXmss.sol](https://github.com/ethereum/lean-xmss/blob/3b90ffe0b12ca3686240cb4024d1c30a3e7bc345/evm/src/ILeanXmss.sol)
interface. The raw Tarn entry checks the ABI itself, so its generated
ABI JSON is empty. `verify(bytes,bytes,bytes)` takes zero value, selector
`0xde8f50a1`, offsets 96, 192 and 288, exact lengths and zero padding.
The call occupies exactly 2,596 bytes including the selector.

| Absolute byte offset | Length | Payload |
| ---: | ---: | --- |
| 132 | 40 | Public seed P followed by root |
| 228 | 40 | Message |
| 324 | 4 | Big-endian leaf index |
| 328 | 20 | Randomizer |
| 348 | 1,600 | 80 WOTS+C chain values |
| 1,948 | 640 | 32 authentication nodes |

The final four rows form the 2,264-byte signature. A wrong digit sum or
root yields the 32-byte word zero. A match yields one.

## What the bridge proves

[Sum](bridge/Sum.lean) proves that the parallel masks, additions and
multiplication in `digitSum` sum exactly the first 80 base-4 digits.
[Paths](bridge/Paths.lean) proves that each complemented digit is exactly
`3 - digit`, then proves chain completion, leaf hashing and all 32 Merkle
steps. [Entry](bridge/Entry.lean) relates those operations and
the target-sum check to `leanXMSS.Spec.verify`. [ABI](bridge/ABI.lean)
characterizes every successful return and identifies the verifier of the
upstream scheme.

The upstream verifier is an oracle computation. `Bridge.run concrete`
answers its forward queries with upstream Keccak-f[1600]. `Matches cd`
requires the chain hash to agree with upstream Keccak-256 on bytes.
Under that assumption, `bytecode_equiv_upstream` gives the exact boolean
on canonical calls. `bytecode_returns_one_implies_spec_true` starts from
any modeled execution returning one and derives both `ValidABI cd` and
upstream acceptance. Tarn abstracts gas and physical memory limits.

The [security statements](https://github.com/ethereum/lean-xmss/blob/3b90ffe0b12ca3686240cb4024d1c30a3e7bc345/formal/Statements/Security.lean)
use the random permutation model. At parameter 32 the single-user SUF-CMA
bound is 159 bits, counting direct and verifier queries. The multi-user
bound is 158 bits for up to 2^40 users, counting signing queries too.
The signer must use each leaf at most once and generate independent seeds
for different keys. The verifier cannot enforce this policy. The execution
proof does not establish ideal randomness for concrete Keccak.

## Level 3 EthLib execution

In `Bridge.Fusaka`, the following implications hold for every Fusaka
message, transaction state, substate, initial gas amount and result frame.
The first uses the generated runtime directly. The second has no Tarn
compiler or interpreter definitions even in the definitions of its inputs.

```lean
variable {msg : Osaka.Msg} {s : TransactionState} {u : Substate} {g : Nat} {z : Osaka.Frame}

theorem ethlib_returns_one_implies_spec_true
    (eth : Osaka.Executes msg s u g z) (code : Verified.code = Osaka.bytes msg.code)
    (success : z.error = none) (one : Osaka.bytes z.output = wordsBytes [1]) :
    ValidABI msg ∧ run concrete (Spec.verify (publicKey msg) (payload msg) (signature msg)) = true

theorem frame_acceptance
    (eth : Osaka.Executes msg s u g z) (code : runtime = Osaka.bytes msg.code)
    (success : z.error = none) (one : Osaka.bytes z.output = List.replicate 31 0 ++ [1]) :
    ValidABI msg ∧ run concrete (Spec.verify (publicKey msg) (payload msg) (signature msg)) = true
```

`input_ok` constructs the call from the message and uses EthLib's EVM
Keccak for the chain hash. `Bridge.runtime_local` checks 8,653 bytes
with kernel reduction. The scan skips PUSH operands, including embedded
`0xfa` and `0x3c`. Thus `Osaka.discipline_of_callFree` and
`Osaka.matching_of_callFree` discharge the control-flow and external
environment conditions. No precompile, satellite or gas bound is assumed.

EthLib and leanXMSS implement Keccak separately. The equality of their
hashes on arbitrary input needs a proof. `Bridge.KeccakEquiv.digest`
relates all 24 rounds, little-endian lanes, full 136-byte blocks, final
padding (including both suffix bits in one byte) and the 32-byte digest.
`keccak_word` proves the big-endian word conversion and `hash_matches`
supplies the Level 2 oracle agreement. There is no hash hypothesis.

The result concerns a successful ordinary bytecode frame after message
setup. It derives the ABI checks from the returned word, with calldata
size taken modulo 2^256 as in the entry. It does not establish deployment,
transaction admission, sufficient gas, or cryptographic security.
`runtimeNumber` elaborates to a numeral from the generated artifact.
`runtime_eq` independently checks its entire big-endian expansion against
`Verified.code`. The runtime equality in either theorem still needs to be
checked against the code being executed.

### Statement boundary

Each theorem has **40 local definition lines**. The external trusted
computing base includes the [EthLib interpreter at 8af1eef](https://github.com/ethereum/EthLib/tree/8af1eef8b3de9fdff4fffbb64de9d969cf6f5b9e),
the [ethereum/lean-xmss Spec at 3b90ffe](https://github.com/ethereum/lean-xmss/tree/3b90ffe0b12ca3686240cb4024d1c30a3e7bc345),
the VCVio and Mathlib definitions reached by that Spec, the Lean 4 kernel
and `[propext, Classical.choice, Quot.sound]`.

**The implication is one-way.** For the specified runtime, returning 1
without error implies canonical ABI checks and upstream `Spec.verify = true`.
Passing revm and Foundry vectors provide evidence of non-vacuity. We have
no Lean proof yet that EthLib returns 1 on valid signatures.
`Osaka.Executes` is a bridge definition for EVM frame execution after
message setup. The bridge has yet to connect this starting frame to
EthLib's top-level `processMessage` or full transaction entry.

Count physical declaration
spans including type aliases and bodies, excluding preceding documentation,
imports, blank separators, proofs and external dependencies (Lean, EthLib,
leanXMSS and its libraries). The first four rows are shared, totaling 32.

| Source | Definitions with line counts | Lines |
| --- | --- | ---: |
| Osaka Decode, Loop | `Frame` 1, `Msg` 1, `children` 5, `execute` 2 | 9 |
| Osaka Frame, Memory | `start` 2, `Executes` 2, `bytes` 1 | 5 |
| FrameABI | `data` 1, `word` 1, `ValidABI` 5, `publicKey` 1, `payload` 1, `signature` 1 | 10 |
| Layout, Oracle | `Data` 1, `slice` 2, `run` 1, `concrete` 4 | 8 |
| Generated Statements and Tarn Evm, first theorem only | `Verified.code` 1, `bytesRev` 3, `bytesOf` 1, `wordsBytes` 3 | 8 |
| Composition, second theorem only | `runtimeNumber` 6 (including elaborator), `runtime` 2 | 8 |

`Inputs`, `Matching`, `Matches`, `Discipline`, `Call`, `Chain` and `Runs`
each contribute zero statement lines. Both proofs use the compiler's
correctness theorem internally. These counts measure local source to
review for the statements, excluding the proofs and their dependencies.

### Level 3 checks

After generating the benchmark proof and setting up the Level 2 cache
as described in the benchmark reproduction steps, run from the repository root.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$HOME/.foundry/bin:$PATH"
bridges/ethlib/fetch.sh
make -C benchmarks/lean-xmss-160 check-composition
```

The target runs `lake build Composition` and
`lake env leanchecker --fresh Composition` in `bridge/` with two Lean
threads. Run it explicitly. Neither `make check`, `make check-bridge`
nor CI runs Composition. The CI frontend check for this benchmark runs
`tarn check` only.

The build checks the 8,653-byte length and scans the transitive dependencies
of the type of `frame_acceptance`. It rejects any `Tarn` or `Verified`
constant, following types, non-theorem bodies and inductive declarations
across packages. Theorem proofs are outside this statement check.

EthLib's evaluated Keccak-256 of the runtime must equal
`0x8d9411f823e5d0470107e3d2280b11fb0775e8d8304a6dad81a506a50154c4d9`.
Compare this with EXTCODEHASH at the intended address. The reference
comes from the generated runtime, without init code. Reproduce it from
the benchmark directory with `cast keccak "0x$(cat .tarn/out/xmss160.hex)"`.
This build-time cross-check does not attest to any deployment.

The optional target shares Level 2's Tarn dependency. The default build
continues to work without an EthLib checkout. The standalone Osaka package
keeps separate Lake outputs.

On Lean 4.36.0, both builds passed (7,530 and 7,886 jobs), all nine
axiom guards, the statement dependency guard and the runtime hash check passed, and `lake env leanchecker --fresh Composition`
exited 0. The standalone Osaka build passed all 39 guards
and `lake env leanchecker --fresh AxiomsCheck` exited 0.
The composition guards check these
`#print axioms` results.

```text
'Bridge.runtime_local' does not depend on any axioms
'Bridge.Fusaka.runtime_eq' does not depend on any axioms
'Bridge.KeccakEquiv.digest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.input_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.valid_eq' depends on axioms: [propext, Quot.sound]
'Bridge.Fusaka.keccak_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.hash_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.ethlib_returns_one_implies_spec_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.frame_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce

From the repository root with Rust, elan, Ruby and Foundry installed, run

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
make build
make lean
export PATH="$PWD/target/release:$PATH"
cd benchmarks/lean-xmss-160
make fetch
tarn check
tarn test
tarn build -j 2 --opt-jobs 2
tarn profile
tarn verify -j 2
tarn audit -j 2
tarn audit --checker both -j 2  # requires leap-kernel
forge test -j 2 -vv
cd bridge
lake exe cache get
lake build
lake env leanchecker --fresh Bridge
```

The isolated Lake project uses Lean 4.36.0. Its [contract wrapper](bridge/contract/lakefile.toml)
loads the generated proof parts. The relative link `contract/Compiled.lean`
points to the generated `.tarn/Statements.lean` so upstream's
`Statements.Security` and `Statements.Correctness` remain resolvable during
fresh replay. Build the contract first. If a different runtime changes the
number of proof parts, update the wrapper's globs from `.tarn/Artifact.modules`.
The [verification record](bridge/Verification.md) lists wall times, theorem
names and Lean's axiom reports.

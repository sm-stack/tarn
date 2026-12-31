# leanXMSS-160 on Tarn

[Lean verifier](src/Main.lean) · [Foundry tests](test/LeanXmss.t.sol) · [Build settings](Tarn.toml.in) · [Level 2 bridge](bridge/Bridge.lean) · [Proof inventory](bridge/Verification.md)

The Lean specification, Python vectors and Geas runtime all come from
[ethereum/lean-xmss at 3b90ffe0](https://github.com/ethereum/lean-xmss/tree/3b90ffe0b12ca3686240cb4024d1c30a3e7bc345)
([license](LICENSE-UPSTREAM)). The pinned revision describes the scheme as
under audit. It uses a height-32 tree, 20-byte nodes, FIPS 205 compressed
addresses and WOTS+C with 80 base-4 digits and target sum 160.

## Ordered execution

The verifier appends 80 chain endpoints to one 42-byte prefix and hashes
the resulting 1,642 bytes. A second loop checks the 32 authentication nodes.
The compiler keeps both loops in the runtime. The earlier build specialized
the chains and used a larger runtime to avoid repeated loop control.

On Osaka, the first valid vector (`key0_0`) uses 32,312 execution gas
with 897 runtime bytes. The previous build used 14,785 gas and 8,653 bytes.

Use `make gate` here after `make build` and `make lean` at the repository root.
It extracts the pinned fixtures, proves `Statements.Verified.bytecode`,
runs the strict claim audit and compares the deployed code with Geas.
Both deployments use the same 10-byte init program. Forge checks the
deployed code hash and the Osaka CREATE formula.

The suite covers 33 upstream expectations (six true and 27 false), one
mutation at each of 2,344 payload positions, and 16 malformed calls.
Forge reports callee execution through `vm.lastCallGas()`, excluding
transaction, calldata and caller overhead.

## Canonical Solidity ABI

Use the upstream [ILeanXmss.sol](https://github.com/ethereum/lean-xmss/blob/3b90ffe0b12ca3686240cb4024d1c30a3e7bc345/evm/src/ILeanXmss.sol)
interface. The typed handler checks the exact layout after decoding. `verify(bytes,bytes,bytes)` takes zero value, selector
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

## Historical bridge results

The remaining bridge notes refer to the previous stateless runtime. The
ordered compiler proves the entry against its bytecode. Connecting the new
loop equations to the upstream specification and EthLib is separate work.

### What the previous bridge proves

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

## Historical Level 3 EthLib execution

[Composition.lean](bridge/Composition.lean) proves the following statements
in `Bridge.Fusaka` using the [shared ABI codec](../../bridges/abi/README.md).
The encoded form follows from `SolidityABI.decodeCall_eq_some_iff`.

```lean
open SolidityABI (encodeTuple encodeCall decodeCall)
variable {msg : Osaka.Msg} {s : TransactionState} {u : Substate} {g : Nat} {z : Osaka.Frame}

theorem frame_acceptance
    (eth : Osaka.Executes msg s u g z) (code : runtime = Osaka.bytes msg.code)
    (sizeBound : msg.data.size < 2^256) (success : z.error = none)
    (one : z.output = encodeTuple [.uint 256] [.num 1]) :
    msg.value.toNat = 0 ∧ ∃ pk payload sig : ByteArray,
      decodeCall 0xde8f50a1 [.bytes,.bytes,.bytes] msg.data =
        some [.bytes pk,.bytes payload,.bytes sig] ∧
      pk.size = 40 ∧ payload.size = 40 ∧ sig.size = 2264 ∧
      run concrete (Spec.verify pk.data.toList payload.data.toList sig.data.toList) = true

theorem frame_acceptance_encoded
    (eth : Osaka.Executes msg s u g z) (code : runtime = Osaka.bytes msg.code)
    (sizeBound : msg.data.size < 2^256) (success : z.error = none)
    (one : z.output = encodeTuple [.uint 256] [.num 1]) :
    msg.value.toNat = 0 ∧ ∃ pk payload sig : ByteArray,
      msg.data = encodeCall 0xde8f50a1 [.bytes,.bytes,.bytes]
        [.bytes pk,.bytes payload,.bytes sig] ∧
      pk.size = 40 ∧ payload.size = 40 ∧ sig.size = 2264 ∧
      run concrete (Spec.verify pk.data.toList payload.data.toList sig.data.toList) = true
```

`Osaka.callFree_returns_abi` recovers the modeled return words.
`Osaka.input_ok` constructs the call from the message and uses EthLib's EVM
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
setup. The explicit bound `msg.data.size < 2^256` makes the entry's
`CALLDATASIZE` (modulo 2^256) equal to Lean's natural-number byte length.
Without this step the entry's size comparison alone cannot exclude extra
bytes after wraparound. The result does not establish deployment,
transaction admission, sufficient gas, or cryptographic security.
`runtimeNumber` elaborates to a numeral from the generated artifact.
`runtime_eq` independently checks its entire big-endian expansion against
`Verified.code`. The runtime equality in either theorem still needs to be
checked against the code being executed.

### Statement boundary

The local review surface is **148 shared codec lines plus 27 other
definition lines**. The handwritten XMSS decoder contributes zero lines
to either statement. The external trusted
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

The codec count includes all comments and blanks. Other counts use
declaration spans including type aliases and bodies, excluding proof
code, imports, blank separators and preceding documentation.

| Source | Definitions with line counts | Lines |
| --- | --- | ---: |
| Shared ABI | Entire `SolidityABI.lean`, counted once across contracts | 148 |
| Osaka Decode, Loop | `Frame` 1, `Msg` 1, `children` 5, `execute` 2 | 9 |
| Osaka Frame, Memory | `start` 2, `Executes` 2, `bytes` 1 | 5 |
| XMSS Oracle | `run` 1, `concrete` 4 | 5 |
| XMSS Composition | `runtimeNumber` 6 (including elaborator), `runtime` 2 | 8 |
| **Total** | **One shared file plus 27 definition lines** | **175** |

The proof in [FrameABI.lean](bridge/FrameABI.lean) reconstructs the
selector, offsets, lengths, payloads and padding from the entry guards.
`ValidABI`, the three field slices, `Data` and `slice` occur only inside
the proof. The selector and three expected lengths are visible directly
in the statements.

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
constant and restricts `Bridge.*` to the runtime and oracle definitions
(including generated helpers). It follows types, non-theorem bodies and inductive declarations
across packages. Theorem proofs are outside this statement check.

The build checks the first four Keccak bytes of `verify(bytes,bytes,bytes)`
against `0xde8f50a1` using EthLib. EthLib's evaluated Keccak-256 of the runtime must equal
`0x8d9411f823e5d0470107e3d2280b11fb0775e8d8304a6dad81a506a50154c4d9`.
Compare this with EXTCODEHASH at the intended address. The reference
comes from the generated runtime, without init code. Reproduce it from
the benchmark directory with `cast keccak "0x$(cat out/xmss160.hex)"`.
This build-time cross-check does not attest to any deployment.

The optional target shares Level 2's Tarn dependency. The default build
continues to work without an EthLib checkout. The standalone Osaka package
keeps separate Lake outputs.

On Lean 4.36.0, `lake build Composition` passed (7,892 jobs), including
nine axiom guards, the statement dependency guard and both Keccak checks.
`lake env leanchecker --fresh Composition` exited 0. The standalone Osaka
build passed 44 guards and `lake env leanchecker --fresh AxiomsCheck`
exited 0. The composition guards check these `#print axioms` results.

```text
'Bridge.runtime_local' does not depend on any axioms
'Bridge.Fusaka.runtime_eq' does not depend on any axioms
'Bridge.KeccakEquiv.digest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.input_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.valid_eq' depends on axioms: [propext, Quot.sound]
'Bridge.Fusaka.keccak_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.hash_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.frame_acceptance_encoded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.frame_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound]
```

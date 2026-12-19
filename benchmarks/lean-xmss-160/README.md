# leanXMSS-160 on Tarn

[Lean verifier](src/Main.lean) · [Foundry tests](test/LeanXmss.t.sol) · [Build settings](Tarn.toml.in) · [Level 2 bridge](bridge/Bridge.lean) · [Proof inventory](bridge/Verification.md)

The Lean specification, Python vectors and Geas runtime all come from
[ethereum/lean-xmss at 3b90ffe0](https://github.com/ethereum/lean-xmss/tree/3b90ffe0b12ca3686240cb4024d1c30a3e7bc345)
([license](LICENSE-UPSTREAM)). The pinned revision describes the scheme as
under audit. It uses a height-32 tree, 20-byte nodes, FIPS 205 compressed
addresses and WOTS+C with 80 base-4 digits and target sum 160.

## Osaka measurements

Tarn uses **26,153 gas** on `key0_0`, 6,518 more than Geas (+33.20%).
The optimizer used rows 0 and 2. The six accepted calls cost 32.93% more
in total. Forge reports callee execution through `vm.lastCallGas()`,
excluding transaction, calldata and caller overhead. Upstream's [roughly 19.8k gas](https://github.com/ethereum/lean-xmss/tree/3b90ffe0b12ca3686240cb4024d1c30a3e7bc345#readme)
is a warm call on Prague, including caller overhead.

| Upstream vector | Tarn gas | Geas gas |
| --- | ---: | ---: |
| `key0_0` | 26,153 | 19,635 |
| `key0_1` | 26,124 | 19,637 |
| `key1_2` | 26,067 | 19,657 |
| `key1_3` | 26,095 | 19,632 |
| `key2_4` | 26,161 | 19,678 |
| `second_randomizer` | 26,088 | 19,633 |
| **Total** | **156,688** | **117,872** |

| Runtime | Bytes | CREATE gas | SHA-256 of runtime bytes |
| --- | ---: | ---: | --- |
| Tarn | 4,625 | 958,217 | `e7e5146b10742cc194b345d29c92ef91f0aa150551e8012a10d1d7f401e7dcba` |
| Geas | 780 | 188,217 | `2ec3a8ce3312f84dc8423cda392df95d0b92a5129d6b686b343648a8a626883d` |

Both deployments use the same 10-byte init program. The harness checks
the deployed code hash and the Osaka CREATE formula, including initcode
metering, copying, memory expansion and code deposit. It subtracts 15 gas
for the surrounding instructions emitted by solc 0.8.38.

[Fixture extraction](fixtures.rb) preserves all 33 upstream expectations
(6 true and 27 false). The harness also flips one bit at each of the
2,344 payload byte positions of row 0 in isolation. Both runtimes return
false on every mutation and revert without data on 16 malformed calls.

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
[Paths](bridge/Paths.lean) proves chain completion, leaf hashing and all
32 Merkle steps. [Entry](bridge/Entry.lean) relates those operations and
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

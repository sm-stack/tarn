# ML-DSA-44 on Osaka

Adder used **43,528 more gas (+3.56%)** than Fireblocks on the 32-byte seed message, including the Solidity adapter needed for ABI parity. Across the 100 Fireblocks KATs the total difference was **+0.60%**. Adder fits in a single EIP-170 runtime with 9,618 bytes free and zero satellites.

## Measurements

[Fireblocks revision cca262b5](https://github.com/fireblocks-labs/evm-ml-dsa-verifier/tree/cca262b537a5ac2ee55efb427e5c61de0308e566) supplies the six unchanged Solidity files, MIT license and raw Keccak-f[1600] helper under `benchmarks/mldsa/fireblocks/`. Both sides ran in the same Forge 1.7.1 test on Osaka. Solidity used the upstream settings of solc 0.8.30, via IR and 10,000 optimizer runs. Adder used the release compiler at `f98de30`, 10,000 runs and bounded layout.

| Path | Seed execution gas | Deployed bytes, excluding key |
| --- | ---: | ---: |
| Fireblocks `verify` | 1,222,945 | 24,032 verifier + 21,622 helper |
| Adder `verify` | 1,266,473 | 854 adapter + 14,958 kernel |
| Adder kernel alone, prepared calldata | 1,252,148 | 14,958 |

`testSeedGas` uses the upstream E2E seed (`cafe` repeated 16 times) and message (`1111222233334444` repeated four times). Each `vm.lastCallGas().gasTotalUsed` includes nested calls and excludes caller encoding, transaction overhead, deployment and key preparation. The first two rows have identical arguments. The raw kernel takes the 20,544-byte key payload directly. Only the adapter path is comparable for an external transaction.

The table uses `forge test -vv --gas-report`. Without gas reporting, touching the accounts before the calls gave 1,217,945 and 1,261,473 gas, both 5,000 lower. Fireblocks' published **1,226,311** uses an external `gasleft()` bracket and a different Forge build. The gas report's aggregate also mixes successful calls with early exits.

| KAT records | Fireblocks gas | Adder gas including adapter |
| --- | ---: | ---: |
| 0–24 | 33,696,923 | 34,564,310 |
| 25–49 | 39,997,393 | 40,463,073 |
| 50–74 | 46,294,257 | 46,354,649 |
| 75–99 | 52,593,149 | 52,242,461 |
| **All 100** | **172,581,722** | **173,624,493** |

Each group runs 25 calls per implementation in one test, with a new key per record and shared verifier accounts. Messages grow from 33 to 3,300 bytes. The last group cost Adder 350,688 less gas. These are measured totals for this corpus, with no general gas bound.

## Interface and proof boundary

Both expose `verify(address pkBlob, bytes message, bytes signature) external view returns (bool)` for [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204) Algorithms 3 and 8, pure mode with an empty context. Registration must authenticate the 20,545-byte key contract against a genuine 1,312-byte public key. A size check alone cannot establish this. Both use the same offline SHAKE128 ExpandA and prepared NTT data.

| Key code offset | Bytes | Content |
| ---: | ---: | --- |
| 0 | 1 | STOP |
| 1 | 64 | SHAKE256(pk, 64) |
| 65 | 4,096 | Four NTT(2^13 · t1) polynomials |
| 4,161 | 16,384 | Row-major ExpandA(rho) |

Each big-endian key word holds eight coefficients with the first in the low 32 bits. Surface lacks a dynamic key-address EXTCODECOPY operation. `AdderVerifier.sol` checks lengths and the kernel code hash captured at deployment, copies the key payload, appends the 2,420-byte signature and unpadded message, and calls the kernel. A failed requirement reverts in the kernel and yields false at the adapter. Deployers must check the kernel against the audited bytes before binding it.

The Surface entry decodes canonical hints, samples the signed challenge with SHAKE256 rejection sampling, and checks the strict norm while unpacking z. The sampler can refill its 136-byte rate block and fails closed after 2^24 blocks, far beyond executable Osaka gas. Four z polynomials and c share five 51-bit lanes in the forward NTT. The matrix product subtracts the challenge times the scaled public key. The inverse NTT uses four 64-bit lanes. Both transforms fuse two layers per pass with Shoup twiddles. The final scale, Decompose and UseHint feed six-bit w1 encoding. The packed Keccak permutation computes both μ = SHAKE256(tr || 00 00 || M, 64) and the final SHAKE256(μ || w1Encode, 32) commitment.

`Verified.bytecode` proves the following for the **kernel** in Adder's EVM model.

```lean
∀ cd, Adder.Runs cd Verified.code (Adder.Outcome.of (verify.asWords cd))
```

This proves compilation preserves the Surface program on every call, including reverts. It leaves FIPS correctness, the Solidity adapter, key preparation, registration, gas and physical memory outside the theorem. The message padding relies on real EVM calldata being zero past its end. The abstract call model allows arbitrary backing bytes there.

Runtime SHA-256 over decoded bytes is `ddefd3dda03c90b5dc2d6586a9e6dc105edc0e34bfb4129008619f688e1a6c01`.

| Command | Wall time | Result |
| --- | ---: | --- |
| `adder build -j 2 --opt-jobs 2` | 8.70 s | Warm export, 11 passing candidates |
| Same with `--no-cache` | 26.08 s | Separate project copy, prebuilt Adder library, identical bytes |
| `adder test` | 0.20 s | Both manifest vectors passed on the fast build |
| `adder verify -j 2` | 99.45 s | 12 proof modules, 2 tamper checks passed |
| `adder audit -j 2` | 151.51 s | Compiled kernel type checked, fresh replay and both tamper checks passed |

The audit reused generated proofs and ran `leanchecker --fresh AuditReplay` over the complete import closure. The only axioms were `[propext, Quot.sound]`. The instruction table rejected both an empty runtime and a first opcode replaced with INVALID. No satellite pins apply.

TCB checks gave zero diff against `55f6ba9` for `formal/Adder/{Lang,Plain,Evm}.lean` and against `df6ec75` for `formal/Adder/Check.lean` and `build.rs`. No compiler or formal library files changed.

## Reproduction and coverage

From the repo root with Lean 4.33.0 and Foundry installed, run the following. The checked-in public fixtures require no FFI, upstream checkout or Python environment.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --bin adder
(cd formal && lake build Adder)
export PATH="$PWD/target/release:$PATH"
cd benchmarks/mldsa
adder build -j 2 --opt-jobs 2
adder test
adder verify -j 2
adder audit -j 2
forge test -vv --gas-report
```

**15 passed, 0 failed, 0 skipped** on both the original and independent builds. Foundry checks the deployed code against the optimized hex file. Fireblocks generated its 100 signatures locally in NIST response format. Records 11 and 43 also fit Adder's word-aligned manifest without changing the message. The separate official NIST ACVP inputs include eight empty-context sigGen and tr1 positives and 15 pure sigVer cases. All 15 reject here, including three valid only with nonempty contexts. Additional cases cover the seed, SHAKE padding for 0, 69, 70 and 71 bytes, changed messages and challenge, another registered key, wrong lengths, malformed hints and both norm boundaries. The malformed encoding tests also require a raw kernel revert.

To regenerate, check out the linked Fireblocks revision, install its Python reference requirements and run `PYTHON=/path/to/venv/bin/python node fixtures.mjs /path/to/upstream` in the benchmark. Each corpus shard contains consecutive two-byte big-endian lengths and raw kernel inputs. The generator checks the manifest against upstream and writes only public material.

## Compiler friction

Imported frame targets rejected the generated attribute, and framing large View wrappers made export slow. The manifest names the local scalar commitment conversion. The selected layout inlines it. An early four-load challenge formulation hit an index error in `src/words.rs`. A single packed load and parallel byte swaps avoided it. The proof checker also refused array writes after nested Keccak loops in an earlier layout. Carrying the sponge in a record, reusing the sampler buffer and spelling out the three lanes per encoded row let the unmodified checker validate the result.

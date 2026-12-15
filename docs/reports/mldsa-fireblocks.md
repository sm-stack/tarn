# ML-DSA-44 on Osaka

Including the ABI adapter, Adder saved **82,022 gas (6.71%) on the seed** and **12,350,126 gas (7.16%) across 100 Fireblocks KATs**. It used less gas on all 100 individually. The verified kernel fits in one EIP-170 runtime with 5,176 bytes free and zero satellites. ABI parity still requires a separate 483-byte Solidity adapter outside the proof.

## Measurements

[Fireblocks revision cca262b5](https://github.com/fireblocks-labs/evm-ml-dsa-verifier/tree/cca262b537a5ac2ee55efb427e5c61de0308e566) supplies the six unchanged Solidity files, MIT license and raw Keccak-f[1600] helper under `benchmarks/mldsa/fireblocks/`. Both sides ran in the same Forge 1.7.1 test on Osaka. Solidity used the upstream settings of solc 0.8.30, via IR and 10,000 optimizer runs. The original tuned build used the release compiler at `f98de30`. The last row uses the [c-12c compiler](evmopt-xray-mldsa-zklighter.md#stage-c-12c-results) with the same manifest.

| Path | Seed gas | 100 KATs gas | Deployed bytes, excluding key |
| --- | ---: | ---: | --- |
| Fireblocks | 1,222,945 | 172,581,722 | 24,032 verifier + 21,622 helper |
| Adder at `03885f8` | 1,266,473 | 173,624,493 | 14,958 kernel + 854 adapter |
| Same, removing only `bounded_layout` | 1,415,642 | 191,732,391 | 17,267 kernel + 854 adapter |
| Bounded, NTT index masks and scratch adapter | 1,178,510 | 164,475,000 | 16,473 kernel + 483 adapter |
| Plus paired z decoding | 1,159,438 | 162,567,800 | 16,680 kernel + 483 adapter |
| Plus paired w1 encoding, proof timeout | 1,147,430 | 161,367,000 | 17,087 kernel + 483 adapter |
| Plus explicit Keccak round pairs | 1,141,022 | 160,241,496 | 19,494 kernel + 483 adapter |
| **Plus c-12c compiler peepholes** | **1,140,923** | **160,231,596** | 19,400 kernel + 483 adapter |

`testSeedGas` uses the upstream E2E seed (`cafe` repeated 16 times) and message (`1111222233334444` repeated four times). Each `vm.lastCallGas().gasTotalUsed` includes nested calls and excludes caller encoding, transaction overhead, deployment and key preparation. All rows use identical ABI arguments. With the prepared key payload passed directly, kernel gas fell from 1,252,148 to 1,129,409. The adapter overhead fell from 14,325 to 11,514.

The table uses `forge test -vv --gas-report`. Without gas reporting, touching the accounts before the calls gave 1,217,945 for Fireblocks and 1,135,923 for tuned Adder, both 5,000 lower. Fireblocks' published **1,226,311** uses an external `gasleft()` bracket and a different Forge build. Forge's contract summary mixes successful calls with early exits.

| KAT records | Fireblocks | Adder at `03885f8` | Tuned Adder | Gas saved vs Fireblocks |
| --- | ---: | ---: | ---: | ---: |
| 0–24 | 33,696,923 | 34,564,310 | 31,372,216 | 2,324,707 |
| 25–49 | 39,997,393 | 40,463,073 | 37,166,895 | 2,830,498 |
| 50–74 | 46,294,257 | 46,354,649 | 42,954,387 | 3,339,870 |
| 75–99 | 52,593,149 | 52,242,461 | 48,738,098 | 3,855,051 |

Each group runs 25 calls per implementation with a new key per record and shared verifier accounts. Relative to `03885f8`, the tuned path saves 125,550 gas on the seed and 13,392,897 across the corpus. Messages grow from 33 to 3,300 bytes. To isolate the cost of one extra SHAKE256 block, `testShakePadding` uses the same key and signature with two incorrect zero-filled messages. Moving from 69 to 70 bytes takes the 66-byte prefix plus message to the 136-byte rate boundary. The extra block costs **38,040 gas for Adder vs 41,368 for Fireblocks**. This includes absorption, padding and call overhead. The measurement cannot isolate Keccak-f alone or establish a general gas bound.

## What changed

Before the [automatic spill retry fix](evmopt-xray-mldsa-zklighter.md#automatic-spill-retry), removing `bounded_layout` gave 15 passing candidates and a slower winner. The flag also enables bounded joins, 32 places and deep operands in the layout search. We kept it enabled with 10,000 runs and KATs 11 and 43 as the two measured workloads. The selected layout inlines the scalar `commitment` frame. The 22,996-byte seed input cannot be represented as whole manifest words without changing the message.

The two NTT inner loops saved 80,384 gas per call together. Each butterfly inserts two zero bits in its first index. Adding one, two or three strides only fills those bits, so masking the offsets with `N-1` preserves their values and exposes the bounds to the compiler. This removes array guards. Specializing the stages with nested loops instead added 3,843 kernel gas and was discarded.

| Inner loop | Gas per call before | Gas per call after |
| --- | ---: | ---: |
| Unpack z | 88,728 | 69,656 |
| Forward NTT | 219,136 | 189,696 |
| Matrix product | 221,696 | 217,216 |
| Inverse NTT | 233,984 | 183,040 |
| Encode w1 | 110,592 | 98,560 |

These are completed inner-loop totals from `adder profile` averaged over KATs 11 and 43. We matched loop order to the generated plan and gas table because some source labels pointed at unrelated functions. Layout selection also unrolled the matrix loop without changing its arithmetic. Decoding reads two 18-bit coefficients per five-byte window and checks both norms together across four polynomials. Encoding pairs adjacent six-bit digits before transposing the rows.

The 17,087-byte candidate passed Foundry but hit the 30-second Lean equation limit on automatically grouped Keccak rounds. The final Surface loop calls a single pure round function twice per iteration at all three permutation sites. This avoids that compiler-generated grouping proof and saves another 6,408 gas on the seed. Binding the intermediate state with `let mid` reduced the exported graph from 413,508 to 62,667 bytes and preserved the exact runtime.

## Interface and proof boundary

Both expose `verify(address pkBlob, bytes message, bytes signature) external view returns (bool)` for [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204) Algorithms 3 and 8, pure mode with an empty context. Registration must authenticate the 20,545-byte key contract against a genuine 1,312-byte public key. A size check alone cannot establish this. Both use the same offline SHAKE128 ExpandA and prepared NTT data.

| Key code offset | Bytes | Content |
| ---: | ---: | --- |
| 0 | 1 | STOP |
| 1 | 64 | SHAKE256(pk, 64) |
| 65 | 4,096 | Four NTT(2^13 · t1) polynomials |
| 4,161 | 16,384 | Row-major ExpandA(rho) |

Each big-endian key word holds eight coefficients with the first in the low 32 bits. Surface lacks a dynamic key-address EXTCODECOPY operation. `AdderVerifier.sol` checks lengths and the kernel code hash captured at deployment, copies the key payload, appends the 2,420-byte signature and unpadded message, and calls the kernel. The adapter writes directly into temporary memory at the free pointer, avoiding zero-initialization and an allocated return buffer. It accepts only a successful STATICCALL returning exactly one 32-byte word equal to one. Kernel reverts yield false. A kernel code hash mismatch reverts in the adapter. Deployers must check the kernel against the audited bytes before binding it.

The Surface entry decodes canonical hints, samples the signed challenge with SHAKE256 rejection sampling, and checks the strict norm while unpacking z. The sampler can refill its 136-byte rate block and fails closed after 2^24 blocks, far beyond executable Osaka gas. Four z polynomials and c share five 51-bit lanes in the forward NTT. The matrix product subtracts the challenge times the scaled public key. The inverse NTT uses four 64-bit lanes. Both transforms fuse two layers per pass with Shoup twiddles. The final scale, Decompose and UseHint feed six-bit w1 encoding. The packed Keccak permutation computes both μ = SHAKE256(tr || 00 00 || M, 64) and the final SHAKE256(μ || w1Encode, 32) commitment.

`Verified.bytecode` proves the following for the **kernel** in Adder's EVM model.

```lean
∀ cd, Adder.Runs cd Verified.code (Adder.Outcome.of (verify.asWords cd))
```

This proves compilation preserves the Surface program on every call, including reverts. It leaves FIPS correctness, the Solidity adapter, key preparation, registration, gas and physical memory outside the theorem. The message padding relies on real EVM calldata being zero past its end. The abstract call model allows arbitrary backing bytes there.

The original tuned kernel had SHA-256 `4d298834cf6348d18fb7c514899a4091f885df88533427a62b018dd5af6ad268`. The c-12c kernel has SHA-256 `2b7ddf62a1cb4db328ea87b5f6bb7c5b8e44daa33c531b05f7695160c3f8e9e6` over decoded runtime bytes.

Wall times are local measurements with two Lean threads and one checker job. Other benchmark jobs overlapped the c-12c run.

| Command | Original | c-12c | Result |
| --- | ---: | ---: | --- |
| `adder build -j 2 --opt-jobs 2 --no-cache` | 27.78 s | 29.72 s | Prebuilt Adder library, 10 passing candidates |
| `adder test` | 7.58 s | 9.23 s | Both manifest vectors passed on the fast build |
| `adder verify -j 2` | 179.19 s | 192.35 s | 16 proof modules, both tamper checks passed |
| `adder audit -j 2` | 201.55 s | 220.27 s | Compiled kernel type checked, fresh replay and both tamper checks passed |

The audit ran `leanchecker --fresh AuditReplay` over the complete import closure. The only axioms were `[propext, Quot.sound]`. The instruction table rejected both an empty runtime and a first opcode replaced with INVALID. No satellite pins apply.

TCB checks gave zero diff against `55f6ba9` for `formal/Adder/{Lang,Plain,Evm}.lean` and against `df6ec75` for `formal/Adder/Check.lean` and `build.rs`. The c-12c compiler and its proof changes stay outside those files.

## Reproduction and coverage

From the repo root with Lean 4.33.0 and Foundry installed, run the following. The checked-in public fixtures require no FFI, upstream checkout or Python environment.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --bin adder
(cd formal && lake build Adder)
export PATH="$PWD/target/release:$PATH"
cd benchmarks/mldsa
adder build -j 2 --opt-jobs 2 --no-cache
adder test
adder verify -j 2
adder audit -j 2
forge test -vv --gas-report
```

**15 passed, 0 failed, 0 skipped** with and without gas reporting. Foundry checks the deployed code against the optimized hex file. Fireblocks generated its 100 signatures locally in NIST response format. Records 11 and 43 also fit Adder's word-aligned manifest without changing the message. The separate official NIST ACVP inputs include eight empty-context sigGen and tr1 positives and 15 pure sigVer cases. All 15 reject here, including three valid only with nonempty contexts. Additional cases cover the seed, SHAKE padding for 0, 69, 70 and 71 bytes, changed messages and challenge, another registered key, wrong lengths, malformed hints and 32 norm mutations covering both strict boundaries at all four bit alignments in every polynomial. Replacing the kernel with code that always returns true must trigger the adapter pin. The malformed encoding tests also require a raw kernel revert.

To regenerate, check out the linked Fireblocks revision, install its Python reference requirements and run `PYTHON=/path/to/venv/bin/python node fixtures.mjs /path/to/upstream` in the benchmark. Each corpus shard contains consecutive two-byte big-endian lengths and raw kernel inputs. The generator checks the manifest against upstream and writes only public material.

## Compiler friction

Imported frame targets rejected the generated attribute, and framing large View wrappers made export slow. An early four-load challenge formulation hit an index error in `src/words.rs`. A single packed load and parallel byte swaps avoided it. The proof checker also refused array writes after nested Keccak loops in an earlier layout. Carrying the sponge in a record, reusing the sampler buffer and spelling out the three lanes per encoded row let the unmodified checker validate the result.

# 11. Nitro P-384 signature verification

This benchmark compares Base's [P384Verifier.sol](https://github.com/base/nitro-validator/blob/0ea0d12366b4fa44f9e07e4755f2ad36561cb674/src/P384Verifier.sol) with two Adder implementations of the same ABI. It measures one ECDSA verification at a time. Hashing the message, parsing certificates and checking the attestation chain are outside the benchmark.

```solidity
function verifyP384SignatureWithHints(
    bytes memory hash,
    bytes memory signature,
    bytes memory pubKey,
    bytes memory inverseHints
) external view returns (bool);
```

## Osaka measurements

Across the five signatures, **hinted used 43.97% less execution gas than Base** with the same calldata. **Jacobian used 9.84% more execution gas than Base** and reduced total calldata by 98.15%. Jacobian needs no off-chain inverses. The cost tradeoff depends on how the calling application pays for data.

| Fixture | Base gas | Hinted gas | Jacobian gas | Hint bytes for Base and hinted | Base and hinted calldata bytes | Jacobian calldata bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| ca1 | 4,953,922 | 2,775,792 | 5,473,750 | 27,456 | 27,972 | 516 |
| ca2 | 4,950,756 | 2,772,552 | 5,322,550 | 27,408 | 27,940 | 516 |
| ca3 | 4,944,283 | 2,772,552 | 5,465,350 | 27,408 | 27,940 | 516 |
| leaf | 4,962,119 | 2,779,032 | 5,566,150 | 27,504 | 28,036 | 516 |
| cose | 4,938,379 | 2,766,072 | 5,356,150 | 27,312 | 27,844 | 516 |
| **Total** | **24,749,459** | **13,866,000** | **27,183,950** | **137,088** | **139,732** | **2,580** |

| Implementation | Runtime bytes | CREATE gas | Adder proof modules |
| --- | ---: | ---: | ---: |
| Base Solidity | 7,671 | 1,568,307 | — |
| Adder hinted | 4,017 | 836,479 | 33 |
| Adder Jacobian | 4,896 | 1,012,511 | 32 |

Foundry 1.7.1 ran all 18 tests with the Osaka EVM and solc 0.8.34, optimizer enabled at 10,000 runs. The MODEXP test confirms the EIP-7883 minimum charge with a call that fails at 499 gas and succeeds at 500. The execution figures come from `vm.lastCallGas().gasTotalUsed` immediately after each verifier's `STATICCALL`. They exclude transaction overhead, transaction calldata charges and the caller's work. Calldata includes the selector, ABI offsets, lengths and padding. Jacobian's fourth argument has zero payload bytes.

CREATE gas is the harness's `gas()` difference around the opcode with creation code already in memory. It includes initialization, code deposit and local measurement overhead. Runtime size comes from the deployed contract. Both Adder builds passed all five revm tests, inspection, verification and fresh kernel replay. Each audit matched every runtime byte to `Verified.code`, reported only `[propext, Quot.sound]` and passed both tamper checks.

| Audited runtime | SHA-256 |
| --- | --- |
| Hinted | `dcf29960018f03a96d5eab70885f567f0be061b992f8e71936b072c98f740bc0` |
| Jacobian | `2f077403e3b855fe9622b513543288c9ebfb227dbd0c74deafa469539d84582e` |
| Layout regression (714 B, 11 proof modules) | `8df6da01a9b4c7a5946caab5fce3d35cc47ff1f5d6d7f8045b7398788dc367ea` |

## What the implementations check

The selector is `0xee974d15`. Signatures are 96 bytes of big-endian `r || s` and keys are 96 bytes of `x || y` without a point prefix. Both implementations require `1 ≤ r,s < n`, nonzero coordinates below `p` and a point on the curve. High S is valid, so a signature alone is unsuitable as a unique identifier. After those checks, a digest of up to 48 bytes is left-padded with zeroes. Invalid signature or key lengths revert. An oversized digest also reverts if execution reaches the digest check.

* [Hinted](hinted/src/Main.lean) uses Base's affine 8 × 8 table of `iG + jQ` and the same three-bit windows on each side of the 256-bit boundary. It consumes two 48-byte inverses of `s` modulo `n`, then one inverse modulo `p` per finite slope. Operand order matters because swapping operands negates a secant denominator. Each supplied inverse must multiply its denominator to one modulo the relevant modulus. Underflow, a bad product and leftover bytes revert, including leftovers on an early rejection. A well-formed stream can still produce `false`.
* [Jacobian](jacobian/src/Main.lean) ignores the fourth argument. Send empty bytes to minimize calldata. It uses Fermat inversion via MODEXP for `s` and the affine joint point, then runs 384 rounds of Shamir's trick with dbl-2001-b and madd-2007-bl. The table handles `Q = G` and `Q = −G`. Mixed addition handles infinity, doubling and cancellation. A final zero Z fails. Otherwise it compares X to `r Z²` and, only if `r + n < p`, to `(r + n) Z²` modulo `p`. These exhaust the possible canonical x coordinates because `p < 2n`.

[Field384.lean](Field384.lean) is shared by symlink. A 128-bit high limb and a 256-bit low limb hold each coordinate. The high half of a word product comes from multiplication modulo both 2²⁵⁶ and 2²⁵⁶ − 1. For Solinas reduction, set B = 2¹²⁸ and c = 2⁹⁶ − 2³² + 1. Then p = B³ − B − c. Folding the upper three columns with B³ ≡ B + c and folding the last carry leaves a value below 2p, so one conditional subtraction produces a canonical residue. Scalar products modulo n use MODEXP with exponent one.

## Fixtures and coverage

The five real inputs cover three CA signatures, the leaf certificate and the COSE signature. The ca1, ca2 and cose signatures have high S. The files under each project's `fixtures/` are complete ABI calls. The harness checks that the compact calls encode the same digest, signature and key with an empty hint stream. It also passes the full calls to Jacobian. The additional files in `hinted/fixtures/edges/` contain only inverse streams for the constructed cases in [NitroP384.t.sol](test/NitroP384.t.sol).

[Field384Test.lean](test/Field384Test.lean) checks normalization up to 2p − 1 and compares wide products and field operations with unbounded natural number arithmetic on 256 pairs of boundary values.

The constructed cases cover both scalar bounds, high S, coordinate bounds, off-curve keys, malformed lengths, short digests, a digest of n, Q = ±G, mixed addition at Q = ±2G, final infinity and a valid x = n + 2. Hint tests check both scalar inverses, a field inverse, truncation, surplus data, stale hints and a congruent inverse represented by n + 1.

## Frontend and proof scope

Both projects use closed frames with explicit frame lists, flat word arguments and right-associated products at scalar frame boundaries. The shared arithmetic uses wrapping word operations with explicit carries and borrows. Review the wrapping operations and calldata loads in `adder inspect` alongside the length checks. The checked chain oracle supplies MODEXP results.

The affine implementation branches in `adder_do` so infinity and cancellation skip the hint read. The compiler emits one conditional jump for the complementary guards. This saves 689,785 gas across the five signatures (4.74%) and 95 runtime bytes compared with `e2d96a5`. Jacobian stores infinity, Q, G and G + Q in a 16-word array. Two scalar bits give a base index of 0, 4, 8 or 12. This keeps the four limb reads together and avoids recomputing a rule-local selection mask for each limb. The reader regression in [ReadTest.lean](../../formal/Test/ReadTest.lean) covers a retained fallible call followed by a guard inside a conditional. Run `make layout` here for the [heap layout regression](test/layout/src/Main.lean). It keeps guards across two MODEXP allocations and checks access to a table returned by a frame.

`Verified.bytecode` relates each literal optimized runtime to its Lean entry in Adder's EVM model. The model relies on the chain for precompiles and does not bound gas or physical memory. Mathematical correctness of the ECDSA formulas and equivalence to Base's Solidity are separate questions. The differential tests provide evidence on the inputs above.

## Reproduce

Use Lean from `formal/lean-toolchain`, the repository's release Adder binary and Foundry. From the repository root run

```sh
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=1 RAYON_NUM_THREADS=1
lake -d formal build Adder Test
cargo build --release
ADDER_STRICT_TRIALS=1 make -C benchmarks/nitro-p384 check layout bench
(cd benchmarks/nitro-p384/test/layout && ../../../../target/release/adder audit --no-cache -j 1)
```

The Makefile runs each project sequentially through `adder test`, `adder build -j 1 --opt-jobs 1`, `adder inspect`, `adder verify -j 1` and `adder audit -j 1`. Both manifests use bounded layout search with 10,000 optimizer runs. The test command uses a fast build. Foundry deploys the optimized creation code from each project's `.adder/out/`.

`make bench` in this directory repeats just the comparison with existing builds. It checks the SHA-256 digests in [upstream.sha256](upstream.sha256) and fetches missing reference files at Base revision `0ea0d12366b4fa44f9e07e4755f2ad36561cb674`. See [LICENSE-UPSTREAM](LICENSE-UPSTREAM) for the Base and Solarity terms.

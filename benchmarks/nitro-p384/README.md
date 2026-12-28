# 11. Nitro P-384 signature verification

This benchmark compares Base's [P384Verifier.sol](https://github.com/base/nitro-validator/blob/0ea0d12366b4fa44f9e07e4755f2ad36561cb674/src/P384Verifier.sol) with two Tarn implementations of the same ABI. It measures one ECDSA verification at a time. Hashing the message, parsing certificates and checking the attestation chain are outside the benchmark.

```solidity
function verifyP384SignatureWithHints(
    bytes memory hash,
    bytes memory signature,
    bytes memory pubKey,
    bytes memory inverseHints
) external view returns (bool);
```

## Osaka measurements

Across the five signatures, **hinted used 48.04% less execution gas than Base** with the same calldata (12,859,968 vs 24,749,459). **Jacobian** is a separate hintless mechanism (no hintless baseline in Base): it runs in 23,692,207 execution gas, 4.27% less than Base, while eliminating off-chain inverse hints and cutting total calldata by 98.15% (2,580 B vs 139,732 B). The cost tradeoff depends on how the calling application pays for data.

| Fixture | Base gas | Hinted gas | Jacobian gas | Hint bytes for Base and hinted | Base and hinted calldata bytes | Jacobian calldata bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| ca1 | 4,953,922 | 2,574,300 | 4,771,481 | 27,456 | 27,972 | 516 |
| ca2 | 4,950,756 | 2,571,417 | 4,636,319 | 27,408 | 27,940 | 516 |
| ca3 | 4,944,283 | 2,571,417 | 4,763,972 | 27,408 | 27,940 | 516 |
| leaf | 4,962,119 | 2,577,183 | 4,854,080 | 27,504 | 28,036 | 516 |
| cose | 4,938,379 | 2,565,651 | 4,666,355 | 27,312 | 27,844 | 516 |
| **Total** | **24,749,459** | **12,859,968** | **23,692,207** | **137,088** | **139,732** | **2,580** |

| Implementation | Runtime bytes | CREATE gas | Tarn proof modules |
| --- | ---: | ---: | ---: |
| Base Solidity | 7,671 | 1,568,307 | — |
| Tarn hinted | 4,796 | 992,485 | 28 |
| Tarn Jacobian | 7,562 | 1,546,445 | 26 |

Foundry 1.7.1 ran all 18 tests with the Osaka EVM and solc 0.8.34, optimizer enabled at 10,000 runs. The MODEXP test confirms the EIP-7883 minimum charge with a call that fails at 499 gas and succeeds at 500. The execution figures come from `vm.lastCallGas().gasTotalUsed` immediately after each verifier's `STATICCALL`. They exclude transaction overhead, transaction calldata charges and the caller's work. Calldata includes the selector, ABI offsets, lengths and padding. Jacobian's fourth argument has zero payload bytes.

CREATE gas is the harness's `gas()` difference around the opcode with creation code already in memory. It includes initialization, code deposit and local measurement overhead. Runtime size comes from the deployed contract. Both Tarn builds passed all five revm tests, inspection, verification and fresh kernel replay. Each audit matched every runtime byte to `Verified.code`, reported only `[propext, Quot.sound]` and passed both tamper checks.

Against the earlier builds, which expanded no frame, hinted has 779 bytes more and Jacobian 2,749. Under Osaka the first call pays for them. At the 1,530 gas a byte of Glamsterdam they cost 1,191,870 and 4,205,970 gas, which the 6th and the 7th call pay back. Those two counts are computed from the execution gas of Osaka, not measured.

| Audited runtime | SHA-256 |
| --- | --- |
| Hinted | `2ad8725678eb366dc3b542319b67d6279882dcece51615c383dee547e7ef8b6f` |
| Jacobian | `4fa4272843a200c1e31f8f3936b740b9e77bea9900a7b76dc830c4735916817d` |
| Layout regression (713 B, 11 proof modules) | `1c7cb561c643a91d277924b4f9c0090f32d7b44ee5559dc6df1a17dcbad05ad4` |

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

Both projects use closed frames with explicit frame lists, flat word arguments and right-associated products at scalar frame boundaries. The shared arithmetic uses wrapping word operations with explicit carries and borrows. Review the wrapping operations and calldata loads in `tarn audit --summary` alongside the length checks. The checked chain oracle supplies MODEXP results.

The affine implementation branches in `tarn_do` so infinity and cancellation skip the hint read. The compiler emits one conditional jump for the complementary guards. Jacobian stores infinity, Q, G and G + Q in a 16-word array. Two scalar bits give a base index of 0, 4, 8 or 12. This keeps the four limb reads together and avoids recomputing a rule-local selection mask for each limb. The reader regression in [ReadTest.lean](../../formal/Test/ReadTest.lean) covers a retained fallible call followed by a guard inside a conditional. Run `make layout` here for the [heap layout regression](test/layout/src/Main.lean). It keeps guards across two MODEXP allocations and checks access to a table returned by a frame.

`Verified.bytecode` relates each literal optimized runtime to its Lean entry in Tarn's EVM model. The model relies on the chain for precompiles and does not bound gas or physical memory. Mathematical correctness of the ECDSA formulas and equivalence to Base's Solidity are separate questions. The differential tests provide evidence on the inputs above.

## Reproduce

Use Lean from `formal/lean-toolchain`, the repository's release Tarn binary and Foundry. From the repository root run

```sh
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=1 RAYON_NUM_THREADS=1
lake -d formal build Tarn Test
cargo build --release
TARN_STRICT_TRIALS=1 make -C benchmarks/nitro-p384 check layout bench
(cd benchmarks/nitro-p384/test/layout && ../../../../target/release/tarn audit --no-cache -j 1)
```

The Makefile runs each project sequentially through `tarn test`, `tarn build -j 1 --opt-jobs 1`, `tarn audit --summary` and `tarn audit -j 1`. Both manifests use 10,000 optimizer runs. The test command uses a fast build. Foundry deploys the optimized creation code from each project's `.tarn/out/`.

`make bench` in this directory repeats just the comparison with existing builds. It checks the SHA-256 digests in [upstream.sha256](upstream.sha256) and fetches missing reference files at Base revision `0ea0d12366b4fa44f9e07e4755f2ad36561cb674`. See [LICENSE-UPSTREAM](LICENSE-UPSTREAM) for the Base and Solarity terms.

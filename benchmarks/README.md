# Verified benchmarks

Eleven stateless verifiers and kernels, and [contracts and libraries beside their
originals](#stateful-contracts): ERC-20, Morpho Blue, Safe v1.4.1, Seaport 1.6
basic orders, cancellation and validation, the math of a Uniswap v3 pool and
Solady. Gas is that of Osaka.

## Stateless benchmarks

All eleven passed fresh kernel replay (`leanchecker --fresh`),
including both Lighter keys. The last column shows passing Forge tests.
Execution gas excludes transaction base and calldata charges. Runtime
sizes exclude creation code.

| Benchmark and fixtures | Execution gas | Verified runtime | Comparison | Proof modules | Forge |
| --- | ---: | ---: | --- | ---: | ---: |
| [Broadcaster](broadcaster/README.md) · mainnet slot 2 | 191,850 | 3,638 B | Solidity used 796,502 gas (4.15× as much, a 75.9% saving for Tarn). Slot 5 used 191,431 gas in Tarn. | 35 | 3/3 |
| [Falcon-512](falcon512/README.md) · ETHFALCON 100 KATs / KAT 16 | 829,083 mean / 827,495 KAT 16 | 4,675 B | ZKNOX `ZKNOX_ethfalcon.sol` (Solidity + hand-tuned Yul, `solc 0.8.25`, 10k runs, Osaka) used 1,337,449 mean (−38.01% for Tarn) and 1,335,452 on KAT 16 (−38.04%) in 7,136 B. Tarn uses packed calldata and decompresses `s2` on-chain; ZKNOX uses Solidity ABI with pre-decompressed `s2`. | 10 | 3/3 |
| [leanSPHINCS-144](lean-sphincs-144/README.md) · `key0_0` | 70,642 | 21,690 B | 13.7% below official Solidity (81,822) and 39 gas below hand-tuned ZeroDev (70,681). The `kat` fixture used 70,629 gas. | 219 | 4/4 |
| [leanSPHINCS-160](lean-sphincs-160/README.md) · `key0_0` | 79,193 | 24,558 B | Ten valid calls averaged 79,203.9 gas vs 90,019.8 for Solidity (−12.0%). Solidity rejected bad checksums more cheaply by exiting early. Only 18 B remain under EIP-170. | 190 | 12/12 |
| [ML-DSA-44](mldsa/README.md) · `seed` | 1,116,021 kernel / 1,122,535 adapted | 19,831 B kernel | Tarn used less gas on 100/100 KATs, totaling 159,707,895 gas vs 172,581,722 for Fireblocks (−7.46%). | 38 | 15/15 |
| [Lighter BLS12-381 PLONK](zklighter/README.md) · batches 293213 and 293211 | 354,160 | 10,281 B | Solidity used 357,074 gas (−0.82% for Tarn) and 8,073 B. | 55 per key | 12/12 |
| [Ziren STARK](ziren/README.md) · `CompactShrink` | **9,482,853** raw / 9,785,984 Mode 3 | 48,690 B across 3 contracts | OPSuccinct used 10,580,055 gas raw (−10.37% for Tarn) and 10,790,610 in Mode 3 (−9.31%). | 256 | 5/5 |
| [Airbender v3](airbender/README.md) · `ethproofs_soundcalc` | **3,216,788** wrapped / 3,054,527 raw | 43,443 B across 2 contracts (raw) | The wrapped call used 3,216,788 gas vs 3,656,477 for ZKsync’s published verifier (generated Yul via `solc --via-ir`, −12.02%). The raw figure (−16.46%) omits the adapter and first registry mark. | 153 | 54/54 |
| [Curve StableSwap-NG Math](curve-stableswap/README.md) · 13 fixtures covering `get_D`, `get_y` and `get_y_D` on 2-, 3- and 4-coin pools plus `exp` | 35,626 total | 2,272 B | Solidity 0.8.30 (`--via-ir`) used 74,150 gas (−52.0% for Tarn) and 2,825 B. | 11 | 14/14 (5 × 512 = 2,560 fuzz runs) |
| [leanXMSS-160](lean-xmss-160/README.md) · `key0_0` | 14,785 | 8,653 B | Tarn saved 24.70% against Geas (19,635 gas in 780 B). On six valid calls Tarn used 88,435 gas vs 117,872 (−24.97%). | 67 | 4/4 |
| [Nitro P-384](nitro-p384/README.md) · 5 signatures | 12,859,968 hinted (~2.57M/sig) / 23,692,207 Jacobian (~4.74M/sig) | 4,796 B / 7,562 B | Hinted saved 48.04% vs Base Solidity (24,749,459) and Jacobian 4.27%. Jacobian is a separate hintless mechanism (2,580 B calldata, −98.15% vs hinted; no hintless baseline in Base). | 28 / 26 | 18/18 combined |


<details>
<summary>Audited runtime SHA-256 digests</summary>

| Decoded runtime | SHA-256 |
| --- | --- |
| Broadcaster | `1a18247531f9cef8ed4aa7b996260a6e40d8af988813916ceb0f3eae6303505b` |
| Falcon-512 | `0ecae535863f9047f147294eea6d81c971cded1e2af1acf41ba186e3bbbd74c1` |
| Curve StableSwap-NG Math | `e9d5c34a8d87c8f89ca399ba9774816eb1d9098500137ed3beecc932f6ae821a` |
| ML-DSA-44 | `c7b13e3fcfc064aec27bc38dcd0de1155e391f21e6764a163e86e139ea8df426` |
| Lighter · Ethereum | `4a8056fa5d253eb78990f91290aa7bd32c0c4958f2f465840fecf29632992d2d` |
| Lighter · GitHub | `c00a634b38445c4a175034123042348ab0d3fddda3d54f2a2a607aba4595bc7a` |
| Ziren · Main | `6b419c75c7259c23aabec7d6c7e6bed05d2d60c6b6e2ad48604e1109e4d1d84c` |
| Ziren · sat_0 | `f2b2af06a7ebc6b2472da48b6112fff15cc9d2e527af49bd0022007ca13b76b8` |
| Ziren · sat_1 | `bc1073ea37dbd807a75a5e61532bad2a6a4ed891dd90a1f6ab77f27887ab2540` |
| Airbender · Main | `16cbd244c94cc6fe3ad67786c95e327d61fa4387700d5c5c7e2e453cdbbea575` |
| Airbender · satellite | `9e1f235502e5189ba4d21de0359c41f649a72f3aa38b8671bdb3602a8fb21146` |
| leanXMSS-160 | `fd5127abd44d341169d37439ea311185cd3d609d4727441f5ab1eeb67a2b891c` |
| Nitro P-384 · hinted | `2ad8725678eb366dc3b542319b67d6279882dcece51615c383dee547e7ef8b6f` |
| Nitro P-384 · Jacobian | `4fa4272843a200c1e31f8f3936b740b9e77bea9900a7b76dc830c4735916817d` |

</details>

## Stateful contracts

The math of Uniswap v3 and most of Solady have no storage. They are here because
they are measured and proved in the same way.

[ERC-20](erc20/README.md) is a token with storage, events and custom errors that
answers as OpenZeppelin's does. Gas is before refunds, less that of the same
transaction to a code that is only STOP, with 200 optimizer runs and no solc metadata:

| Osaka | Tarn | OpenZeppelin | Solmate | Solady |
| --- | ---: | ---: | ---: | ---: |
| transfer, old holder | **12,111** | 12,552 | 12,479 | 12,409 |
| transferFrom, old holder | **17,375** | 17,923 | 17,784 | 17,489 |
| approve, again | **7,095** | 7,225 | 7,205 | 7,106 |
| totalSupply | 2,314 | 2,300 | **2,292** | **2,292** |
| decimals | 280 | 241 | 239 | **233** |
| Runtime bytes | **1,292** | 1,791 | 2,746 | 2,032 |

Its README has every method, Glamsterdam, 2,000 runs, the proved properties and
the licences of the three references.

[Morpho Blue](morpho-blue/README.md) is the lending market with all of its 28
methods, under GPL-2.0-or-later. Two things are proved: that the bytecode
computes Main.lean, and that the totals of a market never owe more than was
supplied. Gas is counted as above, with that of the callees. The original is
built with two versions of solc:

| Osaka | Tarn | solc 0.8.19, 999,999 runs | solc 0.8.34, 200 runs |
| --- | ---: | ---: | ---: |
| supply | **72,812** | 77,531 | 78,811 |
| borrow | **80,644** | 87,688 | 89,507 |
| liquidate | **99,933** | 108,329 | 110,126 |
| DOMAIN_SEPARATOR | **200** | 281 | 282 |
| creation transaction | **2,579,351** | 3,434,706 | 2,838,328 |
| Runtime bytes | **11,568** | 15,569 | 12,746 |

A third build of the original, solc 0.8.34 with 999,999 runs, is in the README
of Morpho Blue. It is the lowest in none of these rows.

[Safe v1.4.1](safe/README.md), under LGPL-3.0-only, is the singleton behind each
Safe with all its methods. It is proved that the bytecode computes Main.lean.
Gas is that of a call through the original proxy, less that of the same
transaction where the singleton is only STOP. The original is the code on
chain, from solc 0.7.6 without the optimizer:

| Osaka | Tarn | original | solc 0.8.34 via IR, 200 runs | the same, 999,999 runs |
| --- | ---: | ---: | ---: | ---: |
| execTransaction, ether, 2 signatures | **32,440** | 34,802 | 34,807 | 34,464 |
| execTransaction, a contract signs | **30,162** | 33,619 | 33,125 | 32,745 |
| getTransactionHash | **1,002** | 2,056 | 2,597 | 2,417 |
| setup, 3 owners, threshold 2 | **160,262** | 162,438 | 163,580 | 162,989 |
| nonce | **2,306** | 2,354 | 2,586 | 2,583 |
| fallback, to a handler | 5,458 | **5,427** | 5,950 | 5,950 |
| Runtime bytes | 16,466 | 23,579 | **10,429** | 15,358 |

Beside these and two more builds of solc it is the lowest on 96 of 98 calls. The
two others go through `fallback` to a handler and cost up to 48 gas more.
Tarn wraps where solc 0.7.6 does and the builds of 0.8.34 check their arithmetic, so
a part of the gain on those is checks that it does not make.

[Seaport 1.6](seaport/README.md), under MIT, covers both names of
`fulfillBasicOrder`, all six basic routes, `incrementCounter`, `cancel`,
`validate`, `getOrderHash`, the other views and the transient guard.
The proofs cover storage effects, cancellation by the offerer or zone,
preservation of filled fractions and the reentrancy guard. The comparison
uses execution gas, with a relay for calls at the EIP-7623 calldata floor.
The Solidity builds below expose the same methods.

| Osaka | Tarn | solc 0.8.24, authors | solc 0.8.34, 200 runs |
| --- | ---: | ---: | ---: |
| ETH to ERC721, 1 recipient | **68,951** | 69,843 | 69,927 |
| ERC20 to ERC721, 3 recipients | **96,201** | 96,710 | 96,978 |
| ERC721 to ERC20, no recipient | **66,138** | 67,194 | 67,381 |
| ERC20 to ERC721, one conduit for both | **94,768** | 95,889 | 96,181 |
| ETH to ERC721, 1 recipient, zone | **96,937** | 97,106 | 97,214 |
| incrementCounter | **23,934** | 24,012 | 24,017 |
| name | 374 | **176** | 179 |
| cancel, 1 order | **25,859** | 26,939 | 26,993 |
| validate, 1 order | **38,463** | 40,499 | 40,458 |
| getOrderHash, 1 item for 1 | **1,680** | 2,187 | 2,157 |
| Runtime bytes | 23,219 | 11,280 | **9,587** |

[Uniswap v3](uniswap-v3/README.md), under GPL-2.0-or-later, has the math of a
pool, 15 functions as methods of one contract, and two builds of the original
pool to measure against. It is proved that the bytecode computes
Main.lean and that `mulDiv` is exact:

| Osaka | Tarn | solc 0.8.34 | Tarn, method alone | solc, method alone |
| --- | ---: | ---: | ---: | ---: |
| mulDiv, of 512 bits | **509** | 818 | **409** | 522 |
| getSqrtRatioAtTick, 0 | **973** | 1,049 | 872 | **797** |
| getSqrtRatioAtTick, -200040 | **1,013** | 1,314 | **912** | 1,062 |
| computeSwapStep, input ends, token0 | **2,126** | 3,006 | **1,985** | 2,886 |
| addDelta, less | **368** | 486 | **234** | 300 |
| Runtime bytes | 8,256 | **5,506** | | |

Of solc it is the lower of 200 and 800 runs. A method alone is without what the
entry spends to find it, which depends on its place in the table.

[The pool](uniswap-v3/pool/README.md) implements 26 methods across a router
and two facets. The kernel checks that the three runtimes implement Main.lean.
The pool proofs cover the lock on an initialized pool, one-time initialization,
factory owner authorization for protocol fees and the `slot0` response.
Gas includes token calls and callbacks. The solc 0.8.34 build uses 200 runs.

| Osaka | Tarn | solc 0.8.34 | solc 0.7.6, as deployed |
| --- | ---: | ---: | ---: |
| swap, within a tick | **73,395** | 76,018 | 78,430 |
| swap, over 10 ticks | **370,787** | 385,874 | 385,169 |
| swap, over 30 ticks | **796,857** | 829,871 | 825,897 |
| mint, again | **103,369** | 109,709 | 111,254 |
| burn, a part | **64,791** | 66,604 | 67,233 |
| collect | **45,348** | 47,427 | 48,106 |
| initialize | 53,108 | 52,095 | **51,968** |
| observe, five times | 76,357 | 75,122 | **68,260** |
| liquidity | **5,351** | 5,439 | 5,507 |
| Runtime bytes, all contracts | 45,813 | **21,097** | 22,142 |

Tarn used less gas on 37 of 50 calls than solc 0.8.34 at 200 runs, including
all 11 successful swaps. The other 13 calls ran through a facet.

[Solady](solady/README.md), under MIT, is seven of its stateless libraries as
contracts, 77 methods: 10 of `FixedPointMathLib`, 11 of `LibBit`, 2 of
`MerkleProofLib`, 8 of `DateTimeLib`, 14 of `ECDSA`, 23 of `EfficientHashLib` and
9 of `LibSort`. It is proved that the bytecode computes each Main.lean, and of 67
methods what the bytes return, such as that `sqrt` and `fullMulDiv` are exact,
that a date survives the way to its timestamp and back and that `union` of two
ascending arrays is the ascending array of what is in either.
solc is the lowest of four builds of the original, with Solady's own settings and
via IR, all with 1,000 runs:

| Osaka | Tarn | solc | Tarn, method alone | solc, method alone |
| --- | ---: | ---: | ---: | ---: |
| mulWad | **133** | 438 | **100** | 167 |
| fullMulDiv, of 512 bits | **602** | 759 | **437** | 551 |
| sqrt | 445 | **363** | **217** | 243 |
| lnWad | **531** | 533 | **388** | 435 |
| rpow, exponent 512 | 1,909 | **1,670** | 1,700 | **1,528** |
| popCount | 255 | **252** | **142** | 170 |
| verify, 10 levels | **1,822** | 2,473 | **1,789** | 2,391 |
| verifyCalldata, 1 level | **463** | 508 | 411 | **405** |
| verifyCalldata, 32 levels | 5,178 | **4,352** | 5,126 | **4,249** |
| timestampToDate | **412** | 606 | **307** | 412 |
| recover, 65 bytes | **3,602** | 3,830 | **3,511** | 3,732 |
| canonicalHash of v, r and s | **319** | 392 | **172** | 228 |
| hash, 4 words | **258** | 460 | **155** | 208 |
| union, 32 elements and as many | **16,191** | 17,446 | **16,071** | 17,326 |
| Runtime bytes, FixedPointMathLib | 2,069 | **1,847** | | |
| Runtime bytes, LibBit, MerkleProofLib and DateTimeLib together | **2,073** | 2,619 | | |
| Runtime bytes, ECDSA | 3,078 | **2,383** | | |
| Runtime bytes, EfficientHashLib | **2,422** | 2,594 | | |
| Runtime bytes, LibSort with all 13 methods | 4,282 | **2,749** | | |

Of the 77 methods it is lower in every row of 71 as called and of 75 with the
method alone, which is 149 and 152 of 162 rows. Four of those rows have the same
gas as another, since the call takes the same path. `rpow` with a long exponent
and `verifyCalldata` lose by themselves, the second from 3 levels on as called
too, and `sqrt`, `popCount`, `lnWad` of 0 and an `expWad` that overflows by the
entry alone. Most of what `verify` and the methods of LibSort gain is that the
original copies its array from calldata to memory and Tarn does not:
`verifyCalldata` is the row without that copy.

Four more methods of LibSort and those of Base64 are on that page and not in these
counts. Tarn takes more gas for `sort` and `insertionSort` of longer arrays that are
not in order, and for `hasDuplicate` and Base64 of all but the shortest inputs.

An eighth, `sha2` of `EfficientHashLib`, costs 3 to 126 gas more in each of its seven
rows than the original that reads the calldata.

Six more are [contracts with storage](solady/STATEFUL.md): `Ownable`,
`OwnableRoles`, `ERC20` with EIP-2612, `WETH`, `ERC721` and `ERC4626`. Tarn is lower in
131 of 144 rows as called and in 139 of 143 with the method alone. The code of the first
four is 9 to 23% smaller than the smallest build of the original, that of `ERC721` 63%
larger and that of `ERC4626` 131% larger. The 13 rows that lose as called do so by
5 to 98 gas, the most of them `totalAssets` of the vault.
Proved are, among others, that nobody but the owner can give a role or the
ownership away, that after any call of ERC20 the supply is still the sum of the
balances, that WETH holds the ether for its whole supply through any
reentrancy, that nobody takes a token of ERC721 or a share of the vault without leave,
and that the vault rounds in its own favour in all four ways in and out.

## How to read the results

Each project uses its own call format and meter. The optimizer can use the
measured inputs to select a layout. Compilation proofs establish runtime
agreement with Lean source. Gas, deployment and protocol correctness
require separate evidence.

- **Broadcaster** checks a supplied block hash. The 45 vectors ran on Lean,
  Anvil and revm. Five expected differences from Solidity cover one inline
  proof and four malformed encodings.
- **Falcon-512** uses a prepared key and ETHFALCON’s Keccak-CTR variant.
  Coverage includes 5,000 differential cases. All 512 noncanonical keys reverted.
- **leanSPHINCS-144** uses the Lean source as written. The ZeroDev
  comparison applies to the valid `key0_0` call. Malformed inputs can
  change the ranking.
- **leanSPHINCS-160** covers 37 vectors and 552,000 single-bit mutations.
  SHA-256 digests of the Correctness and Security files match upstream
  `ethereum/lean-sphincs/formal`. The [functional bridge](lean-sphincs-160/bridge/Functional.lean)
  proves that for every call with matching oracles, returning one
  implies valid ABI input and upstream acceptance (and [Composition.lean](lean-sphincs-160/bridge/Composition.lean)
  composes it end-to-end with EthLib and the shared `SolidityABI` codec). Exact boolean equivalence
  requires canonical calls.
- **leanXMSS-160** uses the same three dynamic ABI arguments as upstream
  Geas. Inlining 80 chains saves execution gas on every valid fixture.
  CREATE costs 1,764,927 gas for Tarn and 188,217 for Geas.
  Its [bridge](lean-xmss-160/bridge/Bridge.lean) proves exact results
  on canonical calls and recovers the ABI and upstream acceptance from any
  return of one, assuming matching Keccak. Signers must track leaf use.
- **ML-DSA-44** includes a separate 483 B Solidity adapter in the adapted
  seed and KAT comparisons. The adapter lies outside the theorem. With it,
  Tarn saved 95,410 gas on the seed call against Fireblocks (1,217,945 gas)
  and 12,873,827 gas across the 100 KATs. Both implementations use prepared
  keys. Measurements exclude registration, key preparation and deployment.
- **Lighter** spends 95.2% of execution gas on precompiles for batch 293213.
  Both proofs pass with the Ethereum mainnet key and fail with the GitHub
  key, matching the corresponding Solidity builds.
- **Ziren** compiles directly from the checked-in Lean source.
  Both encodings use the same 206 KB proof. Tarn saved 1,097,202 gas raw
  and 1,004,626 gas in Mode 3 against OPSuccinct. Mode 3 includes the 985 B
  ZeroRuns Solidity wrapper, bringing the total to 49,675 B. The wrapper
  lies outside the raw theorem. Including base and calldata charges, Anvil
  receipts show 12,678,077 gas raw and 12,642,204 in Mode 3. Raw deployment
  costs 10,633,690 gas for Tarn vs 144,547,894 for OPSuccinct, which
  uses 48 satellites (658,679 B including the main contract).
- **Airbender** has a [component bridge](airbender/bridge/README.md) for
  WHIR folding, claim batching and a weighted sumcheck round. The raw
  bytecode theorem retains the satellite pin. The benchmark uses one
  109,268 B registry proof. The wrapped call includes
  the 590 B `IVerificationRegistry` adapter (44,033 B total runtime) and
  the first registry mark. Both sit outside the raw theorem.
- **Curve StableSwap-NG Math** uses 40.1–55.7% less gas in Tarn than in
  Solidity across the nine pool calls (33,990 vs 71,782 gas). The four `exp`
  calls cost 1,636 gas in Tarn vs 2,368 in Solidity. Tarn’s runtime is
  553 B smaller (2,272 B vs 2,825 B).

## Reproduction

Install Rust, [elan](https://github.com/leanprover/elan) and
[Foundry](https://getfoundry.sh/). From the repository root, build the
pinned Lean 4.36.0 library and the release tools.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
(cd formal && lake build)
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
```

Each tracked manifest describes one application. To load its fixtures
and check its Lean entry without generating bytecode, use `tarn check`.
Large entries can take several minutes to elaborate.

```sh
make -C benchmarks/lean-xmss-160 fetch
(cd benchmarks/lean-xmss-160 && tarn check)
git ls-files 'benchmarks/*/Tarn.toml' | while read -r manifest; do
  (cd "$(dirname "$manifest")" && tarn check) || exit 1
done
```

For one project, follow its linked README for any reference contracts,
compiler versions and setup. For example, to measure the Falcon workload
after the common setup, run

```sh
cd benchmarks/falcon512
tarn build -j 2 --opt-jobs 2
tarn test --profile
forge test -vv --gas-report
```

Each `[[profile]]` points to a complete binary call via `calldata_file`.
`tarn build` uses these inputs for profile-guided layout selection and
`tarn test --profile` measures the selected runtime. Foundry runs the functional
and mutation tests in `test/`. Compare runtime hashes before using the
recorded figures for a new build. The compiler and profiling inputs can
both change the selected layout.

For scalar and packed arithmetic in isolation, see the
[SWAR examples](../examples/swar/README.md).

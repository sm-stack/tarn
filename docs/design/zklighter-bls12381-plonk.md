# Lighter BLS12-381 PLONK on Adder

The [benchmark](../../benchmarks/zklighter/) ports the gnark v0.16.5
`Verify(bytes,uint256[]) returns (bool)` entry point, selector `0x7e4f7a8a`.
The verifier's two empty proxy management hooks are outside this benchmark.

## Two keys and two real proofs

The [pinned GitHub source](https://github.com/elliottech/lighter-contracts/blob/83e1fb3bc9eb457cf34e13fd4a4010f04d2ae6a8/contracts/ZkLighterVerifier.sol)
and [Ethereum verifier](https://eth.blockscout.com/address/0xc3c3fcb808df22f817261d1f1e60250e0bf79b6c?tab=contract)
have different **QL and QK** commitments. The checked-in Lean project uses
the GitHub key. `mainnet.mjs` pins both Solidity source hashes, checks the
eight changed limbs account for the code difference after removing line
comments and normalizing whitespace, and creates a separate project in
`.adder/mainnet`. Only these constants and the project path and expected
results change. Each runtime has a fixed key.

The two vectors in `Adder.toml` reproduce the 1,348-byte verifier call
inputs from Ethereum `verifyBatch` transactions to
`0x3B4D794a66304F130a4Db8F2551B0070dfCf5ca7`. Each contains the
1,184-byte proof and one commitment reduced modulo the scalar field.
Compare the selector followed by the concatenated argument words with
the verifier's `action.input` in the Blockscout raw traces.

| Batch | Block | GitHub Solidity and Adder | Mainnet Solidity and Adder |
|---|---:|---|---|
| [293213](https://eth.blockscout.com/api/v2/transactions/0x35d09e1b30db7be11aa2fbfc058951ad2c1a1cc428beadee6e7faa83a8d2b4e3/raw-trace) | 26,633,135 | false | true |
| [293211](https://eth.blockscout.com/api/v2/transactions/0x5c9ffd0974fc814d9a96c06361ff60e6d31716c993ab8512d6edf63db07497c2/raw-trace) | 26,633,088 | false | true |

**No accepting fixture was found for the GitHub key.** The upstream
tests use a mock. Acceptance coverage comes from the deployed key.
For both keys and both batches, `traces.mjs` checks byte equality of all
nine SHA-256 inputs, all four G1 MSM inputs and the final pairing input
against the corresponding Solidity execution. This checks the intermediate
computation even when the final answer is false.

## Implementation

* `Main.lean` uses Surface `View` and `WordOps`. The raw entry checks value,
  selector, both dynamic tails, input count and range, proof size and seven
  reduced openings in Solidity order. Manual decoding preserves solc's
  acceptance of unaligned or overlapping tails. The generated ABI JSON
  is empty, so callers should encode the signature above.
* `Constants.lean` holds the VK, SRS, field and transcript constants.
  G1 points use 96 bytes on the wire and four padded words in EIP-2537.
  The precompiles check point coordinates and subgroup membership.
* SHA-256 at `0x02` consumes the tagged transcripts and the three
  BSB22-Plonk XMD messages. Gamma, beta and alpha feed the next hash
  before reduction. The final 448-byte batching hash includes the first
  three **padded** words of the folded point because upstream overwrites
  the fourth at offset `0x60`.
* Four Modexp calls at `0x05` suffice by reusing the vanishing evaluation
  and the first Lagrange coefficient. G1 MSM at `0x0c` linearizes the
  constraints, folds seven claims and batches two openings. Pairing at
  `0x0f` checks the digest and negated quotient against the two G2 SRS
  points. An unsuccessful equation returns false. Failed point operations
  revert with gnark's error bytes.

## Osaka comparison

| Both batches, either key | Runtime bytes | Execution gas |
|---|---:|---:|
| Lighter Solidity | 8,073 | 357,074 |
| Adder before c-12c | 10,676 | 355,865 |
| **Adder after c-12c** | **10,604** | **355,673** |

Adder saves 1,401 gas (0.39%) and adds 2,531 bytes. The runtime has
13,972 bytes of EIP-170 headroom. Switching from the earlier software
SHA-256 build (1,895,344 gas) saved 1,539,671 gas.
On batch 293213 Adder spends 337,604 inside precompiles and 18,069 on EVM
logic, versus 342,168 and 14,906 for Solidity. Shorter return sequences
and earlier POPs removed 192 EVM gas. See the [measured breakdown](evmopt-xray-mldsa-zklighter.md#stage-c-12c-results).

Foundry runs the four CREATE deployments on Osaka. The meter reads
`vm.lastCallGas().gasTotalUsed` immediately after each static call,
excluding the caller and transaction intrinsic costs. The harness uses
solc 0.8.34. Both references use 0.8.25 via IR with 1,000 optimizer runs
and Cancun code generation, the latest target supported by that compiler.
The benchmark uses the optimized Adder runtime. `adder test` separately
executes a fast build.

All 12 Forge tests passed, comparing status and exact return or revert
bytes. They cover both batches, altered evaluations, a substituted valid
G1 point, invalid points, infinity, wrong input/count/length, each scalar
bound, malformed ABI, aliased and unaligned tails, and nonzero call value.

## Compiler changes

A live word array previously supported only whole-word precompile input.
`Precompiles.arrayBytes` and `limbBytes` take a byte prefix of big-endian
words for any fixed precompile. The length may be dynamic. Requests past
capacity stop at the buffer end, matching `List.take`. The wide-call proof
checks the clamp, live memory and output projections. The compiler uses
the existing heap cursor when a later allocation must wait for scratch.
Surface and View expose SHA-256, RIPEMD-160, Blake2F, Modexp, BLS pairing
and KZG evaluation. Blake2F sends exactly 213 bytes. Modexp exposes the
first two result words, with individual lanes available through `limbBytes`.

The reader now normalizes precompile matches when linking closed frames.
Result lanes share one scratch address even if a guard intervenes.
The stack optimizer preserves the three leading swaps of
`PureCall.clampBytes` so the proof generator can
recognize the complete instruction block.

The verifier inlines the MSM calls. Sharing an MSM frame with repeated
status guards still hit a proof generation error. The inlined version
fits in a single contract.

The nine temporary revm vectors for the six helpers passed in separate
projects, including SHA lengths 0, 3, 32 and 33 on a single word. All six
View helpers also passed a combined single-entry revm test and
`adder verify`. Exposing all six as separate ABI methods in one
experimental contract ran out of gas on seven vectors. Its plan executed
precompiles before selecting their results, so unrelated calldata could
reach expensive calls. The [pre-Wave-5b fix](evmopt-xray-mldsa-zklighter.md#selector-local-precompiles)
subsequently verified this dispatcher. The benchmark has one entry. The 19 existing p2 projects passed
`adder test` and optimized builds, and p2 Forge passed 22/22.

## What the proof covers

Both projects proved `Verified.bytecode` with the statement

```lean
∀ cd, Adder.Runs cd Verified.code (Adder.Outcome.of (Verify.asWords cd))
```

The proof connects the Lean entry to the exact runtime, including
reverts. The model takes precompile behavior from `cd.chain` and omits
gas and physical resource limits. Solidity parity is differential test
evidence. PLONK soundness, the correctness of the chain's cryptography
and equivalence to Solidity for arbitrary calldata remain outside this
theorem.

Both audits checked the compiled theorem, replayed all 17 proof modules
with `lake env leanchecker --fresh AuditReplay`, and passed both tamper
checks. Both reported only `[propext, Quot.sound]`. Each project passed
all four `adder test` cases.

| Key and compiler | Optimized build | Verify | Fresh audit |
|---|---:|---:|---:|
| GitHub before c-12c | 20.483 s | 83.84 s (warm) | 209.59 s |
| Ethereum before c-12c | 20.842 s | 238.81 s | 203.28 s |
| GitHub c-12c | 13.445 s | 257.39 s | 201.01 s |
| Ethereum c-12c | 20.237 s | 250.56 s | 287.54 s |

These are wall times with two Lean threads and one checker job per run.
The c-12c jobs overlapped other benchmark work. The earlier warm GitHub
run reused compiled proof modules after cleanup of unused frame wrappers.
Its initial verification took 238.39 s.

The audits matched the SHA-256 of the supplied runtime bytes to the
proved code for each key. After the final stack optimizer change,
independent release builds reproduced both creation and runtime bytecode
byte for byte.

| Key and compiler | Runtime SHA-256 |
|---|---|
| GitHub before c-12c | `20068902f8dfb1a146f2c00e59464bba2bf518060404bb91011f31b9c19cbc4d` |
| Ethereum before c-12c | `5160501dbc1195954428fc61da717242b58f51e33972da88f6a4cbff82317700` |
| GitHub c-12c | `e4232729cb9bcbc9af1cb778eafe6da61e24f9903d14ae18f936c68a37437fe4` |
| Ethereum c-12c | `e6483fd64ca34e22fae4f58c4a728a4342001cd34c30d3f5e3817b876bce9de8` |

## Reproduction

From the repository root, with Lean 4.33, Node, Foundry (tested with
1.7.1) and solc 0.8.25 installed, run

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
cargo build --release
cargo test --lib arrays::tests -- --test-threads=2
cargo test --lib codegen::structured::tests -- --test-threads=2
(cd formal && lake build +Adder.PrecompileTest +Adder.ReadTest)
make -C benchmarks/zklighter check
git diff --exit-code 55f6ba9 -- formal/Adder/{Lang,Plain,Evm}.lean
git diff --exit-code df6ec75 -- formal/Adder/Check.lean build.rs
```

Override `SOLC` with the absolute path to 0.8.25 if it is outside macOS
SVM. The first run downloads the pinned GitHub and Blockscout sources.
`make check` runs both sets of Adder vectors, optimized builds, Osaka
Forge with gas reporting, the trace comparison, verification and full
audits. Both protected-file diffs were empty.

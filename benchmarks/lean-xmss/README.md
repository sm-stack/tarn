# Benchmark 10 · leanXMSS

[Lean verifier](src/Main.lean) · [Differential tests](test/LeanXmss.t.sol) · [Build settings](Adder.toml.in) · [EIP-8483](https://eips.ethereum.org/EIPS/eip-8483)

Adder verifies the leanVM known-answer vector in **13,137 gas** on Osaka.
That saves 223,496 gas (94.45%) over the Solidity loops, 1,426 (9.79%)
over generated Yul and 4,783 (26.69%) over sys-asm. The hand-written
geas implementation has the smallest runtime at 702 bytes.

## Osaka measurements

All four runtimes receive identical, selectorless calldata. Execution gas
comes from Forge's `lastCallGas().gasTotalUsed` inside the callee, excluding
transaction, calldata and caller costs. The three columns use upstream's
`verify_valid` (index `0xa5c37e19`), `leaf_00000000` and `leaf_ffffffff`.
Adder priced these three inputs equally during optimization.

| Runtime | leanVM | Leaf 0 | Last leaf | Bytes | CREATE gas |
| --- | ---: | ---: | ---: | ---: | ---: |
| Adder | 13,137 | 13,189 | 13,092 | 7,940 | 1,622,129 |
| LeanXmssReference.sol (loops) | 236,633 | 236,616 | 236,648 | 2,724 | 577,518 |
| LeanXmss.sol (generated Yul) | 14,563 | 14,414 | 14,708 | 10,536 | 2,142,068 |
| sys-asm (geas) | 17,920 | 17,940 | 17,915 | 702 | 172,594 |

Total execution gas across the 762 supplied inputs excludes the separate
registration checks. Rejection costs depend on where verification stops.

| Runtime | 234 accepted | 528 rejected |
| --- | ---: | ---: |
| Adder | 3,076,885 | 4,433,142 |
| LeanXmssReference.sol | 55,371,259 | 124,945,883 |
| LeanXmss.sol | 3,404,274 | 4,976,909 |
| sys-asm | 4,198,188 | 6,017,883 |

The test deploys all four with the same 10-byte init program and checks each
code hash. CREATE includes the base cost, initcode metering, copying, memory
expansion and code deposit. The meter subtracts 15 gas for the surrounding
instructions and checks the result against the Osaka cost formula. The
Solidity builds use solc 0.8.38, 1,000,000 optimizer runs and no CBOR metadata.
Both compilation and execution target Osaka. Upstream runs its own tests on
Amsterdam.

The first passing Adder build used **17,519 gas**, **23,493 bytes** and
**4,737,551 CREATE gas**. It branched on the digit directly, packed a full
eight-byte chain address and climbed two 16-level paths. Switching on the
remaining step count, isolating the position byte and folding all 32 levels
together brought the fast build to 13,406 gas and 7,951 bytes. Inlining the
path saved another 266 gas. The Core port saved 3 more gas on leanVM
for a total reduction of **4,382 gas (25.01%)**.

## Wire format and coverage

Pinned [ethereum/leanxmss-evm-verifier](https://github.com/ethereum/leanxmss-evm-verifier/tree/b3aedfbdd0dce6d40bcbd21a1e9099ae4c3c941f)
at `b3aedfbdd0dce6d40bcbd21a1e9099ae4c3c941f` ([MIT notice](LICENSE-UPSTREAM)).
It follows leanVM `bindings-v0.23.0-beta.3` and includes the
[sys-asm](https://github.com/ethereum/sys-asm/tree/05c1c31bc179e5a3ce42b95cb5cd75745129d3a2)
`leanxmss_test/main.hex` runtime at `05c1c31bc179e5a3ce42b95cb5cd75745129d3a2`.

Both Solidity libraries expose an internal `verify(bytes,bytes,bytes)`
over calldata that returns a boolean. Their upstream external harnesses
add a selector and dynamic ABI encoding. Here two matching fallbacks slice
the raw sys-asm input and map false to an empty revert. All four return
the 32-byte word 1 on success and revert without data on rejection.
Tests send zero value and require gas left after each call.

| Byte offset | Length | Field |
| ---: | ---: | --- |
| 0 | 36 | Public key, root (18) then P (18) |
| 36 | 36 | Message |
| 72 | 4 | Little-endian leaf index |
| 76 | 18 | Randomizer |
| 94 | 1,296 | 72 chain values |
| 1,390 | 576 | 32 sibling nodes |

The signature occupies the last 1,894 of exactly 1,966 bytes. The packed
format can only check total length. All 20 upstream wrong-length cases
change that total. WOTS+C reads 72 big-endian two-bit digits from an
18-byte truncated Keccak-256 digest. Their required sum of 147 leaves
`72 × 3 − 147 = 69` steps. A valid proof uses 103 hashes including the
message digest, one leaf and 32 parents in a single tree.

Adder passed all 762 inputs across 12 leanVM cases, 721 additional cases and 29
proofs of possession (PoPs). The first 733 have 210 accepts. Of the 29
PoPs, 24 verify over the supplied message. Forge also recomputes each
registration message from the domain, chain ID 31337, BLS key and XMSS
key, then checks the separate `registers` expectation. Only four pass.
Both Forge tests passed. All four runtimes matched the expected outcomes
on all 791 calls each, including the 29 recomputed messages. This tests
signature verification, excluding registration state and transaction handling.

## Proof scope

Adder verified **62 proof modules** and passed two tamper checks. The
audit replayed every module in a fresh kernel and confirmed that all
7,940 runtime bytes matched `Verified.code`. The theorem
`∀ cd, Adder.Runs cd Verified.code (Adder.Outcome.of (verify.asWords cd))`
establishes agreement between the bytecode and the elaborated Lean entry.
The only axioms are `[propext, Quot.sound]`. Agreement with the upstream
scheme is tested differentially. There is no formal equivalence proof
against leanVM or the Solidity code.

Decoded runtime SHA-256
`3e5d7a936b816d66e56567bc9073493533ca38a32d7643178aff8363b221e430`.

## Frontend notes

- `Proof.parse` uses `packedLayout!` with `exact` and `le32` (ByteSwap).
  The Core-only `View (List Nat)` entry preserves byte offset zero.
  `@[external]` would add a selector.
- Pure chain and parent helpers use `[ChainCtx]` with `digest Adder.oracleCall`.
  The View scope gives Nat word semantics for packed hashing, the parallel
  digit sum and fixed-width offsets. The indices are bounded by the layout
  and constant iteration ranges. Each digit-sum byte is at most 12 and
  the total fits in one byte.
- The packed hash reader rejects a 72-element array at its 64-word cap.
  Two 36-element `mapRange` arrays feed one hash. Fully expanding the
  original chain folds also exceeded the stack layout search. Separate
  `leaf` and `climb` frames with `adder.closedFrames` and four explicit
  step counts let the compiler share hash tails. It selected 16-byte
  strides for 70 of 72 switches. The final two shifts are below four bits.

## Reproduce

Use the release build of Adder and its Lean library from this checkout,
Git, tar, Ruby with JSON and YAML, and Foundry (tested with Forge 1.7.1).
From this directory run the following commands.

```sh
make fetch
make fast   # optional development pass
ADDER_STRICT_TRIALS=1 make gate
```

`make fetch` extracts pinned inputs and baselines into ignored `.upstream/`.
[fixtures.rb](fixtures.rb) checks the case list against the YAML files
and generates the ignored `Adder.toml`, per-case inputs and Forge stream.
The [Makefile](Makefile) sets all four concurrency limits to two.
`make gate` runs `adder test`, `adder build -j 2 --opt-jobs 2`,
`adder inspect`, `adder verify -j 2`, `adder audit -j 2` and
`forge test -vv` in order. Use the named gas logs, since Forge test totals
include the harness.

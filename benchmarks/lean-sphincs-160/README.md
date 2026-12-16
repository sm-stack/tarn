# leanSPHINCS-160 on Osaka

This single Adder contract implements the verifier from
[ethereum/lean-sphincs at 27c690a](https://github.com/ethereum/lean-sphincs/tree/27c690a43fef4df2077002ab50bbbd0fd5c79f49).
It uses 20-byte nodes, 17 FORS trees of height 10, WOTS+C with 40 base-16 digits
summing to 375, and hypertree heights 5, 5 and 20 from the bottom up.

The entry is `verify(bytes32,bytes32,bytes32,bytes32,bytes)`, selector
`0xf2fd7e98`. Left-align the 20-byte seed and root in the first two words.
Put the first 32 message bytes in the third word and the last eight in the
high bytes of the fourth. Zero-fill the unused bytes. The last argument is a
6,772-byte signature. The result is a single ABI boolean.

| Signature offset | Bytes | Field |
| ---: | ---: | --- |
| 0 | 20 | Randomizer |
| 20 | 3,740 | 17 openings, each a secret and ten siblings |
| 3,760 | 904 | Bottom WOTS+C and five siblings |
| 4,664 | 904 | Middle WOTS+C and five siblings |
| 5,568 | 1,204 | Top WOTS+C and twenty siblings |

Each WOTS+C signature starts with a four-byte counter followed by 40 nodes.
The checksum adds nibbles in parallel, first within bytes and then in
16-bit lanes. A valid layer advances its chains exactly 225 times.

## Osaka measurements

The single contract uses **87,422 gas on `key0_0`**. That saves 592 gas over
the unchanged source on `196119a`, 2,234 over the pre-c-14 build and 2,536
over Solidity. The result remains 2,422 gas above the 85,000 target.

| Build | Runtime bytes | EIP-170 headroom | `key0_0` gas |
| --- | ---: | ---: | ---: |
| Adder before c-14 | 5,406 | 19,170 | 89,656 |
| Adder c-14a + c-14b (`196119a`), unchanged source | 14,716 | 9,860 | 88,014 |
| Adder c-14c, same compiler | 14,916 | 9,660 | 87,422 |
| Upstream Solidity | 11,918 | 12,658 | 89,958 |

Adder runtime SHA-256 is
`5f783b62e989854ce615fdd490ac7dbd0e21a557f1aad01420b5dc03f1e9d60f`.

| Execution gas | Adder | Solidity |
| --- | ---: | ---: |
| Valid `key0_0` | 87,422 | 89,958 |
| Valid range (10) | 87,381–87,566 | 89,954–90,091 |
| Valid mean | 87,470.5 | 90,019.8 |
| Wrong sum range (6) | 87,310–87,587 | 25,049–67,257 |
| Wrong root range (21) | 87,314–87,601 | 89,787–90,223 |

These are callee execution costs from Foundry's `lastCallGas` for identical
calls. They exclude transaction and calldata charges. Adder spends less on
all ten valid signatures, saving 2,392–2,710 gas per call.
Solidity exits early when a checksum fails. Adder
computes all three layers before testing their sums, so it spends more
on those rejections. Solidity uses 0.8.39 via IR with 1,000,000 optimizer
runs. Adder uses 10,000 runs.

### Where the gas went

The winning layout inlines all 17 FORS calls and uses 170 `PrefixMul`
fusions. The source defines seven frames and inlines `wots` into each layer.
Computing the WOTS+C public-key header before the chain pairs keeps it available for
the final hash. Each pair gets a cursor that already includes the four-byte
counter. This saves one addition per pair, 60 per signature.

Digit 15 returns the input unchanged. The other cases share the seed and
address stores and jump through a byte table into the hash chain. The
16-byte stride optimization needs an ordered switch covering every digit.
The zero-step case has no hash, so including it prevents the compiler from
sharing the prefix across all arms. The wider groups tested also cost more.
The selected runtime uses two table dispatches in `chainPair`.

`evmrun prof` on the first official vector gives the following breakdown.
Both builds use `196119a`. Original refers to the unchanged benchmark.

| Category | Original ops | Original gas | Final ops | Final gas | Gas saved |
| --- | ---: | ---: | ---: | ---: | ---: |
| Push | 7,081 | 20,209 | 7,021 | 20,032 | 177 |
| Stack shuffling | 2,537 | 7,511 | 2,506 | 7,418 | 93 |
| Control | 1,838 | 6,624 | 1,738 | 6,482 | 142 |
| Memory | 1,696 | 5,258 | 1,696 | 5,258 | 0 |
| Arithmetic | 864 | 2,938 | 804 | 2,758 | 180 |
| Other | 2,880 | 45,474 | 2,880 | 45,474 | 0 |
| **Total** | **16,896** | **88,014** | **16,645** | **87,422** | **592** |

Both traces contain 900 `KECCAK256` (39,540 gas), 1,696 `MSTORE` (5,258),
675 `MSTORE8` (2,025) and 348 `CALLDATALOAD` (1,044). These opcode costs
are included in the totals. `ADD` falls from 575 to 515, `JUMP` from 262 to
256 and `JUMPDEST` from 1,248 to 1,154.

### Check timings

Wall times from one run on a shared machine with two Lean threads and
two check jobs. The verification, bridge and test runs partly overlapped.

| Command | Seconds | Result |
| --- | ---: | --- |
| `adder build -j 2` on unchanged source | 75.97 | 19 passing candidates |
| `adder build -j 2` on c-14c | 117.59 | 22 passing candidates, 175,009 gas for both revm cases |
| `adder test` | 0.35 | Both revm cases passed on the separate fast layout |
| `adder verify -j 2` | 138.00 | 80 proof modules, two tamper checks passed |
| `adder audit -j 2` | 216.63 | Source scan, compiled type, tamper checks and `leanchecker --fresh AuditReplay` passed |
| `RAYON_NUM_THREADS=1 forge test -vv --gas-report` | 223.58 | 12 passed, 0 failed, 0 skipped |
| `lake build` in `bridge` | 194.01 | 8,944 jobs, all three proof dependency lists checked |

The audit reused proof generation and replayed all modules in a fresh kernel.
All 14,916 runtime bytes match `Verified.code`. The bridge used a warm upstream
cache. Separate preparatory builds of `+Statements.Correctness` (27.30 s) and
`+Entry` (79.85 s) preceded the timed `lake build`. The bridge and contract
produced identical `Export.graph` and `Export.frames` files.

## Reproduce

From this directory, use Lean 4.36.0 and Foundry with the repository's
`adder` and `evmrun` on PATH.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
adder test
adder build -j 2
adder verify -j 2
adder audit -j 2
RAYON_NUM_THREADS=1 forge test -vv --gas-report
evmrun prof .adder/out/sphincs160.hex "cd:$(head -c 6980 test/vectors.bin | xxd -p | tr -d '\n')"
```

The fast test layout and the optimized deployment are separate builds.
Foundry deploys the generated `.adder/out/Sphincs160Deploy.sol` and the
unmodified upstream Solidity source side by side. Adder's audit checks the
compiled statement, two negative proof tests and a fresh kernel replay.
The contract package has no dependency on the optional bridge.

## Differential tests

`test/vectors.bin` contains the 37 ABI calls from upstream's
`evm/test/LeanSphincs.t.sol` in source order. Ten accept, six have invalid
digit sums, and 21 have modified roots. To regenerate the file from the
pinned checkout, run `python3 test/fixtures.py /path/to/lean-sphincs`.
The script also compares the Solidity source byte for byte.

For each valid vector, the suite flips each bit of the four fixed words and
the complete signature, including the three counters. That makes 55,200
single-bit mutations per vector. It also checks combinations
of nonzero padding, adjacent signature lengths, relocated signatures,
trailing bytes and truncated calls. One test moves the signature to offset
161, omits the final padding, then flips the first signature bit.
The suite distinguishes a returned false from an empty revert. For a quick
comparison run
`forge test -vv --match-test 'testVectors|testEncodings'`.

## Optional Lean bridge

Run these commands after `adder verify` with the same environment as above.
The first build compiles upstream's correctness and security certificates.
On a cold checkout, first run `lake exe cache get` inside `bridge`.

```sh
cd bridge
lake build
```

The Lake package imports Adder from `../../../formal` and the pinned upstream
`formal` package. Its checked-in manifest pins the transitive dependencies.
[The contract wrapper](bridge/contract/lakefile.toml) reads the generated
`Export`, `Artifact` and `Statements` sources directly from `../.adder`
relative to the bridge directory. It lists exact module names so Lake leaves
`Statements.Correctness` and `Statements.Security` to upstream. If regenerating
a different runtime changes the proof part count, match the wrapper's
`ArtifactPart` entries to the list in `.adder/lakefile.toml` before rebuilding.

### What the bridge proves

[Bridge.lean](bridge/Bridge.lean) connects the generated `Verified.bytecode`
to upstream's executable verifier. In Adder's EVM semantics, every successful
return of one implies both the ABI checks and acceptance by upstream.

```lean
theorem bytecode_returns_one_implies_spec_true (cd : Call) (oracle : Matches cd)
    (ok : Runs cd Verified.code (Outcome.of (.ok [1]))) :
    ValidABI cd ∧ run concrete (Spec.verify (publicKey cd) (payload cd) (signature cd)) = true
```

* `Matches cd` requires `cd.chain.hash bs = Spec.toNat (hash (bs.map Nat.toUInt8))`
  for every byte list. `run concrete` answers forward queries with
  `Keccak.keccakF1600`. Verification uses only these queries.
* `ValidABI cd` is a conclusion for arbitrary calldata. It establishes zero
  EVM call value, the selector, at least 164 bytes, an offset below 2⁶⁴,
  an in-bounds length word at offset + 4, exactly 6,772 signature bytes
  starting at offset + 36, and zero padding in the seed, root and final
  message word. Size and value are the EVM's 256-bit observations.
  The decoder allows relocated or unaligned signatures, ignores bytes after
  the signature and requires no final padding on the dynamic byte array.
* `entry_equiv_upstream` and `bytecode_equiv_upstream` also establish the exact
  boolean result for `Canonical cd` under `Matches cd`. Canonical calls have
  zero value, size 6,980, offset 160, the expected selector, length and
  fixed-word padding. Their signature starts at byte 196.

The supporting proofs in namespace `Bridge` connect the following steps.

| Result | Role |
| --- | --- |
| `chunks_ok`, `concrete_forward`, `run_verify` | Apply upstream's `Spec.toChunks_flatten` and evaluate the oracle program on byte slices. |
| `cascade_eq`, `end_eq`, `wots_leaf`, `checksum_eq`, `wots_eq` | Recover the 40 endpoints from paired reads and prove the packed digit sum. |
| `opening_eq`, `forest_eq`, `layer_eq`, `accepts_eq`, `accepts_equiv_upstream` | Relate the FORS openings and three layers at the decoded position to `Spec.verify`. |
| `decode`, `accepted_root`, `decode_success` | Evaluate canonical calls and reverse a successful entry result. The comparison with the truncated root forces its low 96 bits to zero. |
| `standard_verifier`, `standard_correctness` | Identify the verifier in `Spec.scheme .standard` and specialize upstream's `correctness .standard`. |

<details>
<summary>All 109 theorem declarations in the bridge sources</summary>

| Module | Theorems in namespace `Bridge` |
| --- | --- |
| [Address](bridge/Address.lean) | `join`, `header_word`, `header_eq`, `zero_suffix`, `fors_suffix`, `chain_header`, `chain_suffix`, `tree_suffix` |
| [Bridge](bridge/Bridge.lean) | `chunks_ok`, `standard_verifier`, `standard_correctness`, `accepts_equiv_upstream`, `entry_equiv_upstream`, `bytecode_equiv_upstream`, `bytecode_returns_one_implies_spec_true` |
| [Concrete](bridge/Concrete.lean) | `concrete_forward` |
| [Encoding](bridge/Encoding.lean) | `snoc`, `bound`, `be_succ`, `roundtrip`, `be_length`, `number_be`, `number_append`, `number_take`, `number_drop`, `be_inj` |
| [Entry](bridge/Entry.lean) | `accepts_eq`, `decode`, `accepted_root`, `revert_view` (private), `pass` (private), `decode_success` |
| [LayerEvm](bridge/LayerEvm.lean) | `layer_eq`, `frame_eq`, `bits_tree`, `bits_leaf`, `root_eq` |
| [Layout](bridge/Layout.lean) | `slice_length`, `slice_add`, `take_slice`, `drop_slice`, `flatten_slices`, `chunks_slice`, `zip_indices`, `zip_maps`, `get_digit`, `digest_indices`, `fors_bits` |
| [Oracle](bridge/Oracle.lean) | `run_pure`, `run_bind`, `run_map`, `run_mapM`, `run_fold`, `absorb`, `run_hash`, `hash_length` |
| [Packing](bridge/Packing.lean) | `word_be`, `data_slice`, `read_word`, `read_high`, `input_pair`, `input_high`, `input_node`, `input_nat`, `input_map`, `hash_input`, `hash_node`, `fold_eq`, `high_len`, `high_number`, `mask`, `nibble` |
| [Paths](bridge/Paths.lean) | `opAdd`, `opMul`, `opSub`, `opShl`, `opShr`, `opAnd`, `opOr`, `fold_high`, `bit_zero`, `div_index`, `parity`, `climb_eq`, `digit_shift`, `cascade_eq`, `end_eq` |
| [Predicates](bridge/Predicates.lean) | `run_th`, `run_chain`, `run_digits`, `run_climb`, `run_digest`, `positions` |
| [RecoverEvm](bridge/RecoverEvm.lean) | `checksum_eq`, `wots_leaf`, `wots_eq`, `opening_eq`, `forest_eq` |
| [Recovery](bridge/Recovery.lean) | `run_wots`, `run_forest` |
| [Sum](bridge/Sum.lean) | `digit_sum`, `and_step`, `mask_pair`, `lane_step`, `lane_bounds`, `horizontal`, `fast_sum` |
| [VerifySpec](bridge/VerifySpec.lean) | `run_layer`, `run_verify` |

</details>

Lean reports the following dependencies.

```text
'Verified.bytecode' depends on axioms: [propext, Quot.sound]
'Bridge.bytecode_equiv_upstream' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.bytecode_returns_one_implies_spec_true' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Correctness and security scope

Upstream's [correctness theorem](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Statements/Correctness.lean)
bounds the probability that signing fails to produce a verifying signature by
q² / 2⁴³⁶ for q ≥ 1 adversary queries in the random permutation model.
The upstream
[security theorems](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Statements/Security.lean)
are bounds in the random permutation model. For one user with at most
130,687 signing requests, `unforgeabilityStandardUsers` bounds forgery
probability by q × 2⁻¹⁵⁹, counting direct and final verification queries.
`multiUserUnforgeabilityStandardSignMode` also counts signing work and gives
154, 148, 144 and 140 bits for up to 2¹⁰, 2²⁰, 2³⁰ and 2⁴⁰ users respectively.
The bridge proves functional equivalence under concrete Keccak. It does
not establish a random permutation security bound for a fixed permutation.

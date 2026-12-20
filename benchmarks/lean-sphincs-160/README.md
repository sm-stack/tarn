# leanSPHINCS-160 on Osaka

This single Tarn contract implements the verifier from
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

The current verifier uses **79,193 gas on `key0_0`**. All 17 FORS openings
and all 40 WOTS+C chains fit in one 24,558-byte runtime. That leaves
**18 bytes** under EIP-170. The WOTS+C code runs once per layer.

| Build | Runtime bytes | EIP-170 headroom | `key0_0` gas | Valid range (10) | Valid mean |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tarn, jump table | 14,916 | 9,660 | 87,422 | 87,381–87,566 | 87,470.5 |
| Tarn, split guard | 24,272 | 304 | 85,001 | 84,956–85,265 | 85,099.3 |
| **Tarn, fully inlined chains (current)** | **24,558** | **18** | **79,193** | **79,163–79,241** | **79,203.9** |
| Upstream Solidity | 11,918 | 12,658 | 89,958 | 89,954–90,091 | 90,019.8 |

On `key0_0`, the current build saves 8,229 gas over the jump table build,
5,808 over the split guard build and 10,765 over Solidity. Across ten
valid signatures, Tarn saves 10,758–10,879 gas per call over Solidity,
averaging 10,815.9 gas (12.0%).

| Rejection case | Current Tarn | Solidity |
| --- | ---: | ---: |
| Wrong sum (6) | 79,147–79,276 | 25,049–67,257 |
| Wrong root (21) | 79,159–79,241 | 89,787–90,223 |

Foundry's `lastCallGas` measures callee execution on identical calls,
excluding transaction and calldata charges. The split guard comparison uses
`evmrun prof` on the same fixtures. Solidity can exit early on a bad checksum.
Tarn computes all three layers before checking the sums. The Solidity build
uses 0.8.39 via IR with 1,000,000 optimizer runs. Tarn uses 10,000 runs.

A second build also used 79,193 gas on `key0_0` and produced the same
24,558 bytes. The ten valid signatures again averaged 79,203.9 gas.
The decoded runtime and the fresh audit both yielded the same SHA-256 digest
`0ccee0611cfa2055fa9599bc57f6a44dee9a7975cb5aaf8723dc33980126916e`.

### How the 16-byte dispatch works

The planner inlines 17 FORS calls with 170 `PrefixMul` fusions and all
20 `chainPair` calls. The five remaining frames are `forest`, `wotsLeaf`,
`layer5`, `layer20` and `accepts`.

Each layer complements its digest once. Nibble `i` of the complemented
word is the remaining step count, `15 - digit`. A single switch covers
counts 0 through 15. Count 0 returns the input unchanged. The other
15 cases share the seed and address stores and fall through successive
hash steps. The compiler can stage those stores before dispatch because
the zero-step case does not read or write scratch memory.

For shift `b = 252 - 4*i`, the destination is
`base - ((counts >> (b - 4)) & 0xf0)`. Each next shift supplies the
witness for the preceding dispatch. For the last chain, the high eight
bytes of `counts >> 92` supply the zero suffix of the public-key address.
The bridge proves these bytes are zero. Keeping each private shift and
mask with its switch lets the checker recognize both dispatches in a pair.

The plan has 40 `WAYS` records. Each corresponding `ways` row in the gas
file has 16 destinations spaced 16 bytes apart. The first destination
is the zero-step join. The last starts the 15-hash chain, 240 bytes earlier.

| Executed opcode on `key0_0` | Split guard | Fully inlined chains |
| --- | ---: | ---: |
| `BYTE` | 104 | 0 |
| `PUSH32` | 106 | 2 |
| `LT` | 123 | 3 |
| `JUMPI` | 328 | 208 |
| `JUMP` | 154 | 136 |
| `MSTORE` | 1,696 | 1,611 |
| `KECCAK256` | 900 | 900 |

The two remaining `PUSH32` instructions load constants. There are no jump
tables. The 120 removed comparisons and conditional jumps correspond to
40 chains across three layers. The hashes still cost 39,540 gas.

### Verification results

Both fast-layout revm cases and all 12 Forge tests passed. The 37 calls
matched the pinned upstream fixtures, and all 552,000 single-bit mutations
were rejected by both verifiers.

`tarn verify -j 2` checked 190 proof modules and both tamper tests.
`tarn audit -j 2` matched all 24,558 bytes to `Verified.code` and ran
`leanchecker --fresh AuditReplay` with only `[propext, Quot.sound]`.

The [Mathlib bridge](#optional-lean-bridge) rebuilt successfully against
the Tarn library on `main`. Its graph and frame list matched the exports
in `.tarn/` byte for byte. All six `#guard_msgs` axiom checks passed for
the three upstream theorems, `Verified.bytecode` and the two bytecode
theorems in [Functional.lean](bridge/Functional.lean).

## Reproduce

From this directory, use Lean 4.36.0 and Foundry with the repository's
`tarn` and `evmrun` on PATH.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
tarn test
tarn build -j 2 --opt-jobs 2
tarn inspect
tarn verify -j 2
tarn audit -j 2
RAYON_NUM_THREADS=2 forge test -vv
evmrun prof .tarn/out/sphincs160.hex "cd:$(head -c 6980 test/vectors.bin | xxd -p | tr -d '\n')"
```

The optimizer profiles two [calls](fixtures/) from `test/vectors.bin`,
the valid `key0_0` signature and the invalid `sum_below_layer0` signature.
Foundry deploys the generated `.tarn/out/Sphincs160Deploy.sol` and the
unmodified upstream Solidity source side by side. Tarn's audit checks the
compiled statement, two negative proof tests and a fresh kernel replay.
The contract package has no dependency on the optional bridge.

## Differential tests

`test/vectors.bin` contains the 37 ABI calls from upstream's
`evm/test/LeanSphincs.t.sol` in source order. Ten accept, six have invalid
digit sums, and 21 have modified roots. To regenerate the file from the
pinned checkout, run `cargo run --release -p bench -- sphincs160-fixtures /path/to/lean-sphincs`.
The Rust helper also regenerates both profiling calls and compares the Solidity
source byte for byte.

For each valid vector, the suite flips each bit of the four fixed words and
the complete signature, including the three counters. That makes 55,200
single-bit mutations per vector and 552,000 in total. It also checks combinations
of nonzero padding, adjacent signature lengths, relocated signatures,
trailing bytes and truncated calls. One test moves the signature to offset
161, omits the final padding, then flips the first signature bit.
The suite distinguishes a returned false from an empty revert. For a quick
comparison run
`forge test -vv --match-test 'testVectors|testEncodings'`.

## Optional Lean bridge

Run these commands after `tarn verify` with the same environment as above.
The build imports upstream's `Statements.Correctness` and `Statements.Security`.
On a cold checkout, first run `lake exe cache get` inside `bridge`.

```sh
cd bridge
lake build
```

The Lake package imports Tarn from `../../../formal` and the pinned upstream
`formal` package. Its checked-in manifest pins the transitive dependencies.
[The contract wrapper](bridge/contract/lakefile.toml) reads the generated
`Export`, `Artifact` and `Statements` sources directly from `../.tarn`
relative to the bridge directory. It lists exact module names so Lake leaves
`Statements.Correctness` and `Statements.Security` to upstream. If regenerating
a different runtime changes the proof part count, match the wrapper's
`ArtifactPart` entries to the names in `.tarn/Artifact.modules` before rebuilding.

### What the bridge proves

[Functional.lean](bridge/Functional.lean) connects the generated `Verified.bytecode`
to upstream's executable verifier. In Tarn's EVM semantics, every successful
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
| `remaining`, `cascade_eq`, `end_eq`, `wots_leaf`, `checksum_eq`, `wots_eq` | Prove the step counts, all 40 endpoints and the packed digit sum. |
| `opening_eq`, `forest_eq`, `layer_eq`, `accepts_eq`, `accepts_equiv_upstream` | Relate the FORS openings and three layers at the decoded position to `Spec.verify`. |
| `decode`, `accepted_root`, `decode_success` | Evaluate canonical calls and reverse a successful entry result. The comparison with the truncated root forces its low 96 bits to zero. |
| `standard_verifier`, `standard_correctness` | Identify the verifier in `Spec.scheme .standard` and specialize upstream's `correctness .standard`. |

<details>
<summary>All 109 theorem declarations in the default bridge</summary>

| Module | Theorems in namespace `Bridge` |
| --- | --- |
| [Address](bridge/Address.lean) | `join`, `header_word`, `header_eq`, `zero_suffix`, `fors_suffix`, `chain_header`, `chain_suffix`, `tree_suffix` |
| [Bridge](bridge/Bridge.lean) | `standard_verifier`, `standard_correctness` |
| [Functional](bridge/Functional.lean) | `chunks_ok`, `accepts_equiv_upstream`, `entry_equiv_upstream`, `bytecode_equiv_upstream`, `bytecode_returns_one_implies_spec_true` |
| [Concrete](bridge/Concrete.lean) | `concrete_forward` |
| [Encoding](bridge/Encoding.lean) | `snoc`, `bound`, `be_succ`, `roundtrip`, `be_length`, `number_be`, `number_append`, `number_take`, `number_drop`, `be_inj` |
| [Entry](bridge/Entry.lean) | `accepts_eq`, `decode`, `accepted_root`, `revert_view` (private), `pass` (private), `decode_success` |
| [LayerEvm](bridge/LayerEvm.lean) | `layer_eq`, `frame_eq`, `bits_tree`, `bits_leaf`, `root_eq` |
| [Layout](bridge/Layout.lean) | `slice_length`, `slice_add`, `take_slice`, `drop_slice`, `flatten_slices`, `chunks_slice`, `zip_indices`, `zip_maps`, `get_digit`, `digest_indices`, `fors_bits` |
| [Oracle](bridge/Oracle.lean) | `run_pure`, `run_bind`, `run_map`, `run_mapM`, `run_fold`, `absorb`, `run_hash`, `hash_length` |
| [Packing](bridge/Packing.lean) | `word_be`, `data_slice`, `read_word`, `read_high`, `input_pair`, `input_high`, `input_node`, `input_nat`, `input_map`, `hash_input`, `hash_node`, `fold_eq`, `high_len`, `high_number`, `mask`, `nibble` |
| [Paths](bridge/Paths.lean) | `opAdd`, `opMul`, `opSub`, `opShl`, `opShr`, `opAnd`, `opOr`, `fold_high`, `bit_zero`, `div_index`, `parity`, `climb_eq`, `remaining`, `cascade_eq`, `end_eq` |
| [Predicates](bridge/Predicates.lean) | `run_th`, `run_chain`, `run_digits`, `run_climb`, `run_digest`, `positions` |
| [RecoverEvm](bridge/RecoverEvm.lean) | `checksum_eq`, `wots_leaf`, `wots_eq`, `opening_eq`, `forest_eq` |
| [Recovery](bridge/Recovery.lean) | `run_wots`, `run_forest` |
| [Sum](bridge/Sum.lean) | `digit_sum`, `and_step`, `mask_pair`, `lane_step`, `lane_bounds`, `horizontal`, `fast_sum` |
| [VerifySpec](bridge/VerifySpec.lean) | `run_layer`, `run_verify` |

</details>

Each `#guard_msgs` check compares the output of `#print axioms` with the
expected dependencies below. A change to any list fails the build.

```text
'leanSphincs.correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'leanSphincs.unforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound]
'leanSphincs.multiUserUnforgeabilityStandardSignMode' depends on axioms: [propext, Classical.choice, Quot.sound]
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

## Level 3 EthLib execution

[Composition.lean](bridge/Composition.lean) relates the 24,558-byte runtime
to upstream `leanSphincs.Spec.verify` evaluated with concrete Keccak.
It imports the functional bridge directly. The default [Bridge](bridge/Bridge.lean)
also checks upstream correctness and security theorems.
All three frame theorems in `Bridge.Fusaka` assume `Osaka.Executes msg s u g z`,
`runtime = Osaka.bytes msg.code` and `z.error = none`. The bridge defines
`Executes` at the EVM frame after message setup. It does not establish entry
through EthLib's top-level `processMessage` or a full transaction.

* **`frame_canonical_equiv`** assumes zero call value and the shared
  `SolidityABI.encodeCall` encoding of the five arguments described above.
  The seed, root and final eight message bytes include explicit right
  padding inside their bytes32 words. For these 6,980-byte calls the
  output is exactly `encodeTuple [.uint 256] [.num decision.toNat]`,
  where `decision` is `run concrete (Spec.verify (seed ++ root) (m₀ ++ m₁) sig.data.toList)`.
  This covers both the zero and one results.
* **`frame_acceptance_canonical`** uses a successful strict
  `SolidityABI.decodeCall` with the same field constraints. Returning one
  is equivalent to that decision being true. Both directions require a
  successful frame. Neither establishes gas sufficiency or existence of
  a successful execution for every valid signature.
* **`frame_acceptance`** assumes only the common hypotheses and a return
  word of one. It proves zero call value, an in-bounds signature and
  upstream acceptance. It takes 20 bytes at offsets 4 and 36 for the key,
  32 and 8 bytes at 68 and 100 for the message, and 6,772 bytes starting
  at 36 plus the big-endian word at 132. The entry permits relocated or
  unaligned signatures and trailing data, so this implication is one-way
  and makes no claim of strict decoding. The proof internally recovers
  `ValidABI` (declared length 6,772, zero right-padding on seed, root and
  tail words, and `offset < 2^64`), while the public conclusion states the
  value, bounds and upstream verification properties directly. The modular
  calldata size is
  bounded above by the actual byte length, which suffices for these reads.

[Runtime.lean](bridge/Runtime.lean) checks the literal against the verified
bytecode and scans instruction boundaries for calls and external code
reads. [KeccakHash.lean](bridge/KeccakHash.lean) proves equality of the two
Keccak digests for arbitrary byte arrays. The proof adapts the XMSS bridge
to the upstream leanSphincs namespace. The Osaka wrappers discharge input
and execution conditions internally. A build-time guard traverses all
three statements, following types, non-theorem bodies and inductive
families. It rejects Tarn and Verified constants and allows only the
listed Bridge definitions and their generated auxiliaries.

| Local statement boundary | Definitions | Lines |
| --- | --- | ---: |
| Shared ABI | Entire [SolidityABI.lean](../../bridges/abi/SolidityABI.lean), counted once | 148 |
| Osaka Decode and Loop | `Frame` 1, `Msg` 1, `children` 5, `execute` 2 | 9 |
| Osaka Frame and Memory | `start` 2, `Executes` 2, `bytes` 1 | 5 |
| Oracle and Concrete | `run` 1, `concrete` 4 | 5 |
| Runtime | `runtimeNumber` 6 including elaborator, `runtime` 2 | 8 |
| **Total** | **148 shared codec lines plus 27 definition lines** | **175** |

Counts use declaration spans outside the codec, excluding imports,
separators, proofs and theorem statements. Review the field lengths and
offsets in the statements themselves as well. The external TCB includes
[EthLib 8af1eef](https://github.com/ethereum/EthLib/tree/8af1eef8b3de9fdff4fffbb64de9d969cf6f5b9e),
[ethereum/lean-sphincs 27c690a](https://github.com/ethereum/lean-sphincs/tree/27c690a43fef4df2077002ab50bbbd0fd5c79f49),
the VCVio and Mathlib definitions reached by the Spec, and the Lean 4
kernel. The axiom guards expect no axioms for `Bridge.runtime_local`
and `Bridge.Fusaka.runtime_eq`, and exactly
`[propext, Classical.choice, Quot.sound]` for the three frame theorems.

After generating the contract and preparing the optional Lean bridge cache
above, run from the repository root. This optional target is outside CI,
`make check`, `make check-bridge` and the default benchmark bridge build.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
bridges/ethlib/fetch.sh
make -C benchmarks/lean-sphincs-160 check-composition
cast keccak "0x$(cat benchmarks/lean-sphincs-160/.tarn/out/sphincs160.hex)"
cast sig 'verify(bytes32,bytes32,bytes32,bytes32,bytes)'
```

The target runs `lake build Composition` and
`lake env leanchecker --fresh Composition`. EthLib evaluation checks
the runtime EXTCODEHASH
`0x3bb9abcd61620f4989e9ec7f60ce6c40412b0eb01c631c7bd2dad713b533927f`
and selector `0xf2fd7e98` against the Foundry values.

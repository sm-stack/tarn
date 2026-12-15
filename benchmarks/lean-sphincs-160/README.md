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

The optimized Adder runtime is **5,406 bytes**, leaving 19,170 bytes under
EIP-170. The reference runtime is 11,918 bytes. The SHA-256 of Adder's
runtime bytes is `cfebdb208945e439cb1c4b97e1de1b7eb9f1bb2e8e38ff1fd2983b76ef601211`.

| Execution gas | Adder | Solidity |
| --- | ---: | ---: |
| Valid `key0_0` | 89,656 | 89,958 |
| Valid range (10) | 89,611–89,810 | 89,954–90,091 |
| Valid mean | 89,707.3 | 90,019.8 |
| Wrong sum range (6) | 89,538–89,827 | 25,049–67,257 |
| Wrong root range (21) | 89,542–89,847 | 89,787–90,223 |

These are callee execution costs from Foundry's `lastCallGas` for identical
calls. They exclude transaction and calldata charges. Adder spends less on
all ten valid signatures. Solidity exits early when a checksum fails. Adder
computes all three layers before testing their sums, so it spends more
on those rejections. Solidity uses 0.8.39 via IR with 1,000,000 optimizer
runs. Adder uses 10,000 runs.

Explicit frames let FORS and WOTS+C stream their outputs into the next hash.
Each `chainPair` call handles two adjacent digits with inlined cascades.
Digit 15 returns the input unchanged. Keeping that case separate lets
Adder hoist the common seed and address stores out of the nonempty cases.
The selected layout jumps through a byte table to shared Keccak steps
(13 bytes per ordinary step, 12 for step zero). The older 16-byte stride
optimization requires all 16 cases in one switch. Including the empty case
there prevents the shared prefix optimization for this layout.

## Reproduce

From this directory with the repository's `adder` on PATH, Lean 4.36.0 and Foundry installed, run

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
adder test
adder build -j 2
adder verify -j 2
adder audit -j 2
RAYON_NUM_THREADS=1 forge test -vv --gas-report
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

For each valid vector, the suite flips every key and message bit, one bit
of every signature byte and every counter bit. It also checks combinations
of nonzero padding, adjacent signature lengths, relocated signatures,
trailing bytes and truncated calls. It distinguishes a returned false from
an empty revert. For a quick comparison run
`forge test -vv --match-test 'testVectors|testEncodings'`.

## Optional Lean bridge

Run these commands after `adder verify` with the same environment as above.
The first build compiles upstream's security certificates and can take a
long time even with the Mathlib cache.

```sh
cd bridge
lake exe cache get
lake build
```

The Lake package imports Adder from `../../../formal` and the pinned upstream
`formal` package. Its checked-in manifest pins the transitive dependencies.
[The contract wrapper](bridge/contract/lakefile.toml) reads the generated
`Export`, `Artifact` and `Statements` sources directly from `../.adder`
relative to the bridge directory. It lists exact module names so Lake leaves
`Statements.Security` to upstream. If regenerating a different runtime changes
the proof part count, match the wrapper's `ArtifactPart` entries to the list
in `.adder/lakefile.toml` before rebuilding the bridge.
[Bridge.lean](bridge/Bridge.lean) imports upstream's `Statements.Security`
and discharges the chunking lemma with `Spec.toChunks_flatten`.

The two results have the following types inside namespace `Bridge`.

```lean
theorem entry_equiv_upstream (cd : Call) (abi : Canonical cd) (oracle : Matches cd) :
    contract.entry cd = .ok [(run concrete
      (Spec.verify (publicKey cd) (payload cd) (signature cd))).toNat]

theorem bytecode_equiv_upstream (cd : Call) (abi : Canonical cd) (oracle : Matches cd) :
    Runs cd Verified.code (Outcome.of (.ok [(run concrete
      (Spec.verify (publicKey cd) (payload cd) (signature cd))).toNat]))
```

* `Canonical` requires zero call value, 6,980 bytes of calldata, the selector
  above, offset 160, length 6,772 and the zero-filled words described above.
  Signature padding is ignored. Other offsets and malformed inputs are outside
  these two theorems. Adder's generated `Verified.bytecode` covers every call.
* `Matches` requires `cd.chain.hash bs = Spec.toNat (hash (bs.map Nat.toUInt8))`
  for every byte list. Here `hash` uses upstream's concrete Keccak-256.
  `run concrete` evaluates the oracle computation with forward queries answered
  by `Keccak.keccakF1600`. The proof uses only forward queries. It places no
  cryptographic assumption on sampling or inverse answers.
* `contract.entry` abbreviates the generated `verify.asWords`. The proof
  connects the packed addresses, hash inputs, message indices, paths, WOTS+C
  and checksums to `Spec.verify` and then rewrites `Verified.bytecode`.
  The result describes execution in Adder's EVM semantics. Gas measurements
  are empirical.

Lean reports the following dependencies for the generated proof and the bridge.

```text
'Verified.bytecode' depends on axioms: [propext, Quot.sound]
'Bridge.bytecode_equiv_upstream' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Security scope

`standard_verifier` identifies the exact verification predicate used by
`Spec.scheme .standard`. The upstream
[security theorems](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Statements/Security.lean)
are bounds in the random permutation model. For one user with at most
130,687 signing requests, `unforgeabilityStandardUsers` bounds forgery
probability by q × 2⁻¹⁵⁹, counting direct and final verification queries.
`multiUserUnforgeabilityStandardSignMode` also counts signing work and gives
154, 148, 144 and 140 bits for up to 2¹⁰, 2²⁰, 2³⁰ and 2⁴⁰ users respectively.
The bridge proves functional equivalence under concrete Keccak. It does
not establish a random permutation security bound for a fixed permutation.

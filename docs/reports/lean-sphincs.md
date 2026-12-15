# Finalized leanSPHINCS on Adder

| Runtime | Bytes | key0_0 direct | key0_0 warm | KAT direct | KAT warm | Mean direct on 711 calls |
|---|---:|---:|---:|---:|---:|---:|
| Upstream `164608f` | 11,582 | 81,822 | 82,507 | 81,770 | 82,455 | 60,039 |
| PR #69 handrolled v4 | 23,198 | 70,681 | **71,366** | 70,668 | 71,353 | 34,420 |
| Adder f-1 with `--cascade 0` | 7,436 | 96,016 | 96,701 | 96,068 | 96,753 | — |
| Adder f-1, full `Runs` | 5,607 | 78,067 | 78,752 | 78,058 | 78,743 | 79,316 |
| Adder f-1b, full `Runs` | **22,658** | **70,637** | **71,322** | **70,624** | **71,309** | 72,543 |

**Adder beats the 71,366 warm bar by 44 gas** on `key0_0`. The same
margin holds for KAT and for both direct calls. The new runtime saves
7,430 gas on the upstream key against f-1 and 11,185 against upstream.
It is 540 bytes smaller than handrolled and leaves 1,918 bytes under
EIP-170. The 70,000 warm stretch goal remains 1,322 gas away.

All entries are measurements. The mean includes malformed inputs and
cryptographic failures. Adder evaluates all three layers even on a bad
digit sum, making many rejected signatures considerably more expensive.

## What was compared

The private workspace `.context/heldout/lean-sphincs` contains two clean
snapshots, the Lean port, its proof, drivers and measurements. The
snapshots are [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs/tree/164608fbb6652e77625b1d024ab85a8c738d808e)
and [kernel-7579-plugins PR #69](https://github.com/zerodevapp/kernel-7579-plugins/pull/69)
at `be392089a7c99de3f28e5250c93024478c809048`. The meter uses the exact
`BenchGasMeter` contract from `test/helpers/LeanSphincsBenchHarness.sol`.
Foundry installs each deployed runtime with `vm.etch`, checks the result,
and reports the second static call including the meter's calldata copy.
The table uses this log value, excluding test setup and the warmup.
The upstream runtime comes from `evm/src/LeanSphincs.sol` with solc
0.8.30, via IR, Prague and 1,000,000 runs. The meter uses 20,000 runs.
For handrolled, `vectors.rb` takes the constructor's literal runtime.
Direct measurements are revm Osaka execution in the target frame.

The common interface is `ILeanSphincs.verify` (`0xf2fd7e98`). On KAT the
PR also returns the ERC-7913 magic value for `0x024ad318` at 70,759 direct
and 71,447 warm. Adder implements only the common interface. The ERC-7913
probe reverts with empty bytes at 73 direct gas in f-1b and 55 in f-1. This difference is outside
the common-interface corpus.

## f-1 baseline (e26870d)

### Source and differential tests

`Final.lean` implements the parameter set
`leanSPHINCS:n18:h5.5.18:k16a10w16v36T340`. It follows the byte layout,
digest framing, FORS reconstruction and three calls to `verifyLayer` in
`upstream/formal/Scheme/Spec.lean`. The public key has two 18-byte halves
and the message has 36 bytes. The signature starts with 18 randomizer
bytes followed by 16 groups of 11 values of 18 bytes. The WOTS+C layers
start at signature offsets 3,186, 3,928 and 4,670. Each uses a four-byte
counter, 36 chains and an authentication path of height 5, 5 or 18,
ending at byte 5,646. The port sums packed nibbles in parallel and checks
340 on each layer. It compares the high 18 bytes of the final hash to
the padded root. The ABI wrapper checks call value, selector, calldata
limits, dynamic length and word padding.

`vectors.rb` reads the two PR fixtures and the KAT message, then generates
696 calls. They include the two positives, 640 seeded bit flips, 28
directed signature mutations, eight wrong lengths, six padding changes
and 12 truncated or unknown-selector calls. Both comparisons agreed on
696/696 including 12 reverts. `extended.rb` adds all 25 signature cases
from `upstream/evm/test/LeanSphincs.t.sol`, including both wrong sums and
19 root-bit cases. It verifies the upstream key0_0 encoding, deduplicates
and attaches explicit expected results. Both comparisons agreed on
**711/711 distinct calls** with five true, 696 false and ten empty
reverts. On this set Adder costs more on 442 calls against upstream and
659 against handrolled. The largest losses are 51,564 and 77,353 gas,
respectively. These are tests of the port against the two EVM references.

An additional malformed call shows where the two references disagree.
`short.cd` declares 5,645 bytes and stops immediately after the length
word. Upstream and Adder revert with empty data (274 and 227 direct gas).
Handrolled returns a zero word (278 gas). The port follows upstream's
ABI validation order. Counting this probe gives **712/712** matches to
upstream and **711/712** to handrolled. No one result can match both
references on that call.

As a separate check, `suite.rb` copies the upstream Foundry tests and
changes only the harness to install and check each runtime by code hash.
All 25 signature tests passed for each runtime (75/75), including the
upstream loops that flip every bit of the four static words, a bit of
every signature byte and every counter bit. The separate pure Solidity
digit-sum self-test is excluded.

### How execution changed

`Adder.Read.uptoForm` now accepts an explicit specialization limit.
The default remains eight. The port requests 16 and proves the walk's
count is at most 15, so the source proof covers cases zero through 15.
The reader specializes the bounded loop. Fixed path levels and hash
part lists are expanded by the private source generator. The compiler
does not recognize a particular signature scheme.

`--cascade 1` enables these structured layouts.

* Store common hash slices in their prologue, allowing the next store to
  repair an overlap before a read. A later store must preserve the live
  bytes of every earlier slice. In the walk, two stores prepare 39 bytes
  once per chain. Each step changes the step byte and the input value.
* Use the existing checked BYTE jump table for bounded dispatch. When
  each smaller arm is an instruction-aligned suffix of the next, emit
  longest first with one entry per suffix. Check the join fixups and
  exclude jumps, PC reads and nonlocal metadata before moving code.
  Keep separate witnesses and include the extra JUMPDEST steps along
  each path. The default case still has displacement zero.
* For a pair of reversed, last-use choices, jump past one SWAP. Move
  independent address stores ahead of the exchange and sink the bit
  test to the jump. Adjacent stores retain their overlap order.
* Try staging immediate and live arguments between wide calls. In a
  pure segment two independent expressions may trade places to put
  results in argument order. Retain the ordinary schedule as a candidate.

The scalar checker already validates the concrete stores, aliases,
table targets, branches, calls and straight-line steps. No extra
checker rule was needed. The port uses word loads and stores for the
18-byte pieces. It does not introduce a new bulk copy primitive, a
general loop inliner or persistent hash memory across independent calls.

### Development measurements

The names below identify frozen output files in `out/`. All rows were
measured using `compare.sh` and `warm.sh`. Intermediate rows include
source layout and search changes. Only `plain` versus `packed` above
isolates the complete switch on the same final graph with the same search
settings. Only `packed` is the release claim.

| Output | Change or comparison | B | key direct | key warm | KAT direct | KAT warm |
|---|---|---:|---:|---:|---:|---:|
| d | Initial counted walk, shared path | 4,697 | 110,923 | 111,608 | 110,906 | 111,591 |
| u | Specialize the walk, smaller search | 6,415 | 101,275 | 101,960 | 101,352 | 102,037 |
| vu | Revise address layout, inline ten levels in the port | 6,241 | 98,500 | 99,185 | 98,559 | 99,244 |
| fold | Prefix reuse and suffix dispatch | 4,746 | 85,544 | 86,229 | 85,523 | 86,208 |
| pair | Conditional exchange | 4,570 | 84,055 | 84,740 | 84,046 | 84,731 |
| search | Wider search | 4,536 | 83,892 | 84,577 | 83,883 | 84,568 |
| prefix | 32-byte address prefix, narrow search | 4,125 | 82,650 | 83,335 | 82,641 | 83,326 |
| wide | Hot search, 10,000 runs | 5,843 | 80,818 | 81,503 | 80,809 | 81,494 |
| deep | Same, beam four | 5,768 | 80,665 | 81,350 | 80,656 | 81,341 |
| early | Earlier stores and later tests, beam one | 5,759 | 79,225 | 79,910 | 79,216 | 79,901 |
| nolast | Stage interior calls | 5,641 | 78,373 | 79,058 | 78,364 | 79,049 |
| packed | Order independent argument producers | 5,607 | 78,067 | 78,752 | 78,058 | 78,743 |

### Remaining cost on key0_0

| `evmrun split` gas | Upstream | Handrolled | Adder | Adder minus handrolled |
|---|---:|---:|---:|---:|
| Compute | 49,289 | 46,855 | 47,812 | +957 |
| Needed copies | 22,195 | 18,817 | 19,889 | +1,072 |
| Other copies | 1,342 | 577 | 2,654 | +2,077 |
| Branches and loops | 5,876 | 4,360 | 4,544 | +184 |
| Calls | 3,120 | 72 | 3,168 | +3,096 |

| `evmrun prof` | Upstream | Handrolled | Adder |
|---|---:|---:|---:|
| KECCAK256 count | 812 | 812 | 812 |
| KECCAK256 gas | 35,664 | 35,664 | 35,664 |
| Push gas | 18,994 | 16,942 | 18,407 |
| Stack shuffling gas | 6,628 | 3,070 | 5,546 |
| Control gas | 6,911 | 3,814 | 6,302 |
| Memory category gas | 5,668 | 4,144 | 4,926 |
| JUMP count | 261 | 115 | 382 |
| JUMPI count | 434 | 199 | 196 |

These are two views of the same gas. Keccak alone reaches the expected
floor. The successful checksums imply 600 chain steps across 108 walks.
The PR inlines 36 chains inside its WOTS helper and uses a 16-byte stride.
Adder still calls the shared walk 108 times and does a table lookup
inside each call. The call and extra-copy categories together account
for 5,173 of the 7,386 gas gap. Even closing those two differences
would leave 2,213 gas elsewhere.

| Gas between hash boundaries on key0_0 | Upstream | Handrolled | Adder | Adder minus handrolled |
|---|---:|---:|---:|---:|
| Through first digest | 456 | 473 | 488 | +15 |
| Through FORS key | 22,890 | 21,364 | 22,553 | +1,189 |
| Three layer digest intervals | 459 | 484 | 477 | −7 |
| Three sets of 200 chain steps | 53,547 | 44,257 | 50,198 | +5,941 |
| Three leaf hashes and preceding setup | 558 | 531 | 564 | +33 |
| Three authentication paths | 3,854 | 3,520 | 3,705 | +185 |
| After last hash | 58 | 52 | 82 | +30 |

`evmrun stretches` splits immediately after each specified hash.
The three chain intervals include checksum and setup after the digest
and end at the last chain hash. They explain 80.4% of the measured gap.

### Proof and audit

The specialized source theorem is `Finalized.verify.upto.outcome`.
`GenU.lean` gives that theorem and the exported kernel to `Adder.Gen`.
The generated `Cert.function` relates the source to the instruction bytes.
`Card.lean` cases on the source result to state the same guarantee in
the `May` interface.

```lean
theorem verified : ∀ cd, Runs cd runtime (Outcome.of (leanSphincs cd))
```

`#print axioms` for the original source, specialized source and final
theorem reports only `[propext, Quot.sound]`. There are 625
`decide +kernel` checks in `Cert.lean`. The SHA-256 of the decoded
5,607 bytes is
`58aed06f2eebc23d8ffa0610baf4baf55ed6e3aea4668ee1fd3d85fec3a6f645`.
`audit.rb` left-pads the proof's `codeNat` to `codeLen`, checks the
`bytesOf` definition, enforces EIP-170 and compares the literal to both
the compiler and meter inputs before hashing. A fresh release build
also reproduced the IR, facts and plan byte-for-byte.

| Checked file | Refusals | Other kernel checks | Seconds | Process / group peak MiB |
|---|---:|---:|---:|---:|
| FactNeg | 63 | 0 | 1.0 | 1,319 / 1,319 |
| CallNeg | 14 | 35 | 109.3 | 3,822 / 3,822 |
| ByteNeg | 2 | 2 | 1.3 | 1,432 / 1,432 |
| Cases | 207 | 0 | 6.9 | 1,372 / 1,372 |

All 286 negative assertions passed. A separate reader test in
`LimitNeg.lean` confirms the default skips specialization and a claimed
upper bound of 14 fails to prove the source link. The first three files check facts,
branch and revert bytes, argument and return slots, output locations,
memory footprints, table entries and joins. `Cases` changes the decoded
instruction in individual checker inputs. Its 107 segment checks cover
suffix entries, step literals, offsets, store widths and exchanges.
Two dispatch checks corrupt prefix stores and 98 fork checks corrupt
stores ahead of a branch. The 37 other checks are controls. These
local checks do not each recompile a whole verifier.

The universal theorem is about the port and the exact bytes under Adder's
EVM semantics, including arbitrary calls and the model's abstract hash.
There is no Lean equivalence theorem to the upstream VCVio oracle model
or either Solidity implementation. It does not establish cryptographic
security, Keccak implementation correctness, gas bounds, gas sufficiency,
deployment or behavior of a surrounding account. The corpus does not
establish equality on all malformed ABI combinations or value transfers.

### Reproduction in the f-1 workspace

Run from the repository root in Bash with the private snapshots and
drivers present. The watch log is `/tmp/adder-dx/f1/runs.txt`. The
helpers use the same watch script for Lean, Adder, revm and Forge.
The upstream test names refer to the source of the vectors. No Python
generator is needed.

```bash
export R="$PWD" H="$PWD/.context/heldout/lean-sphincs" D=/tmp/adder-dx/f1
export W="$D/watch.pl" A="$R/target/release/adder" V="$R/target/release/evmrun"
export LEAN_NUM_THREADS=3 CHECK_JOBS=2 RERUN_JOBS=4
perl "$W" rustrelease cargo build --release --workspace
(cd formal && perl "$W" readlib lake build Adder.Read Adder.Gen Adder.Export)
cd "$H"
source ./env
git -C upstream rev-parse HEAD
git -C pr69 rev-parse HEAD
cmp upstream/evm/src/LeanSphincs.sol meter/src/LeanSphincs.sol
ruby extended.rb
watch foundry forge build --root meter --offline
ruby -rjson -e 'File.write("meter/inputs/up.hex", JSON.parse(File.read("meter/out/LeanSphincs.sol/LeanSphincs.json")).fetch("deployedBytecode").fetch("object").delete_prefix("0x")+"\n")'
bash source.sh prefix
watch ureadprefix "$L" -s 65536 -o Upto.olean Upto.lean
watch uexportprefix "$L" -s 65536 --run ExpU.lean
cp "$D/uexportprefix.log" out/prefixu.graph
for n in plain packed release; do
  flag=1
  if [ "$n" = plain ]; then flag=0; fi
  bash compile.sh "$n" prefixu --beam 1 --swap 6 --moves 5 --cascade "$flag" --runs 10000 --hot 1
done
watch directCompare bash compare.sh up hr packed
watch warmCompare bash warm.sh up hr packed
watch hrPacked "$V" diff meter/inputs/hr.hex out/packed.hex 0 0 in:cases.txt
for n in hr up; do
  watch "extended$n" "$V" diff "meter/inputs/$n.hex" out/packed.hex 0 0 in:extended.txt each
done
watch ercDirect "$V" call meter/inputs/hr.hex "$(cat meter/inputs/erc.cd)"
watch dispatch "$V" call out/packed.hex "$(cat meter/inputs/erc.cd)"
ruby -e 'k=File.read("meter/inputs/key.cd").strip; File.write("short.cd",k[0,328]+"%064x"%5645+"\n")'
for n in up hr packed; do
  watch "short$n" "$V" call "meter/inputs/$n.hex" "$(cat short.cd)"
  watch "slices$n" "$V" stretches "meter/inputs/$n.hex" "$(cat meter/inputs/key.cd)" KECCAK256 1 178 179 379 380 385 386 586 587 592 593 793 794 812
done
ruby suite.rb
watch vectorSuite forge test --root suite --offline --match-test '^test_python_' -j 2
watch limitNeg "$L" -s 65536 LimitNeg.lean
bash check.sh packed
bash tamper.sh packed
ruby mutate.rb packed > Cases.lean
watch extraPacked "$L" -s 65536 Cases.lean
for ext in hex ir facts plan; do cmp "out/packed.$ext" "out/release.$ext"; done
ruby audit.rb release
grep -c 'decide +kernel' Cert.lean
grep -c '= false' FactNeg.lean CallNeg.lean ByteNeg.lean Cases.lean
```

`compile.sh` invokes `target/release/adder lean out/prefixu.graph out NAME`
with `--again 0 --shapes 0` and the search options above. To remeasure
the historical bytecodes use the following commands. They use
`evmrun call` on both vectors, `diff` on `cases.txt`, `prof` and `split`
on the upstream key, and `forge test --offline -vv` in the meter.

```bash
rows=(d u vu fold pair search prefix wide deep early nolast packed)
watch historyDirect bash compare.sh "${rows[@]}"
watch historyWarm bash warm.sh "${rows[@]}"
```

| Watched step | Seconds | Process / group peak MiB |
|---|---:|---:|
| Final.lean | 3.3 | 1,759 / 1,759 |
| Upto.lean | 28.9 | 5,733 / 5,733 |
| ExpU.lean | 0.8 | 1,303 / 1,303 |
| Adder packed | 5.0 | 253 / 253 |
| Generate Cert.lean | 7.4 | 1,357 / 1,357 |
| Check Cert.lean | 39.6 | 2,550 / 2,550 |
| Check Card.lean | 1.0 | 1,300 / 1,300 |
| LimitNeg.lean | 1.0 | 1,313 / 1,313 |
| Foundry signature suites | 23.5 | 264 / 294 |
| `make test` | 22.1 | 914 / 1,552 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 277.2 | 2,380 / 9,499 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | 516.5 | 2,208 / 3,400 |

The three gates ran from the repository root through
`perl "$W" endTest`, `perl "$W" endCheck` and `perl "$W" endRerun`
respectively. All 172 Rust tests passed. All six test suites and four
examples passed the check gate. Every artifact rebuilt byte-for-byte.
The test time includes a build lock wait. The check gate rebuilt Lean
modules after the reader change.

No watchdog kills, stops or higher-memory retries. Maximum sampled RSS
was 5,733 MiB for a process and 9,499 MiB for a group, also the largest
combined sample. The limits were 8,000 and 12,000 MiB. Ordinary failed
trials included three shallow stack searches, two missing-graph launches,
a nested call in a function writing to a caller-supplied address, two
uses of the wrong source theorem name and a transient compiler build
error during editing. Differential testing also rejected the intermediate
`tight` address packing on the first positive. The corrected port and
the clean compiler rebuild are the inputs to the reported results.
`Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean` have no changes
from `d66c44c`.

## f-1b — Inline the hash producers under a byte budget

Two early monolithic Lean attempts hit the process watchdog. `link` stopped
at 6,773 MiB after 62.0 s and `proof` at 6,676 MiB after 20.4 s. I stopped
the slow combined lower check at 468.0 s and 4,984 MiB to split it further.
I also stopped the unsplit dispatch proof at 348.7 s and 5,153 MiB once
the same proof with 36 separate dispatch lemmas had checked in 6.2 s.
All four exited 143. The process threshold stayed at 6,656 MiB with an
8,000 MiB group limit. The watcher also counted simultaneous jobs.

### Source and compiler

`cmp ../Final.lean Final.lean` succeeds in the f-1b directory. The SHA-256
of both source files is
`8761c1591408b11ca18f02ea464629f6d14476f1869c970f4cdff3737bb7e584`.
The f-1 input already names 16 FORS calls and 36 walk calls and spells
out the fixed path levels. The shared `walk` still uses `iterate`. No
calls, levels, sharing annotations or selectors changed in the port.
All savings below come from compiler passes. No pass tests a signature
parameter, source name or verifier address.

* `adder cascade-plan` reads the previous linked plan and runtime. It
  considers repeated frames that transfer their outputs directly into
  hash memory, including frames with branches and nested calls. It charges
  extra copies by frame span, including growth of expanded children.
  `reify_plan%` resolves the selected IDs against the original export
  before rereading the source. Here IDs 0 and 2 expand the FORS and walk
  helpers. The layer code stays shared. The estimate guides selection.
  The linked byte count under `--hot 1` enforces EIP-170.
* In a call-free frame, stream completed branch and hash results into
  dedicated wide hash inputs in slice order. Stage common initial stores
  of the switch arms before dispatch. At joins retain a held byte only
  if both sides preserve it. Reuse low scratch in sibling leaf frames
  and include the full write interval in the call check.
* For consecutive bounded cases with matching suffixes, pad unequal
  steps to a power-of-two stride by widening existing nonzero-width
  PUSH instructions. Enter the empty suffix at the join. Where a matching
  shift is available, compute the displacement as
  `(x >> (b - d)) & (m << d)` and subtract it from the base. This equals
  `((x >> b) & m) << d`. The checker verifies the common operand, literal
  shifts, mask, all targets and every suffix. Unsupported layouts keep
  BYTE dispatch. Here 35 of 36 sites use the stride and one retains BYTE.
* `Adder.PrefixMul` combines a constant high tag and a shifted masked
  index in one multiplication for short high-byte hash slices. An extra
  bit at position 128 supplies the tag. The proof bounds the low cross
  term below the slice, discards overflow, and checks exactly where
  masks and shifts can ignore the marker. The reference expansion is
  separately linked to the port. Applying the pass to every scalar
  frame exports the same graph as the decomposed proof.
* With simplification, `--hot 1 --cascade 1` also explores single fixed
  array loops up to 64 turns and 512 estimated nodes, with bounded
  constant-store forwarding. It compares linked size and exact trip
  cost with deployment charged at 200 gas/byte. The default limit stays
  four. The f-1 input uses bounded scalar specialization, so the wider
  array search gets **zero** credit for this result.

### Measured progression

These are cumulative development builds. Inlining, prefix reuse and
streaming first measured together. The rows do not isolate them from
one another. Each passed the 696-input comparison. Only the final row
is the new release candidate.

| Frozen output | Change | Bytes | key direct | key warm | Δ warm | KAT direct | KAT warm |
|---|---|---:|---:|---:|---:|---:|---:|
| packed | f-1 | 5,607 | 78,067 | 78,752 | — | 78,058 | 78,743 |
| x4 | Expand, stream and reuse prefixes, folding off | 23,261 | 72,243 | 72,928 | −5,824 | 72,230 | 72,915 |
| x5 | Fold constants | 23,328 | 72,016 | 72,701 | −227 | 72,003 | 72,688 |
| s7 | Stride dispatch and shared empty suffix | 23,712 | 71,278 | 71,963 | −738 | 71,265 | 71,950 |
| mul | Fuse high tags | 22,752 | 70,878 | 71,563 | −400 | 70,865 | 71,550 |
| fused | Share marker with index tests | 22,674 | 70,735 | 71,420 | −143 | 70,722 | 71,407 |
| low / final / release | Reuse low scratch | 22,658 | 70,637 | 71,322 | −98 | 70,624 | 71,309 |

| key0_0, direct | PR #69 | f-1 | f-1b | f-1b minus PR |
|---|---:|---:|---:|---:|
| Compute | 46,855 | 47,812 | 46,852 | −3 |
| Needed copies | 18,817 | 19,889 | 18,480 | −337 |
| Other copies | 577 | 2,654 | 783 | +206 |
| Branches and loops | 4,360 | 4,544 | 4,330 | −30 |
| Calls | 72 | 3,168 | 192 | +120 |
| **Total** | **70,681** | **78,067** | **70,637** | **−44** |

| key0_0 hash intervals | PR #69 | f-1 | f-1b | f-1b minus PR |
|---|---:|---:|---:|---:|
| Through first digest | 473 | 488 | 467 | −6 |
| Through FORS key | 21,364 | 22,553 | 21,053 | −311 |
| Three layer digests | 484 | 477 | 475 | −9 |
| Three sets of chains | 44,257 | 50,198 | 44,372 | +115 |
| Three leaf hashes and setup | 531 | 564 | 525 | −6 |
| Three authentication paths | 3,520 | 3,705 | 3,663 | +143 |
| After last hash | 52 | 82 | 82 | +30 |

The split and hash intervals partition the same execution. In `prof`,
JUMP fell from 382 to 125 and BYTE from 108 to 3. JUMPI stayed at 196.
Push gas fell from 18,407 to 16,569, stack shuffling from 5,546 to
3,333, control from 6,302 to 3,883 and memory from 4,926 to 4,459.
The 812 Keccaks still cost 35,664 gas.

### Differential results and limits

All 75 Foundry signature tests passed. Both references agree with
Adder on the 711 distinct common cases including ten reverts.
The extra `short.cd` reverts empty upstream (274 gas) and on Adder
(230 gas), while PR #69 returns a zero word (278 gas). Thus agreement
is **712/712 upstream and 711/712 handrolled**. ERC-7913 remains outside
the port. The 44-gas win on the two positive vectors does not extend
to the rejection-heavy corpus. Adder still evaluates all three layers.

| Reference on 711 calls | Its mean | Adder mean | Adder dearer | Largest loss | Adder cheaper | Largest saving |
|---|---:|---:|---:|---:|---:|---:|
| Upstream | 60,039 | 72,543 | 442 | 44,130 | 269 | 81,513 |
| Handrolled | 34,420 | 72,543 | 528 | 69,923 | 183 | 66 |

### Reproduce f-1b

Run from the repository root with the private f-1 and f-1b workspaces
and the watcher. `front.sh` uses the frame plan in `Expand.lean` and
checks the source through `Link`. `Auto.lean` exports the all-frame pass.
`m.sh` runs `compile.sh` with the options expanded below and measures
both positives. The earlier outputs are frozen snapshots of development
compilers, so use their hex files for the progression table.

```bash
export R="$PWD" H="$PWD/.context/heldout/lean-sphincs/f1b" D=/tmp/adder-dx/f1b
export W="$D/watch.pl" A="$R/target/release/adder" V="$R/target/release/evmrun"
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 RERUN_JOBS=4
perl "$W" endTest make test
perl "$W" endBuild make build
perl "$W" warmLean make lean
cd "$H"
source ./env
cmp ../Final.lean Final.lean
shasum -a 256 ../Final.lean Final.lean
watch planRelease "$A" cascade-plan out/packed.plan out/packed.hex 24576
bash front.sh
bash runfiles.sh Lit Checked Proof
watch auto "$L" -s 65536 --run Auto.lean
cmp "$D/auto.log" out/m.graph
cmp "$D/checkexport.log" out/m.graph
bash m.sh release
# Expanded compiler invocation inside m.sh and compile.sh
# "$A" lean out/m.graph out release --beam 2 --moves 3 --swap 3 --again 0 --shapes 0 \
#   --beam 1 --swap 6 --moves 5 --cascade 1 --runs 10000 --hot 1 --turn-jumps 1
for ext in hex ir facts plan; do
  cmp out/low.$ext out/final.$ext
  cmp out/final.$ext out/release.$ext
done
watch directCompare bash compare.sh up hr packed final
watch warmCompare bash warm.sh up hr packed final
watch historyDirect bash compare.sh x4 x5 s7 mul fused low
watch historyWarm bash warm.sh x4 x5 s7 mul fused low
watch releaseUp "$V" diff meter/inputs/up.hex out/release.hex 0 0 in:extended.txt each
watch releaseHr "$V" diff meter/inputs/hr.hex out/release.hex 0 0 in:extended.txt each
for n in up hr release; do
  watch "short$n" "$V" call "meter/inputs/$n.hex" "$(cat short.cd)"
done
watch erc "$V" call out/final.hex "$(cat meter/inputs/erc.cd)"
watch stretchesRelease "$V" stretches out/release.hex "$(cat meter/inputs/key.cd)" KECCAK256 1 178 179 379 380 385 386 586 587 592 593 793 794 812
ruby suite.rb
cmp out/release.hex suite/inputs/low.hex
watch vectors forge test --root suite --offline --match-test '^test_python_' -j 2
```

`compare.sh` runs `evmrun call` twice, `diff` on `cases.txt` and
`prof` and `split` on the key. `warm.sh` runs `forge test --offline -vv`
in the meter directory. To check the independent fixed-loop example,
`Wide.lean` fills 16 slots with the input plus the index, then returns
the first and last. Adder shrank it from 93 to 20 bytes and from 1,113 to
48 direct gas on 100/100 matching calls. `WideCert.runs` uses only
`[propext, Quot.sound]`. Changing the index literal 15 to 14 made the
kernel reject `flatOutcome`.

```bash
watch wide "$L" -o Wide.olean Wide.lean
watch widegraph "$L" --run WideGen.lean
watch widebase "$A" lean "$D/widegraph.log" out widebase --hot 1 --cascade 0 --runs 10000 --again 0 --shapes 0
watch widebuild "$A" lean "$D/widegraph.log" out wide --hot 1 --cascade 1 --runs 10000 --again 0 --shapes 0
watch widecmp "$V" diff out/widebase.hex out/wide.hex 1 100
watch widegen "$L" --run WideGen.lean structured WideCert out/wide.{hex,facts,plan,low} WideCert.lean
echo '#print axioms WideCert.runs' >> WideCert.lean
watch wideprove "$L" -s 65536 WideCert.lean
! watch wideBad "$L" WideBad.lean
```

### Certificate and tamper reproduction

The private harness splits source equality at frame boundaries and checks
the expanded node order separately. The certificate generator produced
4,030 occurrences of `decide +kernel` on 4,025 lines. To fit the memory budget,
`resplit.rb` replays the module split, interns common tails of literal
memory lists, factors each switch into a separate lemma and uses the
already checked `seq1` for one source body equality. The 13 certificate
modules contain 4,029 occurrences on 4,024 lines. The
generator and file split are outside the trust boundary. Lean checks
the declarations and their composition.

```bash
watch regen "$L" -s 65536 --run GenU.lean structured Cert out/final.{hex,ir,facts,plan} Reproduced.lean
cmp Cert.lean Reproduced.lean
ruby resplit.rb
bash runfiles.sh Base TablesA ApplyA BStates States BChecks TablesB ApplyB Rest
bash runfiles.sh UpperA UpperB UpperC EndProof Card
ruby audit.rb release
grep -c 'decide +kernel' Cert.lean
grep -oF 'decide +kernel' Cert.lean | wc -l
cat {Base,TablesA,ApplyA,BStates,States,BChecks,TablesB,ApplyB,Rest,UpperA,UpperB,UpperC,EndProof}.lean | grep -oF 'decide +kernel' | wc -l
watch replayFacts "$L" -s 65536 --run GenU.lean tamper-facts FactNeg Cert out/release.{hex,ir,facts} replay/FactNeg.lean
sed -i '' 's/^import Cert$/import EndProof/' replay/FactNeg.lean
watch replayByte "$L" -s 65536 --run GenU.lean tamper ByteNeg Cert out/release.{hex,ir,plan} replay/ByteNeg.lean
watch replayCalls "$L" -s 65536 --run GenU.lean tamper-calls CallNeg out/release.{hex,ir,plan} replay/CallNeg.lean return argument slots
for n in FactNeg ByteNeg CallNeg; do cmp "$n.lean" "replay/$n.lean"; done
ruby negsplit.rb
ruby cases.rb
bash runfiles.sh FactNeg NegByte Neg{0..8} LimitNeg BadDispatch BadSteps BadForest BadPaths
grep -c '= false' FactNeg.lean NegByte.lean Neg[0-8].lean Bad*.lean
grep -c '^example : refused' Neg2.lean
cd "$R"
perl "$W" endCheck make check CHECK_JOBS=2 LEAN_NUM_THREADS=2
```

`audit.rb` recovers the exact 22,658 bytes from the compiled declaration's
source literal, compares them with compiler and meter inputs, and reports
SHA-256 `2c0222da1d8d1ec88edb7fac0dbbc9e3fbc222fe750c6bf153438ed4d51ac5c7`.
The release rebuild also matched the plan, IR and facts byte for byte.

The audit reads both `Base.lean` (used by the proof) and `Cert.lean`
(before splitting) and also compares the Foundry suite input. The port,
reference snapshots, split certificates, mutants and meter are held out
locally. The repository contains the general compiler, proofs of the
new rules and their regression tests.

### What the checks establish

The source link checks that expanding the chosen frames preserves the
Lean port. The optimization proof compares the tagged product with its
reference expansion on the bytes that enter a hash. On the bytecode
side, the new `cway` case in `Check.lean` recognizes a scaled selector.
Without this rule, the checker cannot relate the earlier right shift and
larger mask in the emitted AND to the original selector. `Sound.lean`
proves the equality bit by bit. `Frame.lean` proves this step preserves
memory. The existing destination and path checks still apply to each case.
`make lean` prints only `[propext, Quot.sound]` for both `cway_next` and
`PrefixMul.run_den`. Eight stride and six tag negatives in `FactsTest.lean`
cover changed operands, masks, shifts, node order, stack order, witnesses,
tag alignment and slice length, alongside positive controls.

The execution statement is relative to Adder's EVM semantics and the
same abstract hash on both sides. It does not establish the cryptographic
security of the scheme, correctness of Keccak, equivalence to either
Solidity implementation on untested inputs, gas bounds, or deployment
behavior. The byte budget applies to the linked runtime. The early
`x1`, `x2` and `x3` attempts were refused at 215,533, 91,878 and
91,878 bytes. There is no execution gas result for those attempts.

### Watched release checks

The successful `make test` passed 175 Rust tests in 17.7 s (930 MiB
process, 1,633 MiB group). `make check CHECK_JOBS=2 LEAN_NUM_THREADS=2`
passed all six suites and four examples in 185.1 s (2,368 MiB process,
5,092 MiB group). The check used a warm build of `formal` and several
packages. The separate `make lean` took 29.0 s. The separate `lake build`
runs in `tests/{array,control,do,straight}/formal` and
`examples/math/formal` took 37.0, 19.4, 48.0, 17.3 and 24.0 s respectively.
The new code generation requires explicit cascade or source pass selection.
Default output policy stays unchanged, so the conditional `make rerun`
was skipped.

Development failures included intermediate build errors, bad proof
imports, a wrong sidecar for the unroll proof and failing tests for
the larger unroll limit. The test graph uses hexadecimal counts, and
the wider pass needed a correspondingly larger forwarding limit.
The final release build took 1.6 s, compiling the verifier took 24.2 s,
regenerating its certificate took 19.2 s and the Foundry signature suite
took 20.5 s. Times come from `/tmp/adder-dx/f1b/runs.txt`, excluding
queue time.

`Card.lean` checked the following statement with **only
`[propext, Quot.sound]`**.

```lean
theorem verified : ∀ (cd : Call), Runs cd runtime (Outcome.of (leanSphincs cd))
```

| Successful checks | Sum of watched seconds | Peak single process and job group, MiB |
|---|---:|---:|
| Source link, Final through Proof | 117.0 | 5,749 |
| 13 certificate modules, Base through EndProof | 1,084.8 | 5,742 |
| Universal theorem, Card | 0.7 | 1,359 |
| Artifact negatives | 494.0 | 2,687 |
| Two reader limits, LimitNeg | 1.0 | 1,305 |

These are sums of the successful module runs in the reproduction commands.
Some ran concurrently. Across all attempts the peak was 6,773 MiB for
one process and its job group, and 7,005 MiB across simultaneous watched
jobs. The maximum single process on successful attempts was 6,636 MiB.
No group limit fired.

All **2,850/2,850 artifact rejection assertions** passed. There are 2,849
scenarios because the crossed-slot join checks both alternatives.
The first three rows use the generator's tamper suites. The last four
change decoded instructions at the indicated positions and recheck
the local block against its witness. They do not require 2,787 complete
rebuilds. The reader limits, 14 rule negatives and independent unroll
proof rejection are additional checks.

| Negative check | Assertions passed |
|---|---:|
| Requirement jump and revert | 2 |
| Calls, table operand, return, memory and joins | 10 |
| Source refinement facts | 51 |
| Dispatch stores, shifts, masks, table and destinations | 231 |
| Suffix entry, constant and store width | 1,620 |
| FORS swaps, stores and fused multiplies | 848 |
| Authentication path swaps and stores | 88 |

Relative to `e26870d`, `git diff --numstat e26870d HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean`
reports only 26 additions in `Check.lean`. The three core files are unchanged.

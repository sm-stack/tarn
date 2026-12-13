# Finalized leanSPHINCS on Adder (f-1)

| Runtime | Bytes | key0_0 direct | key0_0 warm | KAT direct | KAT warm | Mean direct on 711 calls |
|---|---:|---:|---:|---:|---:|---:|
| Upstream `164608f` | 11,582 | 81,822 | 82,507 | 81,770 | 82,455 | 60,039 |
| PR #69 handrolled v4 | 23,198 | 70,681 | **71,366** | 70,668 | 71,353 | 34,420 |
| Adder, same final graph with `--cascade 0` | 7,436 | 96,016 | 96,701 | 96,068 | 96,753 | — |
| Adder, `--cascade 1`, full `Runs` | **5,607** | **78,067** | **78,752** | **78,058** | **78,743** | 79,316 |

**The 71,366 warm target remains open.** On the upstream key, Adder saves
3,755 gas against upstream and costs 7,386 more than handrolled. The final
compiler switch saves 17,949 gas and 1,829 bytes on the same graph. The
proved runtime leaves 18,969 bytes under the 24,576 byte EIP-170 limit.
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
probe reverts with empty bytes at 55 direct gas. This difference is outside
the common-interface corpus.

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

## How execution changed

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

## Proof and audit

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

## Reproduction in the held-out workspace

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

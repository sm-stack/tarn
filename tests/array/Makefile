# Functions that keep arrays in regions of memory: `sortUnique` (an
# insertion sort, its inner loop a function that stops, duplicates dropped
# into a second array), `layer` (a Merkle layer: an array hashed two words
# at a time into a new one), `batchInv` (the inverses of an array's words
# by one power, the power a function), `runMax` (a loop that stops, a
# store under a choice), `packRuns` (equal neighbours packed in place,
# a singleton zero rejected), `window` (a fixed frame), `tariff` and `score`
# (constant tables with and without an index test), `gates` (a leaf that takes
# the scratch address with no calldata hash to need it), `digest` and `tagged`
# (calldata slices with and without a word prefix), and three nested loops,
# `distribute`, `scanRows` (inner break and revert) and `twoPass` (mixed failures).
# `scaled` joins
# distinct arrays across a failing loop and `buckets` uses a temporary
# row in every turn. `sized` hands two arrays through the same functions, one
# of a literal length and one whose length only a test shows. The two precompile tests use the same region
# checker with word and calldata inputs. The array kernels use Lean's
# `Array Nat`, read by `plain_kernel` and held to Solidity written here
# (`baseline/`). The reader writes a node for each time an entry is named,
# a choice of arrays over a choice, and an array read by its old name
# after a loop that only reads it.
# A test of the reader of such functions (`DoArr.lean`, `ArrPlain.lean`),
# of the rules for regions (`formal/Tarn/Proof/Region.lean`, `ArrLoop.lean`,
# `carr` in `Check.lean`), of the bounds an entry is read or written
# under with no test of its index (`Facts.lean`, found by `src/bounds.rs`),
# of the upper check of a kernel that keeps arrays (`RefineArr.lean`) and
# of the generator for all of it (`GenArr.lean`), not an example.
#
# check   Lean proofs, tamper rejection, the EVM comparison and the cost
#         model.
# regen   rebuild the artifacts from the Lean sources.
# proofs  rewrite only the Lean files that prove them.

ROOT    := ../..
TARN   := $(ROOT)/target/release/tarn
EVMRUN  := $(ROOT)/target/release/evmrun
CALLS   := $(ROOT)/target/release/array-rs
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# sortUnique(uint256[]), layer(bytes32[]), batchInv(uint256[]),
# runMax(uint256[]), packRuns(uint256[]) and window(uint256[4])
SORT    := 54ab6f1c
LAYER   := 5be0e822
BATCH   := b9e82f1c
MAX     := 001b1f1c
PACK    := f9032d85
WINDOW  := d37837b6
SINGLE  := sort-unique layer batch-inv run-max pack-runs window tariff score digest tagged scaled buckets power sha shrink snapshot forkBuffer
NESTED  := distribute scan-rows two-pass
KERNELS := $(SINGLE) $(NESTED) filter-pair odd-totals sized gates
BASE    := baseline/out-r500/Array.sol
# The rules every variable-length kernel takes, each with a mutant refused.
EACH    := zeroOk newOk asegOk aforkValOk arevertOk aentryOk astepOk aexitOk alastOk "the hash of a region" "size: 32 times a length"
# A head with a counter, and a head bounded by its first test.
COUNTED := aforkOk
GUARD   := BZ BP GUARD firstExitOk
# An entry read or written with no test, and the bounds that pay for it,
# through a loop: every variable-length kernel.
BOUNDS  := fsegOk withinOk entryOwes roundOwes exitOwes
# A store under a choice and a loop that stops: `sortUnique`, `runMax`.
# The end of a turn is read again by `readOk` in `runMax`, and with its
# regions by `areadOk` in `sortUnique`, whose stop is tested a side at a
# time and whose store is made past both. A stop that is an ISZERO tells
# its path of the node under it (`flipOk`), in both.
CHOICE  := ctest "an address under a choice's test" "a word to store under a choice's test" "a store under a choice" aleaveOk signOf achooseOk flipOk
# A function, and the bounds it gives back: `sortUnique`, `batchInv`.
CALL    := aenterOk abackOk backOwes
# A second region after one whose length is no literal: `sortUnique`, `layer`, `packRuns`.
SECOND  := "the end of a region, where the next starts"
# The upper check, of every one: a node under the map, what a body keeps
# and leaves, whether it copies the call's data, the outputs, what is asked.
UPPER   := sentOk keepOkA endsOkA copyOkB wordsOkA
# A turn that can fail and a shared block reached by either short-circuit
# test. The next turn's bounds are checked on each side before they meet.
FAILING := "areadOk where sides meet" "roundOwes by side" addDown "arevertOk in a turn" aturn_fails reqsRanOkA
# A loop that fills a new array from the call's data, as one node and one
# CALLDATACOPY: `sortUnique`, `layer`, `runMax`, `packRuns`.
COPY    := ccopy copyOk
# A second array laid after one no loop has taken, whose size is 32 times
# the node it was made as long as: `layer`, `packRuns`.
SIZED   := csize
# The module, the Lean file and the tamper file of each kernel.
sort-unique  := Sort
layer        := Layer
batch-inv    := Batch
run-max      := Max
pack-runs    := Pack
window       := Window
tariff       := Tariff
score        := Score
gates        := Gates
distribute   := Distribute
scan-rows    := ScanRows
two-pass := TwoPass
digest       := Digest
tagged       := Tagged
filter-pair  := FilterPair
odd-totals   := OddTotals
scaled       := Scaled
buckets      := Buckets
power        := Power
sha          := Sha
shrink       := Shrink
snapshot     := Snapshot
forkBuffer   := ForkBuffer
sized        := Sized
PRECOMPILE   := callZero callOutLen callOutOff callInLen callInOff callAddr callGas callMissing callStatus callDrop aforkValOk
# The files of a kernel's code, as the generator takes them.
FILES    = ../artifacts/$(1).hex ../artifacts/$(1).facts ../artifacts/$(1).plan ../artifacts/$(1).low
TAMPERED = cd formal && $(GEN) $(1) tamper Arr.$($(1))Tamper Arr.$($(1))Artifact $(call FILES,$(1)) $($(1))Tamper.lean $(EACH) $(UPPER)

.PHONY: check lean tamper diff cost regen proofs tools

check: lean tamper diff cost rom nested slices workspace scoped precompiles versions sized compact optimization

# Build a project from source, including placement, revm selection and
# generation of the region proof for the winning nested-loop schedule.
.PHONY: optimization
optimization: tools variants
	cd optimization && ../$(TARN) build --no-verify
	grep -q 'pairStep' optimization/.tarn/out/mix.export.json
	cd optimization && ../$(TARN) build --proof-only

# Force each rewrite even when another candidate would win on gas.
# Rebuild the proof against the original kernel and execute the result.
.PHONY: variants
variants: tools lean
	mkdir -p out
	# Packing the only live ROM must still produce a region certificate.
	cd formal && $(EXPORT) tariff > ../out/tariff.graph
	$(TARN) __candidate out/tariff.graph out/packed --reduce-words 1
	grep -q '^REGIONS ' out/packed/code.plan
	test "$$(grep -c '^rom ' out/packed/code.ir)" = 0
	cd formal && $(GEN) tariff structured Packed ../out/packed/code.hex ../out/packed/code.facts \
	  ../out/packed/code.plan ../out/packed/code.low ../out/packed/Proof.lean
	cd formal && lake env lean ../out/packed/Proof.lean
	$(EVMRUN) diff baseline/out-r500/Rom.sol/Tariff.json out/packed/code.hex 1 5000 16b51928
	cd formal && lake build Arr.Optimizations Tarn.Gen.GenArr
	cd formal && lake env lean --run Optimizations.lean > ../out/updates.graph
	set -e; for mode in 1 2 3 4 32 34 forward reduce-words; do \
	  dir=out/updates-$$mode; \
	  case $$mode in [1-4]|32|34) flags="--expand $$mode";; *) flags="--$$mode 1";; esac; \
	  $(TARN) __candidate out/updates.graph $$dir --runs 200 --turns 8 --hot 1 \
	    --stride-bounds 1 --hot-body 0 --word-bounds 1 --static-entries 1 $$flags; \
	  case $$mode in \
	    32|34) grep -q '^THEN$$' $$dir/code.rewrite && grep -Eq "^SITE [0-9]+ $${mode#3} 4$$" $$dir/code.rewrite;; \
	    forward) grep -q ' forward ' $$dir/code.facts;; \
	    reduce-words) grep -q '^U 3722150d$$' $$dir/code.low; if grep -q '^wdiv ' $$dir/code.low; then exit 1; fi;; \
	    *) grep -Eq "^SITE [0-9]+ $$mode 4$$" $$dir/code.rewrite;; \
	  esac; \
	  (cd formal && lake env lean --run Optimizations.lean structured Updates \
	    ../$$dir/code.hex ../$$dir/code.facts ../$$dir/code.plan ../$$dir/code.low ../$$dir/Proof.lean \
	    && lake env lean ../$$dir/Proof.lean); \
	  $(EVMRUN) call $$dir/code.hex 00000000$$(printf "%064x" 34) \
	    | grep -E "^ret=$$(printf "%064x%064x" 142 8) gas=[0-9]+ err=none$$"; \
	done

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build
	cd baseline && forge build

lean:
	cd formal && lake build

# Each mutant is a check of the artifact with one thing wrong, the code
# and its table the artifact's: the generator keeps those the checker
# refuses, fails where a rule named here has none, and Lean's kernel
# refuses each again.
tamper-run: lean
	cd formal && lake env lean RelocationTamper.lean
	$(MAKE) -C $(ROOT) lean
	$(call TAMPERED,sort-unique) $(COUNTED) $(GUARD) reqsOkA $(BOUNDS) $(CHOICE) $(CALL) $(SECOND) $(COPY) rootOf swapOk areadOk
	$(call TAMPERED,layer) $(COUNTED) reqsOkA $(BOUNDS) $(SECOND) $(COPY) $(SIZED)
	$(call TAMPERED,batch-inv) $(COUNTED) reqsOkA $(BOUNDS) $(CALL) achooseOk
	$(call TAMPERED,run-max) $(COUNTED) reqsOkA $(BOUNDS) $(CHOICE) $(COPY) mergeOk readOk
	grep -qx INTO artifacts/pack-runs.plan
	grep -qx BLOCK artifacts/pack-runs.plan
	$(call TAMPERED,pack-runs) $(GUARD) firstHeld $(FAILING) $(BOUNDS) $(SECOND) $(COPY) $(SIZED) flipOk
	cd formal && $(GEN) window tamper Arr.WindowTamper Arr.WindowArtifact $(call FILES,window) WindowTamper.lean fixedCopy literalOffOk literalSizeOk copyOk
	grep -q "rewrite with a wrong mask" formal/WindowTamper.lean
	grep -q "rewrite dropping an overlapping OR operand" formal/WindowTamper.lean
	grep -q "rewrite across different moduli" formal/WindowTamper.lean
	cd formal && $(GEN) tariff tamper Arr.TariffTamper Arr.TariffArtifact $(call FILES,tariff) TariffTamper.lean imageOk lookupOk unchecked literal mask
	grep -q "wrong folded entry" formal/TariffTamper.lean
	grep -q "wrong folded length" formal/TariffTamper.lean
	cd formal && $(GEN) score tamper Arr.ScoreTamper Arr.ScoreArtifact $(call FILES,score) ScoreTamper.lean imageOk lookupOk unchecked guarded literal mask
	cd formal && $(GEN) gates tamper Arr.GatesTamper Arr.GatesArtifact $(call FILES,gates) GatesTamper.lean aenterOk abackOk cursorPassed
	cd formal && $(GEN) distribute tamper Arr.DistributeTamper Arr.DistributeArtifact $(call FILES,distribute) DistributeTamper.lean aentryOk astepOk aexitOk entryOwes withinOk
	cd formal && $(GEN) scan-rows tamper Arr.ScanRowsTamper Arr.ScanRowsArtifact $(call FILES,scan-rows) ScanRowsTamper.lean $(GUARD) nested reqsRanOkA "arevertOk in a turn" aturn_fails aleaveOk
	cd formal && $(GEN) two-pass tamper Arr.TwoPassTamper Arr.TwoPassArtifact $(call FILES,two-pass) TwoPassTamper.lean nestedOrder aturn_fails
	grep -q "a nested failure moved across another check" formal/TwoPassTamper.lean
	cd formal && $(GEN) digest tamper Arr.DigestTamper Arr.DigestArtifact $(call FILES,digest) DigestTamper.lean sliceOffset sliceLength sliceScratch
	cd formal && $(GEN) tagged tamper Arr.TaggedTamper Arr.TaggedArtifact $(call FILES,tagged) TaggedTamper.lean sliceOffset sliceLength sliceScratch sliceRegion slicePrefix
	cd formal && $(GEN) filter-pair tamper Arr.FilterPairTamper Arr.FilterPairArtifact $(call FILES,filter-pair) FilterPairTamper.lean aleaveOk aentryOk astepOk aexitOk
	cd formal && $(GEN) odd-totals tamper Arr.OddTotalsTamper Arr.OddTotalsArtifact $(call FILES,odd-totals) OddTotalsTamper.lean lengthViewOk regionSizeOk rangeSizeOk countedSizeOk tallyOk areadOk
	cd formal && $(GEN) scaled tamper Arr.ScaledTamper Arr.ScaledArtifact $(call FILES,scaled) ScaledTamper.lean newOk achooseOk reqsRanOkA aturn_fails
	cd formal && $(GEN) buckets tamper Arr.BucketsTamper Arr.BucketsArtifact $(call FILES,buckets) BucketsTamper.lean newOk aentryOk astepOk clearStore
	cd formal && $(GEN) power tamper Arr.PowerTamper Arr.PowerArtifact $(call FILES,power) PowerTamper.lean $(PRECOMPILE)
	cd formal && $(GEN) sha tamper Arr.ShaTamper Arr.ShaArtifact $(call FILES,sha) ShaTamper.lean $(PRECOMPILE)
	cd formal && $(GEN) shrink tamper Arr.ShrinkTamper Arr.ShrinkArtifact $(call FILES,shrink) ShrinkTamper.lean newOk maskedSizeOk
	cd formal && $(GEN) snapshot tamper Arr.SnapshotTamper Arr.SnapshotArtifact $(call FILES,snapshot) SnapshotTamper.lean newOk commonSize
	cd formal && $(GEN) forkBuffer tamper Arr.ForkBufferTamper Arr.ForkBufferArtifact $(call FILES,forkBuffer) ForkBufferTamper.lean newOk snapshotSource snapshotResult snapshotArray copyRoot copyChoice inheritedSize copyOrder copyDestination copyOpcode copyOverlap
	cd formal && $(GEN) sized tamper Arr.SizedTamper Arr.SizedArtifact $(call FILES,sized) SizedTamper.lean aentryOk astepOk aexitOk entryOwes roundOwes exitOwes withinOk $(CALL)
	grep -q "different snapshot" formal/SnapshotTamper.lean
	grep -q "suspended array" formal/ForkBufferTamper.lean
	grep -q "unrelated array argument" formal/ForkBufferTamper.lean
	grep -q "reversed array alternatives" formal/SnapshotTamper.lean
	grep -q "a saved entry at the next scratch word" formal/FilterPairTamper.lean
	cd formal && $(foreach k,$(KERNELS),lake env lean $($(k))Tamper.lean && ) true

# Calls laid out as the ABI lays out one array, and one whose array is said
# to be 2^32 words long, on which code and baseline revert alike.
diff: tools
	$(EVMRUN) diff $(BASE)/Window.json artifacts/window.hex 4 5000 $(WINDOW)
	mkdir -p out
	$(CALLS) sort 5000 > out/sort.txt
	$(CALLS) words 5000 > out/words.txt
	$(CALLS) long >> out/sort.txt
	$(CALLS) long >> out/words.txt
	$(EVMRUN) diff $(BASE)/SortUnique.json artifacts/sort-unique.hex 1 0 $(SORT) in:out/sort.txt
	$(EVMRUN) diff $(BASE)/SortUnique.json artifacts/sort-unique.hex 1 0 $(SORT) in:out/words.txt
	$(EVMRUN) diff $(BASE)/Layer.json artifacts/layer.hex 1 0 $(LAYER) in:out/words.txt
	$(EVMRUN) diff $(BASE)/BatchInv.json artifacts/batch-inv.hex 1 0 $(BATCH) in:out/words.txt
	$(EVMRUN) diff $(BASE)/RunMax.json artifacts/run-max.hex 1 0 $(MAX) in:out/words.txt
	$(EVMRUN) diff $(BASE)/RunMax.json artifacts/run-max.hex 1 0 $(MAX) in:out/sort.txt
	$(EVMRUN) diff $(BASE)/PackRuns.json artifacts/pack-runs.hex 1 0 $(PACK) in:out/sort.txt
	$(EVMRUN) diff $(BASE)/PackRuns.json artifacts/pack-runs.hex 1 0 $(PACK) in:out/words.txt

# `batchInv`'s costlier path multiplies on every turn of its power, which
# no exponent's bits ask of it here: `path:any`.
cost: diff
	$(EVMRUN) cost artifacts/window.hex artifacts/window.gas 4 1000 $(WINDOW)
	$(EVMRUN) cost artifacts/sort-unique.hex artifacts/sort-unique.gas 1 0 $(SORT) in:out/sort.txt
	$(EVMRUN) cost artifacts/layer.hex artifacts/layer.gas 1 0 $(LAYER) in:out/words.txt
	$(EVMRUN) cost artifacts/batch-inv.hex artifacts/batch-inv.gas 1 0 $(BATCH) in:out/words.txt path:any
	$(EVMRUN) cost artifacts/run-max.hex artifacts/run-max.gas 1 0 $(MAX) in:out/words.txt
	$(EVMRUN) cost artifacts/pack-runs.hex artifacts/pack-runs.gas 1 0 $(PACK) in:out/sort.txt

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Arr.Functions Arr.Rom Arr.Nested Arr.Slices Arr.Workspace Arr.Scoped Arr.Precompiles Arr.Versions Arr.Resize Arr.Sized Arr.Leaf
	cd formal && for k in $(KERNELS) compact; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in $(SINGLE); do $(TARN) lean out/$$k.graph artifacts $$k || exit 1; done
	for k in $(NESTED); do $(TARN) lean out/$$k.graph artifacts $$k --shapes 0 --beam 3 --again 0 || exit 1; done
	$(TARN) lean out/filter-pair.graph artifacts filter-pair --shapes 0 --beam 4 --again 0 --moves 3 --swap 6 --places 16 --turn-jumps 1 --hot 1
	$(TARN) lean out/odd-totals.graph artifacts odd-totals --shapes 0 --beam 10 --again 1 --swap 6
	$(TARN) lean out/sized.graph artifacts sized --hot 1
	$(TARN) lean out/compact.graph artifacts compact --shapes 0 --beam 3 --again 0 --swap 6 --places 9
	$(TARN) lean out/gates.graph artifacts gates --objects 1
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Arr.Functions Arr.Rom Arr.Nested Arr.Slices Arr.Workspace Arr.Scoped Arr.Precompiles Arr.Versions Arr.Resize Arr.Sized Arr.Leaf
	cd formal && $(GEN) compact buffer Arr.CompactArtifact Arr.CompactLayout ../artifacts/compact.hex ../artifacts/compact.plan Arr/CompactLayout.lean Arr/CompactArtifact.lean
	cd formal && $(foreach k,$(KERNELS),$(GEN) $(k) structured Arr.$($(k))Artifact $(call FILES,$(k)) Arr/$($(k))Artifact.lean && ) true

# Both ROM paths and the table used only by the constant folder.
.PHONY: rom
rom: tools
	mkdir -p out
	grep -Eq 'mask:.*literal:|literal:.*mask:' artifacts/tariff.facts
	test "$$(grep -c '^rom ' artifacts/tariff.ir)" = 1
	test -s artifacts/tariff.rewrite
	grep -q '^rom .* 0$$' artifacts/score.ir
	grep -q '^rom .* 1$$' artifacts/score.ir
	test "$$(grep -c '^theorem image' formal/Arr/ScoreArtifact.lean)" = 1
	$(EVMRUN) diff baseline/out-r500/Rom.sol/Tariff.json artifacts/tariff.hex 1 5000 16b51928
	$(EVMRUN) cost artifacts/tariff.hex artifacts/tariff.gas 1 5000 16b51928
	perl -e 'for my $$i (0..8) { for (0..7) { printf "%064x%064x\n", $$i, $$_; print "f"x62, sprintf("%02x%064x\n", 255-$$i, $$_) } }' > out/windows.txt
	$(EVMRUN) diff baseline/out-r500/Rom.sol/Score.json artifacts/score.hex 2 5000 b445e7a1 in:out/windows.txt
	$(EVMRUN) cost artifacts/score.hex artifacts/score.gas 2 5000 b445e7a1 in:out/windows.txt
	# The loop and its leaf each take a word past their own: the cursor.
	grep -q '^LOOP 1 1 4 ' artifacts/gates.plan
	grep -Eq '^FN 0 [0-9]+ 2 1$$' artifacts/gates.plan
	$(EVMRUN) diff baseline/out-r500/Rom.sol/Gates.json artifacts/gates.hex 1 5000 3d783d7b
	$(EVMRUN) cost artifacts/gates.hex artifacts/gates.gas 1 5000 3d783d7b

# Every triangular size, the first invalid size, wrapping additions,
# early and late failures, empty rows and re-entry after a short row.
.PHONY: nested
nested: tools
	mkdir -p out
	test "$$(grep -c '^LOOP ' artifacts/distribute.plan)" = 2
	test "$$(grep -c '^BG 1 ' artifacts/distribute.facts)" = 2
	grep -q '^Q ran:' artifacts/scan-rows.low
	grep -q '^GUARD ' artifacts/scan-rows.plan
	perl -MDigest::SHA=sha256_hex -e 'for (0..3001) { print sha256_hex($$_), sprintf("%064x", $$_%17),"\n" } print "f"x64, sprintf("%064x", 15),"\n","f"x128,"\n"' >out/payments.txt
	perl -e 'for (0..32) { printf "%064x%064x\n", (8<<32)+4294967295, 1<<$$_ } for my $$w (0..9) { for (0..8) { printf "%064x%064x\n", ($$w<<32)+((1<<$$_)-1)*0x01010101,0 } }' >out/rows.txt
	$(EVMRUN) diff baseline/out-r500/Nested.sol/Distribute.json artifacts/distribute.hex 2 0 7625391a in:out/payments.txt
	$(EVMRUN) cost artifacts/distribute.hex artifacts/distribute.gas 2 0 7625391a in:out/payments.txt
	$(EVMRUN) diff baseline/out-r500/Nested.sol/ScanRows.json artifacts/scan-rows.hex 2 3000 006f1b78 in:out/rows.txt
	$(EVMRUN) cost artifacts/scan-rows.hex artifacts/scan-rows.gas 2 3000 006f1b78 in:out/rows.txt
	perl -e 'printf "%064x\n", $$_ for 0..31' >out/flags.txt
	$(EVMRUN) diff baseline/out-r500/Nested.sol/TwoPass.json artifacts/two-pass.hex 1 0 7268c261 in:out/flags.txt
	$(EVMRUN) cost artifacts/two-pass.hex artifacts/two-pass.gas 1 0 7268c261 in:out/flags.txt

# Byte windows including high offsets, short inputs and zero lengths.
.PHONY: slices
slices: tools
	mkdir -p out
	perl -e 'for my $$o (0, 4, 35, 67, 68, 99, 100, 101) { for (0..127) { printf "%064x%064x\n", $$o, $$_ } } for (0..127) { print "f"x64, sprintf("%064x\n", $$_) }' >out/slices.txt
	perl -MDigest::SHA=sha256_hex -ne 'print sha256_hex($$.), $$_' out/slices.txt >out/tags.txt
	$(EVMRUN) diff baseline/out-r500/Slices.sol/Digest.json artifacts/digest.hex 2 3000 2d17d96c in:out/slices.txt
	$(EVMRUN) cost artifacts/digest.hex artifacts/digest.gas 2 3000 2d17d96c in:out/slices.txt
	$(EVMRUN) diff baseline/out-r500/Slices.sol/Tagged.json artifacts/tagged.hex 3 3000 35896b06 in:out/tags.txt
	$(EVMRUN) cost artifacts/tagged.hex artifacts/tagged.gas 3 3000 35896b06 in:out/tags.txt

# The filter spills in the inner loop. The prefix totals exercise a
# length-only alias and a derived allocation.
.PHONY: workspace
workspace: tools
	mkdir -p out
	$(EVMRUN) diff baseline/out-r500/Workspace.sol/OddTotals.json artifacts/odd-totals.hex 8 1000 3e09a0d0
	$(EVMRUN) cost artifacts/odd-totals.hex artifacts/odd-totals.gas 8 1000 3e09a0d0 path:any
	perl -e 'for my $$i (1..8) { for my $$s (0..7) { print join("", map { sprintf("%064x", $$_ == $$i ? 0 : $$_+1+$$s) } 0..16),"\n" } }' > out/stop.txt
	$(EVMRUN) diff baseline/out-r500/Workspace.sol/FilterPair.json artifacts/filter-pair.hex 17 1000 072310f6 in:out/stop.txt
	$(EVMRUN) cost artifacts/filter-pair.hex artifacts/filter-pair.gas 17 1000 072310f6 in:out/stop.txt path:any

.PHONY: scoped
scoped: tools
	mkdir -p out
	perl -e 'for my $$n (0..9) { for my $$k (0..99) { print join("",map { sprintf("%064x", $$_) } $$n, map { $$k < 8 && $$k == $$_ ? 0 : $$k + $$_ + 1 } 0..7),"\n" } }' > out/scoped.txt
	# On either side of the join only the selected region is hashed.
	# Use a fresh layout so a change in scheduling is exercised by check.
	cd formal && $(EXPORT) scaled > ../out/scaled.graph
	$(TARN) lean out/scaled.graph out scaled --shapes 0 --again 0 --beam 3
	for n in 0 2; do \
	  data=$$(printf 'f8db3cf2%064x%064x%064x' $$n 4 5); \
	  $(EVMRUN) trace out/scaled.hex $$data > out/scaled-$$n.trace || exit 1; \
	  test "$$(grep -c ' KECCAK256 ' out/scaled-$$n.trace)" = 1 || exit 1; \
	  grep -q ' RETURN ' out/scaled-$$n.trace || exit 1; \
	done
	$(EVMRUN) diff baseline/out-r500/Scoped.sol/Scaled.json out/scaled.hex 0 0 f8db3cf2 in:out/scoped.txt
	$(EVMRUN) diff baseline/out-r500/Scoped.sol/Scaled.json artifacts/scaled.hex 0 0 f8db3cf2 in:out/scoped.txt
	$(EVMRUN) cost artifacts/scaled.hex artifacts/scaled.gas 0 0 f8db3cf2 in:out/scoped.txt path:any
	$(EVMRUN) diff baseline/out-r500/Scoped.sol/Buckets.json artifacts/buckets.hex 0 0 ae307777 in:out/scoped.txt
	$(EVMRUN) cost artifacts/buckets.hex artifacts/buckets.gas 0 0 ae307777 in:out/scoped.txt path:any

.PHONY: precompiles
precompiles: tools
	$(EVMRUN) diff baseline/out-r500/Precompiles.sol/Power.json artifacts/power.hex 3 1000 38caf90b each
	$(EVMRUN) cost artifacts/power.hex artifacts/power.gas 3 1000 38caf90b
	$(EVMRUN) diff baseline/out-r500/Precompiles.sol/Sha.json artifacts/sha.hex 2 1000 2d17d96c each
	$(EVMRUN) diff baseline/out-r500/Precompiles.sol/Sha.json artifacts/sha.hex 2 1000 2d17d96c cap:0:68 each
	$(EVMRUN) cost artifacts/sha.hex artifacts/sha.gas 2 1000 2d17d96c

.PHONY: versions
versions: tools
	mkdir -p out
	perl -e 'for my $$x (0..31) { for my $$i (0..5) { for (0,1) { printf "%064x%064x%064x%064x\n", $$x, 42, $$i, $$_ } } }' > out/versions.txt
	$(EVMRUN) diff baseline/out-r500/Versions.sol/Shrink.json artifacts/shrink.hex 2 1000 efab6938
	$(EVMRUN) cost artifacts/shrink.hex artifacts/shrink.gas 2 1000 efab6938
	$(EVMRUN) diff baseline/out-r500/Versions.sol/Snapshot.json artifacts/snapshot.hex 4 1000 e9edd5ed in:out/versions.txt
	$(EVMRUN) cost artifacts/snapshot.hex artifacts/snapshot.gas 4 1000 e9edd5ed in:out/versions.txt path:any
	$(EVMRUN) diff baseline/out-r500/Versions.sol/ForkBuffer.json artifacts/forkBuffer.hex 3 1000 e2756227
	$(EVMRUN) cost artifacts/forkBuffer.hex artifacts/forkBuffer.gas 3 1000 e2756227 path:any

# No access tests its index: the facts show each one. A random length is
# wrong most of the time, so half of the calls listed have the right one.
.PHONY: sized
sized: tools
	mkdir -p out
	test "$$(grep '^BG ' artifacts/sized.facts | sort -u | wc -l)" -eq 6
	perl -e 'for my $$k (0..249) { for my $$n (40,104,39,41) { print join("", map { sprintf("%064x", $$_) } $$n, $$k, map { $$_ * $$k } 1..40), "\n" } }' > out/sized.txt
	$(EVMRUN) diff baseline/out-r500/Sized.sol/Sized.json artifacts/sized.hex 42 5000 6f33de2c in:out/sized.txt
	$(EVMRUN) cost artifacts/sized.hex artifacts/sized.gas 42 1000 6f33de2c in:out/sized.txt

.PHONY: compact
compact: tools
	grep -Fxq "def code := bytesOf 199 0x$$(cat artifacts/compact.hex)" formal/Arr/CompactLayout.lean
	$(EVMRUN) diff baseline/out-r500/Resize.sol/Compact.json artifacts/compact.hex 1 1000 4d1bade2
	$(EVMRUN) cost artifacts/compact.hex artifacts/compact.gas 1 1000 4d1bade2

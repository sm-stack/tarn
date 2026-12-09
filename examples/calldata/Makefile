# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
INPUTS  := $(ROOT)/target/release/calldata-rs
OUT     := baseline/out-r500/Calldata.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
KERNELS := sum-build sum sum-checked horner horner-checked peek
# sum(uint256[])
SUM     := 0194db8e
# horner(uint256,uint256[])
HORNER  := e9aa1ef4
# peek(uint256)
PEEK    := 7861d269

.PHONY: check lean tamper diff cost regen proofs tools harness

check: lean tamper diff cost

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy must be refused: of the straight-line code that reads
# the call, by the lower check; of the facts about each loop and each read,
# by the upper one; and of each loop's entry, turn and exit, by the lower.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) peek tamper Calldata.PeekTamper Calldata.PeekArtifact ../artifacts/peek.hex ../artifacts/peek.ir ../artifacts/peek.plan PeekTamper.lean
	cd formal && $(GEN) sum-build tamper-facts Calldata.SumBuildFactsTamper Calldata.SumBuildArtifact ../artifacts/sum-build.hex ../artifacts/sum-build.ir ../artifacts/sum-build.facts ../artifacts/sum-build.plan SumBuildFactsTamper.lean
	cd formal && $(GEN) sum-$$(cat ../artifacts/sum.form) tamper-facts Calldata.SumFactsTamper Calldata.SumArtifact ../artifacts/sum.hex ../artifacts/sum.ir ../artifacts/sum.facts ../artifacts/sum.plan SumFactsTamper.lean
	cd formal && $(GEN) sum-checked-$$(cat ../artifacts/sum-checked.form) tamper-facts Calldata.SumCheckedFactsTamper Calldata.SumCheckedArtifact ../artifacts/sum-checked.hex ../artifacts/sum-checked.ir ../artifacts/sum-checked.facts ../artifacts/sum-checked.plan SumCheckedFactsTamper.lean
	cd formal && $(GEN) horner-$$(cat ../artifacts/horner.form) tamper-facts Calldata.HornerFactsTamper Calldata.HornerArtifact ../artifacts/horner.hex ../artifacts/horner.ir ../artifacts/horner.facts ../artifacts/horner.plan HornerFactsTamper.lean
	cd formal && $(GEN) horner-checked-$$(cat ../artifacts/horner-checked.form) tamper-facts Calldata.HornerCheckedFactsTamper Calldata.HornerCheckedArtifact ../artifacts/horner-checked.hex ../artifacts/horner-checked.ir ../artifacts/horner-checked.facts ../artifacts/horner-checked.plan HornerCheckedFactsTamper.lean
	cd formal && for m in Peek SumBuildFacts SumFacts SumCheckedFacts HornerFacts HornerCheckedFacts; do lake env lean $${m}Tamper.lean || exit 1; done
	grep -q "a CALLDATASIZE turned into CALLVALUE" formal/PeekTamper.lean
	grep -q "a component kept as a word" formal/HornerFactsTamper.lean
	grep -q "a calldata word read said to be another source node" formal/SumFactsTamper.lean
	grep -q "a number added said to make the node the source makes a step before" formal/SumFactsTamper.lean

# Random words are no array, so calls laid out as Solidity's ABI lays an
# array out go first, each with the answer.
# The optimizer's cost model beside revm. `adder` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's. The calls are arrays of many lengths, so each loop takes a turn in
# some.
cost: diff
	mkdir -p out
	$(INPUTS) sum 5000 > out/sum.txt
	$(INPUTS) horner 5000 > out/horner.txt
	for k in sum-build sum sum-checked; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 1 0 $(SUM) in:out/sum.txt || exit 1; done
	for k in horner horner-checked; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 2 0 $(HORNER) in:out/horner.txt || exit 1; done
	$(EVMRUN) cost artifacts/peek.hex artifacts/peek.gas 1 1000 $(PEEK) cap:0:3

diff: tools harness
	mkdir -p out
	$(INPUTS) sum 5000 > out/sum.txt
	$(INPUTS) sum 5000 bad > out/sum-bad.txt
	$(INPUTS) horner 5000 > out/horner.txt
	$(INPUTS) horner 5000 bad > out/horner-bad.txt
	# Without Solidity's checks: on calls Solidity accepts.
	$(EVMRUN) diff $(OUT)/Sum.json artifacts/sum-build.hex 1 0 $(SUM) in:out/sum.txt
	$(EVMRUN) diff $(OUT)/Sum.json artifacts/sum.hex 1 0 $(SUM) in:out/sum.txt
	$(EVMRUN) diff $(OUT)/Horner.json artifacts/horner.hex 2 0 $(HORNER) in:out/horner.txt
	# With them: on those, on calls Solidity refuses, on random words, and
	# where a value is sent.
	$(EVMRUN) diff $(OUT)/Sum.json artifacts/sum-checked.hex 1 0 $(SUM) in:out/sum.txt
	$(EVMRUN) diff $(OUT)/Sum.json artifacts/sum-checked.hex 1 5000 $(SUM) in:out/sum-bad.txt
	$(EVMRUN) diff $(OUT)/Horner.json artifacts/horner-checked.hex 2 0 $(HORNER) in:out/horner.txt
	$(EVMRUN) diff $(OUT)/Horner.json artifacts/horner-checked.hex 2 5000 $(HORNER) in:out/horner-bad.txt
	cut -d' ' -f1 out/sum.txt > out/sum-calls.txt
	cut -d' ' -f1 out/horner.txt > out/horner-calls.txt
	$(EVMRUN) diff $(OUT)/Sum.json artifacts/sum-checked.hex 1 0 $(SUM) in:out/sum-calls.txt value:1
	$(EVMRUN) diff $(OUT)/Horner.json artifacts/horner-checked.hex 2 0 $(HORNER) in:out/horner-calls.txt value:1
	# The call's own numbers: the word is read inside the data and past its
	# end, and a value is sent or not.
	$(EVMRUN) diff $(OUT)/Peek.json artifacts/peek.hex 1 5000 $(PEEK) cap:0:3
	$(EVMRUN) diff $(OUT)/Peek.json artifacts/peek.hex 1 5000 $(PEEK) value:12345

# The kernels whose loop may be taken several turns at a time: each is read
# as written and 4 turns at a time, both are laid out, and the cheaper
# is kept by gas at $(TURNS) turns over the calls expected plus 200 a byte.
# `<name>.form` says which, for the proof to be written against.
LOOPS   := sum sum-checked horner horner-checked
TURNS   := 16

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Calldata.Build Calldata.Sum Calldata.Horner Calldata.Peek
	cd formal && for k in $(KERNELS); do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	cd formal && for k in $(LOOPS); do for f in by4; do $(EXPORT) $$k-$$f > ../out/$$k-$$f.graph || exit 1; done; done
	for k in $(filter-out $(LOOPS),$(KERNELS)); do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	for k in $(LOOPS); do $(ADDER) lean out/$$k.graph artifacts $$k --as by1 --form by4=out/$$k-by4.graph --turns $(TURNS) || exit 1; done
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Calldata.Build Calldata.Sum Calldata.Horner Calldata.Peek
	cd formal && $(GEN) sum-build structured Calldata.SumBuildArtifact ../artifacts/sum-build.hex ../artifacts/sum-build.ir ../artifacts/sum-build.facts ../artifacts/sum-build.plan Calldata/SumBuildArtifact.lean
	cd formal && $(GEN) sum-$$(cat ../artifacts/sum.form) structured Calldata.SumArtifact ../artifacts/sum.hex ../artifacts/sum.ir ../artifacts/sum.facts ../artifacts/sum.plan Calldata/SumArtifact.lean
	cd formal && $(GEN) sum-checked-$$(cat ../artifacts/sum-checked.form) structured Calldata.SumCheckedArtifact ../artifacts/sum-checked.hex ../artifacts/sum-checked.ir ../artifacts/sum-checked.facts ../artifacts/sum-checked.plan Calldata/SumCheckedArtifact.lean
	cd formal && $(GEN) horner-$$(cat ../artifacts/horner.form) structured Calldata.HornerArtifact ../artifacts/horner.hex ../artifacts/horner.ir ../artifacts/horner.facts ../artifacts/horner.plan Calldata/HornerArtifact.lean
	cd formal && $(GEN) horner-checked-$$(cat ../artifacts/horner-checked.form) structured Calldata.HornerCheckedArtifact ../artifacts/horner-checked.hex ../artifacts/horner-checked.ir ../artifacts/horner-checked.facts ../artifacts/horner-checked.plan Calldata/HornerCheckedArtifact.lean
	cd formal && $(GEN) peek structured Calldata.PeekArtifact ../artifacts/peek.hex ../artifacts/peek.ir ../artifacts/peek.facts ../artifacts/peek.plan Calldata/PeekArtifact.lean

# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.
# gas     gas by depth, beside Solady's and OpenZeppelin's.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
PATHS   := $(ROOT)/target/release/merkle-rs
OUT     := baseline/out-r500/Merkle.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
KERNELS := verify verify-checked pair verify-at step-at
# verify(bytes32[],bytes32,bytes32)
VERIFY  := 5a9a49c7
# pair(bytes32,bytes32)
PAIR    := ed528d1b
# verifyAt(bytes32[],bytes32,bytes32,uint256)
AT      := 68b03208
# stepAt(bytes32,bytes32,uint256)
STEP    := 812a40ec

.PHONY: check lean tamper diff cost gas regen proofs tools harness

check: lean tamper diff cost

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy must be refused: of the straight-line code that
# hashes, by the lower check; of the facts about the loop, its reads and its
# hash, by the upper one; and of the loop's entry, turn and exit, by the lower.
# A store at a place a bit chooses has cases only its rule refuses, the code
# and the kernel of words agreeing up to it: with a comparison for the bit
# (`pair`) and with the lowest bit of an index (`step-at`).
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) pair tamper Merkle.PairTamper Merkle.PairArtifact ../artifacts/pair.hex ../artifacts/pair.ir ../artifacts/pair.plan PairTamper.lean
	cd formal && $(GEN) pair tamper-facts Merkle.PairFactsTamper Merkle.PairArtifact ../artifacts/pair.hex ../artifacts/pair.ir ../artifacts/pair.facts PairFactsTamper.lean
	cd formal && $(GEN) verify-$$(cat ../artifacts/verify.form) tamper-facts Merkle.VerifyFactsTamper Merkle.VerifyArtifact ../artifacts/verify.hex ../artifacts/verify.ir ../artifacts/verify.facts ../artifacts/verify.plan VerifyFactsTamper.lean
	cd formal && $(GEN) verify-checked-$$(cat ../artifacts/verify-checked.form) tamper-facts Merkle.VerifyCheckedFactsTamper Merkle.VerifyCheckedArtifact ../artifacts/verify-checked.hex ../artifacts/verify-checked.ir ../artifacts/verify-checked.facts ../artifacts/verify-checked.plan VerifyCheckedFactsTamper.lean
	cd formal && $(GEN) step-at tamper Merkle.StepAtTamper Merkle.StepAtArtifact ../artifacts/step-at.hex ../artifacts/step-at.ir ../artifacts/step-at.plan StepAtTamper.lean
	cd formal && $(GEN) verify-at-$$(cat ../artifacts/verify-at.form) tamper-facts Merkle.VerifyAtFactsTamper Merkle.VerifyAtArtifact ../artifacts/verify-at.hex ../artifacts/verify-at.ir ../artifacts/verify-at.facts ../artifacts/verify-at.plan VerifyAtFactsTamper.lean
	cd formal && for m in Pair PairFacts VerifyFacts VerifyCheckedFacts StepAt VerifyAtFacts; do lake env lean $${m}Tamper.lean || exit 1; done
	for f in Pair StepAt; do for what in "a store at a place a bit shifted by another number chooses" \
	  "a store at a place chosen by a word that is no bit" "the two words a store at a chosen place leaves, exchanged"; do \
	  grep -q "$$what" formal/$${f}Tamper.lean || exit 1; done; done
	grep -q "a hash over another length of memory" formal/PairTamper.lean
	grep -q "a word of a hash stored in another place" formal/PairTamper.lean
	grep -q "a hash said to be another source node" formal/VerifyFactsTamper.lean
	grep -q "a number added said to make the node the source makes a step before" formal/VerifyFactsTamper.lean

# The optimizer's cost model beside revm. `adder` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's. The paths are of every depth up to 40.
cost: diff
	mkdir -p out
	$(PATHS) paths 5000 > out/paths.txt
	$(PATHS) paths-at 5000 > out/paths-at.txt
	for k in verify verify-checked; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 3 0 $(VERIFY) in:out/paths.txt || exit 1; done
	$(EVMRUN) cost artifacts/verify-at.hex artifacts/verify-at.gas 4 0 $(AT) in:out/paths-at.txt
	$(EVMRUN) cost artifacts/pair.hex artifacts/pair.gas 2 1000 $(PAIR)
	$(EVMRUN) cost artifacts/step-at.hex artifacts/step-at.gas 3 1000 $(STEP)

# Random words are no path that leads anywhere, so paths of every depth up
# to 40 go first, most of them leading to their root.
diff: tools harness
	mkdir -p out
	$(PATHS) paths 5000 > out/paths.txt
	$(PATHS) paths 5000 bad > out/paths-bad.txt
	# Without Solidity's checks: on calls Solidity accepts.
	$(EVMRUN) diff $(OUT)/Solady.json artifacts/verify.hex 3 0 $(VERIFY) in:out/paths.txt
	$(EVMRUN) diff $(OUT)/OpenZeppelin.json artifacts/verify.hex 3 0 $(VERIFY) in:out/paths.txt
	# With them: on those, on calls Solidity refuses, on random words, and
	# where a value is sent.
	$(EVMRUN) diff $(OUT)/Solady.json artifacts/verify-checked.hex 3 0 $(VERIFY) in:out/paths.txt
	$(EVMRUN) diff $(OUT)/Solady.json artifacts/verify-checked.hex 3 5000 $(VERIFY) in:out/paths-bad.txt
	$(EVMRUN) diff $(OUT)/OpenZeppelin.json artifacts/verify-checked.hex 3 5000 $(VERIFY) in:out/paths-bad.txt
	cut -d' ' -f1 out/paths.txt > out/paths-calls.txt
	$(EVMRUN) diff $(OUT)/Solady.json artifacts/verify-checked.hex 3 0 $(VERIFY) in:out/paths-calls.txt value:1
	# One step, on any two words: the hash is Keccak-256 of the smaller, then the larger.
	$(EVMRUN) diff $(OUT)/Pair.json artifacts/pair.hex 2 5000 $(PAIR)
	# By the place of the leaf: paths with an index of every size, a quarter
	# of them not leading to the root; and one level on any three words.
	$(PATHS) paths-at 5000 > out/paths-at.txt
	$(EVMRUN) diff $(OUT)/Indexed.json artifacts/verify-at.hex 4 0 $(AT) in:out/paths-at.txt
	$(EVMRUN) diff $(OUT)/Indexed.json artifacts/step-at.hex 3 5000 $(STEP)
	$(EVMRUN) diff $(OUT)/Indexed.json artifacts/step-at.hex 3 5000 $(STEP) cap:2:4

# One path of each depth, on all four.
gas: tools harness
	@echo "depth solady openzeppelin verify verify-checked"
	@for d in 0 1 8 16 32; do c=$(VERIFY)$$($(PATHS) path $$d); \
	  echo "$$d $$($(EVMRUN) gas $(OUT)/Solady.json $$c) $$($(EVMRUN) gas $(OUT)/OpenZeppelin.json $$c) $$($(EVMRUN) gas artifacts/verify.hex $$c) $$($(EVMRUN) gas artifacts/verify-checked.hex $$c)"; done
	@echo "depth solidity verify-at"
	@for d in 0 1 8 16 32; do c=$(AT)$$($(PATHS) path-at $$d); \
	  echo "$$d $$($(EVMRUN) gas $(OUT)/Indexed.json $$c) $$($(EVMRUN) gas artifacts/verify-at.hex $$c)"; done

# The kernels whose loop may be taken several turns at a time: each is read
# as written and 4 and 8 turns at a time, all are laid out, and the cheapest
# is kept by gas at $(TURNS) turns over the calls expected plus 200 a byte.
# `<name>.form` says which, for the proof to be written against.
LOOPS   := verify verify-checked verify-at
TURNS   := 16

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Merkle.Verify
	cd formal && for k in $(KERNELS); do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	cd formal && for k in $(LOOPS); do for f in by4 by8; do $(EXPORT) $$k-$$f > ../out/$$k-$$f.graph || exit 1; done; done
	for k in $(filter-out $(LOOPS),$(KERNELS)); do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	for k in $(LOOPS); do $(ADDER) lean out/$$k.graph artifacts $$k --as by1 --form by4=out/$$k-by4.graph --form by8=out/$$k-by8.graph --turns $(TURNS) || exit 1; done
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Merkle.Verify
	cd formal && $(GEN) verify-$$(cat ../artifacts/verify.form) structured Merkle.VerifyArtifact ../artifacts/verify.hex ../artifacts/verify.ir ../artifacts/verify.facts ../artifacts/verify.plan Merkle/VerifyArtifact.lean
	cd formal && $(GEN) verify-checked-$$(cat ../artifacts/verify-checked.form) structured Merkle.VerifyCheckedArtifact ../artifacts/verify-checked.hex ../artifacts/verify-checked.ir ../artifacts/verify-checked.facts ../artifacts/verify-checked.plan Merkle/VerifyCheckedArtifact.lean
	cd formal && $(GEN) pair structured Merkle.PairArtifact ../artifacts/pair.hex ../artifacts/pair.ir ../artifacts/pair.facts ../artifacts/pair.plan Merkle/PairArtifact.lean
	cd formal && $(GEN) verify-at-$$(cat ../artifacts/verify-at.form) structured Merkle.VerifyAtArtifact ../artifacts/verify-at.hex ../artifacts/verify-at.ir ../artifacts/verify-at.facts ../artifacts/verify-at.plan Merkle/VerifyAtArtifact.lean
	cd formal && $(GEN) step-at structured Merkle.StepAtArtifact ../artifacts/step-at.hex ../artifacts/step-at.ir ../artifacts/step-at.facts ../artifacts/step-at.plan Merkle/StepAtArtifact.lean

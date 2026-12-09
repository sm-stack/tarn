# Two pieces of the leanSPHINCS verifier with the scheme's own hashes, kept
# for the rules on bytes of memory they take in a kernel's own code: tests,
# not examples. The verifier itself, whole, is `examples/sphincs`.
#
#   climb    a tree's climb whose height is an input: a loop whose turn
#            stores a word at the place a bit gives it, copies calldata to
#            the other and hashes 64 bytes; read one, four and eight turns
#            at a time, the cheapest at 16 turns kept.
#   climb8   the same eight levels written out.
#   chain3   three steps of a WOTS chain in a line: a hash of 48 bytes, one
#            of them stored alone.
#
# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.
# gas     a level, a step and the loop beside the verifier's statements.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
INPUTS  := $(ROOT)/target/release/hash-rs
OUT     := baseline/out-r200/Pieces.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
KERNELS := climb climb8 chain3
# climb8(bytes32,bytes32,uint256,bytes32,bytes), climb4 likewise
CLIMB8  := 92d3d58d
CLIMB4  := a24e7abf
# climb(bytes32,bytes32,uint256,bytes32,uint256,bytes)
CLIMB   := fa08470a
# chain(uint256,bytes32,uint256)
CHAIN   := e0ec66a8

.PHONY: check lean tamper diff cost gas regen proofs tools harness

check: lean tamper diff cost

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build

# `baseline/src/Pieces.sol` holds the statements of LeanSphincsLayeredAsm.sol
# for these pieces, built with that repository's settings: solc 0.8.33,
# via-IR, 200 runs.
harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy must be refused: of the code written out, by the lower
# check; of the facts about each kernel of words, by the upper one. The
# climb written out has a store at a bit's place, a copy of calldata and a
# hash of bytes a bit places; the three steps in a line have a byte stored
# and a hash of 48 bytes. Among the corruptions of each are those only the
# rules on bytes of memory refuse (`Gen.byteMutants`): a copy of half its
# bytes, which leaves in the hash half of the word stored there before; a
# byte or a hash one place off; a word that is no bit in the bit's place.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) climb8 tamper Hashes.Climb8Tamper Hashes.Climb8Artifact ../artifacts/climb8.hex ../artifacts/climb8.ir ../artifacts/climb8.plan Climb8Tamper.lean
	cd formal && $(GEN) chain3 tamper Hashes.Chain3Tamper Hashes.Chain3Artifact ../artifacts/chain3.hex ../artifacts/chain3.ir ../artifacts/chain3.plan Chain3Tamper.lean
	grep -q "half of the word stored there before stays" formal/Climb8Tamper.lean
	grep -q "a store at a place chosen by a word that is no bit" formal/Climb8Tamper.lean
	grep -q "a hash of words a bit places, checked as if none did" formal/Climb8Tamper.lean
	grep -q "a byte of a hash stored one place off" formal/Chain3Tamper.lean
	grep -q "a hash of bytes from one byte later" formal/Chain3Tamper.lean
	cd formal && $(GEN) climb8 tamper-facts Hashes.Climb8FactsTamper Hashes.Climb8Artifact ../artifacts/climb8.hex ../artifacts/climb8.ir ../artifacts/climb8.facts Climb8FactsTamper.lean
	cd formal && $(GEN) climb-$$(cat ../artifacts/climb.form) tamper-facts Hashes.ClimbFactsTamper Hashes.ClimbArtifact ../artifacts/climb.hex ../artifacts/climb.ir ../artifacts/climb.facts ../artifacts/climb.plan ClimbFactsTamper.lean
	cd formal && $(GEN) chain3 tamper-facts Hashes.Chain3FactsTamper Hashes.Chain3Artifact ../artifacts/chain3.hex ../artifacts/chain3.ir ../artifacts/chain3.facts Chain3FactsTamper.lean
	cd formal && for m in Climb8 Chain3 Climb8Facts ClimbFacts Chain3Facts; do lake env lean $${m}Tamper.lean || exit 1; done

# Each piece against the verifier's own statements for it. The climbs on
# calls laid out as the ABI lays out a path: written out for eight levels,
# and in a loop for heights 0 to 24. The three steps on a prefix word whose
# last byte is 1, as a chain's at step 0 is, where the count the verifier's
# statements are given is 3.
diff: tools harness
	mkdir -p out
	$(INPUTS) climb8 5000 > out/climb8.txt
	$(INPUTS) climb 5000 > out/climb.txt
	$(INPUTS) chain 5000 > out/chain3.txt
	$(EVMRUN) diff $(OUT)/Theirs.json artifacts/climb8.hex 10 0 $(CLIMB8) in:out/climb8.txt
	$(EVMRUN) diff $(OUT)/Looped.json artifacts/climb.hex 6 0 $(CLIMB) in:out/climb.txt
	$(EVMRUN) diff $(OUT)/Theirs.json artifacts/chain3.hex 3 0 $(CHAIN) in:out/chain3.txt

# The optimizer's cost model beside revm. `adder` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's.
cost: diff
	mkdir -p out
	$(INPUTS) climb8 5000 > out/climb8.txt
	$(INPUTS) climb 5000 > out/climb.txt
	$(INPUTS) chain 5000 > out/chain3.txt
	$(EVMRUN) cost artifacts/climb8.hex artifacts/climb8.gas 10 0 $(CLIMB8) in:out/climb8.txt
	$(EVMRUN) cost artifacts/climb.hex artifacts/climb.gas 6 0 $(CLIMB) in:out/climb.txt
	$(EVMRUN) cost artifacts/chain3.hex artifacts/chain3.gas 3 0 $(CHAIN) in:out/chain3.txt

# Three steps of a chain; eight levels written out, and four of the
# verifier's (a call of the four goes through one more test of the selector
# than a call of the eight, so the difference of the two is not four
# levels'); the loop at heights 0, 8 and 16.
gas: tools harness
	@mkdir -p out; $(INPUTS) climb8 1 > out/one8.txt; \
	  a=abcdefabcdefabcdefabcdefabcdefab112233445566778899aabbccddeeff01; \
	  v=1111111111111111111111111111111122222222222222222222222222222222; \
	  w() { printf "%064x" $$1; }; \
	  echo "three steps of a chain: verifier $$($(EVMRUN) gas $(OUT)/Theirs.json $(CHAIN)$$a$$v$$(w 3)), ours $$($(EVMRUN) gas artifacts/chain3.hex $(CHAIN)$$a$$v$$(w 3))"; \
	  echo "levels written out: verifier 8 $$($(EVMRUN) gas $(OUT)/Theirs.json $(CLIMB8)$$(cat out/one8.txt)), 4 $$($(EVMRUN) gas $(OUT)/Theirs.json $(CLIMB4)$$(cat out/one8.txt)); ours 8 $$($(EVMRUN) gas artifacts/climb8.hex $(CLIMB8)$$(cat out/one8.txt))"; \
	  echo "loop, heights 0 8 16: verifier's statements $$(for h in 0 8 16; do printf '%s ' $$($(EVMRUN) gas $(OUT)/Looped.json $(CLIMB)$$($(INPUTS) one $$h)); done), ours $$(for h in 0 8 16; do printf '%s ' $$($(EVMRUN) gas artifacts/climb.hex $(CLIMB)$$($(INPUTS) one $$h)); done)"

# The kernels whose loop may be taken several turns at a time: each is read
# as written and 4 and 8 turns at a time, all are laid out, and the cheapest
# is kept by gas at $(TURNS) turns over the calls expected plus 200 a byte.
# `<name>.form` says which, for the proof to be written against.
LOOPS   := climb
TURNS   := 16

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Hashes.Pieces
	cd formal && for k in $(KERNELS); do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	cd formal && for k in $(LOOPS); do for f in by4 by8; do $(EXPORT) $$k-$$f > ../out/$$k-$$f.graph || exit 1; done; done
	for k in $(filter-out $(LOOPS),$(KERNELS)); do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	for k in $(LOOPS); do $(ADDER) lean out/$$k.graph artifacts $$k --as by1 --form by4=out/$$k-by4.graph --form by8=out/$$k-by8.graph --turns $(TURNS) || exit 1; done
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Hashes.Pieces
	cd formal && $(GEN) climb-$$(cat ../artifacts/climb.form) structured Hashes.ClimbArtifact ../artifacts/climb.hex ../artifacts/climb.ir ../artifacts/climb.facts ../artifacts/climb.plan Hashes/ClimbArtifact.lean
	cd formal && for pair in climb8:Climb8 chain3:Chain3; do \
	  k=$${pair%%:*}; m=$${pair##*:}; \
	  $(GEN) $$k structured Hashes.$${m}Artifact ../artifacts/$$k.hex ../artifacts/$$k.ir ../artifacts/$$k.facts ../artifacts/$$k.plan Hashes/$${m}Artifact.lean || exit 1; done

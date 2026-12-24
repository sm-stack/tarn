# Two pieces of the leanSPHINCS verifier with the scheme's own hashes, kept
# for the rules on bytes of memory they exercise independently.
#
#   climb    a tree's climb whose height is an input: a loop whose turn
#            stores a word at the place a bit gives it, copies calldata to
#            the other and hashes 64 bytes; read one, four and eight turns
#            at a time, the cheapest at 16 turns kept.
#   climb8   the same eight levels written out.
#   chain3   three steps of a WOTS chain in a line: a hash of 48 bytes, one
#            of them stored alone.
#
# And one written here, for a loop in a function and after a store:
#
#   leaf4    four walks of a hash, each of the steps two bits say, and the
#            hash of their ends. A walk is a function that holds a loop;
#            it is laid out called (`leaf4-called`) and written out where
#            it is called (`leaf4-walk`: four loops in the kernel's own
#            code, an end stored before the next loop), and `leaf4` is
#            the cheaper of the two.
#   hops     two such walks of at most five steps, the bound a remainder's
#            and a mask's: `walk` by cases of its steps, which the reader
#            writes because every call of it has the bound (`hops.upto`).
#            No loop is left in the code.
#   stretch  two windows of an array hashed in place, neither from its first
#            entry: one of any two words, clamped to the array, and one that
#            masks show to end inside it, with no test.
#
# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.
# gas     a level, a step and the loop beside the verifier's statements.

ROOT    := ../..
TARN   := $(ROOT)/target/release/tarn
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
# leaf4(uint256,uint256,bytes32,bytes32,bytes32,bytes32)
LEAF4   := 6184460f
OUT4    := baseline/out-r200/Leaf4.sol
# `leaf4` as the optimizer keeps it, and its two forms each kept.
LEAVES  := leaf4 leaf4-called leaf4-walk
# hops(uint256,uint256,bytes32,bytes32)
HOPS    := 72e8c175
OUTH    := baseline/out-r200/Hops.sol
# stretch(uint256,uint256,uint256)
STRETCH := ce5970d5
OUTS    := baseline/out-r200/Stretch.sol

# Each start and count up to two past the array, and the two together with a
# word that wraps the address or the end of the window.
WINDOWS := my @n = ((map { sprintf "%064x", $$_ } 0..10), "f" x 64, "8" . "0" x 63, "08" . "0" x 62, sprintf "%064x", 1 << 59); \
	for my $$s (@n) { for my $$c (@n) { print $$s, $$c, "0123456789abcdef" x 4, "\n" } }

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
	cd formal && $(GEN) leaf4-called tamper-calls Hashes.Leaf4CalledCallsTamper ../artifacts/leaf4-called.hex ../artifacts/leaf4-called.ir ../artifacts/leaf4-called.plan Leaf4CalledCallsTamper.lean return argument result
	cd formal && $(GEN) leaf4-called tamper-aside Hashes.Leaf4CalledAsideTamper ../artifacts/leaf4-called.hex ../artifacts/leaf4-called.ir ../artifacts/leaf4-called.plan Leaf4CalledAsideTamper.lean
	grep -q "still remembers, where the loop may write" formal/Leaf4CalledAsideTamper.lean
	cd formal && $(GEN) stretch tamper Hashes.StretchTamper Hashes.StretchArtifact ../artifacts/stretch.hex ../artifacts/stretch.facts ../artifacts/stretch.plan ../artifacts/stretch.low StretchTamper.lean windowStart windowCount windowBase windowOrder windowLength windowInside
	cd formal && for m in Climb8 Chain3 Climb8Facts ClimbFacts Chain3Facts Leaf4CalledCalls Leaf4CalledAside Stretch; do lake env lean $${m}Tamper.lean || exit 1; done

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
	for k in $(LEAVES); do $(EVMRUN) diff $(OUT4)/Leaf4.json artifacts/$$k.hex 6 5000 $(LEAF4) || exit 1; done
	$(EVMRUN) diff $(OUTH)/Hops.json artifacts/hops.hex 4 5000 $(HOPS)
	perl -e '$(WINDOWS)' > out/stretch.txt
	$(EVMRUN) diff $(OUTS)/Stretch.json artifacts/stretch.hex 3 5000 $(STRETCH) in:out/stretch.txt

# The optimizer's cost model beside revm. `tarn` writes beside each code what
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
	for k in $(LEAVES); do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 6 5000 $(LEAF4) || exit 1; done
	$(EVMRUN) cost artifacts/hops.hex artifacts/hops.gas 4 5000 $(HOPS)
	perl -e '$(WINDOWS)' > out/stretch.txt
	$(EVMRUN) cost artifacts/stretch.hex artifacts/stretch.gas 3 5000 $(STRETCH) in:out/stretch.txt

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
	cd formal && lake build Hashes.Pieces Hashes.Stretch
	cd formal && for k in $(KERNELS); do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	cd formal && for k in $(LOOPS); do for f in by4 by8; do $(EXPORT) $$k-$$f > ../out/$$k-$$f.graph || exit 1; done; done
	for k in $(filter-out $(LOOPS),$(KERNELS)); do $(TARN) lean out/$$k.graph artifacts $$k || exit 1; done
	for k in $(LOOPS); do $(TARN) lean out/$$k.graph artifacts $$k --as by1 --form by4=out/$$k-by4.graph --form by8=out/$$k-by8.graph --turns $(TURNS) || exit 1; done
	# `leaf4` with `walk` called and with it written out where it is called:
	# the cheaper is kept (`leaf4.form`), and each is kept as it is too.
	cd formal && for k in leaf4 leaf4-walk; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	$(TARN) lean out/leaf4.graph artifacts leaf4 --as called --form walk=out/leaf4-walk.graph
	$(TARN) lean out/leaf4.graph artifacts leaf4-called
	$(TARN) lean out/leaf4-walk.graph artifacts leaf4-walk
	cd formal && $(EXPORT) hops > ../out/hops.graph
	$(TARN) lean out/hops.graph artifacts hops
	cd formal && $(EXPORT) stretch > ../out/stretch.graph
	$(TARN) lean out/stretch.graph artifacts stretch
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Hashes.Pieces Hashes.Stretch
	cd formal && $(GEN) climb-$$(cat ../artifacts/climb.form) structured Hashes.ClimbArtifact ../artifacts/climb.hex ../artifacts/climb.ir ../artifacts/climb.facts ../artifacts/climb.plan Hashes/ClimbArtifact.lean
	cd formal && $(GEN) leaf4-$$(cat ../artifacts/leaf4.form) structured Hashes.Leaf4Artifact ../artifacts/leaf4.hex ../artifacts/leaf4.ir ../artifacts/leaf4.facts ../artifacts/leaf4.plan Hashes/Leaf4Artifact.lean
	cd formal && $(GEN) leaf4-called structured Hashes.Leaf4CalledArtifact ../artifacts/leaf4-called.hex ../artifacts/leaf4-called.ir ../artifacts/leaf4-called.facts ../artifacts/leaf4-called.plan Hashes/Leaf4CalledArtifact.lean
	cd formal && $(GEN) leaf4-walk structured Hashes.Leaf4WalkArtifact ../artifacts/leaf4-walk.hex ../artifacts/leaf4-walk.ir ../artifacts/leaf4-walk.facts ../artifacts/leaf4-walk.plan Hashes/Leaf4WalkArtifact.lean
	cd formal && $(GEN) hops structured Hashes.HopsArtifact ../artifacts/hops.hex ../artifacts/hops.ir ../artifacts/hops.facts ../artifacts/hops.plan Hashes/HopsArtifact.lean
	cd formal && $(GEN) stretch structured Hashes.StretchArtifact ../artifacts/stretch.hex ../artifacts/stretch.facts ../artifacts/stretch.plan ../artifacts/stretch.low Hashes/StretchArtifact.lean
	cd formal && for pair in climb8:Climb8 chain3:Chain3; do \
	  k=$${pair%%:*}; m=$${pair##*:}; \
	  $(GEN) $$k structured Hashes.$${m}Artifact ../artifacts/$$k.hex ../artifacts/$$k.ir ../artifacts/$$k.facts ../artifacts/$$k.plan Hashes/$${m}Artifact.lean || exit 1; done

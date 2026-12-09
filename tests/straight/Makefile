# Field arithmetic in a straight line, written to take paths of the
# optimizer and of the checker that no example takes: tests, not examples.
#
#   mix            sixteen wide constants each read twice, which do not all
#                  fit on the stack: the less read are kept in memory.
#   sixteen        sixteen rounds written out, an ordinary function: built
#                  straight-line and, the round found again, as a loop of a
#                  fixed number of turns over a table.
#   sixteen-build  the same rounds with `Build`: the same bytes, and from
#                  the two theorems one that the two sources are one
#                  function (`Straight/Agree.lean`).
#   wide           twenty words mixed three times, more alive at once
#                  than the stack reaches: words are sent to memory as
#                  the code is laid out, and their places taken again.
#
# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
OUT     := baseline/out-r500/Straight.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# mix(uint256,uint256,uint256,uint256)
MIX     := 9cba0885
# sixteen(uint256,uint256)
SIXTEEN := 667999ac
# wide(uint256,uint256)
WIDE    := 0c992426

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

# Each corrupted artifact must be refused: its code by the lower check, and
# the facts about its kernel of words by the upper one. `sixteen-build` is
# the bytes of `sixteen`: its facts alone.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) mix tamper Straight.MixTamper Straight.MixArtifact ../artifacts/mix.hex ../artifacts/mix.ir ../artifacts/mix.wit MixTamper.lean
	cd formal && $(GEN) mix tamper-facts Straight.MixFactsTamper Straight.MixArtifact ../artifacts/mix.hex ../artifacts/mix.ir ../artifacts/mix.facts MixFactsTamper.lean
	cd formal && $(GEN) sixteen tamper Straight.SixteenTamper Straight.SixteenArtifact ../artifacts/sixteen.hex ../artifacts/sixteen.ir ../artifacts/sixteen.wit SixteenTamper.lean
	cd formal && $(GEN) sixteen tamper-facts Straight.SixteenFactsTamper Straight.SixteenArtifact ../artifacts/sixteen.hex ../artifacts/sixteen.ir ../artifacts/sixteen.facts SixteenFactsTamper.lean
	cd formal && $(GEN) sixteen tamper Straight.SixteenLoopTamper Straight.SixteenLoopArtifact ../artifacts/sixteen-loop.hex ../artifacts/sixteen-loop.ir ../artifacts/sixteen-loop.wit SixteenLoopTamper.lean
	cd formal && $(GEN) sixteen tamper-facts Straight.SixteenLoopFactsTamper Straight.SixteenLoopArtifact ../artifacts/sixteen-loop.hex ../artifacts/sixteen-loop.ir ../artifacts/sixteen-loop.facts SixteenLoopFactsTamper.lean
	cd formal && $(GEN) sixteen-build tamper-facts Straight.SixteenBuildFactsTamper Straight.SixteenBuildArtifact ../artifacts/sixteen-build.hex ../artifacts/sixteen-build.ir ../artifacts/sixteen-build.facts SixteenBuildFactsTamper.lean
	cd formal && $(GEN) wide tamper Straight.WideTamper Straight.WideArtifact ../artifacts/wide.hex ../artifacts/wide.ir ../artifacts/wide.plan WideTamper.lean
	cd formal && $(GEN) wide tamper-facts Straight.WideFactsTamper Straight.WideArtifact ../artifacts/wide.hex ../artifacts/wide.ir ../artifacts/wide.facts WideFactsTamper.lean
	cd formal && lake env lean MixTamper.lean && lake env lean MixFactsTamper.lean
	cd formal && lake env lean WideTamper.lean && lake env lean WideFactsTamper.lean
	cd formal && lake env lean SixteenTamper.lean && lake env lean SixteenFactsTamper.lean
	cd formal && lake env lean SixteenLoopTamper.lean && lake env lean SixteenLoopFactsTamper.lean
	cd formal && lake env lean SixteenBuildFactsTamper.lean

# Against a Solidity version of each, on 5,000 inputs.
diff: tools harness
	$(EVMRUN) diff $(OUT)/Mix.json artifacts/mix.hex 4 5000 $(MIX)
	$(EVMRUN) diff $(OUT)/Sixteen.json artifacts/sixteen.hex 2 5000 $(SIXTEEN)
	$(EVMRUN) diff $(OUT)/Sixteen.json artifacts/sixteen-loop.hex 2 5000 $(SIXTEEN)
	$(EVMRUN) diff $(OUT)/Wide.json artifacts/wide.hex 2 5000 $(WIDE)
	# The rounds written with `Build` are the same bytes: `Agree.lean`
	# builds only while they are.
	cmp artifacts/sixteen.hex artifacts/sixteen-build.hex

# The optimizer's cost model beside revm. `adder` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's.
cost: diff
	$(EVMRUN) cost artifacts/mix.hex artifacts/mix.gas 4 1000 $(MIX)
	for k in sixteen sixteen-loop; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 2 1000 $(SIXTEEN) || exit 1; done
	$(EVMRUN) cost artifacts/wide.hex artifacts/wide.gas 2 1000 $(WIDE)

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Straight.Mix Straight.Sixteen Straight.Wide
	cd formal && for k in mix sixteen sixteen-build wide; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in mix sixteen sixteen-build wide; do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	# The loop is kept once, from the function.
	rm -f artifacts/sixteen-build-loop.*
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Straight.Mix Straight.Sixteen Straight.Wide
	cd formal && $(GEN) wide structured Straight.WideArtifact ../artifacts/wide.hex ../artifacts/wide.ir ../artifacts/wide.facts ../artifacts/wide.plan Straight/WideArtifact.lean
	cd formal && $(GEN) mix artifact Straight.MixArtifact ../artifacts/mix.hex ../artifacts/mix.ir ../artifacts/mix.facts ../artifacts/mix.wit Straight/MixArtifact.lean
	cd formal && $(GEN) sixteen artifact Straight.SixteenArtifact ../artifacts/sixteen.hex ../artifacts/sixteen.ir ../artifacts/sixteen.facts ../artifacts/sixteen.wit Straight/SixteenArtifact.lean
	cd formal && $(GEN) sixteen artifact Straight.SixteenLoopArtifact ../artifacts/sixteen-loop.hex ../artifacts/sixteen-loop.ir ../artifacts/sixteen-loop.facts ../artifacts/sixteen-loop.wit Straight/SixteenLoopArtifact.lean
	cd formal && $(GEN) sixteen-build artifact Straight.SixteenBuildArtifact ../artifacts/sixteen-build.hex ../artifacts/sixteen-build.ir ../artifacts/sixteen-build.facts ../artifacts/sixteen-build.wit Straight/SixteenBuildArtifact.lean

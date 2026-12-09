# check   Lean proof, tamper rejection and EVM comparison of the proved artifact.
# regen   rebuild it from the Lean source.
# proofs  rewrite only the Lean file that proves it.
# gas     the same source compiled as it is written, nothing shared or folded.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
OUT     := baseline/out-r500/Algebra.sol
OUTP    := baseline/out-r500/Packed.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# both(uint256,uint256)
BOTH    := 56d0b49d
# plain(uint256,uint256)
PLAIN   := 6c4e4217
# goldRound(uint256,uint256,uint256)
GOLD    := 8f991d8f
# ext4Mul(uint256[4],uint256[4])
EXT4    := f889299e
# ext5Mul(uint256[5],uint256[5])
EXT5    := c7d37cad
# mul(uint256,uint256)
PACKED  := c8a4ac9c
# Every argument word of a product below the KoalaBear modulus.
BELOW4  := cap:0:2130706433 cap:1:2130706433 cap:2:2130706433 cap:3:2130706433 cap:4:2130706433 cap:5:2130706433 cap:6:2130706433 cap:7:2130706433
BELOW5  := $(BELOW4) cap:8:2130706433 cap:9:2130706433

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

# Each corrupted copy must be refused: of the code by the lower check, and of
# the facts and sums about its kernel of words by the upper one.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) plain tamper Algebra.Tamper Algebra.PlainArtifact ../artifacts/plain.hex ../artifacts/plain.ir ../artifacts/plain.wit Tamper.lean
	cd formal && $(GEN) plain tamper-facts Algebra.FactsTamper Algebra.PlainArtifact ../artifacts/plain.hex ../artifacts/plain.ir ../artifacts/plain.facts FactsTamper.lean
	cd formal && $(GEN) both tamper-facts Algebra.BothFactsTamper Algebra.BothArtifact ../artifacts/both.hex ../artifacts/both.ir ../artifacts/both.facts BothFactsTamper.lean
	# Another modulus: the code with one bit of that constant changed is among
	# the corrupted copies, as it is for the default's.
	cd formal && $(GEN) gold tamper Algebra.GoldTamper Algebra.GoldArtifact ../artifacts/gold.hex ../artifacts/gold.ir ../artifacts/gold.plan GoldTamper.lean
	cd formal && $(GEN) gold tamper-facts Algebra.GoldFactsTamper Algebra.GoldArtifact ../artifacts/gold.hex ../artifacts/gold.ir ../artifacts/gold.facts GoldFactsTamper.lean
	cd formal && lake env lean Tamper.lean && lake env lean FactsTamper.lean && lake env lean BothFactsTamper.lean
	cd formal && $(GEN) mixed tamper Algebra.MixedTamper Algebra.MixedArtifact ../artifacts/mixed.hex ../artifacts/mixed.plan MixedTamper.lean
	cd formal && lake env lean GoldTamper.lean && lake env lean GoldFactsTamper.lean && lake env lean MixedTamper.lean
	# The products in two extensions of a 31-bit field.
	cd formal && $(GEN) ext4 tamper Algebra.Ext4Tamper Algebra.Ext4Artifact ../artifacts/ext4.hex ../artifacts/ext4.ir ../artifacts/ext4.wit Ext4Tamper.lean
	cd formal && $(GEN) ext4 tamper-facts Algebra.Ext4FactsTamper Algebra.Ext4Artifact ../artifacts/ext4.hex ../artifacts/ext4.ir ../artifacts/ext4.facts Ext4FactsTamper.lean
	cd formal && $(GEN) ext5 tamper-facts Algebra.Ext5FactsTamper Algebra.Ext5Artifact ../artifacts/ext5.hex ../artifacts/ext5.ir ../artifacts/ext5.facts Ext5FactsTamper.lean
	# The quintic's code: with swaps to any depth it keeps nothing in memory.
	cd formal && $(GEN) ext5 tamper Algebra.Ext5Tamper Algebra.Ext5Artifact ../artifacts/ext5.hex ../artifacts/ext5.ir ../artifacts/ext5.plan Ext5Tamper.lean
	cd formal && lake env lean Ext4Tamper.lean && lake env lean Ext4FactsTamper.lean && lake env lean Ext5FactsTamper.lean
	cd formal && lake env lean Ext5Tamper.lean
	# The same products on packed words: no modulus, word instructions alone.
	cd formal && $(GEN) packed4 tamper Algebra.Packed4Tamper Algebra.Packed4Artifact ../artifacts/packed4.hex ../artifacts/packed4.ir ../artifacts/packed4.plan Packed4Tamper.lean
	cd formal && lake env lean Packed4Tamper.lean
	grep -q "one bit of the modulus" formal/Tamper.lean
	grep -q "one bit of the modulus" formal/GoldTamper.lean

# The optimizer's cost model beside revm. `adder` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's. The contract of two functions has no such file.
cost: diff
	$(EVMRUN) cost artifacts/plain.hex artifacts/plain.gas 2 1000 $(PLAIN)
	$(EVMRUN) cost artifacts/both.hex artifacts/both.gas 2 1000 $(BOTH)
	$(EVMRUN) cost artifacts/gold.hex artifacts/gold.gas 3 1000 $(GOLD)
	$(EVMRUN) cost artifacts/ext4.hex artifacts/ext4.gas 8 1000 $(EXT4)
	$(EVMRUN) cost artifacts/ext5.hex artifacts/ext5.gas 10 1000 $(EXT5)
	$(EVMRUN) cost artifacts/packed4.hex artifacts/packed4.gas 2 1000 $(PACKED)
	$(EVMRUN) cost artifacts/packed5.hex artifacts/packed5.gas 2 1000 $(PACKED)

diff: tools harness
	$(EVMRUN) diff $(OUT)/Plain.json artifacts/plain.hex 2 5000 $(PLAIN)
	$(EVMRUN) diff $(OUT)/Both.json artifacts/both.hex 2 5000 $(BOTH)
	$(EVMRUN) diff $(OUT)/Gold.json artifacts/gold.hex 3 5000 $(GOLD)
	# The products: against Solidity that reduces at each step, on any words,
	# and against Solidity that reduces once a coefficient, on words below
	# the modulus, which that one asks for.
	$(EVMRUN) diff $(OUT)/Koala.json artifacts/ext4.hex 8 5000 $(EXT4)
	$(EVMRUN) diff $(OUT)/Koala.json artifacts/ext5.hex 10 5000 $(EXT5)
	$(EVMRUN) diff $(OUT)/KoalaLazy.json artifacts/ext4.hex 8 5000 $(EXT4) $(BELOW4)
	$(EVMRUN) diff $(OUT)/KoalaLazy.json artifacts/ext5.hex 10 5000 $(EXT5) $(BELOW5)
	# The products on packed words, against sol-whir-p3's library: on any
	# words, since both are the same arithmetic of words.
	$(EVMRUN) diff $(OUTP)/Packed4.json artifacts/packed4.hex 2 5000 $(PACKED)
	$(EVMRUN) diff $(OUTP)/Packed5.json artifacts/packed5.hex 2 5000 $(PACKED)
	# The contract of two moduli, under each selector and under one neither has.
	$(EVMRUN) diff $(OUT)/Mixed.json artifacts/mixed.hex 2 5000 $(BOTH)
	$(EVMRUN) diff $(OUT)/Mixed.json artifacts/mixed.hex 3 5000 $(GOLD)
	$(EVMRUN) diff $(OUT)/Mixed.json artifacts/mixed.hex 2 1000 deadbeef

# Not proved: for the size and the gas sharing and folding save.
gas: tools harness
	mkdir -p out/unshared
	$(ADDER) lean out/plain.graph out/unshared plain --share 0
	$(EVMRUN) diff $(OUT)/Plain.json out/unshared/plain.hex 2 5000 $(PLAIN)
	$(EVMRUN) diff $(OUT)/Plain.json artifacts/plain.hex 2 5000 $(PLAIN)

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Algebra.Plain Algebra.Both Algebra.Gold Algebra.Mixed Algebra.Koala Algebra.Packed
	cd formal && $(EXPORT) plain > ../out/plain.graph && $(EXPORT) both > ../out/both.graph
	cd formal && $(EXPORT) ext4 > ../out/ext4.graph && $(EXPORT) ext5 > ../out/ext5.graph
	cd formal && $(EXPORT) gold > ../out/gold.graph && $(EXPORT) mixed > ../out/mixed.graph
	cd formal && $(EXPORT) packed4 > ../out/packed4.graph && $(EXPORT) packed5 > ../out/packed5.graph
	$(ADDER) lean out/plain.graph artifacts plain
	$(ADDER) lean out/both.graph artifacts both
	$(ADDER) lean out/gold.graph artifacts gold
	$(ADDER) lean out/mixed.graph artifacts mixed
	$(ADDER) lean out/ext4.graph artifacts ext4
	$(ADDER) lean out/ext5.graph artifacts ext5
	$(ADDER) lean out/packed4.graph artifacts packed4
	$(ADDER) lean out/packed5.graph artifacts packed5
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Algebra.Plain Algebra.Both Algebra.Gold Algebra.Mixed Algebra.Koala Algebra.Packed
	cd formal && $(GEN) ext4 artifact Algebra.Ext4Artifact ../artifacts/ext4.hex ../artifacts/ext4.ir ../artifacts/ext4.facts ../artifacts/ext4.wit Algebra/Ext4Artifact.lean
	cd formal && $(GEN) ext5 structured Algebra.Ext5Artifact ../artifacts/ext5.hex ../artifacts/ext5.ir ../artifacts/ext5.facts ../artifacts/ext5.plan Algebra/Ext5Artifact.lean
	cd formal && $(GEN) packed4 structured Algebra.Packed4Artifact ../artifacts/packed4.hex ../artifacts/packed4.ir ../artifacts/packed4.facts ../artifacts/packed4.plan Algebra/Packed4Artifact.lean
	cd formal && $(GEN) packed5 structured Algebra.Packed5Artifact ../artifacts/packed5.hex ../artifacts/packed5.ir ../artifacts/packed5.facts ../artifacts/packed5.plan Algebra/Packed5Artifact.lean
	# Each function of the contract against its own kernel of words and modulus.
	cd formal && $(GEN) mixed contract Algebra.MixedArtifact ../artifacts/mixed.hex ../artifacts/mixed.ir ../artifacts/mixed.facts ../artifacts/mixed.plan Algebra/MixedArtifact.lean
	cd formal && $(GEN) gold structured Algebra.GoldArtifact ../artifacts/gold.hex ../artifacts/gold.ir ../artifacts/gold.facts ../artifacts/gold.plan Algebra/GoldArtifact.lean
	cd formal && $(GEN) both structured Algebra.BothArtifact ../artifacts/both.hex ../artifacts/both.ir ../artifacts/both.facts ../artifacts/both.plan Algebra/BothArtifact.lean
	cd formal && $(GEN) plain artifact Algebra.PlainArtifact ../artifacts/plain.hex ../artifacts/plain.ir ../artifacts/plain.facts ../artifacts/plain.wit Algebra/PlainArtifact.lean

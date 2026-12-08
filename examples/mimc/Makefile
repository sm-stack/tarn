# check   Lean proofs, tamper rejection and EVM comparison of the proved artifact.
# regen   rebuild it from the Lean source (under a minute).
# proofs  rewrite only the Lean file that proves it.
# consts  regenerate the constants from the baseline's code.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
EXAMPLE := $(ROOT)/target/release/mimc-rs
OUT     := baseline/out-r500/Harness.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# MiMCSponge(uint256,uint256,uint256)
SPONGE  := 3f1a1187
# Where the comparison puts the generator's code and the code compiled
# here, for the two contracts of `Harness.sol` to ask.
GEN_AT  := 0x00000000000000000000000000000000000B1B00
HERE_AT := 0x00000000000000000000000000000000000A11b5
# Words at the edges of the field and of a word: 0, 1, p - 1, p, p + 1,
# 2p, 2^256 - 1.
EDGES   := 0000000000000000000000000000000000000000000000000000000000000000 \
           0000000000000000000000000000000000000000000000000000000000000001 \
           30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000 \
           30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001 \
           30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000002 \
           60c89ce5c263405370a08b6d0302b0ba5067d090f372e12287c3eb27e0000002 \
           ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

.PHONY: check lean tamper diff cost regen proofs consts tools harness

check: lean tamper diff cost

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted artifact must be refused: its code by the lower check, and
# the facts about its kernel of words by the upper one.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) sponge tamper Mimc.SpongeTamper Mimc.SpongeArtifact ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.wit SpongeTamper.lean
	cd formal && $(GEN) sponge tamper-facts Mimc.SpongeFactsTamper Mimc.SpongeArtifact ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.facts SpongeFactsTamper.lean
	cd formal && lake env lean SpongeTamper.lean && lake env lean SpongeFactsTamper.lean

# The baseline is the code circomlibjs's generator writes: `baseline/generated`
# holds what `createCode("mimcsponge", 220)` of `src/mimcsponge_gencontract.js`
# returned (circomlibjs 0.1.8, commit 48b3ab3) on 2026-12-07, less the loader
# in front of it. It is a contract of its own, written opcode by opcode.
# First each called directly, the edges before the random words; then two
# contracts that hash by a call, one asking each code.
diff: tools harness
	mkdir -p out
	for a in $(EDGES); do for b in $(EDGES); do for c in $(EDGES); do echo "$$a$$b$$c"; done; done; done > out/edges3.txt
	$(EVMRUN) diff baseline/generated/MiMCSponge.hex artifacts/sponge.hex 3 5000 $(SPONGE) in:out/edges3.txt
	$(EVMRUN) diff $(OUT)/AsksGenerated.json $(OUT)/AsksCompiled.json 3 5000 $(SPONGE) $(GEN_AT)=baseline/generated/MiMCSponge.hex $(HERE_AT)=artifacts/sponge.hex in:out/edges3.txt

# The optimizer's cost model beside revm. `adder` writes beside the code what
# its model says a call costs (`sponge.gas`), and `diff` holds each call of
# the code to it. Here some call must also return on the costlier path.
cost: diff
	$(EVMRUN) cost artifacts/sponge.hex artifacts/sponge.gas 3 1000 $(SPONGE)

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Mimc.Sponge
	cd formal && $(EXPORT) sponge > ../out/sponge.graph
	$(ADDER) lean out/sponge.graph artifacts sponge
	# The rounds as a loop cost more than the baseline: not kept.
	rm -f artifacts/sponge-loop.*
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Mimc.Sponge
	cd formal && $(GEN) sponge artifact Mimc.SpongeArtifact ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.facts ../artifacts/sponge.wit Mimc/SpongeArtifact.lean

consts: tools
	$(EXAMPLE) consts baseline/generated/MiMCSponge.hex formal/Mimc/Consts.lean

# check   Lean proof, tamper rejection and EVM comparison of the proved artifact.
# regen   rebuild it from the Lean source.
# proofs  rewrite only the Lean file that proves it.
# gas     the same source compiled as it is written, nothing shared or folded.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
OUT     := baseline/out-r500/Algebra.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# plain(uint256,uint256)
PLAIN   := 6c4e4217

.PHONY: check lean tamper diff gas regen proofs tools harness

check: lean tamper diff

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy must be refused: of the code by the lower check, and of
# the facts and sums about its kernel of words by the upper one.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) plain tamper Algebra.Tamper Algebra.PlainArtifact ../artifacts/plain.hex ../artifacts/plain.ir ../artifacts/plain.wit Tamper.lean
	cd formal && $(GEN) plain tamper-facts Algebra.FactsTamper Algebra.PlainArtifact ../artifacts/plain.hex ../artifacts/plain.ir ../artifacts/plain.facts FactsTamper.lean
	cd formal && lake env lean Tamper.lean && lake env lean FactsTamper.lean

diff: tools harness
	$(EVMRUN) diff $(OUT)/Plain.json artifacts/plain.hex 2 5000 $(PLAIN)

# Not proved: for the size and the gas sharing and folding save.
gas: tools harness
	mkdir -p out/unshared
	$(ADDER) lean out/plain.graph out/unshared plain --share 0
	$(EVMRUN) diff $(OUT)/Plain.json out/unshared/plain.hex 2 5000 $(PLAIN)
	$(EVMRUN) diff $(OUT)/Plain.json artifacts/plain.hex 2 5000 $(PLAIN)

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Algebra.Plain
	cd formal && $(EXPORT) plain > ../out/plain.graph
	$(ADDER) lean out/plain.graph artifacts plain
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Algebra.Plain
	cd formal && $(GEN) plain artifact Algebra.PlainArtifact ../artifacts/plain.hex ../artifacts/plain.ir ../artifacts/plain.facts ../artifacts/plain.wit Algebra/PlainArtifact.lean

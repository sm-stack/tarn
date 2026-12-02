# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean source.
# proofs  rewrite only the Lean files that prove them.
# gas     gas on usable keys, the path a caller pays for.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
POINTS  := $(ROOT)/target/release/babyjubjub-rs points
KEY     := baseline/out-r500/Key.sol/Key.json
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# isValidPublicKey(uint256,uint256)
SELECT  := 3e99c395

.PHONY: check lean tamper diff gas regen proofs tools harness

check: lean tamper diff

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy of the kernel without a branch must be refused.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) key tamper BabyJubJub.Tamper BabyJubJub.KeyArtifact ../artifacts/key.hex ../artifacts/key.plan Tamper.lean
	cd formal && lake env lean Tamper.lean

# A random word is never on the curve, so points of each kind go first.
diff: tools harness
	mkdir -p out
	$(POINTS) 1000 > out/points.txt
	$(EVMRUN) diff $(KEY) artifacts/key.hex 2 5000 $(SELECT) in:out/points.txt
	$(EVMRUN) diff $(KEY) artifacts/key-early.hex 2 5000 $(SELECT) in:out/points.txt

gas: tools harness
	mkdir -p out
	$(POINTS) 200 valid > out/valid.txt
	$(EVMRUN) diff $(KEY) artifacts/key.hex 2 0 $(SELECT) in:out/valid.txt
	$(EVMRUN) diff $(KEY) artifacts/key-early.hex 2 0 $(SELECT) in:out/valid.txt

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build BabyJubJub.Source
	cd formal && $(EXPORT) key > ../out/key.graph && $(EXPORT) key-early > ../out/key-early.graph
	$(ADDER) lean out/key.graph artifacts key
	$(ADDER) lean out/key-early.graph artifacts key-early
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build BabyJubJub.Source
	cd formal && $(GEN) key structured BabyJubJub.KeyArtifact ../artifacts/key.hex ../artifacts/key.plan BabyJubJub/KeyArtifact.lean
	cd formal && $(GEN) key-early structured BabyJubJub.KeyEarlyArtifact ../artifacts/key-early.hex ../artifacts/key-early.plan BabyJubJub/KeyEarlyArtifact.lean

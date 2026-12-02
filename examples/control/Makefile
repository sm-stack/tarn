# check   Lean proofs and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
OUT     := baseline/out-r500/Control.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# pick(uint256,uint256)
PICK    := a62f4550

.PHONY: check lean diff regen proofs tools harness

check: lean diff

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

diff: tools harness
	$(EVMRUN) diff $(OUT)/Pick.json artifacts/pick.hex 2 5000 $(PICK)

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Control.Pick && $(EXPORT) pick > ../out/pick.graph
	$(ADDER) lean out/pick.graph artifacts pick
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Control.Pick
	cd formal && $(GEN) pick branching Control.PickArtifact ../artifacts/pick.hex ../artifacts/pick.plan Control/PickArtifact.lean

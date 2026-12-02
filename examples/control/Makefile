# check   Lean proofs and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
OUT     := baseline/out-r500/Control.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# pow(uint256,uint256)
POW     := 2e4c697f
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
	# The count is kept small: each side loops that many times.
	$(EVMRUN) diff $(OUT)/Pow.json artifacts/pow.hex 2 5000 $(POW) cap:1:300

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Control.Pick Control.Pow
	cd formal && $(EXPORT) pick > ../out/pick.graph && $(EXPORT) pow > ../out/pow.graph
	$(ADDER) lean out/pick.graph artifacts pick
	$(ADDER) lean out/pow.graph artifacts pow
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Control.Pick Control.Pow
	cd formal && $(GEN) pick structured Control.PickArtifact ../artifacts/pick.hex ../artifacts/pick.plan Control/PickArtifact.lean
	cd formal && $(GEN) pow structured Control.PowArtifact ../artifacts/pow.hex ../artifacts/pow.plan Control/PowArtifact.lean

# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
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
# rounds(uint256,uint256)
ROUNDS  := e6da9213

.PHONY: check lean tamper diff regen proofs tools harness

check: lean tamper diff

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy of the loop that reads a table must be refused, and
# each corrupted fact about a loop in the kernel of words.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) rounds tamper Control.RoundsTamper Control.RoundsArtifact ../artifacts/rounds.hex ../artifacts/rounds.plan RoundsTamper.lean
	cd formal && $(GEN) pow refined-tamper Control.PowRefinedTamper Control.PowRefined ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.facts ../artifacts/pow.irplan PowRefinedTamper.lean
	cd formal && $(GEN) rounds refined-tamper Control.RoundsRefinedTamper Control.RoundsRefined ../artifacts/rounds.hex ../artifacts/rounds.ir ../artifacts/rounds.facts ../artifacts/rounds.irplan RoundsRefinedTamper.lean
	cd formal && lake env lean RoundsTamper.lean
	# The corrupted loop again, against the kernel of words.
	cd formal && $(GEN) rounds tamper Control.RoundsWordTamper Control.RoundsRefined ../artifacts/rounds.hex ../artifacts/rounds.ir ../artifacts/rounds.irplan RoundsWordTamper.lean
	cd formal && lake env lean PowRefinedTamper.lean && lake env lean RoundsRefinedTamper.lean
	cd formal && lake env lean RoundsWordTamper.lean

diff: tools harness
	$(EVMRUN) diff $(OUT)/Pick.json artifacts/pick.hex 2 5000 $(PICK)
	# The count is kept small: each side loops that many times.
	$(EVMRUN) diff $(OUT)/Pow.json artifacts/pow.hex 2 5000 $(POW) cap:1:300
	# Up to the sixteen turns the table has, then counts that must revert.
	$(EVMRUN) diff $(OUT)/Rounds.json artifacts/rounds.hex 2 5000 $(ROUNDS) cap:1:17
	$(EVMRUN) diff $(OUT)/Rounds.json artifacts/rounds.hex 2 1000 $(ROUNDS) cap:1:40

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Control.Pick Control.Pow Control.Rounds
	cd formal && $(EXPORT) pick > ../out/pick.graph && $(EXPORT) pow > ../out/pow.graph
	cd formal && $(EXPORT) rounds > ../out/rounds.graph
	$(ADDER) lean out/pick.graph artifacts pick
	$(ADDER) lean out/pow.graph artifacts pow
	$(ADDER) lean out/rounds.graph artifacts rounds
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Control.Pick Control.Pow Control.Rounds
	cd formal && $(GEN) pick structured Control.PickArtifact ../artifacts/pick.hex ../artifacts/pick.plan Control/PickArtifact.lean
	cd formal && $(GEN) pow structured Control.PowArtifact ../artifacts/pow.hex ../artifacts/pow.plan Control/PowArtifact.lean
	cd formal && $(GEN) rounds structured Control.RoundsArtifact ../artifacts/rounds.hex ../artifacts/rounds.plan Control/RoundsArtifact.lean
	# The same code through its kernel of words.
	cd formal && for pair in pick:Pick pow:Pow rounds:Rounds; do \
	  k=$${pair%%:*}; m=$${pair##*:}; \
	  $(GEN) $$k refined-structured Control.$${m}Refined ../artifacts/$$k.hex ../artifacts/$$k.ir ../artifacts/$$k.facts ../artifacts/$$k.irplan Control/$${m}Refined.lean || exit 1; done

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
# goldRounds(uint256,uint256)
GOLD    := 826a171b

.PHONY: check lean tamper diff regen proofs tools harness

check: lean tamper diff

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy of the loop that reads a table must be refused, each
# corrupted fact about a loop in the kernel of words, and each corrupted sum
# where a zero was folded away; the same for the loops read from plain
# functions.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) rounds tamper Control.RoundsTamper Control.RoundsArtifact ../artifacts/rounds.hex ../artifacts/rounds.ir ../artifacts/rounds.plan RoundsTamper.lean
	cd formal && $(GEN) pick tamper-facts Control.PickFactsTamper Control.PickArtifact ../artifacts/pick.hex ../artifacts/pick.ir ../artifacts/pick.facts PickFactsTamper.lean
	cd formal && $(GEN) pow tamper-facts Control.PowFactsTamper Control.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.facts ../artifacts/pow.plan PowFactsTamper.lean
	cd formal && $(GEN) rounds tamper-facts Control.RoundsFactsTamper Control.RoundsArtifact ../artifacts/rounds.hex ../artifacts/rounds.ir ../artifacts/rounds.facts ../artifacts/rounds.plan RoundsFactsTamper.lean
	cd formal && $(GEN) rounds-plain tamper Control.RoundsPlainTamper Control.RoundsPlainArtifact ../artifacts/rounds-plain.hex ../artifacts/rounds-plain.ir ../artifacts/rounds-plain.plan RoundsPlainTamper.lean
	cd formal && $(GEN) pow-plain tamper-facts Control.PowPlainFactsTamper Control.PowPlainArtifact ../artifacts/pow-plain.hex ../artifacts/pow-plain.ir ../artifacts/pow-plain.facts ../artifacts/pow-plain.plan PowPlainFactsTamper.lean
	cd formal && lake env lean RoundsTamper.lean && lake env lean PowFactsTamper.lean && lake env lean RoundsFactsTamper.lean && lake env lean PickFactsTamper.lean
	cd formal && lake env lean RoundsPlainTamper.lean && lake env lean PowPlainFactsTamper.lean
	# The kernel written with `Build` over another modulus: its table and
	# its facts.
	cd formal && $(GEN) gold-rounds tamper Control.GoldRoundsTamper Control.GoldRoundsArtifact ../artifacts/gold-rounds.hex ../artifacts/gold-rounds.ir ../artifacts/gold-rounds.plan GoldRoundsTamper.lean
	cd formal && $(GEN) gold-rounds tamper-facts Control.GoldRoundsFactsTamper Control.GoldRoundsArtifact ../artifacts/gold-rounds.hex ../artifacts/gold-rounds.ir ../artifacts/gold-rounds.facts ../artifacts/gold-rounds.plan GoldRoundsFactsTamper.lean
	cd formal && lake env lean GoldRoundsTamper.lean && lake env lean GoldRoundsFactsTamper.lean

diff: tools harness
	$(EVMRUN) diff $(OUT)/Pick.json artifacts/pick.hex 2 5000 $(PICK)
	# The count is kept small: each side loops that many times.
	$(EVMRUN) diff $(OUT)/Pow.json artifacts/pow.hex 2 5000 $(POW) cap:1:300
	# Up to the sixteen turns the table has, then counts that must revert.
	$(EVMRUN) diff $(OUT)/Rounds.json artifacts/rounds.hex 2 5000 $(ROUNDS) cap:1:17
	$(EVMRUN) diff $(OUT)/Rounds.json artifacts/rounds.hex 2 1000 $(ROUNDS) cap:1:40
	# Another modulus: up to the eight turns the table has, then counts that
	# must revert. The eighth turn reads the constant above the modulus.
	$(EVMRUN) diff $(OUT)/GoldRounds.json artifacts/gold-rounds.hex 2 5000 $(GOLD) cap:1:9
	$(EVMRUN) diff $(OUT)/GoldRounds.json artifacts/gold-rounds.hex 2 1000 $(GOLD) cap:1:40
	# The loops read from plain functions compile to the same bytes; they are
	# run all the same.
	cmp artifacts/pow.hex artifacts/pow-plain.hex
	cmp artifacts/rounds.hex artifacts/rounds-plain.hex
	$(EVMRUN) diff $(OUT)/Pow.json artifacts/pow-plain.hex 2 5000 $(POW) cap:1:300
	$(EVMRUN) diff $(OUT)/Rounds.json artifacts/rounds-plain.hex 2 5000 $(ROUNDS) cap:1:17
	$(EVMRUN) diff $(OUT)/Rounds.json artifacts/rounds-plain.hex 2 1000 $(ROUNDS) cap:1:40

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Control.Pick Control.Pow Control.Rounds Control.GoldRounds Control.Plain
	cd formal && for k in pick pow rounds gold-rounds pow-plain rounds-plain; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in pick pow rounds gold-rounds pow-plain rounds-plain; do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Control.Pick Control.Pow Control.Rounds Control.GoldRounds Control.Plain
	cd formal && $(GEN) gold-rounds structured Control.GoldRoundsArtifact ../artifacts/gold-rounds.hex ../artifacts/gold-rounds.ir ../artifacts/gold-rounds.facts ../artifacts/gold-rounds.plan Control/GoldRoundsArtifact.lean
	cd formal && $(GEN) pow-plain structured Control.PowPlainArtifact ../artifacts/pow-plain.hex ../artifacts/pow-plain.ir ../artifacts/pow-plain.facts ../artifacts/pow-plain.plan Control/PowPlainArtifact.lean
	cd formal && $(GEN) rounds-plain structured Control.RoundsPlainArtifact ../artifacts/rounds-plain.hex ../artifacts/rounds-plain.ir ../artifacts/rounds-plain.facts ../artifacts/rounds-plain.plan Control/RoundsPlainArtifact.lean
	cd formal && $(GEN) pick structured Control.PickArtifact ../artifacts/pick.hex ../artifacts/pick.ir ../artifacts/pick.facts ../artifacts/pick.plan Control/PickArtifact.lean
	cd formal && $(GEN) pow structured Control.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.facts ../artifacts/pow.plan Control/PowArtifact.lean
	cd formal && $(GEN) rounds structured Control.RoundsArtifact ../artifacts/rounds.hex ../artifacts/rounds.ir ../artifacts/rounds.facts ../artifacts/rounds.plan Control/RoundsArtifact.lean

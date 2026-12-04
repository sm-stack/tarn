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
# twoPowers(uint256,uint256)
TWO     := 3f04c901
# tower(uint256,uint256,uint256)
TOWER   := 1162b845

.PHONY: check lean tamper diff regen proofs tools harness forms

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
	# The rules for a call: a return address that is no JUMPDEST, an argument
	# in another's slot, a result said to be another node, and a function
	# that does not jump back to the address it was given.
	cd formal && $(GEN) tower tamper-calls Control.TowerCallsTamper ../artifacts/tower.hex ../artifacts/tower.ir ../artifacts/tower.plan TowerCallsTamper.lean
	cd formal && $(GEN) tower tamper-facts Control.TowerFactsTamper Control.TowerArtifact ../artifacts/tower.hex ../artifacts/tower.ir ../artifacts/tower.facts TowerFactsTamper.lean
	cd formal && $(GEN) tower-plain tamper-facts Control.TowerPlainFactsTamper Control.TowerPlainArtifact ../artifacts/tower-plain.hex ../artifacts/tower-plain.ir ../artifacts/tower-plain.facts TowerPlainFactsTamper.lean
	cd formal && lake env lean TowerCallsTamper.lean && lake env lean TowerFactsTamper.lean
	cd formal && lake env lean TowerPlainFactsTamper.lean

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

	# Functions: the count of the inner loop and of the outer are kept small.
	$(EVMRUN) diff $(OUT)/TwoPowers.json artifacts/two-powers.hex 2 5000 $(TWO) cap:1:60
	$(EVMRUN) diff $(OUT)/Tower.json artifacts/tower.hex 3 5000 $(TOWER) cap:1:20 cap:2:6
	# The same two read from plain functions, `powerOf` and `bothOf` kept as
	# functions: the first in the form the optimizer kept.
	$(EVMRUN) diff $(OUT)/TwoPowers.json artifacts/two-powers-plain.hex 2 5000 $(TWO) cap:1:60
	$(EVMRUN) diff $(OUT)/Tower.json artifacts/tower-plain.hex 3 5000 $(TOWER) cap:1:20 cap:2:6

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Control.Pick Control.Pow Control.Rounds Control.GoldRounds Control.Plain Control.Calls
	cd formal && for k in pick pow rounds gold-rounds pow-plain rounds-plain two-powers tower two-powers-plain two-powers-plain-placed tower-plain; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in pick pow rounds gold-rounds pow-plain rounds-plain two-powers tower tower-plain; do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	# A plain function that calls functions has two kernels, one with them
	# called and one with them in place: the optimizer keeps the cheaper, and
	# `two-powers-plain.form` says which, for the proof to be written against.
	$(ADDER) lean out/two-powers-plain.graph artifacts two-powers-plain --placed out/two-powers-plain-placed.graph
	$(MAKE) proofs

# Each kernel with functions laid out both ways, with its functions called
# and with each written in place, and which of the two the optimizer keeps.
# The artifacts here are the called form, whichever is cheaper: they are
# the examples of a call.
forms: tools
	mkdir -p out/forms
	cd formal && lake build Control.Calls
	cd formal && for k in two-powers tower two-powers-flat tower-flat; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in two-powers tower; do $(ADDER) lean out/$$k.graph out/forms $$k --placed out/$$k-flat.graph || exit 1; done

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Control.Pick Control.Pow Control.Rounds Control.GoldRounds Control.Plain Control.Calls
	cd formal && $(GEN) two-powers structured Control.TwoPowersArtifact ../artifacts/two-powers.hex ../artifacts/two-powers.ir ../artifacts/two-powers.facts ../artifacts/two-powers.plan Control/TwoPowersArtifact.lean
	cd formal && $(GEN) tower structured Control.TowerArtifact ../artifacts/tower.hex ../artifacts/tower.ir ../artifacts/tower.facts ../artifacts/tower.plan Control/TowerArtifact.lean
	cd formal && $(GEN) two-powers-plain-$$(cat ../artifacts/two-powers-plain.form) structured Control.TwoPowersPlainArtifact ../artifacts/two-powers-plain.hex ../artifacts/two-powers-plain.ir ../artifacts/two-powers-plain.facts ../artifacts/two-powers-plain.plan Control/TwoPowersPlainArtifact.lean
	cd formal && $(GEN) tower-plain structured Control.TowerPlainArtifact ../artifacts/tower-plain.hex ../artifacts/tower-plain.ir ../artifacts/tower-plain.facts ../artifacts/tower-plain.plan Control/TowerPlainArtifact.lean
	cd formal && $(GEN) gold-rounds structured Control.GoldRoundsArtifact ../artifacts/gold-rounds.hex ../artifacts/gold-rounds.ir ../artifacts/gold-rounds.facts ../artifacts/gold-rounds.plan Control/GoldRoundsArtifact.lean
	cd formal && $(GEN) pow-plain structured Control.PowPlainArtifact ../artifacts/pow-plain.hex ../artifacts/pow-plain.ir ../artifacts/pow-plain.facts ../artifacts/pow-plain.plan Control/PowPlainArtifact.lean
	cd formal && $(GEN) rounds-plain structured Control.RoundsPlainArtifact ../artifacts/rounds-plain.hex ../artifacts/rounds-plain.ir ../artifacts/rounds-plain.facts ../artifacts/rounds-plain.plan Control/RoundsPlainArtifact.lean
	cd formal && $(GEN) pick structured Control.PickArtifact ../artifacts/pick.hex ../artifacts/pick.ir ../artifacts/pick.facts ../artifacts/pick.plan Control/PickArtifact.lean
	cd formal && $(GEN) pow structured Control.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.facts ../artifacts/pow.plan Control/PowArtifact.lean
	cd formal && $(GEN) rounds structured Control.RoundsArtifact ../artifacts/rounds.hex ../artifacts/rounds.ir ../artifacts/rounds.facts ../artifacts/rounds.plan Control/RoundsArtifact.lean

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
# twoPicks(uint256,uint256,uint256)
PICKS   := 5ed0a53f
# twoWays(uint256,uint256,uint256)
WAYS    := 31da2af8
# skipWay(uint256,uint256)
SKIP    := f27a368c
# hashRounds(uint256,uint256)
HROUNDS := 49f411fd
# twoHashes(uint256,uint256)
HASHES  := a590b2c6

.PHONY: check lean tamper diff cost regen proofs tools harness forms

check: lean tamper diff cost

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
	cd formal && $(GEN) pow-plain-$$(cat ../artifacts/pow-plain.form) tamper-facts Control.PowPlainFactsTamper Control.PowPlainArtifact ../artifacts/pow-plain.hex ../artifacts/pow-plain.ir ../artifacts/pow-plain.facts ../artifacts/pow-plain.plan PowPlainFactsTamper.lean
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
	# A function that branches: the rule for a branch refuses in a function
	# what it refuses elsewhere, a JUMPI made a JUMP, and the upper check a
	# branch whose arms are exchanged, among the facts of the function's body.
	cd formal && $(GEN) two-picks tamper-calls Control.TwoPicksCallsTamper ../artifacts/two-picks.hex ../artifacts/two-picks.ir ../artifacts/two-picks.plan TwoPicksCallsTamper.lean branch return result
	cd formal && $(GEN) two-picks tamper-facts Control.TwoPicksFactsTamper Control.TwoPicksArtifact ../artifacts/two-picks.hex ../artifacts/two-picks.ir ../artifacts/two-picks.facts TwoPicksFactsTamper.lean
	cd formal && grep -q 'a branch with its arms exchanged' TwoPicksFactsTamper.lean
	cd formal && lake env lean TwoPicksCallsTamper.lean && lake env lean TwoPicksFactsTamper.lean
	# A function with a chain of tests of one word, laid out as one jump by
	# a table of bytes: the table's bytes for two values exchanged, every
	# place one past its JUMPDEST, and the word the table is read at said
	# to be another node.
	cd formal && $(GEN) two-ways-plain tamper-calls Control.TwoWaysCallsTamper ../artifacts/two-ways-plain.hex ../artifacts/two-ways-plain.ir ../artifacts/two-ways-plain.plan TwoWaysCallsTamper.lean table places node return result
	cd formal && lake env lean TwoWaysCallsTamper.lean
	# The same three where the chain is in the kernel's own code, the word
	# may be any word and the side for 0 has no code: its byte leads to
	# where the sides meet.
	cd formal && $(GEN) skip-way-plain tamper-calls Control.SkipWayCallsTamper ../artifacts/skip-way-plain.hex ../artifacts/skip-way-plain.ir ../artifacts/skip-way-plain.plan SkipWayCallsTamper.lean table places node
	cd formal && lake env lean SkipWayCallsTamper.lean
	# A function that writes memory: after a call of it, what the caller
	# remembered where the function may write is no longer known. The state
	# that still remembers it, where the caller's own word would be found
	# again under what the function wrote, is refused.
	cd formal && $(GEN) two-hashes tamper-calls Control.TwoHashesCallsTamper ../artifacts/two-hashes.hex ../artifacts/two-hashes.ir ../artifacts/two-hashes.plan TwoHashesCallsTamper.lean forgotten region return result
	cd formal && lake env lean TwoHashesCallsTamper.lean

# The optimizer's cost model beside revm. `adder` writes beside each code
# what its model says a call costs (`<name>.gas`: the costlier path with one
# turn of each loop, and a turn of each loop), and the dearest call run,
# counted as one turn of each loop, must cost exactly that, and every turn
# run after a call's first what the model says of a turn. The counts
# are those of `diff`; a chain of tests is run on words below 5, which
# reach each of its sides.
cost: tools
	$(EVMRUN) cost artifacts/pick.hex artifacts/pick.gas 2 1000 $(PICK)
	for k in pow pow-plain; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 2 1000 $(POW) cap:1:300 || exit 1; done
	for k in rounds rounds-plain; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 2 1000 $(ROUNDS) cap:1:17 || exit 1; done
	$(EVMRUN) cost artifacts/gold-rounds.hex artifacts/gold-rounds.gas 2 1000 $(GOLD) cap:1:9
	for k in two-powers two-powers-plain; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 2 1000 $(TWO) cap:1:60 || exit 1; done
	for k in tower tower-plain; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 3 1000 $(TOWER) cap:1:20 cap:2:6 || exit 1; done
	for k in two-picks two-picks-plain; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 3 1000 $(PICKS) cap:0:2 cap:1:2 || exit 1; done
	$(EVMRUN) cost artifacts/two-ways-plain.hex artifacts/two-ways-plain.gas 3 1000 $(WAYS) cap:0:5 cap:1:5
	$(EVMRUN) cost artifacts/skip-way-plain.hex artifacts/skip-way-plain.gas 2 1000 $(SKIP) cap:0:5
	$(EVMRUN) cost artifacts/hash-rounds.hex artifacts/hash-rounds.gas 2 1000 $(HROUNDS) cap:1:17
	$(EVMRUN) cost artifacts/two-hashes.hex artifacts/two-hashes.gas 2 1000 $(HASHES)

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
	# The table loop read from a plain function compiles to the same bytes as
	# the one written with `Build`; it is run all the same. The power's loop
	# is unrolled where it is read from a function, and is other bytes.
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
	# A function that branches, called twice: any words, then conditions of
	# 0 and 1, so that each side is taken about as often.
	for k in two-picks two-picks-plain; do \
	  $(EVMRUN) diff $(OUT)/TwoPicks.json artifacts/$$k.hex 3 5000 $(PICKS) || exit 1; \
	  $(EVMRUN) diff $(OUT)/TwoPicks.json artifacts/$$k.hex 3 5000 $(PICKS) cap:0:2 cap:1:2 || exit 1; \
	done
	# A function that jumps by a table, called twice: any words, then words
	# below 5 and below 40, which the table's 32 bytes do not all reach.
	$(EVMRUN) diff $(OUT)/TwoWays.json artifacts/two-ways-plain.hex 3 5000 $(WAYS)
	$(EVMRUN) diff $(OUT)/TwoWays.json artifacts/two-ways-plain.hex 3 5000 $(WAYS) cap:0:5 cap:1:5
	$(EVMRUN) diff $(OUT)/TwoWays.json artifacts/two-ways-plain.hex 3 5000 $(WAYS) cap:0:40 cap:1:40
	# A chain whose side for 0 has no code: any word, and words below 5 and 40.
	$(EVMRUN) diff $(OUT)/SkipWay.json artifacts/skip-way-plain.hex 2 5000 $(SKIP)
	$(EVMRUN) diff $(OUT)/SkipWay.json artifacts/skip-way-plain.hex 2 5000 $(SKIP) cap:0:5
	$(EVMRUN) diff $(OUT)/SkipWay.json artifacts/skip-way-plain.hex 2 5000 $(SKIP) cap:0:40
	# A loop that reads a table and calls a function that writes memory: up
	# to the sixteen turns the table has, then counts that must revert. And
	# a call of that function after the kernel's own hash.
	$(EVMRUN) diff $(OUT)/HashRounds.json artifacts/hash-rounds.hex 2 5000 $(HROUNDS) cap:1:17
	$(EVMRUN) diff $(OUT)/HashRounds.json artifacts/hash-rounds.hex 2 1000 $(HROUNDS) cap:1:40
	$(EVMRUN) diff $(OUT)/TwoHashes.json artifacts/two-hashes.hex 2 5000 $(HASHES)

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Control.Pick Control.Pow Control.Rounds Control.GoldRounds Control.Plain Control.Calls
	cd formal && for k in pick pow rounds gold-rounds pow-plain rounds-plain two-powers tower two-powers-plain two-powers-plain-placed tower-plain two-picks two-picks-plain two-ways-plain skip-way-plain hash-rounds two-hashes pow-plain-by4 pow-plain-by8; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in pick pow rounds gold-rounds rounds-plain two-powers tower tower-plain two-picks two-picks-plain two-ways-plain skip-way-plain hash-rounds two-hashes; do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	# The loop of `powPlain` may be taken several turns at a time: the kernel
	# is read as written and 4 and 8 turns at a time, and the cheapest is
	# kept by gas at 16 turns; `pow-plain.form` says which. `pow`, written
	# with `Build`, stays a turn at a time.
	$(ADDER) lean out/pow-plain.graph artifacts pow-plain --as by1 --form by4=out/pow-plain-by4.graph --form by8=out/pow-plain-by8.graph --turns 16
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
	cd formal && for k in two-powers tower two-picks two-powers-flat tower-flat two-picks-flat; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in two-powers tower two-picks; do $(ADDER) lean out/$$k.graph out/forms $$k --placed out/$$k-flat.graph || exit 1; done

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Control.Pick Control.Pow Control.Rounds Control.GoldRounds Control.Plain Control.Calls
	cd formal && $(GEN) two-powers structured Control.TwoPowersArtifact ../artifacts/two-powers.hex ../artifacts/two-powers.ir ../artifacts/two-powers.facts ../artifacts/two-powers.plan Control/TwoPowersArtifact.lean
	cd formal && $(GEN) tower structured Control.TowerArtifact ../artifacts/tower.hex ../artifacts/tower.ir ../artifacts/tower.facts ../artifacts/tower.plan Control/TowerArtifact.lean
	cd formal && $(GEN) two-powers-plain-$$(cat ../artifacts/two-powers-plain.form) structured Control.TwoPowersPlainArtifact ../artifacts/two-powers-plain.hex ../artifacts/two-powers-plain.ir ../artifacts/two-powers-plain.facts ../artifacts/two-powers-plain.plan Control/TwoPowersPlainArtifact.lean
	cd formal && $(GEN) two-picks structured Control.TwoPicksArtifact ../artifacts/two-picks.hex ../artifacts/two-picks.ir ../artifacts/two-picks.facts ../artifacts/two-picks.plan Control/TwoPicksArtifact.lean
	cd formal && $(GEN) two-picks-plain structured Control.TwoPicksPlainArtifact ../artifacts/two-picks-plain.hex ../artifacts/two-picks-plain.ir ../artifacts/two-picks-plain.facts ../artifacts/two-picks-plain.plan Control/TwoPicksPlainArtifact.lean
	cd formal && $(GEN) two-ways-plain structured Control.TwoWaysPlainArtifact ../artifacts/two-ways-plain.hex ../artifacts/two-ways-plain.ir ../artifacts/two-ways-plain.facts ../artifacts/two-ways-plain.plan Control/TwoWaysPlainArtifact.lean
	cd formal && $(GEN) skip-way-plain structured Control.SkipWayPlainArtifact ../artifacts/skip-way-plain.hex ../artifacts/skip-way-plain.ir ../artifacts/skip-way-plain.facts ../artifacts/skip-way-plain.plan Control/SkipWayPlainArtifact.lean
	cd formal && $(GEN) hash-rounds structured Control.HashRoundsArtifact ../artifacts/hash-rounds.hex ../artifacts/hash-rounds.ir ../artifacts/hash-rounds.facts ../artifacts/hash-rounds.plan Control/HashRoundsArtifact.lean
	cd formal && $(GEN) two-hashes structured Control.TwoHashesArtifact ../artifacts/two-hashes.hex ../artifacts/two-hashes.ir ../artifacts/two-hashes.facts ../artifacts/two-hashes.plan Control/TwoHashesArtifact.lean
	cd formal && $(GEN) tower-plain structured Control.TowerPlainArtifact ../artifacts/tower-plain.hex ../artifacts/tower-plain.ir ../artifacts/tower-plain.facts ../artifacts/tower-plain.plan Control/TowerPlainArtifact.lean
	cd formal && $(GEN) gold-rounds structured Control.GoldRoundsArtifact ../artifacts/gold-rounds.hex ../artifacts/gold-rounds.ir ../artifacts/gold-rounds.facts ../artifacts/gold-rounds.plan Control/GoldRoundsArtifact.lean
	cd formal && $(GEN) pow-plain-$$(cat ../artifacts/pow-plain.form) structured Control.PowPlainArtifact ../artifacts/pow-plain.hex ../artifacts/pow-plain.ir ../artifacts/pow-plain.facts ../artifacts/pow-plain.plan Control/PowPlainArtifact.lean
	cd formal && $(GEN) rounds-plain structured Control.RoundsPlainArtifact ../artifacts/rounds-plain.hex ../artifacts/rounds-plain.ir ../artifacts/rounds-plain.facts ../artifacts/rounds-plain.plan Control/RoundsPlainArtifact.lean
	cd formal && $(GEN) pick structured Control.PickArtifact ../artifacts/pick.hex ../artifacts/pick.ir ../artifacts/pick.facts ../artifacts/pick.plan Control/PickArtifact.lean
	cd formal && $(GEN) pow structured Control.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.facts ../artifacts/pow.plan Control/PowArtifact.lean
	cd formal && $(GEN) rounds structured Control.RoundsArtifact ../artifacts/rounds.hex ../artifacts/rounds.ir ../artifacts/rounds.facts ../artifacts/rounds.plan Control/RoundsArtifact.lean

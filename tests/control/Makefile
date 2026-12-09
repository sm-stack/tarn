# Kernels written to take the rules for control flow: tests, not examples.
#
# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.
# cost    the optimizer's cost model beside the runs, for these artifacts
#         (part of `check`).

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
OUT     := baseline/out-r500/Control.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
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
# landThen(uint256,uint256,uint256)
LTHEN   := 66387b6d
# landIn(uint256,uint256,uint256)
LIN     := 825d1b37
# landWays(uint256,uint256,uint256)
LWAYS   := 53cd6516
# pickPair(uint256,uint256,uint256)
PAIR    := d3e0b781
# pickApart(uint256,uint256,uint256)
APART   := ec9ae42d
# blendTwice(uint256,uint256)
BLEND   := 672c1030
# lateSum(uint256)
LATE    := 60ae2e0e
# askTwice(uint256,uint256)
ASK     := 98c4cac9
# sideAsk(uint256,uint256)
SIDE    := 9d9467ce
# pickWord(uint256,uint256,uint256)
WORD    := ded45d10
# bitPairs(uint256)
BITS    := e801e229

.PHONY: check lean tamper diff cost regen proofs tools harness forms

check: lean tamper diff cost

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy of the loop that reads a table must be refused, and
# each corrupted fact about that loop in the kernel of words.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) rounds-plain tamper Control.RoundsPlainTamper Control.RoundsPlainArtifact ../artifacts/rounds-plain.hex ../artifacts/rounds-plain.ir ../artifacts/rounds-plain.plan RoundsPlainTamper.lean
	cd formal && $(GEN) rounds-plain tamper-facts Control.RoundsPlainFactsTamper Control.RoundsPlainArtifact ../artifacts/rounds-plain.hex ../artifacts/rounds-plain.ir ../artifacts/rounds-plain.facts ../artifacts/rounds-plain.plan RoundsPlainFactsTamper.lean
	cd formal && lake env lean RoundsPlainTamper.lean && lake env lean RoundsPlainFactsTamper.lean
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
	cd formal && lake env lean TowerCallsTamper.lean && lake env lean TowerFactsTamper.lean
	# A function that branches: the rule for a branch refuses in a function
	# what it refuses elsewhere, a JUMPI made a JUMP, and the upper check a
	# branch whose arms are exchanged, among the facts of the function's body,
	# and each corrupted sum where a zero was folded away.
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
	# A function that writes its results where a hash takes them, at an
	# address each call gives it: the function writing a result one byte
	# beside its place, a call that gives an address below the bound it
	# asks, a state after the call that says the results lie elsewhere,
	# and a region one byte short of what the function writes. The hash
	# has a part stored after the last call, over what the last result's
	# store left there.
	cd formal && $(GEN) land-then tamper-calls Control.LandThenCallsTamper ../artifacts/land-then.hex ../artifacts/land-then.ir ../artifacts/land-then.plan LandThenCallsTamper.lean beside bounds place region return result
	cd formal && $(GEN) land-then tamper-facts Control.LandThenFactsTamper Control.LandThenArtifact ../artifacts/land-then.hex ../artifacts/land-then.ir ../artifacts/land-then.facts LandThenFactsTamper.lean
	cd formal && lake env lean LandThenCallsTamper.lean && lake env lean LandThenFactsTamper.lean
	# The same where the calls that write are made by a function's code:
	# the address below the bound, the results said to lie elsewhere, and
	# the region one byte short.
	cd formal && $(GEN) land-in tamper-calls Control.LandInCallsTamper ../artifacts/land-in.hex ../artifacts/land-in.ir ../artifacts/land-in.plan LandInCallsTamper.lean bounds place region return result
	cd formal && $(GEN) land-in tamper-facts Control.LandInFactsTamper Control.LandInArtifact ../artifacts/land-in.hex ../artifacts/land-in.ir ../artifacts/land-in.facts LandInFactsTamper.lean
	cd formal && lake env lean LandInCallsTamper.lean && lake env lean LandInFactsTamper.lean
	# Such a function with a chain of tests of a count under a mask, a jump
	# by a table whose side for no hash has no code: the mask 3 said to be
	# 7, in the code and in the kernel of words, which asks a place of four
	# values that have none; the table's bytes for two counts exchanged,
	# every place one past its JUMPDEST, and the count said to be another
	# node; and the join of the sides, which hashed a different number of
	# times, said to remember a write only one of them made. With them the
	# cases of a function that writes at an address.
	cd formal && $(GEN) land-ways tamper-calls Control.LandWaysCallsTamper ../artifacts/land-ways.hex ../artifacts/land-ways.ir ../artifacts/land-ways.plan LandWaysCallsTamper.lean join mask table places node beside bounds place region return result
	cd formal && $(GEN) land-ways tamper-facts Control.LandWaysFactsTamper Control.LandWaysArtifact ../artifacts/land-ways.hex ../artifacts/land-ways.ir ../artifacts/land-ways.facts LandWaysFactsTamper.lean
	cd formal && lake env lean LandWaysCallsTamper.lean && lake env lean LandWaysFactsTamper.lean
	# A value and a condition one test chooses, a call on a side: one
	# branch for the two, the call on its side and the requirement tested
	# on each, in a function and in the kernel's own code. The cases of a
	# call and of a branch in a function, the facts of the kernel of
	# words, and what only one branch for several choices gives rise to:
	# a side that tests another word than the requirement it is to test,
	# and a join that says the two choices lie in each other's slot.
	cd formal && $(GEN) pick-pair tamper-calls Control.PickPairCallsTamper ../artifacts/pick-pair.hex ../artifacts/pick-pair.ir ../artifacts/pick-pair.plan PickPairCallsTamper.lean branch return result asked slots
	cd formal && $(GEN) pick-pair tamper-facts Control.PickPairFactsTamper Control.PickPairArtifact ../artifacts/pick-pair.hex ../artifacts/pick-pair.ir ../artifacts/pick-pair.facts PickPairFactsTamper.lean
	cd formal && lake env lean PickPairCallsTamper.lean && lake env lean PickPairFactsTamper.lean
	# Three choices of one test, the second between results of calls made
	# outside the sides: the first and the third one branch, the second
	# its own. The join of the one branch said to hold its two choices in
	# each other's slot, and the facts of the kernel of words. Its calls
	# come after a join, where no case of a call is written.
	cd formal && $(GEN) pick-apart tamper-calls Control.PickApartCallsTamper ../artifacts/pick-apart.hex ../artifacts/pick-apart.ir ../artifacts/pick-apart.plan PickApartCallsTamper.lean slots
	cd formal && $(GEN) pick-apart tamper-facts Control.PickApartFactsTamper Control.PickApartArtifact ../artifacts/pick-apart.hex ../artifacts/pick-apart.ir ../artifacts/pick-apart.facts PickApartFactsTamper.lean
	cd formal && lake env lean PickApartCallsTamper.lean && lake env lean PickApartFactsTamper.lean
	# A function laid out as a second graph computes it: the cases of a
	# call, and the facts of its body, which are sums of the source's
	# nodes: a number that a sum is multiplied by, one more.
	cd formal && $(GEN) blend-twice tamper-calls Control.BlendTwiceCallsTamper ../artifacts/blend-twice.hex ../artifacts/blend-twice.ir ../artifacts/blend-twice.plan BlendTwiceCallsTamper.lean return result back
	cd formal && $(GEN) blend-twice tamper-facts Control.BlendTwiceFactsTamper Control.BlendTwiceArtifact ../artifacts/blend-twice.hex ../artifacts/blend-twice.ir ../artifacts/blend-twice.facts BlendTwiceFactsTamper.lean
	cd formal && lake env lean BlendTwiceCallsTamper.lean && lake env lean BlendTwiceFactsTamper.lean
	# A kernel laid out with each operation where it is first needed, in
	# the form the optimizer kept and with its function called: the facts
	# of each kernel of words, and of the second the cases of a call, its
	# calls being made where the fold comes to them.
	cd formal && $(GEN) late-sum-$$(cat ../artifacts/late-sum.form) tamper-facts Control.LateSumFactsTamper Control.LateSumArtifact ../artifacts/late-sum.hex ../artifacts/late-sum.ir ../artifacts/late-sum.facts LateSumFactsTamper.lean
	cd formal && $(GEN) late-sum-called tamper-calls Control.LateSumCalledCallsTamper ../artifacts/late-sum-called.hex ../artifacts/late-sum-called.ir ../artifacts/late-sum-called.plan LateSumCalledCallsTamper.lean return result back
	cd formal && $(GEN) late-sum-called tamper-facts Control.LateSumCalledFactsTamper Control.LateSumCalledArtifact ../artifacts/late-sum-called.hex ../artifacts/late-sum-called.ir ../artifacts/late-sum-called.facts LateSumCalledFactsTamper.lean
	cd formal && lake env lean LateSumFactsTamper.lean && lake env lean LateSumCalledCallsTamper.lean && lake env lean LateSumCalledFactsTamper.lean
	# One condition required twice: the facts of its kernel of words, a
	# requirement said to be on another node among them.
	cd formal && $(GEN) ask-twice tamper-facts Control.AskTwiceFactsTamper Control.AskTwiceArtifact ../artifacts/ask-twice.hex ../artifacts/ask-twice.ir ../artifacts/ask-twice.facts AskTwiceFactsTamper.lean
	cd formal && lake env lean AskTwiceFactsTamper.lean
	# A choice between outcomes: the facts of its kernel of words, where a
	# side's requirement is a choice of the condition and 1; and, each
	# side testing its own requirement inside the one branch, a side that
	# tests another word.
	cd formal && $(GEN) side-ask tamper-facts Control.SideAskFactsTamper Control.SideAskArtifact ../artifacts/side-ask.hex ../artifacts/side-ask.ir ../artifacts/side-ask.facts SideAskFactsTamper.lean
	cd formal && $(GEN) side-ask tamper-calls Control.SideAskCallsTamper ../artifacts/side-ask.hex ../artifacts/side-ask.ir ../artifacts/side-ask.plan SideAskCallsTamper.lean asked
	cd formal && lake env lean SideAskFactsTamper.lean && lake env lean SideAskCallsTamper.lean
	# A branch on a word of the call as it is: the upper check's cases.
	cd formal && $(GEN) pick-word tamper-facts Control.PickWordFactsTamper Control.PickWordArtifact ../artifacts/pick-word.hex ../artifacts/pick-word.ir ../artifacts/pick-word.facts PickWordFactsTamper.lean
	cd formal && lake env lean PickWordFactsTamper.lean
	# Eighteen tests that each choose two values, one branch a test: the
	# upper check's cases, and a join that says the two choices lie in
	# each other's slot.
	cd formal && $(GEN) bit-pairs tamper-facts Control.BitPairsFactsTamper Control.BitPairsArtifact ../artifacts/bit-pairs.hex ../artifacts/bit-pairs.ir ../artifacts/bit-pairs.facts BitPairsFactsTamper.lean
	cd formal && $(GEN) bit-pairs tamper-calls Control.BitPairsCallsTamper ../artifacts/bit-pairs.hex ../artifacts/bit-pairs.ir ../artifacts/bit-pairs.plan BitPairsCallsTamper.lean slots
	cd formal && lake env lean BitPairsFactsTamper.lean && lake env lean BitPairsCallsTamper.lean

# The optimizer's cost model beside revm. `adder` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's. The counts are those of `diff`; a chain of tests is run on words
# below 5, which reach each of its sides, and the four counts of `landWays` on
# words below 256, of which those that end in 255 hash three times in each.
# `pickPair` and `sideAsk` have one branch for the choices of one test, so a
# call takes the costlier side of all of them at once. `pickApart` has two
# branches on one test, each dearer on another side: no call takes the
# costlier side of both (`path:any`), and each is held to the way it took.
cost: diff
	$(EVMRUN) cost artifacts/rounds-plain.hex artifacts/rounds-plain.gas 2 1000 $(ROUNDS) cap:1:17
	$(EVMRUN) cost artifacts/gold-rounds.hex artifacts/gold-rounds.gas 2 1000 $(GOLD) cap:1:9
	$(EVMRUN) cost artifacts/two-powers-plain.hex artifacts/two-powers-plain.gas 2 1000 $(TWO) cap:1:60
	$(EVMRUN) cost artifacts/tower.hex artifacts/tower.gas 3 1000 $(TOWER) cap:1:20 cap:2:6
	$(EVMRUN) cost artifacts/two-picks.hex artifacts/two-picks.gas 3 1000 $(PICKS) cap:0:2 cap:1:2
	$(EVMRUN) cost artifacts/two-ways-plain.hex artifacts/two-ways-plain.gas 3 1000 $(WAYS) cap:0:5 cap:1:5
	$(EVMRUN) cost artifacts/skip-way-plain.hex artifacts/skip-way-plain.gas 2 1000 $(SKIP) cap:0:5
	$(EVMRUN) cost artifacts/hash-rounds.hex artifacts/hash-rounds.gas 2 1000 $(HROUNDS) cap:1:17
	$(EVMRUN) cost artifacts/two-hashes.hex artifacts/two-hashes.gas 2 1000 $(HASHES)
	$(EVMRUN) cost artifacts/land-then.hex artifacts/land-then.gas 3 1000 $(LTHEN)
	$(EVMRUN) cost artifacts/land-in.hex artifacts/land-in.gas 3 1000 $(LIN)
	$(EVMRUN) cost artifacts/land-ways.hex artifacts/land-ways.gas 3 5000 $(LWAYS) cap:0:256
	$(EVMRUN) cost artifacts/pick-pair.hex artifacts/pick-pair.gas 3 1000 $(PAIR) cap:0:4
	$(EVMRUN) cost artifacts/pick-apart.hex artifacts/pick-apart.gas 3 1000 $(APART) cap:0:4 path:any
	$(EVMRUN) cost artifacts/blend-twice.hex artifacts/blend-twice.gas 2 1000 $(BLEND)
	$(EVMRUN) cost artifacts/late-sum.hex artifacts/late-sum.gas 1 1000 $(LATE)
	$(EVMRUN) cost artifacts/late-sum-called.hex artifacts/late-sum-called.gas 1 1000 $(LATE)
	$(EVMRUN) cost artifacts/ask-twice.hex artifacts/ask-twice.gas 2 1000 $(ASK) cap:1:3
	$(EVMRUN) cost artifacts/side-ask.hex artifacts/side-ask.gas 2 1000 $(SIDE) cap:0:4 cap:1:4
	$(EVMRUN) cost artifacts/pick-word.hex artifacts/pick-word.gas 3 1000 $(WORD) cap:0:2
	# The costlier path is one way of 2^18, the first bit clear and the
	# others set: a call that takes it is written here.
	mkdir -p out && printf '%064x\n' 262142 > out/bit-pairs.txt
	$(EVMRUN) cost artifacts/bit-pairs.hex artifacts/bit-pairs.gas 1 1000 $(BITS) cap:0:262144 in:out/bit-pairs.txt

diff: tools harness
	# The loop that reads a table, read from a plain function: up to the
	# sixteen turns the table has, then counts that must revert.
	$(EVMRUN) diff $(OUT)/Rounds.json artifacts/rounds-plain.hex 2 5000 $(ROUNDS) cap:1:17
	$(EVMRUN) diff $(OUT)/Rounds.json artifacts/rounds-plain.hex 2 1000 $(ROUNDS) cap:1:40
	# The same loop written with `Build` is laid out to the same bytes. No
	# artifact is kept of it: it is built here, each time, and compared.
	# The reader writes other nodes than `Build` does (the two graphs
	# differ), so this holds only while the optimizer does not mind how a
	# source wrote the same steps.
	mkdir -p out/same
	cd formal && $(EXPORT) rounds > ../out/rounds.graph
	$(ADDER) lean out/rounds.graph out/same rounds > /dev/null
	cmp out/same/rounds.hex artifacts/rounds-plain.hex
	# Another modulus: up to the eight turns the table has, then counts that
	# must revert. The eighth turn reads the constant above the modulus.
	$(EVMRUN) diff $(OUT)/GoldRounds.json artifacts/gold-rounds.hex 2 5000 $(GOLD) cap:1:9
	$(EVMRUN) diff $(OUT)/GoldRounds.json artifacts/gold-rounds.hex 2 1000 $(GOLD) cap:1:40

	# Functions: the count of the inner loop and of the outer are kept small.
	# `twoPowersPlain` is in the form the optimizer kept.
	$(EVMRUN) diff $(OUT)/TwoPowers.json artifacts/two-powers-plain.hex 2 5000 $(TWO) cap:1:60
	$(EVMRUN) diff $(OUT)/Tower.json artifacts/tower.hex 3 5000 $(TOWER) cap:1:20 cap:2:6
	# A function that branches, called twice: any words, then conditions of
	# 0 and 1, so that each side is taken about as often.
	$(EVMRUN) diff $(OUT)/TwoPicks.json artifacts/two-picks.hex 3 5000 $(PICKS)
	$(EVMRUN) diff $(OUT)/TwoPicks.json artifacts/two-picks.hex 3 5000 $(PICKS) cap:0:2 cap:1:2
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
	# Functions that write their results where a hash takes them: in the
	# kernel's own code, with a part of the hash after the results, and
	# called by a function.
	$(EVMRUN) diff $(OUT)/LandThen.json artifacts/land-then.hex 3 5000 $(LTHEN)
	$(EVMRUN) diff $(OUT)/LandThen.json artifacts/land-in.hex 3 5000 $(LIN)
	# Such a function with a jump by a table: any word, whose low byte
	# gives the four counts.
	$(EVMRUN) diff $(OUT)/LandWays.json artifacts/land-ways.hex 3 5000 $(LWAYS)
	# A value and a condition chosen by one test: any words, then a `t` of
	# 0 to 3, which takes each side of each branch, and with it words of 0
	# to 2, of which a third has no quotient.
	$(EVMRUN) diff $(OUT)/PickPair.json artifacts/pick-pair.hex 3 5000 $(PAIR)
	$(EVMRUN) diff $(OUT)/PickPair.json artifacts/pick-pair.hex 3 5000 $(PAIR) cap:0:4
	$(EVMRUN) diff $(OUT)/PickPair.json artifacts/pick-pair.hex 3 5000 $(PAIR) cap:0:4 cap:1:3 cap:2:3
	# Three choices of one test, one between results of calls made outside
	# the sides: any words, then a `t` of 0 to 3 with words of 0 to 2, of
	# which a third has a quotient by zero.
	$(EVMRUN) diff $(OUT)/PickApart.json artifacts/pick-apart.hex 3 5000 $(APART)
	$(EVMRUN) diff $(OUT)/PickApart.json artifacts/pick-apart.hex 3 5000 $(APART) cap:0:4 cap:1:3 cap:2:3
	# A function laid out as a second graph computes it, called twice: any
	# words, then small ones.
	$(EVMRUN) diff $(OUT)/BlendTwice.json artifacts/blend-twice.hex 2 5000 $(BLEND)
	$(EVMRUN) diff $(OUT)/BlendTwice.json artifacts/blend-twice.hex 2 5000 $(BLEND) cap:0:3 cap:1:3
	# One condition required twice, by a helper called twice: any words,
	# then a divisor of 0 to 2, of which a third reverts.
	$(EVMRUN) diff $(OUT)/AskTwice.json artifacts/ask-twice.hex 2 5000 $(ASK)
	$(EVMRUN) diff $(OUT)/AskTwice.json artifacts/ask-twice.hex 2 5000 $(ASK) cap:1:3
	# Eighteen words each read once, long after they are made, in both forms:
	# any word, then a number of 0 to 3.
	$(EVMRUN) diff $(OUT)/LateSum.json artifacts/late-sum.hex 1 5000 $(LATE)
	$(EVMRUN) diff $(OUT)/LateSum.json artifacts/late-sum.hex 1 5000 $(LATE) cap:0:4
	$(EVMRUN) diff $(OUT)/LateSum.json artifacts/late-sum-called.hex 1 5000 $(LATE)
	$(EVMRUN) diff $(OUT)/LateSum.json artifacts/late-sum-called.hex 1 5000 $(LATE) cap:0:4
	# A choice between outcomes, each side with a requirement of its own:
	# any words, of which the side that subtracts reverts with its error;
	# then numbers of 0 to 3, where the side that divides reverts on 0.
	$(EVMRUN) diff $(OUT)/SideAsk.json artifacts/side-ask.hex 2 5000 $(SIDE)
	$(EVMRUN) diff $(OUT)/SideAsk.json artifacts/side-ask.hex 2 5000 $(SIDE) cap:0:4 cap:1:4
	# A branch on an argument word as it is, read by nothing before: any
	# words, then a test that is 0 for half the calls.
	$(EVMRUN) diff $(OUT)/PickWord.json artifacts/pick-word.hex 3 5000 $(WORD)
	$(EVMRUN) diff $(OUT)/PickWord.json artifacts/pick-word.hex 3 5000 $(WORD) cap:0:2
	# Eighteen tests that each choose two values: any words, then words
	# of 18 bits, which are all the tests read.
	$(EVMRUN) diff $(OUT)/BitPairs.json artifacts/bit-pairs.hex 1 5000 $(BITS)
	$(EVMRUN) diff $(OUT)/BitPairs.json artifacts/bit-pairs.hex 1 5000 $(BITS) cap:0:262144

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Control.Rounds Control.GoldRounds Control.Plain Control.Calls
	cd formal && for k in gold-rounds rounds-plain tower two-powers-plain two-powers-plain-placed two-picks two-ways-plain skip-way-plain hash-rounds two-hashes land-then land-in land-ways pick-pair pick-apart blend-twice blend-hint late-sum late-sum-placed ask-twice side-ask pick-word bit-pairs; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in gold-rounds rounds-plain tower two-picks two-ways-plain skip-way-plain hash-rounds two-hashes land-then land-in land-ways pick-pair pick-apart ask-twice side-ask pick-word bit-pairs; do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	# A plain function that calls functions has two kernels, one with them
	# called and one with them in place: the optimizer keeps the cheaper, and
	# `two-powers-plain.form` says which, for the proof to be written against.
	$(ADDER) lean out/two-powers-plain.graph artifacts two-powers-plain --placed out/two-powers-plain-placed.graph
	# A kernel with a second graph of the function it calls, a hint: the
	# function is laid out as that graph computes it where that is cheaper
	# and a certificate is found.
	$(ADDER) lean out/blend-twice.graph artifacts blend-twice --hint out/blend-hint.graph
	# A kernel no copy of which is laid out in the order as written, in
	# either form: both are laid out again with each operation where it is
	# first needed, and the cheaper kept (`late-sum.form`). Then the form
	# that calls alone, which is not the one kept: the test of a call
	# made where its results are needed. The depth of swap is asked for:
	# the search with swaps to any depth would lay a copy out, and the
	# order by need is tried only where none is.
	$(ADDER) lean out/late-sum.graph artifacts late-sum --placed out/late-sum-placed.graph --swap 6
	$(ADDER) lean out/late-sum.graph artifacts late-sum-called --swap 6
	$(MAKE) proofs

# Each kernel with functions laid out both ways, with its functions called
# and with each written in place, and which of the two the optimizer keeps.
# The artifacts here are the called form, whichever is cheaper: they are
# the tests of a call.
forms: tools
	mkdir -p out/forms
	cd formal && lake build Control.Calls
	cd formal && for k in tower two-picks tower-flat two-picks-flat; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in tower two-picks; do $(ADDER) lean out/$$k.graph out/forms $$k --placed out/$$k-flat.graph || exit 1; done

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Control.Rounds Control.GoldRounds Control.Plain Control.Calls
	cd formal && $(GEN) tower structured Control.TowerArtifact ../artifacts/tower.hex ../artifacts/tower.ir ../artifacts/tower.facts ../artifacts/tower.plan Control/TowerArtifact.lean
	cd formal && $(GEN) two-powers-plain-$$(cat ../artifacts/two-powers-plain.form) structured Control.TwoPowersPlainArtifact ../artifacts/two-powers-plain.hex ../artifacts/two-powers-plain.ir ../artifacts/two-powers-plain.facts ../artifacts/two-powers-plain.plan Control/TwoPowersPlainArtifact.lean
	cd formal && $(GEN) two-picks structured Control.TwoPicksArtifact ../artifacts/two-picks.hex ../artifacts/two-picks.ir ../artifacts/two-picks.facts ../artifacts/two-picks.plan Control/TwoPicksArtifact.lean
	cd formal && $(GEN) two-ways-plain structured Control.TwoWaysPlainArtifact ../artifacts/two-ways-plain.hex ../artifacts/two-ways-plain.ir ../artifacts/two-ways-plain.facts ../artifacts/two-ways-plain.plan Control/TwoWaysPlainArtifact.lean
	cd formal && $(GEN) skip-way-plain structured Control.SkipWayPlainArtifact ../artifacts/skip-way-plain.hex ../artifacts/skip-way-plain.ir ../artifacts/skip-way-plain.facts ../artifacts/skip-way-plain.plan Control/SkipWayPlainArtifact.lean
	cd formal && $(GEN) hash-rounds structured Control.HashRoundsArtifact ../artifacts/hash-rounds.hex ../artifacts/hash-rounds.ir ../artifacts/hash-rounds.facts ../artifacts/hash-rounds.plan Control/HashRoundsArtifact.lean
	cd formal && $(GEN) two-hashes structured Control.TwoHashesArtifact ../artifacts/two-hashes.hex ../artifacts/two-hashes.ir ../artifacts/two-hashes.facts ../artifacts/two-hashes.plan Control/TwoHashesArtifact.lean
	cd formal && $(GEN) land-then structured Control.LandThenArtifact ../artifacts/land-then.hex ../artifacts/land-then.ir ../artifacts/land-then.facts ../artifacts/land-then.plan Control/LandThenArtifact.lean
	cd formal && $(GEN) land-in structured Control.LandInArtifact ../artifacts/land-in.hex ../artifacts/land-in.ir ../artifacts/land-in.facts ../artifacts/land-in.plan Control/LandInArtifact.lean
	cd formal && $(GEN) land-ways structured Control.LandWaysArtifact ../artifacts/land-ways.hex ../artifacts/land-ways.ir ../artifacts/land-ways.facts ../artifacts/land-ways.plan Control/LandWaysArtifact.lean
	cd formal && $(GEN) pick-pair structured Control.PickPairArtifact ../artifacts/pick-pair.hex ../artifacts/pick-pair.ir ../artifacts/pick-pair.facts ../artifacts/pick-pair.plan Control/PickPairArtifact.lean
	cd formal && $(GEN) pick-apart structured Control.PickApartArtifact ../artifacts/pick-apart.hex ../artifacts/pick-apart.ir ../artifacts/pick-apart.facts ../artifacts/pick-apart.plan Control/PickApartArtifact.lean
	cd formal && $(GEN) blend-twice structured Control.BlendTwiceArtifact ../artifacts/blend-twice.hex ../artifacts/blend-twice.ir ../artifacts/blend-twice.facts ../artifacts/blend-twice.plan Control/BlendTwiceArtifact.lean
	cd formal && $(GEN) late-sum-$$(cat ../artifacts/late-sum.form) structured Control.LateSumArtifact ../artifacts/late-sum.hex ../artifacts/late-sum.ir ../artifacts/late-sum.facts ../artifacts/late-sum.plan Control/LateSumArtifact.lean
	cd formal && $(GEN) late-sum-called structured Control.LateSumCalledArtifact ../artifacts/late-sum-called.hex ../artifacts/late-sum-called.ir ../artifacts/late-sum-called.facts ../artifacts/late-sum-called.plan Control/LateSumCalledArtifact.lean
	cd formal && $(GEN) ask-twice structured Control.AskTwiceArtifact ../artifacts/ask-twice.hex ../artifacts/ask-twice.ir ../artifacts/ask-twice.facts ../artifacts/ask-twice.plan Control/AskTwiceArtifact.lean
	cd formal && $(GEN) side-ask structured Control.SideAskArtifact ../artifacts/side-ask.hex ../artifacts/side-ask.ir ../artifacts/side-ask.facts ../artifacts/side-ask.plan Control/SideAskArtifact.lean
	cd formal && $(GEN) pick-word structured Control.PickWordArtifact ../artifacts/pick-word.hex ../artifacts/pick-word.ir ../artifacts/pick-word.facts ../artifacts/pick-word.plan Control/PickWordArtifact.lean
	cd formal && $(GEN) bit-pairs structured Control.BitPairsArtifact ../artifacts/bit-pairs.hex ../artifacts/bit-pairs.ir ../artifacts/bit-pairs.facts ../artifacts/bit-pairs.plan Control/BitPairsArtifact.lean
	cd formal && $(GEN) gold-rounds structured Control.GoldRoundsArtifact ../artifacts/gold-rounds.hex ../artifacts/gold-rounds.ir ../artifacts/gold-rounds.facts ../artifacts/gold-rounds.plan Control/GoldRoundsArtifact.lean
	cd formal && $(GEN) rounds-plain structured Control.RoundsPlainArtifact ../artifacts/rounds-plain.hex ../artifacts/rounds-plain.ir ../artifacts/rounds-plain.facts ../artifacts/rounds-plain.plan Control/RoundsPlainArtifact.lean

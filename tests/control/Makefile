# Retain the EVM differential and gas tests on the reference bytecode.
# The ordered compiler's proof tests run in the project suite.
ROOT    := ../..
EVMRUN  := $(ROOT)/target/release/evmrun
OUT     := baseline/out-r500/Control.sol
ROUNDS  := e6da9213
GOLD    := 826a171b
TWO     := 3f04c901
TOWER   := 1162b845
PICKS   := 5ed0a53f
WAYS    := 31da2af8
SKIP    := f27a368c
HROUNDS := 49f411fd
HASHES  := a590b2c6
LTHEN   := 66387b6d
LIN     := 825d1b37
LWAYS   := 53cd6516
PAIR    := d3e0b781
APART   := ec9ae42d
BLEND   := 672c1030
LATE    := 60ae2e0e
ASK     := 98c4cac9
SIDE    := 9d9467ce
WORD    := ded45d10
BITS    := e801e229

.PHONY: check diff cost tools harness
check: cost

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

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

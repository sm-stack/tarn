# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.
# gas     gas on each path of mulDiv: the long division, the short one, a revert.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
OUT     := baseline/out-r500/MulDiv.sol
OUTW    := baseline/out-r500/Words.sol
OUTB    := baseline/out-r500/Bits.sol
OUTC    := baseline/out-r500/Checked.sol
OUTG    := baseline/out-r500/Gf128.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# mulDiv(uint256,uint256,uint256)
SELECT  := aa9a0912
# words(uint256,uint256,uint256)
WORDS   := 72b1d380
# log2(uint256)
LOG2    := 5456bf13
# ints(int256,int256)
INTS    := 678ef03f
# checked(uint256,uint256,uint256,uint256)
CHECKED := 1239168b
# gf128Mul(uint256,uint256)
GF128   := 0d05fdbe
# 2^128, 2^128 - 1, 0, 1 and 2^256 - 1: products and sums at the edge of a word.
HALF    := 0000000000000000000000000000000100000000000000000000000000000000
BELOW   := 00000000000000000000000000000000ffffffffffffffffffffffffffffffff
ZERO    := 0000000000000000000000000000000000000000000000000000000000000000
ONE     := 0000000000000000000000000000000000000000000000000000000000000001
MAX     := ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
# Signed numbers at their edges: the least, -1, the greatest, 0, 1, 7, -7.
EDGES   := 8000000000000000000000000000000000000000000000000000000000000000 \
           ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff \
           7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff \
           0000000000000000000000000000000000000000000000000000000000000000 \
           0000000000000000000000000000000000000000000000000000000000000001 \
           0000000000000000000000000000000000000000000000000000000000000007 \
           fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9
# And as a shift: the last that is not everything, and the first that is.
SHIFTS  := 00000000000000000000000000000000000000000000000000000000000000ff \
           0000000000000000000000000000000000000000000000000000000000000100

.PHONY: check lean tamper diff cost gas regen proofs tools harness

check: lean tamper diff cost

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy must be refused: of mulDiv's arithmetic before its
# requirement and of the requirement, written with `Build` and as a plain
# function; of each kind of instruction in words; and of the facts about
# mulDiv's kernel of words.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && for pair in muldiv:MulDiv words:Words log2:Log2 ints:Ints checked:Checked muldiv-plain:MulDivPlain gf128:Gf128; do \
	  k=$${pair%%:*}; m=$${pair##*:}; \
	  $(GEN) $$k tamper Math.$${m}Tamper Math.$${m}Artifact ../artifacts/$$k.hex ../artifacts/$$k.ir ../artifacts/$$k.plan $${m}Tamper.lean && \
	  lake env lean $${m}Tamper.lean || exit 1; done
	cd formal && $(GEN) muldiv tamper-facts Math.MulDivFactsTamper Math.MulDivArtifact ../artifacts/muldiv.hex ../artifacts/muldiv.ir ../artifacts/muldiv.facts MulDivFactsTamper.lean
	cd formal && $(GEN) muldiv-plain tamper-facts Math.MulDivPlainFactsTamper Math.MulDivPlainArtifact ../artifacts/muldiv-plain.hex ../artifacts/muldiv-plain.ir ../artifacts/muldiv-plain.facts MulDivPlainFactsTamper.lean
	cd formal && lake env lean MulDivFactsTamper.lean && lake env lean MulDivPlainFactsTamper.lean

# Against the Solidity and against the hand-written Yul: any three words (a
# seventh revert), then small factors for the short division, then a small
# divisor, where nearly all revert.
# The optimizer's cost model beside revm. `adder` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's. The model prices an EXP at an exponent of one byte, each further
# byte being 50 gas more, and the check counts every EXP so: `ints` is run on
# exponents below 256.
cost: diff
	for k in muldiv muldiv-plain; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 3 1000 $(SELECT) || exit 1; done
	$(EVMRUN) cost artifacts/words.hex artifacts/words.gas 3 1000 $(WORDS)
	$(EVMRUN) cost artifacts/log2.hex artifacts/log2.gas 1 1000 $(LOG2) bits:0
	$(EVMRUN) cost artifacts/ints.hex artifacts/ints.gas 2 1000 $(INTS) cap:1:256
	$(EVMRUN) cost artifacts/checked.hex artifacts/checked.gas 4 1000 $(CHECKED) cap:0:4000000000 cap:1:4000000000
	for k in gf128 gf128-bits; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 2 1000 $(GF128) bits:0 bits:1 || exit 1; done

diff: tools harness
	$(EVMRUN) diff $(OUT)/MulDiv.json artifacts/muldiv.hex 3 5000 $(SELECT)
	$(EVMRUN) diff $(OUT)/MulDiv.json artifacts/muldiv.hex 3 5000 $(SELECT) cap:0:1000000007 cap:1:1000000007
	$(EVMRUN) diff $(OUT)/MulDiv.json artifacts/muldiv.hex 3 5000 $(SELECT) cap:2:4000000000
	$(EVMRUN) diff $(OUT)/MulDivYul.json artifacts/muldiv.hex 3 5000 $(SELECT)
	$(EVMRUN) diff $(OUT)/MulDivYul.json artifacts/muldiv.hex 3 5000 $(SELECT) cap:0:1000000007 cap:1:1000000007
	# The function read from plain Lean compiles to the same bytes; it is run
	# all the same, on the three kinds of input.
	cmp artifacts/muldiv.hex artifacts/muldiv-plain.hex
	$(EVMRUN) diff $(OUT)/MulDiv.json artifacts/muldiv-plain.hex 3 5000 $(SELECT)
	$(EVMRUN) diff $(OUT)/MulDiv.json artifacts/muldiv-plain.hex 3 5000 $(SELECT) cap:0:1000000007 cap:1:1000000007
	$(EVMRUN) diff $(OUT)/MulDiv.json artifacts/muldiv-plain.hex 3 5000 $(SELECT) cap:2:4000000000
	# words: any three words, then a modulus of 0 to 2, then operands near each other.
	$(EVMRUN) diff $(OUTW)/Words.json artifacts/words.hex 3 5000 $(WORDS)
	$(EVMRUN) diff $(OUTW)/Words.json artifacts/words.hex 3 5000 $(WORDS) cap:2:3
	$(EVMRUN) diff $(OUTW)/Words.json artifacts/words.hex 3 5000 $(WORDS) cap:0:5 cap:1:5
	# log2: words of every size, against the Solidity and the hand-written Yul.
	$(EVMRUN) diff $(OUTB)/Log2.json artifacts/log2.hex 1 5000 $(LOG2) bits:0
	$(EVMRUN) diff $(OUTB)/Log2Yul.json artifacts/log2.hex 1 5000 $(LOG2) bits:0
	# ints: every pair of edges first, then any words, small shifts, and every size.
	mkdir -p out
	for a in $(EDGES); do for b in $(EDGES) $(SHIFTS); do echo "$$a$$b"; done; done > out/signed.txt
	$(EVMRUN) diff $(OUTB)/Ints.json artifacts/ints.hex 2 5000 $(INTS) in:out/signed.txt
	$(EVMRUN) diff $(OUTB)/Ints.json artifacts/ints.hex 2 5000 $(INTS) cap:1:300
	$(EVMRUN) diff $(OUTB)/Ints.json artifacts/ints.hex 2 5000 $(INTS) bits:0 bits:1
	# checked: a product and a sum that just fit and just do not, a zero
	# divisor alone and after an overflow; then any words (nearly all
	# overflow), small factors, small factors with a divisor of 0 to 2, and
	# every size.
	for line in $(HALF)$(HALF)$(ZERO)$(ONE) $(HALF)$(BELOW)$(HALF)$(ONE) $(HALF)$(BELOW)$(BELOW)$(ONE) \
	  $(BELOW)$(BELOW)$(MAX)$(ONE) $(ONE)$(ONE)$(MAX)$(ONE) $(ONE)$(ONE)$(ONE)$(ZERO) $(HALF)$(HALF)$(ZERO)$(ZERO) \
	  $(ZERO)$(MAX)$(MAX)$(ONE) $(ZERO)$(ZERO)$(ZERO)$(ZERO) $(MAX)$(ONE)$(ZERO)$(MAX) $(MAX)$(ONE)$(ONE)$(MAX); do \
	  echo $$line; done > out/checked.txt
	$(EVMRUN) diff $(OUTC)/Checked.json artifacts/checked.hex 4 5000 $(CHECKED) in:out/checked.txt
	$(EVMRUN) diff $(OUTC)/Checked.json artifacts/checked.hex 4 5000 $(CHECKED) cap:0:4000000000 cap:1:4000000000
	$(EVMRUN) diff $(OUTC)/Checked.json artifacts/checked.hex 4 5000 $(CHECKED) cap:0:4000000000 cap:1:4000000000 cap:3:3
	$(EVMRUN) diff $(OUTC)/Checked.json artifacts/checked.hex 4 5000 $(CHECKED) bits:0 bits:1 bits:2
	# The product in a binary field, by integer products and a bit at a time:
	# leanVM's vectors with their answers first, then any words, against the
	# Solidity that follows the definition; then one against the other on
	# words of every size.
	$(EVMRUN) diff $(OUTG)/Gf128.json artifacts/gf128.hex 2 5000 $(GF128) in:baseline/gf128-vectors.txt
	$(EVMRUN) diff $(OUTG)/Gf128.json artifacts/gf128-bits.hex 2 5000 $(GF128) in:baseline/gf128-vectors.txt
	$(EVMRUN) diff artifacts/gf128-bits.hex artifacts/gf128.hex 2 5000 $(GF128) bits:0 bits:1

gas: tools harness
	mkdir -p out
	printf '8000000000000000000000000000000000000000000000000000000000003039%s%s\n' 40000000000000000000000000000000000000000000000000000000000003e7 ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff > out/long.txt
	printf '%064x%064x%064x\n' 123456789 987654321 1000003 > out/short.txt
	printf '%064x%064x%064x\n' 5 7 0 > out/zero.txt
	for b in MulDiv MulDivYul; do for f in long short zero; do \
	  $(EVMRUN) diff $(OUT)/$$b.json artifacts/muldiv.hex 3 0 $(SELECT) in:out/$$f.txt; done; done

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Math.MulDiv Math.Words Math.Log2 Math.Ints Math.Checked Math.MulDivPlain Math.Gf128
	cd formal && for k in muldiv words log2 ints checked muldiv-plain gf128 gf128-bits; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in words log2 ints checked gf128 gf128-bits; do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	# `mulDiv` branches once, on whether the product fits a word. The side for
	# one that fits is the cheaper, and is the one laid out to pay no jump:
	# the tool does not know which way a call goes more often.
	for k in muldiv muldiv-plain; do $(ADDER) lean out/$$k.graph artifacts $$k --fall-cheap 1 || exit 1; done
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Math.MulDiv Math.Words Math.Log2 Math.Ints Math.Checked Math.MulDivPlain Math.Gf128
	cd formal && for pair in muldiv:MulDiv words:Words log2:Log2 ints:Ints checked:Checked muldiv-plain:MulDivPlain gf128:Gf128 gf128-bits:Gf128Bits; do \
	  k=$${pair%%:*}; m=$${pair##*:}; \
	  $(GEN) $$k structured Math.$${m}Artifact ../artifacts/$$k.hex ../artifacts/$$k.ir ../artifacts/$$k.facts ../artifacts/$$k.plan Math/$${m}Artifact.lean || exit 1; done

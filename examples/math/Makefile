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

.PHONY: check lean tamper diff gas regen proofs tools harness

check: lean tamper diff

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy must be refused: of mulDiv's arithmetic before its
# requirement and of the requirement, and of each kind of instruction in words.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) muldiv tamper Math.Tamper Math.MulDivArtifact ../artifacts/muldiv.hex ../artifacts/muldiv.plan Tamper.lean
	cd formal && $(GEN) words tamper Math.WordsTamper Math.WordsArtifact ../artifacts/words.hex ../artifacts/words.plan WordsTamper.lean
	cd formal && $(GEN) log2 tamper Math.Log2Tamper Math.Log2Artifact ../artifacts/log2.hex ../artifacts/log2.plan Log2Tamper.lean
	cd formal && $(GEN) ints tamper Math.IntsTamper Math.IntsArtifact ../artifacts/ints.hex ../artifacts/ints.plan IntsTamper.lean
	cd formal && lake env lean Tamper.lean && lake env lean WordsTamper.lean
	cd formal && lake env lean Log2Tamper.lean && lake env lean IntsTamper.lean

# Against the Solidity and against the hand-written Yul: any three words (a
# seventh revert), then small factors for the short division, then a small
# divisor, where nearly all revert.
diff: tools harness
	$(EVMRUN) diff $(OUT)/MulDiv.json artifacts/muldiv.hex 3 5000 $(SELECT)
	$(EVMRUN) diff $(OUT)/MulDiv.json artifacts/muldiv.hex 3 5000 $(SELECT) cap:0:1000000007 cap:1:1000000007
	$(EVMRUN) diff $(OUT)/MulDiv.json artifacts/muldiv.hex 3 5000 $(SELECT) cap:2:4000000000
	$(EVMRUN) diff $(OUT)/MulDivYul.json artifacts/muldiv.hex 3 5000 $(SELECT)
	$(EVMRUN) diff $(OUT)/MulDivYul.json artifacts/muldiv.hex 3 5000 $(SELECT) cap:0:1000000007 cap:1:1000000007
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
	cd formal && lake build Math.MulDiv Math.Words Math.Log2 Math.Ints
	cd formal && for k in muldiv words log2 ints; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in muldiv words log2 ints; do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Math.MulDiv Math.Words Math.Log2 Math.Ints
	cd formal && $(GEN) muldiv structured Math.MulDivArtifact ../artifacts/muldiv.hex ../artifacts/muldiv.plan Math/MulDivArtifact.lean
	cd formal && $(GEN) words structured Math.WordsArtifact ../artifacts/words.hex ../artifacts/words.plan Math/WordsArtifact.lean
	cd formal && $(GEN) log2 structured Math.Log2Artifact ../artifacts/log2.hex ../artifacts/log2.plan Math/Log2Artifact.lean
	cd formal && $(GEN) ints structured Math.IntsArtifact ../artifacts/ints.hex ../artifacts/ints.plan Math/IntsArtifact.lean

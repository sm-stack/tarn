# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.
# gas     gas on each path of mulDiv: the long division, the short one, a revert.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
OUT     := baseline/out-r500/MulDiv.sol
OUTW    := baseline/out-r500/Words.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# mulDiv(uint256,uint256,uint256)
SELECT  := aa9a0912
# words(uint256,uint256,uint256)
WORDS   := 72b1d380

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
	cd formal && lake env lean Tamper.lean && lake env lean WordsTamper.lean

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
	cd formal && lake build Math.MulDiv Math.Words
	cd formal && $(EXPORT) muldiv > ../out/muldiv.graph && $(EXPORT) words > ../out/words.graph
	$(ADDER) lean out/muldiv.graph artifacts muldiv
	$(ADDER) lean out/words.graph artifacts words
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Math.MulDiv Math.Words
	cd formal && $(GEN) muldiv structured Math.MulDivArtifact ../artifacts/muldiv.hex ../artifacts/muldiv.plan Math/MulDivArtifact.lean
	cd formal && $(GEN) words structured Math.WordsArtifact ../artifacts/words.hex ../artifacts/words.plan Math/WordsArtifact.lean

# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.
# gas     what a hash costs in each piece, beside the verifier's own statements.
# spec    EthLib's definition, kept in `spec/`, and the verifier's bytecode on
#         the verifier's known answers, and on eight signatures that are not.
# model   the model of `Evm.lean` beside revm, on codes assembled by hand.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
INPUTS  := $(ROOT)/target/release/sphincs-rs
OUT     := baseline/out-r200/Pieces.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
KERNELS := climb climb8 chain
# climb8(bytes32,bytes32,uint256,bytes32,bytes), climb4 likewise
CLIMB8  := 92d3d58d
CLIMB4  := a24e7abf
# climb(bytes32,bytes32,uint256,bytes32,uint256,bytes)
CLIMB   := fa08470a
# chain(bytes32,bytes32,uint256,uint256), and the verifier's chain(uint256,bytes32,uint256)
CHAIN   := e6e780e4
THEIRS  := e0ec66a8
# verify(bytes32,bytes32,bytes32,bytes)
VERIFY  := 2bf6eda8
VERIFIER := baseline/out-r200/LeanSphincsLayeredAsm.sol/LeanSphincsLayeredAsm.json

.PHONY: check lean tamper diff gas regen proofs tools harness spec model

check: lean tamper diff spec model

tools:
	$(MAKE) -C $(ROOT) build

# `baseline/src/Pieces.sol` holds the statements of LeanSphincsLayeredAsm.sol
# for these pieces, built with that repository's settings: solc 0.8.33,
# via-IR, 200 runs.
harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy must be refused: of the code written out, by the lower
# check; of the facts about each kernel of words, by the upper one.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) climb8 tamper Sphincs.Climb8Tamper Sphincs.Climb8Artifact ../artifacts/climb8.hex ../artifacts/climb8.ir ../artifacts/climb8.plan Climb8Tamper.lean
	cd formal && $(GEN) climb8 tamper-facts Sphincs.Climb8FactsTamper Sphincs.Climb8Artifact ../artifacts/climb8.hex ../artifacts/climb8.ir ../artifacts/climb8.facts Climb8FactsTamper.lean
	cd formal && $(GEN) climb tamper-facts Sphincs.ClimbFactsTamper Sphincs.ClimbArtifact ../artifacts/climb.hex ../artifacts/climb.ir ../artifacts/climb.facts ../artifacts/climb.plan ClimbFactsTamper.lean
	cd formal && $(GEN) chain tamper-facts Sphincs.ChainFactsTamper Sphincs.ChainArtifact ../artifacts/chain.hex ../artifacts/chain.ir ../artifacts/chain.facts ../artifacts/chain.plan ChainFactsTamper.lean
	cd formal && for m in Climb8 Climb8Facts ClimbFacts ChainFacts; do lake env lean $${m}Tamper.lean || exit 1; done

# The climbs against the verifier's own statements, on calls laid out as
# the ABI lays out a path: written out for eight levels, and in a loop for
# heights 0 to 24. The chain against Solidity on whole words, which is not
# the verifier's chain: on any words, then with a shift that reaches the word.
diff: tools harness
	mkdir -p out
	$(INPUTS) climb8 5000 > out/climb8.txt
	$(INPUTS) climb 5000 > out/climb.txt
	$(EVMRUN) diff $(OUT)/Theirs.json artifacts/climb8.hex 10 0 $(CLIMB8) in:out/climb8.txt
	$(EVMRUN) diff $(OUT)/Looped.json artifacts/climb.hex 6 0 $(CLIMB) in:out/climb.txt
	$(EVMRUN) diff $(OUT)/Aligned.json artifacts/chain.hex 4 5000 $(CHAIN)
	$(EVMRUN) diff $(OUT)/Aligned.json artifacts/chain.hex 4 5000 $(CHAIN) cap:3:200

# `baseline/kat.txt` holds the verifier's six known answers, a line each:
# the public key (root, then P), the message and the signature. The
# definition must say true of each, and the verifier's code return 1 for the
# call Solidity would make: P and the root each in the high half of a word,
# the message, then the signature as `bytes`. Then the first of them with
# one hex digit of its signature changed, at eight places from its first
# bytes to its last (`sphincs-rs forged`): the definition must say false of
# each, and the verifier's code return 0.
spec: tools harness
	cd spec && lake build EthLib.Cryptography.Sphincs.Verify EthLib.Cryptography.Sphincs.Serialization
	while read key message sig; do \
	  said=$$(cd spec && lake env lean --run Run.lean $$key $$message $$sig); \
	  zeros=00000000000000000000000000000000; root=$$(echo $$key | cut -c1-32); seed=$$(echo $$key | cut -c33-64); \
	  call=$(VERIFY)$$seed$$zeros$$root$$zeros$$message$$(printf '%064x%064x' 128 7740)$${sig}00000000; \
	  ran=$$($(EVMRUN) call $(VERIFIER) $$call); \
	  echo "definition $$said, verifier $${ran#ret=}" | cut -c1-110; \
	  [ "$$said" = true ] || exit 1; \
	  case "$$ran" in ret=0000000000000000000000000000000000000000000000000000000000000001\ *) ;; *) exit 1;; esac; \
	done < baseline/kat.txt
	mkdir -p out
	$(INPUTS) forged baseline/kat.txt > out/forged.txt
	while read key message sig; do \
	  said=$$(cd spec && lake env lean --run Run.lean $$key $$message $$sig); \
	  zeros=00000000000000000000000000000000; root=$$(echo $$key | cut -c1-32); seed=$$(echo $$key | cut -c33-64); \
	  call=$(VERIFY)$$seed$$zeros$$root$$zeros$$message$$(printf '%064x%064x' 128 7740)$${sig}00000000; \
	  ran=$$($(EVMRUN) call $(VERIFIER) $$call); \
	  echo "forged: definition $$said, verifier $${ran#ret=}" | cut -c1-110; \
	  [ "$$said" = false ] || exit 1; \
	  case "$$ran" in ret=0000000000000000000000000000000000000000000000000000000000000000\ *) ;; *) exit 1;; esac; \
	done < out/forged.txt

# `model/Cases.lean` runs the model on short codes that take the ways
# through memory no artifact takes: stores that overlap, loads of what was
# never written, hashes, copies of code and reverts at places and lengths
# that are no multiples of 32. The model's hash is EthLib's Keccak-256 in
# Lean. Each code is then run in revm, which must return or revert with
# the same bytes.
model: tools
	$(MAKE) -C $(ROOT) lean
	cd spec && lake build EthLib.Cryptography.Hash.Keccak
	mkdir -p out
	cd model && lake env lean --run Cases.lean > ../out/model.txt
	[ $$(wc -l < out/model.txt) -ge 20 ]
	while read name code data said; do \
	  echo $$code > out/model.hex; \
	  ran=$$($(EVMRUN) call out/model.hex $$data | sed 's/ gas=[0-9]*//'); \
	  if [ "$$ran" = "$$said" ]; then echo "$$name: the model and revm agree"; \
	  else echo "$$name: the model says $$said, revm $$ran"; exit 1; fi; \
	done < out/model.txt

# A chain of 0 to 3 steps; eight levels written out, and four of the
# verifier's for what one costs; the loop at heights 0, 8 and 16.
gas: tools harness
	@mkdir -p out; $(INPUTS) climb8 1 > out/one8.txt; \
	  a=1111111111111111111111111111111100000000000000000000000000000000; \
	  v=abcdefabcdefabcdefabcdefabcdefab00000000000000000000000000000000; \
	  w() { printf "%064x" $$1; }; \
	  echo "chain, 0 to 3 steps: verifier $$(for n in 0 1 2 3; do printf '%s ' $$($(EVMRUN) gas $(OUT)/Theirs.json $(THEIRS)$$(w 1)$$v$$(w $$n)); done), ours $$(for d in 3 2 1 0; do printf '%s ' $$($(EVMRUN) gas artifacts/chain.hex $(CHAIN)$$a$$v$$(w $$d)$$(w 0)); done)"; \
	  echo "levels written out: verifier 8 $$($(EVMRUN) gas $(OUT)/Theirs.json $(CLIMB8)$$(cat out/one8.txt)), 4 $$($(EVMRUN) gas $(OUT)/Theirs.json $(CLIMB4)$$(cat out/one8.txt)); ours 8 $$($(EVMRUN) gas artifacts/climb8.hex $(CLIMB8)$$(cat out/one8.txt))"; \
	  echo "loop, heights 0 8 16: verifier's statements $$(for h in 0 8 16; do printf '%s ' $$($(EVMRUN) gas $(OUT)/Looped.json $(CLIMB)$$($(INPUTS) one $$h)); done), ours $$(for h in 0 8 16; do printf '%s ' $$($(EVMRUN) gas artifacts/climb.hex $(CLIMB)$$($(INPUTS) one $$h)); done)"

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Sphincs.Pieces
	cd formal && for k in $(KERNELS); do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in $(KERNELS); do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Sphincs.Pieces
	cd formal && for pair in climb:Climb climb8:Climb8 chain:Chain; do \
	  k=$${pair%%:*}; m=$${pair##*:}; \
	  $(GEN) $$k structured Sphincs.$${m}Artifact ../artifacts/$$k.hex ../artifacts/$$k.ir ../artifacts/$$k.facts ../artifacts/$$k.plan Sphincs/$${m}Artifact.lean || exit 1; done

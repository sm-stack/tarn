# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean source.
# proofs  rewrite only the Lean files that prove them.
# gas     gas on usable keys, the path a caller pays for.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
POINTS  := $(ROOT)/target/release/babyjubjub-rs points
KEY     := baseline/out-r500/Key.sol/Key.json
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# isValidPublicKey(uint256,uint256)
SELECT  := 3e99c395
# requireValidPublicKey(uint256,uint256)
REQUIRE := a91e37a2

.PHONY: check lean tamper diff gas regen proofs tools harness

check: lean tamper diff

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy must be refused: of the kernel without a branch, of the
# first requirement of the one that reverts, and of the contract's dispatcher.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) key tamper BabyJubJub.Tamper BabyJubJub.KeyArtifact ../artifacts/key.hex ../artifacts/key.plan Tamper.lean
	cd formal && $(GEN) key-require tamper BabyJubJub.RequireTamper BabyJubJub.KeyRequireArtifact ../artifacts/key-require.hex ../artifacts/key-require.plan RequireTamper.lean
	cd formal && $(GEN) contract tamper BabyJubJub.ContractTamper BabyJubJub.ContractArtifact ../artifacts/contract.hex ../artifacts/contract.plan ContractTamper.lean
	cd formal && $(GEN) contract tamper BabyJubJub.ContractRefinedTamper BabyJubJub.ContractRefined ../artifacts/contract.hex ../artifacts/contract.irplan ContractRefinedTamper.lean
	cd formal && $(GEN) key-early refined-tamper BabyJubJub.EarlyRefinedTamper BabyJubJub.KeyEarlyRefined ../artifacts/key-early.hex ../artifacts/key-early.ir ../artifacts/key-early.facts EarlyRefinedTamper.lean
	cd formal && $(GEN) key-require refined-tamper BabyJubJub.RequireRefinedTamper BabyJubJub.KeyRequireRefined ../artifacts/key-require.hex ../artifacts/key-require.ir ../artifacts/key-require.facts RequireRefinedTamper.lean
	cd formal && lake env lean Tamper.lean && lake env lean RequireTamper.lean && lake env lean ContractTamper.lean
	cd formal && lake env lean EarlyRefinedTamper.lean && lake env lean RequireRefinedTamper.lean
	# The corrupted code again, against the kernels of words.
	cd formal && $(GEN) key tamper BabyJubJub.WordTamper BabyJubJub.KeyRefined ../artifacts/key.hex ../artifacts/key.ir ../artifacts/key.irplan WordTamper.lean
	cd formal && $(GEN) key-require tamper BabyJubJub.RequireWordTamper BabyJubJub.KeyRequireRefined ../artifacts/key-require.hex ../artifacts/key-require.ir ../artifacts/key-require.irplan RequireWordTamper.lean
	cd formal && lake env lean ContractRefinedTamper.lean
	cd formal && lake env lean WordTamper.lean && lake env lean RequireWordTamper.lean

# A random word is never on the curve, so points of each kind go first.
diff: tools harness
	mkdir -p out
	$(POINTS) 1000 > out/points.txt
	$(EVMRUN) diff $(KEY) artifacts/key.hex 2 5000 $(SELECT) in:out/points.txt
	$(EVMRUN) diff $(KEY) artifacts/key-early.hex 2 5000 $(SELECT) in:out/points.txt
	$(POINTS) 1000 require > out/points-require.txt
	$(EVMRUN) diff $(KEY) artifacts/key-require.hex 2 5000 $(REQUIRE) in:out/points-require.txt
	# The contract of both, under each selector and under one neither has.
	$(EVMRUN) diff $(KEY) artifacts/contract.hex 2 5000 $(SELECT) in:out/points.txt
	$(EVMRUN) diff $(KEY) artifacts/contract.hex 2 5000 $(REQUIRE) in:out/points-require.txt
	$(EVMRUN) diff $(KEY) artifacts/contract.hex 2 1000 deadbeef

gas: tools harness
	mkdir -p out
	$(POINTS) 200 valid > out/valid.txt
	$(EVMRUN) diff $(KEY) artifacts/key.hex 2 0 $(SELECT) in:out/valid.txt
	$(EVMRUN) diff $(KEY) artifacts/key-early.hex 2 0 $(SELECT) in:out/valid.txt
	$(POINTS) 200 valid require > out/valid-require.txt
	$(EVMRUN) diff $(KEY) artifacts/key-require.hex 2 0 $(REQUIRE) in:out/valid-require.txt
	$(EVMRUN) diff $(KEY) artifacts/contract.hex 2 0 $(SELECT) in:out/valid.txt
	$(EVMRUN) diff $(KEY) artifacts/contract.hex 2 0 $(REQUIRE) in:out/valid-require.txt

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build BabyJubJub.Source
	cd formal && $(EXPORT) key > ../out/key.graph && $(EXPORT) key-early > ../out/key-early.graph
	cd formal && $(EXPORT) key-require > ../out/key-require.graph
	cd formal && $(EXPORT) contract > ../out/contract.graph
	$(ADDER) lean out/key.graph artifacts key
	$(ADDER) lean out/key-early.graph artifacts key-early
	$(ADDER) lean out/key-require.graph artifacts key-require
	$(ADDER) lean out/contract.graph artifacts contract
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build BabyJubJub.Source
	cd formal && $(GEN) key structured BabyJubJub.KeyArtifact ../artifacts/key.hex ../artifacts/key.plan BabyJubJub/KeyArtifact.lean
	cd formal && $(GEN) key-early structured BabyJubJub.KeyEarlyArtifact ../artifacts/key-early.hex ../artifacts/key-early.plan BabyJubJub/KeyEarlyArtifact.lean
	cd formal && $(GEN) key-require structured BabyJubJub.KeyRequireArtifact ../artifacts/key-require.hex ../artifacts/key-require.plan BabyJubJub/KeyRequireArtifact.lean
	cd formal && $(GEN) contract contract BabyJubJub.ContractArtifact ../artifacts/contract.hex ../artifacts/contract.plan BabyJubJub/ContractArtifact.lean
	# The single kernels through their kernels of words.
	cd formal && for pair in key:Key key-early:KeyEarly key-require:KeyRequire; do \
	  k=$${pair%%:*}; m=$${pair##*:}; \
	  $(GEN) $$k refined-structured BabyJubJub.$${m}Refined ../artifacts/$$k.hex ../artifacts/$$k.ir ../artifacts/$$k.facts ../artifacts/$$k.irplan BabyJubJub/$${m}Refined.lean || exit 1; done
	# The contract, each function through its kernel of words.
	cd formal && $(GEN) contract refined-contract BabyJubJub.ContractRefined ../artifacts/contract.hex ../artifacts/contract.ir ../artifacts/contract.facts ../artifacts/contract.irplan BabyJubJub/ContractRefined.lean

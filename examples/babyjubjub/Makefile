# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts,
#         then `pack`.
# regen   rebuild them from the Lean source.
# proofs  rewrite only the Lean files that prove them.
# gas     gas on usable keys, the path a caller pays for.
# pack    what a Solidity project takes of the contract of both functions,
#         and `pack/`, a project that takes it, run in forge on no chain.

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

.PHONY: check lean tamper diff cost gas regen proofs pack tools harness

check: lean tamper diff cost pack

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy must be refused: of the kernel without a branch, of the
# first requirement of the one that reverts, of the contract's dispatcher,
# and of the facts about the kernels of words.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) key tamper BabyJubJub.Tamper BabyJubJub.KeyArtifact ../artifacts/key.hex ../artifacts/key.ir ../artifacts/key.plan Tamper.lean
	cd formal && $(GEN) key-require tamper BabyJubJub.RequireTamper BabyJubJub.KeyRequireArtifact ../artifacts/key-require.hex ../artifacts/key-require.ir ../artifacts/key-require.plan RequireTamper.lean
	cd formal && $(GEN) contract tamper BabyJubJub.ContractTamper BabyJubJub.ContractArtifact ../artifacts/contract.hex ../artifacts/contract.plan ContractTamper.lean
	cd formal && $(GEN) key-early tamper-facts BabyJubJub.EarlyFactsTamper BabyJubJub.KeyEarlyArtifact ../artifacts/key-early.hex ../artifacts/key-early.ir ../artifacts/key-early.facts EarlyFactsTamper.lean
	cd formal && $(GEN) key-require tamper-facts BabyJubJub.RequireFactsTamper BabyJubJub.KeyRequireArtifact ../artifacts/key-require.hex ../artifacts/key-require.ir ../artifacts/key-require.facts RequireFactsTamper.lean
	cd formal && lake env lean Tamper.lean && lake env lean RequireTamper.lean && lake env lean ContractTamper.lean
	cd formal && lake env lean EarlyFactsTamper.lean && lake env lean RequireFactsTamper.lean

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

# The optimizer's cost model beside revm. `adder` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's. The costlier path is a point on the curve, which the points written
# first reach.
cost: diff
	mkdir -p out
	$(POINTS) 1000 > out/points.txt
	$(POINTS) 1000 require > out/points-require.txt
	$(EVMRUN) cost artifacts/key.hex artifacts/key.gas 2 0 $(SELECT) in:out/points.txt
	$(EVMRUN) cost artifacts/key-early.hex artifacts/key-early.gas 2 0 $(SELECT) in:out/points.txt
	$(EVMRUN) cost artifacts/key-require.hex artifacts/key-require.gas 2 0 $(REQUIRE) in:out/points-require.txt

gas: tools harness
	mkdir -p out
	$(POINTS) 200 valid > out/valid.txt
	$(EVMRUN) diff $(KEY) artifacts/key.hex 2 0 $(SELECT) in:out/valid.txt
	$(EVMRUN) diff $(KEY) artifacts/key-early.hex 2 0 $(SELECT) in:out/valid.txt
	$(POINTS) 200 valid require > out/valid-require.txt
	$(EVMRUN) diff $(KEY) artifacts/key-require.hex 2 0 $(REQUIRE) in:out/valid-require.txt
	$(EVMRUN) diff $(KEY) artifacts/contract.hex 2 0 $(SELECT) in:out/valid.txt
	$(EVMRUN) diff $(KEY) artifacts/contract.hex 2 0 $(REQUIRE) in:out/valid-require.txt

# The contract's functions as Solidity declares them, in the order of the
# selectors in `artifacts/contract.ir`.
SIGNATURES := isValidPublicKey(uint256 x, uint256 y)(bool); requireValidPublicKey(uint256 x, uint256 y)()

# What a Solidity project takes of the contract, the code behind a
# dispatcher: `evmrun deploy` puts it at its address in revm and prints the
# address and the code's hash; `adder pack` holds each signature to its own
# function's kernel of words and writes one interface of both; the second
# `deploy` holds the init code written to that address. Then `pack/`, a
# contract that calls each function and its test, with the tree beside it:
# in forge's own EVM solc's selector of each function is the one the code
# answers it under, the init code puts the code at the address the file
# names, and a contract that checks gets the library's answers. The script
# is run against no chain and sends nothing (`docs/design/packaging.md`).
pack: tools
	rm -rf out/pack && mkdir -p out && cp -R pack out/pack
	$(EVMRUN) deploy artifacts/contract.hex > out/pack/deployed.txt
	$(ADDER) pack artifacts/contract.hex '$(SIGNATURES)' BabyJubJub out/pack \
	  $$(awk '/^codehash/ {h = $$2} /^address/ {a = $$2} END {print h, a}' out/pack/deployed.txt) \
	  --theorem contract_bytecode --statements examples/babyjubjub/formal/BabyJubJub/Statements.lean
	$(EVMRUN) deploy artifacts/contract.hex init:out/pack/adder/BabyJubJub.init.hex \
	  at:$$(awk '/^address/ {print $$2}' out/pack/deployed.txt)
	cd out/pack && forge test && forge script script/DeployBabyJubJub.s.sol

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
	cd formal && $(GEN) key structured BabyJubJub.KeyArtifact ../artifacts/key.hex ../artifacts/key.ir ../artifacts/key.facts ../artifacts/key.plan BabyJubJub/KeyArtifact.lean
	cd formal && $(GEN) key-early structured BabyJubJub.KeyEarlyArtifact ../artifacts/key-early.hex ../artifacts/key-early.ir ../artifacts/key-early.facts ../artifacts/key-early.plan BabyJubJub/KeyEarlyArtifact.lean
	cd formal && $(GEN) key-require structured BabyJubJub.KeyRequireArtifact ../artifacts/key-require.hex ../artifacts/key-require.ir ../artifacts/key-require.facts ../artifacts/key-require.plan BabyJubJub/KeyRequireArtifact.lean
	# Each function of the contract against its own kernel of words.
	cd formal && $(GEN) contract contract BabyJubJub.ContractArtifact ../artifacts/contract.hex ../artifacts/contract.ir ../artifacts/contract.facts ../artifacts/contract.plan BabyJubJub/ContractArtifact.lean

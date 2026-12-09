# check   Lean proofs, tamper rejection and EVM comparison of the proved artifact.
# regen   rebuild it from the Lean source.
# proofs  rewrite only the Lean file that proves it.
# consts  regenerate the coefficients from the Solidity source.
# gas     one call of the deployed column and of ours.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
EXAMPLE := $(ROOT)/target/release/starknet-rs
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# compute(uint256)
COMPUTE := 5ed86d5c
# PedersenHashPointsXColumn as the verifier of Cairo's layout 7
# (recursive_large_output) calls it on Ethereum mainnet, at
# 0xdc596b881bd9e33d3a56ae86031417645d1d9e70: `baseline/deployed` holds its
# code, fetched with eth_getCode on 2026-12-04, and `baseline/src` its
# source as verified there. solc 0.6.12, which built it, is not run here.
DEPLOYED := baseline/deployed/PedersenHashPointsXColumn.hex
# The Stark prime and the words about it and about a word's end.
EDGES   := 0800000000000011000000000000000000000000000000000000000000000000 \
           0800000000000011000000000000000000000000000000000000000000000001 \
           0800000000000011000000000000000000000000000000000000000000000002 \
           1000000000000022000000000000000000000000000000000000000000000002 \
           ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

.PHONY: check lean tamper diff cost gas regen proofs consts tools

check: lean tamper diff cost

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build

lean:
	cd formal && lake build

consts: tools
	$(EXAMPLE) consts baseline/src/PedersenHashPointsXColumn.sol pedersenX formal/Starknet/Consts.lean

# Each corrupted copy must be refused: of the code by the lower check, and of
# the facts about its kernel of words by the upper one.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) pedersen-x tamper Starknet.PedersenXTamper Starknet.PedersenXArtifact ../artifacts/pedersen-x.hex ../artifacts/pedersen-x.ir ../artifacts/pedersen-x.wit PedersenXTamper.lean
	cd formal && $(GEN) pedersen-x tamper-facts Starknet.PedersenXFactsTamper Starknet.PedersenXArtifact ../artifacts/pedersen-x.hex ../artifacts/pedersen-x.ir ../artifacts/pedersen-x.facts PedersenXFactsTamper.lean
	cd formal && lake env lean PedersenXTamper.lean && lake env lean PedersenXFactsTamper.lean
	# The contract: its dispatcher's first selector, and its function's first requirement.
	cd formal && $(GEN) column tamper Starknet.ColumnTamper Starknet.ColumnArtifact ../artifacts/column.hex ../artifacts/column.plan ColumnTamper.lean
	cd formal && lake env lean ColumnTamper.lean

# Against the code deployed, under the call the verifier makes: the values
# the contract gave on the chain for 0, 1, 2 and 3 first (`eth_call`), then
# the words about the prime, any words, and words of every size.
diff: tools
	mkdir -p out
	for x in $(EDGES); do echo $$x; done > out/edges.txt
	$(EVMRUN) diff $(DEPLOYED) artifacts/pedersen-x.hex 1 5000 $(COMPUTE) in:baseline/vectors.txt in:out/edges.txt
	$(EVMRUN) diff $(DEPLOYED) artifacts/pedersen-x.hex 1 5000 $(COMPUTE) bits:0
	# The contract, on every kind of call: the same values; then another
	# selector, a value sent, and data that is too short, a cut selector
	# included, where both revert with no data.
	$(EVMRUN) diff $(DEPLOYED) artifacts/column.hex 1 5000 $(COMPUTE) in:baseline/vectors.txt in:out/edges.txt
	$(EVMRUN) diff $(DEPLOYED) artifacts/column.hex 1 2000 deadbeef
	$(EVMRUN) diff $(DEPLOYED) artifacts/column.hex 1 2000 $(COMPUTE) value:1
	{ echo 00; echo 00000000000000000000000000000000000000000000000000000000000003; } > out/short.txt
	$(EVMRUN) diff $(DEPLOYED) artifacts/column.hex 1 0 $(COMPUTE) in:out/short.txt
	$(EVMRUN) diff $(DEPLOYED) artifacts/column.hex 1 0 5ed86d in:out/short.txt

# The optimizer's cost model beside revm. `adder` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's. The contract has no such file.
cost: diff
	$(EVMRUN) cost artifacts/pedersen-x.hex artifacts/pedersen-x.gas 1 1000 $(COMPUTE)

gas: tools
	@x=0000000000000000000000000000000000000000000000000000000000000003; \
	  echo "deployed $$($(EVMRUN) gas $(DEPLOYED) $(COMPUTE)$$x), ours $$($(EVMRUN) gas artifacts/pedersen-x.hex $(COMPUTE)$$x), as a contract $$($(EVMRUN) gas artifacts/column.hex $(COMPUTE)$$x)"

# `--slack 2`: the search then puts three copies of the prime under the sum
# at a time and not two, 252 gas less. More takes it minutes and gains none.
regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Starknet.Columns
	cd formal && $(EXPORT) pedersen-x > ../out/pedersen-x.graph
	$(ADDER) lean out/pedersen-x.graph artifacts pedersen-x --slack 2
	cd formal && $(EXPORT) column > ../out/column.graph
	$(ADDER) lean out/column.graph artifacts column --slack 2
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Starknet.Columns
	cd formal && $(GEN) pedersen-x artifact Starknet.PedersenXArtifact ../artifacts/pedersen-x.hex ../artifacts/pedersen-x.ir ../artifacts/pedersen-x.facts ../artifacts/pedersen-x.wit Starknet/PedersenXArtifact.lean
	cd formal && $(GEN) column contract Starknet.ColumnArtifact ../artifacts/column.hex ../artifacts/column.ir ../artifacts/column.facts ../artifacts/column.plan Starknet/ColumnArtifact.lean

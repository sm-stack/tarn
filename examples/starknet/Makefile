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

.PHONY: check lean tamper diff gas regen proofs consts tools

check: lean tamper diff

tools:
	$(MAKE) -C $(ROOT) build

lean:
	cd formal && lake build

consts: tools
	$(EXAMPLE) consts baseline/src/PedersenHashPointsXColumn.sol pedersenX formal/Starknet/Consts.lean

# Each corrupted copy must be refused: of the code by the lower check, and of
# the facts about its kernel of words by the upper one.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) pedersen-x tamper Starknet.PedersenXTamper Starknet.PedersenXArtifact ../artifacts/pedersen-x.hex ../artifacts/pedersen-x.ir ../artifacts/pedersen-x.wit PedersenXTamper.lean
	cd formal && $(GEN) pedersen-x tamper-facts Starknet.PedersenXFactsTamper Starknet.PedersenXArtifact ../artifacts/pedersen-x.hex ../artifacts/pedersen-x.ir ../artifacts/pedersen-x.facts PedersenXFactsTamper.lean
	cd formal && lake env lean PedersenXTamper.lean && lake env lean PedersenXFactsTamper.lean

# Against the code deployed, under the call the verifier makes: the values
# the contract gave on the chain for 0, 1, 2 and 3 first (`eth_call`), then
# the words about the prime, any words, and words of every size.
diff: tools
	mkdir -p out
	for x in $(EDGES); do echo $$x; done > out/edges.txt
	$(EVMRUN) diff $(DEPLOYED) artifacts/pedersen-x.hex 1 5000 $(COMPUTE) in:baseline/vectors.txt in:out/edges.txt
	$(EVMRUN) diff $(DEPLOYED) artifacts/pedersen-x.hex 1 5000 $(COMPUTE) bits:0

gas: tools
	@x=0000000000000000000000000000000000000000000000000000000000000003; \
	  echo "deployed $$($(EVMRUN) gas $(DEPLOYED) $(COMPUTE)$$x), ours $$($(EVMRUN) gas artifacts/pedersen-x.hex $(COMPUTE)$$x)"

# `--slack 2`: the search then puts three copies of the prime under the sum
# at a time and not two, 252 gas less. More takes it minutes and gains none.
regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Starknet.Columns
	cd formal && $(EXPORT) pedersen-x > ../out/pedersen-x.graph
	$(ADDER) lean out/pedersen-x.graph artifacts pedersen-x --slack 2
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Starknet.Columns
	cd formal && $(GEN) pedersen-x artifact Starknet.PedersenXArtifact ../artifacts/pedersen-x.hex ../artifacts/pedersen-x.ir ../artifacts/pedersen-x.facts ../artifacts/pedersen-x.wit Starknet/PedersenXArtifact.lean

# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts,
#         then `pack`.
# regen   rebuild them from the Lean source (about three minutes).
# proofs  rewrite only the Lean files that prove them.
# consts  regenerate the constants from the Solidity baseline.
# pack    what a Solidity project takes of T3's code, and `pack/`, a project
#         that takes it, run in forge on no chain.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
EXAMPLE := $(ROOT)/target/release/poseidon-rs
OUT     := baseline/out-r500/Harness.sol
# The build is made once more with no copy of a last read past the limit
# every kernel has: the hash's search looks at 48 million layouts, and
# that build is 264 gas cheaper for 1.7 times the time of the builds.
SEARCH  ?= --again 50
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# hash(uint256[2])
T3      := 561558fe
# Where poseidon-solidity deploys its library on every chain, and where
# the contract of `Harness.sol` is linked to it.
T3_AT   := 0x3333333C0A88F9BE4fd23ed0536F9B6c427e3B93
# Words at the edges of the field and of a word: 0, 1, p - 1, p, 2^256 - 1.
EDGES   := 0000000000000000000000000000000000000000000000000000000000000000 \
           0000000000000000000000000000000000000000000000000000000000000001 \
           30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000 \
           30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001 \
           ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

.PHONY: check lean tamper diff cost regen proofs consts pack tools harness

check: lean tamper diff cost pack

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted artifact must be refused: its code by the lower check, and
# the facts about its kernel of words by the upper one.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) t3 tamper Poseidon.T3Tamper Poseidon.T3Artifact ../artifacts/t3.hex ../artifacts/t3.ir ../artifacts/t3.wit T3Tamper.lean
	cd formal && $(GEN) t3 tamper-facts Poseidon.T3FactsTamper Poseidon.T3Artifact ../artifacts/t3.hex ../artifacts/t3.ir ../artifacts/t3.facts T3FactsTamper.lean
	cd formal && lake env lean T3Tamper.lean && lake env lean T3FactsTamper.lean

# The baseline is the library as it is deployed: `baseline/deployed` holds
# the code at poseidon-solidity's address on Ethereum mainnet, fetched with
# eth_getCode on 2026-12-03. It was built with solc 0.7.6, which this
# example's profile (0.8.34, via-IR) is not, and which costs a third as much
# as that profile's build of the same source. First each called directly,
# then Adder's code put at the library's address under a contract that
# hashes through the library, as protocols do.
diff: tools harness
	mkdir -p out
	for a in $(EDGES); do for b in $(EDGES); do echo "$$a$$b"; done; done > out/edges2.txt
	$(EVMRUN) diff baseline/deployed/PoseidonT3.hex artifacts/t3.hex 2 5000 $(T3) in:out/edges2.txt
	$(EVMRUN) diff baseline/deployed/PoseidonT3.hex $(OUT)/Caller3.json 2 5000 $(T3) $(T3_AT)=artifacts/t3.hex

# The optimizer's cost model beside revm. `adder` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's.
cost: diff
	$(EVMRUN) cost artifacts/t3.hex artifacts/t3.gas 2 1000 $(T3)

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Poseidon.T3
	cd formal && $(EXPORT) t3 > ../out/t3.graph
	# The hash with its partial rounds written another way, a round 2t - 1
	# products with a constant for t * t: a hint. `adder` builds from it
	# too, and keeps that build only with a certificate that its words are
	# the Lean source's, and where it is cheaper. The theorem is about the
	# function as written either way.
	$(EXAMPLE) sparse baseline/src/PoseidonT3.sol > out/t3-sparse.graph
	$(ADDER) lean out/t3.graph artifacts t3 --hint out/t3-sparse.graph $(SEARCH)
	# The partial rounds as a loop cost more than the library: not kept.
	rm -f artifacts/t3-loop.*
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Poseidon.T3
	cd formal && $(GEN) t3 artifact Poseidon.T3Artifact ../artifacts/t3.hex ../artifacts/t3.ir ../artifacts/t3.facts ../artifacts/t3.wit Poseidon/T3Artifact.lean

consts: tools
	$(EXAMPLE) consts baseline/src/PoseidonT3.sol formal/Poseidon/Consts.lean

# The function as the library declares it. The form is an interface: a
# call of the code at its own address, and not the library's DELEGATECALL.
SIGNATURE := hash(uint256[2] inputs)(uint256)

# What a Solidity project takes of the code, as `examples/mimc`'s Makefile
# says of its own, and `pack/` run in forge on no chain: a contract that
# checks gets the answer of the library deployed.
pack: tools
	rm -rf out/pack && mkdir -p out && cp -R pack out/pack
	$(EVMRUN) deploy artifacts/t3.hex > out/pack/deployed.txt
	$(ADDER) pack artifacts/t3.hex '$(SIGNATURE)' PoseidonT3 out/pack \
	  $$(awk '/^codehash/ {h = $$2} /^address/ {a = $$2} END {print h, a}' out/pack/deployed.txt) \
	  --theorem poseidonT3_bytecode --statements examples/poseidon/formal/Poseidon/Statements.lean
	$(EVMRUN) deploy artifacts/t3.hex init:out/pack/adder/PoseidonT3.init.hex \
	  at:$$(awk '/^address/ {print $$2}' out/pack/deployed.txt)
	cd out/pack && forge test && forge script script/DeployPoseidonT3.s.sol

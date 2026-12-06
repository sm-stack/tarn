# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources (about 14 minutes: T3 about two
#         and a half, T4 about eleven).
# proofs  rewrite only the Lean files that prove them.
# consts  regenerate the constants from the Solidity baseline.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
EXAMPLE := $(ROOT)/target/release/poseidon-rs
OUT     := baseline/out-r500/Harness.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# hash(uint256[2]) and hash(uint256[3])
T3      := 561558fe
T4      := 20cf0a37
# Where poseidon-solidity deploys its libraries on every chain, and where
# the contracts of `Harness.sol` are linked to them.
T3_AT   := 0x3333333C0A88F9BE4fd23ed0536F9B6c427e3B93
T4_AT   := 0x4443338EF595F44e0121df4C21102677B142ECF0
# Words at the edges of the field and of a word: 0, 1, p - 1, p, 2^256 - 1.
EDGES   := 0000000000000000000000000000000000000000000000000000000000000000 \
           0000000000000000000000000000000000000000000000000000000000000001 \
           30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000 \
           30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001 \
           ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

.PHONY: check lean tamper diff cost regen proofs consts tools harness

check: lean tamper diff cost

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted artifact must be refused: its code by the lower check, and
# the facts about its kernel of words by the upper one.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && for k in 3 4; do \
	  $(GEN) t$$k tamper Poseidon.T$${k}Tamper Poseidon.T$${k}Artifact ../artifacts/t$$k.hex ../artifacts/t$$k.ir ../artifacts/t$$k.wit T$${k}Tamper.lean && \
	  $(GEN) t$$k tamper-facts Poseidon.T$${k}FactsTamper Poseidon.T$${k}Artifact ../artifacts/t$$k.hex ../artifacts/t$$k.ir ../artifacts/t$$k.facts T$${k}FactsTamper.lean && \
	  lake env lean T$${k}Tamper.lean && lake env lean T$${k}FactsTamper.lean || exit 1; done

# The baseline is the library as it is deployed: `baseline/deployed` holds
# the code at poseidon-solidity's addresses on Ethereum mainnet, fetched with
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
	for a in $(EDGES); do for b in $(EDGES); do for c in $(EDGES); do echo "$$a$$b$$c"; done; done; done > out/edges3.txt
	$(EVMRUN) diff baseline/deployed/PoseidonT4.hex artifacts/t4.hex 3 5000 $(T4) in:out/edges3.txt
	$(EVMRUN) diff baseline/deployed/PoseidonT4.hex $(OUT)/Caller4.json 3 5000 $(T4) $(T4_AT)=artifacts/t4.hex

# The optimizer's cost model beside revm. `adder` writes beside each code
# what its model says a call costs (`<name>.gas`: the costlier path with one
# turn of each loop, and a turn of each loop), and the dearest call run,
# counted as one turn of each loop, must cost exactly that, and every turn
# run after a call's first what the model says of a turn.
cost: tools
	$(EVMRUN) cost artifacts/t3.hex artifacts/t3.gas 2 1000 $(T3)
	$(EVMRUN) cost artifacts/t4.hex artifacts/t4.gas 3 1000 $(T4)

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Poseidon.T3 Poseidon.T4
	cd formal && $(EXPORT) t3 > ../out/t3.graph && $(EXPORT) t4 > ../out/t4.graph
	# The hash with its partial rounds written another way, a round 2t - 1
	# products with a constant for t * t: a hint. `adder` builds from it
	# too, and keeps that build only with a certificate that its words are
	# the Lean source's, and where it is cheaper. The theorem is about the
	# function as written either way.
	$(EXAMPLE) sparse baseline/src/PoseidonT3.sol 3 > out/t3-sparse.graph
	$(EXAMPLE) sparse baseline/src/PoseidonT4.sol 4 > out/t4-sparse.graph
	$(ADDER) lean out/t3.graph artifacts t3 --hint out/t3-sparse.graph
	# T4's sixteen matrix entries do not all fit on the stack: the code
	# generator keeps some in memory (about six minutes, for the tries, and
	# five more for the two copies of the hint).
	$(ADDER) lean out/t4.graph artifacts t4 --hint out/t4-sparse.graph
	# The partial rounds as a loop cost more than the library: not kept.
	rm -f artifacts/t3-loop.* artifacts/t4-loop.*
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Poseidon.T3 Poseidon.T4
	cd formal && for k in 3 4; do $(GEN) t$$k artifact Poseidon.T$${k}Artifact ../artifacts/t$$k.hex ../artifacts/t$$k.ir ../artifacts/t$$k.facts ../artifacts/t$$k.wit Poseidon/T$${k}Artifact.lean || exit 1; done

consts: tools
	$(EXAMPLE) consts baseline/src/PoseidonT3.sol baseline/src/PoseidonT4.sol formal/Poseidon/Consts.lean

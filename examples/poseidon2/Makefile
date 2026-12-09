# check     Lean proof, tamper rejection and EVM comparison of the proved artifact.
# regen     rebuild the proved artifact from the Lean source (about a minute).
# proofs    rewrite only the Lean file that proves it, from the bytecode and
#           plan already there (seconds); for a change to the checker.
# forms     the sponge with the permutation called and in place: which is kept.
# huff      gas of a direct call beside zemse's Huff contract as deployed.
# evm       Rust-source path: straight-line and looped bytecode, no Lean proof
#           (about 5 minutes).
# verbatim  kernels as Yul `verbatim`: a wrapper object, and inlined into solc's IR.
# marginal  baseline gas of a second permutation over loaded constants.
# consts    regenerate both constant files from the Solidity baseline.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
EXAMPLE := $(ROOT)/target/release/poseidon2-rs
HARNESS := baseline/out-r500/Harness.sol
SOL     := baseline/src/hash/Poseidon2T4.sol
SEARCH  ?= --slack 2 --beam 32
# The sponge is built once more with no copy of a last read past the limit
# every kernel has: its search looks at 45 million layouts, and that build
# is 180 gas cheaper for 2.5 times the time of the builds.
AGAIN   ?= --again 50
SOLC    ?= $(HOME)/Library/Application Support/svm/0.8.34/solc-0.8.34
export SOLC

# Runs the Lean generator, which needs the compiler's library built.
GEN       := lake env lean --run Gen.lean
# hashUpTo5(uint256,uint256,uint256,uint256,uint256,uint256)
SPONGE    := 0bda1d56
# Where SpongeCaller expects the kernel.
KERNEL_AT := 0x00000000000000000000000000000000000A11b5
# hash2(uint256,uint256) and hash3(uint256,uint256,uint256) of the two
# callers, and hash_2 and hash_3 of the Huff contract.
HASH2     := 511c53ff
HASH3     := 2dbf86c6
HUFF2     := 055d8d54
HUFF3     := e16f6200
# zemse/poseidon2-evm (MIT), the Huff build: `baseline/deployed` holds the
# code at the address it is deployed to on the test networks, fetched from
# Sepolia with eth_getCode on 2026-12-06. Its authors call it experimental
# and not audited; it is the cheapest public Poseidon2 we know of.
HUFF_AT   := 0xB25421813D7d7B8001BB19d6b70642A277422eff
HUFF      := baseline/deployed/Poseidon2Huff.hex

.PHONY: check lean tamper diff cost regen proofs graphs evm verbatim marginal consts tools harness forms huff

check: lean tamper diff cost

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted artifact must be refused: its code by the lower check, and
# the facts about its kernel of words and about the function's body by the
# upper one.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) tamper Poseidon2.SpongeTamper Poseidon2.SpongeArtifact ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.plan SpongeTamper.lean
	cd formal && $(GEN) tamper-facts Poseidon2.SpongeFactsTamper Poseidon2.SpongeArtifact ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.facts SpongeFactsTamper.lean
	cd formal && lake env lean SpongeTamper.lean && lake env lean SpongeFactsTamper.lean

# Against the baseline behind the same Solidity function: lengths 0 to 7,
# where 2 to 5 hash and the rest revert with the library's error, then any
# length.
diff: tools harness
	$(EVMRUN) diff $(HARNESS)/SpongeAbi.json artifacts/sponge.hex 6 5000 $(SPONGE) cap:0:8
	$(EVMRUN) diff $(HARNESS)/SpongeAbi.json artifacts/sponge.hex 6 500 $(SPONGE)
	# Beside the Huff contract as deployed, for the two hashes it has in
	# common with the sponge, of two inputs and of three: each behind a
	# Solidity contract that calls it, so that both sides pay for a caller.
	# The sponge's caller sends six words where the Huff contract's sends
	# two or three.
	$(EVMRUN) diff $(HARNESS)/HuffCaller.json $(HARNESS)/SpongeCaller.json 2 5000 $(HASH2) $(HUFF_AT)=$(HUFF) $(KERNEL_AT)=artifacts/sponge.hex
	$(EVMRUN) diff $(HARNESS)/HuffCaller.json $(HARNESS)/SpongeCaller.json 3 5000 $(HASH3) $(HUFF_AT)=$(HUFF) $(KERNEL_AT)=artifacts/sponge.hex

# The gas of one direct call of each, on the same two and three inputs.
huff: tools
	@in2=$$(printf '%064x%064x' 11 12); in3=$$in2$$(printf '%064x' 13); zero=$$(printf '%064x' 0); \
	echo "two inputs:   Huff $$($(EVMRUN) gas $(HUFF) $(HUFF2)$$in2), sponge $$($(EVMRUN) gas artifacts/sponge.hex $(SPONGE)$$(printf '%064x' 2)$$in2$$zero$$zero$$zero)"; \
	echo "three inputs: Huff $$($(EVMRUN) gas $(HUFF) $(HUFF3)$$in3), sponge $$($(EVMRUN) gas artifacts/sponge.hex $(SPONGE)$$(printf '%064x' 3)$$in3$$zero$$zero)"; \
	echo "sizes:        Huff $$(( $$(tr -d '\n' < $(HUFF) | wc -c) / 2 )) B, sponge $$(( $$(tr -d '\n' < artifacts/sponge.hex | wc -c) / 2 )) B"

# The optimizer's cost model beside revm. `adder` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's. The sponge's costlier path is a length of 4 or 5, which permutes
# twice.
cost: diff
	$(EVMRUN) cost artifacts/sponge.hex artifacts/sponge.gas 6 1000 $(SPONGE) cap:0:8

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out/lean
	cd formal && lake build Poseidon2.Sponge
	cd formal && lake env lean --run Export.lean > ../out/lean/sponge.graph
	# The default search, and the permutation called: `make forms` lays out
	# the kernel with it in place too and says which the optimizer keeps.
	$(ADDER) lean out/lean/sponge.graph artifacts sponge $(AGAIN)
	$(MAKE) proofs

# The sponge laid out both ways, with the permutation called and with it in
# place, and which the optimizer keeps for the calls expected (`--runs`).
forms: tools
	mkdir -p out/lean out/forms
	cd formal && lake build Poseidon2.Sponge
	cd formal && lake env lean --run Export.lean > ../out/lean/sponge.graph
	cd formal && lake env lean --run Export.lean placed > ../out/lean/sponge-placed.graph
	$(ADDER) lean out/lean/sponge.graph out/forms sponge --placed out/lean/sponge-placed.graph $(AGAIN)

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Poseidon2.Sponge
	cd formal && $(GEN) structured Poseidon2.SpongeArtifact ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.facts ../artifacts/sponge.plan Poseidon2/SpongeArtifact.lean

graphs: tools
	$(EXAMPLE) graphs out

evm: graphs harness
	$(ADDER) evm out/permute.graph out permute $(SEARCH)
	$(ADDER) evm out/hash2.graph out hash2 $(SEARCH)
	$(EVMRUN) diff $(HARNESS)/PermuteHarness.json out/permute.hex 4 5000
	$(EVMRUN) diff $(HARNESS)/PermuteHarness.json out/permute-loop.hex 4 5000
	$(EVMRUN) diff $(HARNESS)/Hash2Harness.json out/hash2.hex 2 5000
	$(EVMRUN) diff $(HARNESS)/Hash2Harness.json out/hash2-loop.hex 2 5000

verbatim: graphs harness
	$(ADDER) fragment out/permute.graph out/frag permute
	$(ADDER) fragment out/hash2.graph out/frag hash2
	$(ADDER) yul out/frag/permute.yul out/frag/permute.lib.hex
	$(ADDER) yul out/frag/hash2.yul out/frag/hash2.lib.hex
	$(EVMRUN) diff $(HARNESS)/PermuteHarness.json out/frag/permute.lib.hex 4 5000
	$(EVMRUN) diff $(HARNESS)/Hash2Harness.json out/frag/hash2.lib.hex 2 5000
	cd baseline && "$(SOLC)" --ir --evm-version osaka --no-cbor-metadata --overwrite src/=src/ src/Harness.sol -o ../out/frag/ir
	$(ADDER) inline out/frag/ir/Hash2Harness.yul fun_hash2_ out/frag/hash2.frag.hex out/frag/Hash2Inlined.yul
	$(ADDER) yul out/frag/Hash2Inlined.yul out/frag/hash2.inlined.hex
	$(EVMRUN) diff $(HARNESS)/Hash2Harness.json out/frag/hash2.inlined.hex 2 5000

# SpongeHarness runs one permutation for length 3 and two for length 5.
marginal: tools harness
	@one=$$($(EVMRUN) gas $(HARNESS)/SpongeHarness.json $$(printf '%064x' 3)); \
	two=$$($(EVMRUN) gas $(HARNESS)/SpongeHarness.json $$(printf '%064x' 5)); \
	echo "one permutation $$one, two $$two, marginal $$((two - one))"

consts: tools
	$(EXAMPLE) consts $(SOL) rust/src/consts.rs formal/Poseidon2/Consts.lean

# check     Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen     rebuild the proved artifacts from the Lean source (about 14 minutes).
# proofs    rewrite only the Lean files that prove them, from the bytecode and
#           witnesses already there (seconds); for a change to the checker.
# evm       Rust-source path: straight-line and looped bytecode, no Lean proof.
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
SOLC    ?= $(HOME)/Library/Application Support/svm/0.8.34/solc-0.8.34
export SOLC

# Runs the Lean generator, which needs the compiler's library built.
GEN       := lake env lean --run Gen.lean
# permute(uint256,uint256,uint256,uint256), and where PermuteCaller expects the kernel.
SELECTOR  := da5fb280
# hashUpTo5(uint256,uint256,uint256,uint256,uint256,uint256)
SPONGE    := 0bda1d56
KERNEL_AT := 0x00000000000000000000000000000000000A11b5

.PHONY: check lean tamper diff cost regen proofs graphs evm verbatim marginal consts tools harness forms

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
	cd formal && $(GEN) tamper Poseidon2.Tamper Poseidon2.Artifact ../artifacts/permute.hex ../artifacts/permute.ir ../artifacts/permute.wit Tamper.lean
	cd formal && $(GEN) tamper Poseidon2.LoopTamper Poseidon2.LoopArtifact ../artifacts/permute-loop.hex ../artifacts/permute-loop.ir ../artifacts/permute-loop.wit LoopTamper.lean
	cd formal && $(GEN) sponge tamper Poseidon2.SpongeTamper Poseidon2.SpongeArtifact ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.plan SpongeTamper.lean
	cd formal && $(GEN) tamper-facts Poseidon2.FactsTamper Poseidon2.Artifact ../artifacts/permute.hex ../artifacts/permute.ir ../artifacts/permute.facts FactsTamper.lean
	cd formal && $(GEN) tamper-facts Poseidon2.LoopFactsTamper Poseidon2.LoopArtifact ../artifacts/permute-loop.hex ../artifacts/permute-loop.ir ../artifacts/permute-loop.facts LoopFactsTamper.lean
	cd formal && $(GEN) sponge tamper-facts Poseidon2.SpongeFactsTamper Poseidon2.SpongeArtifact ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.facts SpongeFactsTamper.lean
	cd formal && $(GEN) plain tamper-facts Poseidon2.PlainFactsTamper Poseidon2.PlainArtifact ../artifacts/permute-plain.hex ../artifacts/permute-plain.ir ../artifacts/permute-plain.facts PlainFactsTamper.lean
	cd formal && lake env lean Tamper.lean && lake env lean LoopTamper.lean && lake env lean SpongeTamper.lean
	cd formal && lake env lean FactsTamper.lean && lake env lean LoopFactsTamper.lean && lake env lean SpongeFactsTamper.lean
	cd formal && lake env lean PlainFactsTamper.lean
	# The sponge with the permutation called: its requirement, and the facts
	# about its kernel of words and about the function's body.
	cd formal && $(GEN) sponge-called tamper Poseidon2.SpongeCalledTamper Poseidon2.SpongeCalledArtifact ../artifacts/sponge-called.hex ../artifacts/sponge-called.ir ../artifacts/sponge-called.plan SpongeCalledTamper.lean
	cd formal && $(GEN) sponge-called tamper-facts Poseidon2.SpongeCalledFactsTamper Poseidon2.SpongeCalledArtifact ../artifacts/sponge-called.hex ../artifacts/sponge-called.ir ../artifacts/sponge-called.facts SpongeCalledFactsTamper.lean
	cd formal && lake env lean SpongeCalledTamper.lean && lake env lean SpongeCalledFactsTamper.lean

# Against the baseline behind the same Solidity function: each build called
# directly, then the straight-line build called from a Solidity contract.
diff: tools harness
	$(EVMRUN) diff $(HARNESS)/PermuteAbi.json artifacts/permute.hex 4 5000 $(SELECTOR)
	$(EVMRUN) diff $(HARNESS)/PermuteAbi.json artifacts/permute-loop.hex 4 5000 $(SELECTOR)
	$(EVMRUN) diff $(HARNESS)/PermuteAbi.json $(HARNESS)/PermuteCaller.json 4 5000 $(SELECTOR) $(KERNEL_AT)=artifacts/permute.hex
	# The permutation written as ordinary functions compiles to the same
	# bytes as the straight-line build; it is run all the same.
	cmp artifacts/permute.hex artifacts/permute-plain.hex
	$(EVMRUN) diff $(HARNESS)/PermuteAbi.json artifacts/permute-plain.hex 4 5000 $(SELECTOR)
	# The sponge: lengths 0 to 7, where 2 to 5 hash and the rest revert with the
	# library's error, then any length.
	$(EVMRUN) diff $(HARNESS)/SpongeAbi.json artifacts/sponge.hex 6 5000 $(SPONGE) cap:0:8
	$(EVMRUN) diff $(HARNESS)/SpongeAbi.json artifacts/sponge.hex 6 500 $(SPONGE)
	# The same sponge with the permutation called.
	$(EVMRUN) diff $(HARNESS)/SpongeAbi.json artifacts/sponge-called.hex 6 5000 $(SPONGE) cap:0:8
	$(EVMRUN) diff $(HARNESS)/SpongeAbi.json artifacts/sponge-called.hex 6 500 $(SPONGE)

# The optimizer's cost model beside revm. `adder` writes beside each code
# what its model says a call costs (`<name>.gas`: the costlier path with one
# turn of each loop, and a turn of each loop), and the dearest call run,
# counted as one turn of each loop, must cost exactly that, and every turn
# run after a call's first what the model says of a turn. The sponge's
# costlier path is a length of 4 or 5, which permutes twice.
cost: tools
	for k in permute permute-loop permute-plain; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 4 1000 $(SELECTOR) || exit 1; done
	for k in sponge sponge-called; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 6 1000 $(SPONGE) cap:0:8 || exit 1; done

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out/lean
	# `Export.lean` imports all three sources: each must be built before any is exported.
	cd formal && lake build Poseidon2.Source Poseidon2.Sponge Poseidon2.Plain
	cd formal && lake env lean --run Export.lean > ../out/lean/permute.graph
	cd formal && lake env lean --run Export.lean sponge > ../out/lean/sponge.graph
	cd formal && lake env lean --run Export.lean sponge-called > ../out/lean/sponge-called.graph
	$(ADDER) lean out/lean/permute.graph artifacts permute $(SEARCH)
	# The same from ordinary functions. Its straight-line build is proved;
	# its looped build is that of `permute-loop` and is not kept twice.
	cd formal && lake env lean --run Export.lean plain > ../out/lean/permute-plain.graph
	$(ADDER) lean out/lean/permute-plain.graph artifacts permute-plain $(SEARCH)
	rm -f artifacts/permute-plain-loop.*
	# The default search: the wider one takes four minutes here for under 1% of the gas.
	$(ADDER) lean out/lean/sponge.graph artifacts sponge
	# The sponge with the permutation as a function: both are kept, each
	# with its theorem. `make forms` says which the optimizer would keep.
	$(ADDER) lean out/lean/sponge-called.graph artifacts sponge-called
	$(MAKE) proofs

# The sponge laid out both ways, with the permutation called and with it in
# place, and which the optimizer keeps for the calls expected (`--runs`).
forms: tools
	mkdir -p out/lean out/forms
	cd formal && lake build Poseidon2.Source Poseidon2.Sponge Poseidon2.Plain
	cd formal && lake env lean --run Export.lean sponge > ../out/lean/sponge.graph
	cd formal && lake env lean --run Export.lean sponge-called > ../out/lean/sponge-called.graph
	$(ADDER) lean out/lean/sponge-called.graph out/forms sponge --placed out/lean/sponge.graph

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Poseidon2.Source Poseidon2.Sponge Poseidon2.Plain
	cd formal && $(GEN) plain artifact Poseidon2.PlainArtifact ../artifacts/permute-plain.hex ../artifacts/permute-plain.ir ../artifacts/permute-plain.facts ../artifacts/permute-plain.wit Poseidon2/PlainArtifact.lean
	cd formal && $(GEN) artifact Poseidon2.Artifact ../artifacts/permute.hex ../artifacts/permute.ir ../artifacts/permute.facts ../artifacts/permute.wit Poseidon2/Artifact.lean
	cd formal && $(GEN) artifact Poseidon2.LoopArtifact ../artifacts/permute-loop.hex ../artifacts/permute-loop.ir ../artifacts/permute-loop.facts ../artifacts/permute-loop.wit Poseidon2/LoopArtifact.lean
	cd formal && $(GEN) sponge structured Poseidon2.SpongeArtifact ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.facts ../artifacts/sponge.plan Poseidon2/SpongeArtifact.lean
	cd formal && $(GEN) sponge-called structured Poseidon2.SpongeCalledArtifact ../artifacts/sponge-called.hex ../artifacts/sponge-called.ir ../artifacts/sponge-called.facts ../artifacts/sponge-called.plan Poseidon2/SpongeCalledArtifact.lean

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

# check     Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen     rebuild the proved artifacts from the Lean source (about 4 minutes).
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

.PHONY: check lean tamper diff regen proofs graphs evm verbatim marginal consts tools harness

check: lean tamper diff

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted artifact must be refused by the checker.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) tamper Poseidon2.Tamper Poseidon2.Artifact ../artifacts/permute.hex ../artifacts/permute.wit Tamper.lean
	cd formal && $(GEN) tamper Poseidon2.LoopTamper Poseidon2.LoopArtifact ../artifacts/permute-loop.hex ../artifacts/permute-loop.wit LoopTamper.lean
	cd formal && $(GEN) sponge tamper Poseidon2.SpongeTamper Poseidon2.SpongeArtifact ../artifacts/sponge.hex ../artifacts/sponge.plan SpongeTamper.lean
	cd formal && $(GEN) refined-tamper Poseidon2.RefinedTamper Poseidon2.Refined ../artifacts/permute.hex ../artifacts/permute.ir ../artifacts/permute.facts RefinedTamper.lean
	cd formal && $(GEN) refined-tamper Poseidon2.LoopRefinedTamper Poseidon2.LoopRefined ../artifacts/permute-loop.hex ../artifacts/permute-loop.ir ../artifacts/permute-loop.facts LoopRefinedTamper.lean
	cd formal && lake env lean Tamper.lean && lake env lean LoopTamper.lean && lake env lean SpongeTamper.lean
	cd formal && $(GEN) sponge refined-tamper Poseidon2.SpongeRefinedTamper Poseidon2.SpongeRefined ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.facts SpongeRefinedTamper.lean
	# The corrupted code again, against the kernels of words.
	cd formal && $(GEN) tamper Poseidon2.WordTamper Poseidon2.Refined ../artifacts/permute.hex ../artifacts/permute.ir ../artifacts/permute.irwit WordTamper.lean
	cd formal && $(GEN) tamper Poseidon2.LoopWordTamper Poseidon2.LoopRefined ../artifacts/permute-loop.hex ../artifacts/permute-loop.ir ../artifacts/permute-loop.irwit LoopWordTamper.lean
	cd formal && $(GEN) sponge tamper Poseidon2.SpongeWordTamper Poseidon2.SpongeRefined ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.irplan SpongeWordTamper.lean
	cd formal && lake env lean RefinedTamper.lean && lake env lean LoopRefinedTamper.lean && lake env lean SpongeRefinedTamper.lean
	cd formal && lake env lean WordTamper.lean && lake env lean LoopWordTamper.lean && lake env lean SpongeWordTamper.lean

# Against the baseline behind the same Solidity function: each build called
# directly, then the straight-line build called from a Solidity contract.
diff: tools harness
	$(EVMRUN) diff $(HARNESS)/PermuteAbi.json artifacts/permute.hex 4 5000 $(SELECTOR)
	$(EVMRUN) diff $(HARNESS)/PermuteAbi.json artifacts/permute-loop.hex 4 5000 $(SELECTOR)
	$(EVMRUN) diff $(HARNESS)/PermuteAbi.json $(HARNESS)/PermuteCaller.json 4 5000 $(SELECTOR) $(KERNEL_AT)=artifacts/permute.hex
	# The sponge: lengths 0 to 7, where 2 to 5 hash and the rest revert with the
	# library's error, then any length.
	$(EVMRUN) diff $(HARNESS)/SpongeAbi.json artifacts/sponge.hex 6 5000 $(SPONGE) cap:0:8
	$(EVMRUN) diff $(HARNESS)/SpongeAbi.json artifacts/sponge.hex 6 500 $(SPONGE)

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out/lean
	cd formal && lake build Poseidon2.Source && lake env lean --run Export.lean > ../out/lean/permute.graph
	cd formal && lake build Poseidon2.Sponge && lake env lean --run Export.lean sponge > ../out/lean/sponge.graph
	$(ADDER) lean out/lean/permute.graph artifacts permute $(SEARCH)
	# The default search: the wider one takes four minutes here for under 1% of the gas.
	$(ADDER) lean out/lean/sponge.graph artifacts sponge
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Poseidon2.Source Poseidon2.Sponge
	cd formal && $(GEN) artifact Poseidon2.Artifact ../artifacts/permute.hex ../artifacts/permute.wit Poseidon2/Artifact.lean
	cd formal && $(GEN) artifact Poseidon2.LoopArtifact ../artifacts/permute-loop.hex ../artifacts/permute-loop.wit Poseidon2/LoopArtifact.lean
	cd formal && $(GEN) sponge structured Poseidon2.SpongeArtifact ../artifacts/sponge.hex ../artifacts/sponge.plan Poseidon2/SpongeArtifact.lean
	cd formal && $(GEN) refined Poseidon2.Refined ../artifacts/permute.hex ../artifacts/permute.ir ../artifacts/permute.facts ../artifacts/permute.irwit Poseidon2/Refined.lean
	cd formal && $(GEN) refined Poseidon2.LoopRefined ../artifacts/permute-loop.hex ../artifacts/permute-loop.ir ../artifacts/permute-loop.facts ../artifacts/permute-loop.irwit Poseidon2/LoopRefined.lean
	cd formal && $(GEN) sponge refined-structured Poseidon2.SpongeRefined ../artifacts/sponge.hex ../artifacts/sponge.ir ../artifacts/sponge.facts ../artifacts/sponge.irplan Poseidon2/SpongeRefined.lean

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

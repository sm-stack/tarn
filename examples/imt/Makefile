# check   Lean proofs, tamper rejection and EVM comparison of the proved artifact,
#         then `pack`.
# gas     the library and the code at some depths, and on the calls that revert.
# regen   rebuild the artifact from the Lean source (about three minutes).
# proofs  rewrite only the Lean file that proves it.
# pack    what a Solidity project takes of the code, and `pack/`, a project
#         that takes it, run in forge on no chain.
#
# The hash of a level is `examples/poseidon`'s: its Lean package is required
# by this one's, and its library file, the code deployed from it and its
# crate's second graph of the hash are read from there
# (`docs/design/architecture.md`).

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
PATHS   := $(ROOT)/target/release/imt-rs
SPARSE  := $(ROOT)/target/release/poseidon-rs
OUT     := baseline/out-r500/Harness.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# verify(uint256,uint256,uint256,uint256[],uint8[])
VERIFY  := f20b8041
# poseidon-solidity's library as deployed, where it is on every chain, and
# where the comparison puts the code compiled here for `Asks` to call.
T3_CODE := ../poseidon/baseline/deployed/PoseidonT3.hex
T3      := 0x3333333C0A88F9BE4fd23ed0536F9B6c427e3B93=$(T3_CODE)
HERE    := 0x00000000000000000000000000000000000A11b5=artifacts/verify.hex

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

# Each corrupted copy of the facts about the kernel of words must be refused
# by the upper check: of the hash as the hint computes it, of the loop and
# its state, of a calldata word read at a computed offset, of a revert's
# data. The corrupted calls (`Gen.tamperCalls`) and the corrupted code of a
# loop are not written for this kernel, whose one call is made in a loop's
# turn: why, and what each would take, is in `docs/design/testing.md`.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) verify tamper-facts Imt.VerifyFactsTamper Imt.VerifyArtifact ../artifacts/verify.hex ../artifacts/verify.ir ../artifacts/verify.facts VerifyFactsTamper.lean
	cd formal && lake env lean VerifyFactsTamper.lean
	grep -q "a requirement that reverts with other data" formal/VerifyFactsTamper.lean
	grep -q "a loop whose body is said to stand for another body of the source" formal/VerifyFactsTamper.lean

# The baseline is zk-kit's library as it is (`baseline/src/zk-kit`), in a
# contract of `Harness.sol` that holds a tree and puts the root and the
# depth of a call where the library reads them, hashing with
# poseidon-solidity's library as deployed. Random words are no path and no
# arrays: the example's crate writes 5,000 calls, of thirteen kinds and of
# every depth from 0 to 32, each with what it must do. First the library
# against the code called directly, then against the same contract asking
# the code at another address in the library's place.
diff: tools harness
	mkdir -p out
	$(PATHS) paths $(T3_CODE) 5000 > out/paths.txt
	$(EVMRUN) diff $(OUT)/Library.json artifacts/verify.hex 5 0 $(VERIFY) $(T3) in:out/paths.txt
	$(EVMRUN) diff $(OUT)/Library.json $(OUT)/Asks.json 5 0 $(VERIFY) $(T3) $(HERE) in:out/paths.txt

# The optimizer's cost model beside revm. `adder` writes beside the code what
# its model says a call costs (`verify.gas`), and `diff` holds each call of
# the code to it at the price of the way the call took, a revert and every
# turn of the loop among them. Here some call must also return on the
# costlier path and the loop be taken a turn.
cost: diff
	$(EVMRUN) cost artifacts/verify.hex artifacts/verify.gas 5 0 $(VERIFY) in:out/paths.txt

# One path that leads to its root at each depth: the library behind its
# entry, the entry alone (the two stores of `Harness.sol` with no library),
# the code called directly, and the contract that asks the code. Then the
# same four as means over 400 calls of each kind that reverts, depths in
# turn: `diff` gives the mean of each of its two codes, and of a code
# beside itself where the other would answer otherwise.
MEAN    := sed -E 's/.*mean gas A=([0-9]+) B=([0-9]+).*/\1/'
MEANS   := sed -E 's/.*mean gas A=([0-9]+) B=([0-9]+).*/\1 \2/'
gas: tools harness
	@echo "depth library entry here asks"
	@for d in 0 1 2 4 8 16 20 32; do c=$(VERIFY)$$($(PATHS) path $(T3_CODE) $$d); \
	  echo "$$d $$($(EVMRUN) gas $(OUT)/Library.json $$c $(T3)) $$($(EVMRUN) gas $(OUT)/Entry.json $$c) $$($(EVMRUN) gas artifacts/verify.hex $$c) $$($(EVMRUN) gas $(OUT)/Asks.json $$c $(HERE))"; done
	@mkdir -p out
	@echo "kind library entry here asks"
	@for k in index great both leaf-great siblings-length indices-length leaf-and-length depth; do \
	  $(PATHS) paths $(T3_CODE) 400 $$k > out/$$k.txt; cut -d' ' -f1 out/$$k.txt > out/$$k-calls.txt; \
	  echo "$$k $$($(EVMRUN) diff $(OUT)/Library.json $(OUT)/Library.json 5 0 $(VERIFY) $(T3) in:out/$$k-calls.txt | $(MEAN)) $$($(EVMRUN) diff $(OUT)/Entry.json $(OUT)/Entry.json 5 0 $(VERIFY) in:out/$$k-calls.txt | $(MEAN)) $$($(EVMRUN) diff artifacts/verify.hex $(OUT)/Asks.json 5 0 $(VERIFY) $(T3) $(HERE) in:out/$$k.txt | $(MEANS))"; done

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Imt.Verify
	cd formal && $(EXPORT) verify > ../out/verify.graph
	# The hash a level calls, laid out as a second graph of it computes it:
	# the hint of `examples/poseidon`, from the same library file. `adder`
	# keeps that build of the function only with a certificate that its
	# words are the Lean source's, and where no way through is dearer.
	$(SPARSE) sparse ../poseidon/baseline/src/PoseidonT3.sol > out/t3-sparse.graph
	$(ADDER) lean out/verify.graph artifacts verify --hint out/t3-sparse.graph
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Imt.Verify
	cd formal && $(GEN) verify structured Imt.VerifyArtifact ../artifacts/verify.hex ../artifacts/verify.ir ../artifacts/verify.facts ../artifacts/verify.plan Imt/VerifyArtifact.lean

# The function as zk-kit's library declares it, with the root and the depth
# the library reads from its tree's storage as the first two arguments.
SIGNATURE := verify(uint256 root, uint256 depth, uint256 leaf, uint256[] proofSiblings, uint8[] proofPathIndices)(bool)

# What a Solidity project takes of the code, as `examples/mimc`'s Makefile
# says of its own, and `pack/` run in forge on no chain: a contract that
# holds a root gets the library's answer on a path of depth one, on each
# side.
pack: tools
	rm -rf out/pack && mkdir -p out && cp -R pack out/pack
	$(EVMRUN) deploy artifacts/verify.hex > out/pack/deployed.txt
	$(ADDER) pack artifacts/verify.hex '$(SIGNATURE)' ImtVerify out/pack \
	  $$(awk '/^codehash/ {h = $$2} /^address/ {a = $$2} END {print h, a}' out/pack/deployed.txt) \
	  --theorem verify_bytecode --statements examples/imt/formal/Imt/Statements.lean
	$(EVMRUN) deploy artifacts/verify.hex init:out/pack/adder/ImtVerify.init.hex \
	  at:$$(awk '/^address/ {print $$2}' out/pack/deployed.txt)
	cd out/pack && forge test && forge script script/DeployImtVerify.s.sol

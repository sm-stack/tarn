# check   Lean proofs, tamper rejection and EVM comparison of the proved artifacts.
# regen   rebuild them from the Lean sources.
# proofs  rewrite only the Lean files that prove them.
# gas     what a hash costs in each piece, beside the verifier's own statements.
# spec    EthLib's definition, kept in `spec/`, and the verifier's bytecode on
#         the verifier's known answers, and on eight signatures that are not.
# model   the model of `Evm.lean` beside revm, on codes assembled by hand.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
INPUTS  := $(ROOT)/target/release/sphincs-rs
OUT     := baseline/out-r200/Pieces.sol
CALLERS := baseline/out-r200/Callers.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
KERNELS := climb climb8 chain chain3 leaf verify
# climb8(bytes32,bytes32,uint256,bytes32,bytes), climb4 likewise
CLIMB8  := 92d3d58d
CLIMB4  := a24e7abf
# climb(bytes32,bytes32,uint256,bytes32,uint256,bytes)
CLIMB   := fa08470a
# chain(uint256,bytes32,uint256)
CHAIN   := e0ec66a8
# leaf(bytes32,bytes32,uint256,bytes32,bytes)
LEAF    := c7d8d8d2
# verify(bytes32,bytes32,bytes32,bytes)
VERIFY  := 2bf6eda8
VERIFIER := baseline/out-r200/LeanSphincsLayeredAsm.sol/LeanSphincsLayeredAsm.json
# check(bytes32,bytes32,bytes32,bytes) of the two callers of `Callers.sol`,
# and where each expects the code it asks.
CHECK   := 7ebb4a9f
VERIFIER_AT := 0x00000000000000000000000000000000005E4F1e
KERNEL_AT := 0x00000000000000000000000000000000000A11b5
# Where `gas` cuts a call that is accepted, by the hashes run: after the
# digest's two; after the 240 of the FORS trees and the bottom layer's
# encoding; and after each of the two lower layers, an encoding (the
# bottom's is counted before), 64 steps of chains, a leaf and eight levels.
# What remains is the top layer and the answer.
CUTS    := 2 243 316 390

.PHONY: check lean tamper diff cost gas regen proofs tools harness spec model whole

check: lean tamper diff cost spec model

tools:
	$(MAKE) -C $(ROOT) build

# `baseline/src/Pieces.sol` holds the statements of LeanSphincsLayeredAsm.sol
# for these pieces, built with that repository's settings: solc 0.8.33,
# via-IR, 200 runs.
harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy must be refused: of the code written out, by the lower
# check; of the facts about each kernel of words, by the upper one. The
# climb written out has a store at a bit's place, a copy of calldata and a
# hash of bytes a bit places; the three steps in a line have a byte stored
# and a hash of 48 bytes. Among the corruptions of each are those only the
# rules on bytes of memory refuse (`Gen.byteMutants`): a copy of half its
# bytes, which leaves in the hash half of the word stored there before; a
# byte or a hash one place off; a word that is no bit in the bit's place.
#
# The leaf calls a function that writes its results where it is told. Of
# that: the function writing a result one byte beside its place, a call
# that gives it an address below the bound it asks, a state after the call
# that says the results lie elsewhere, and a region one byte short of what
# the function writes (`Gen.tamperCalls`).
#
# The function and the chain each take a JUMP to one of several places,
# by a table of bytes read at the count of steps. Of that: the table's
# bytes for two counts exchanged, every place one past its JUMPDEST, and
# the count the table is read at said to be another node. A chain with no
# step left has no code in the function: its byte leads to where the
# chains meet, since the count is masked with 3 and the table has a place
# for each count up to 3. Of that: the mask widened to 7, in the code and
# in the kernel of words (`mask`).
#
# The whole verifier has all of these but the result one byte beside its
# place, which the generator writes only where the kernel's own code makes
# the call (`land-then` of `tests/control` has it), and with them: a
# function that jumps back to its result, a call after which a write the
# function may have written over is still remembered, and each of its
# requirements never tested or going on where it fails. Its file of
# corrupted calls is the longest check here: every corruption brings the
# whole code's table with it.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) leaf tamper-calls Sphincs.LeafCallsTamper ../artifacts/leaf.hex ../artifacts/leaf.ir ../artifacts/leaf.plan LeafCallsTamper.lean beside bounds place region join table places node mask
	cd formal && $(GEN) chain tamper-calls Sphincs.ChainWaysTamper ../artifacts/chain.hex ../artifacts/chain.ir ../artifacts/chain.plan ChainWaysTamper.lean table places node
	cd formal && $(GEN) verify tamper-calls Sphincs.VerifyCallsTamper ../artifacts/verify.hex ../artifacts/verify.ir ../artifacts/verify.plan VerifyCallsTamper.lean bounds place region join table places node mask return argument result back forgotten
	cd formal && $(GEN) verify tamper-facts Sphincs.VerifyFactsTamper Sphincs.VerifyArtifact ../artifacts/verify.hex ../artifacts/verify.ir ../artifacts/verify.facts VerifyFactsTamper.lean
	cd formal && $(GEN) verify tamper Sphincs.VerifyTamper Sphincs.VerifyArtifact ../artifacts/verify.hex ../artifacts/verify.ir ../artifacts/verify.plan VerifyTamper.lean
	grep -q "a requirement that reverts with other data" formal/VerifyFactsTamper.lean
	cd formal && $(GEN) leaf tamper-facts Sphincs.LeafFactsTamper Sphincs.LeafArtifact ../artifacts/leaf.hex ../artifacts/leaf.ir ../artifacts/leaf.facts LeafFactsTamper.lean
	cd formal && $(GEN) climb8 tamper Sphincs.Climb8Tamper Sphincs.Climb8Artifact ../artifacts/climb8.hex ../artifacts/climb8.ir ../artifacts/climb8.plan Climb8Tamper.lean
	cd formal && $(GEN) chain3 tamper Sphincs.Chain3Tamper Sphincs.Chain3Artifact ../artifacts/chain3.hex ../artifacts/chain3.ir ../artifacts/chain3.plan Chain3Tamper.lean
	grep -q "half of the word stored there before stays" formal/Climb8Tamper.lean
	grep -q "a store at a place chosen by a word that is no bit" formal/Climb8Tamper.lean
	grep -q "a hash of words a bit places, checked as if none did" formal/Climb8Tamper.lean
	grep -q "a byte of a hash stored one place off" formal/Chain3Tamper.lean
	grep -q "a hash of bytes from one byte later" formal/Chain3Tamper.lean
	cd formal && $(GEN) climb8 tamper-facts Sphincs.Climb8FactsTamper Sphincs.Climb8Artifact ../artifacts/climb8.hex ../artifacts/climb8.ir ../artifacts/climb8.facts Climb8FactsTamper.lean
	cd formal && $(GEN) climb-$$(cat ../artifacts/climb.form) tamper-facts Sphincs.ClimbFactsTamper Sphincs.ClimbArtifact ../artifacts/climb.hex ../artifacts/climb.ir ../artifacts/climb.facts ../artifacts/climb.plan ClimbFactsTamper.lean
	cd formal && $(GEN) chain tamper-facts Sphincs.ChainFactsTamper Sphincs.ChainArtifact ../artifacts/chain.hex ../artifacts/chain.ir ../artifacts/chain.facts ChainFactsTamper.lean
	cd formal && $(GEN) chain3 tamper-facts Sphincs.Chain3FactsTamper Sphincs.Chain3Artifact ../artifacts/chain3.hex ../artifacts/chain3.ir ../artifacts/chain3.facts Chain3FactsTamper.lean
	cd formal && for m in Climb8 Chain3 Climb8Facts ClimbFacts ChainFacts Chain3Facts LeafCalls LeafFacts ChainWays VerifyCalls VerifyFacts Verify; do lake env lean $${m}Tamper.lean || exit 1; done

# Each piece against the verifier's own statements for it. The climbs on
# calls laid out as the ABI lays out a path: written out for eight levels,
# and in a loop for heights 0 to 24. The chain on a prefix word whose last
# byte is 1, as a chain's at step 0 is, with 0 to 4 steps left or any
# count; its three steps in a line on the same calls, where the count the
# verifier's statements are given is 3: any word, three of them a call.
# The leaf on calls with any encoding word and a valid key's seed, with
# which each chain's prefix word ends in 1.
diff: tools harness whole
	mkdir -p out
	$(INPUTS) climb8 5000 > out/climb8.txt
	$(INPUTS) climb 5000 > out/climb.txt
	$(INPUTS) chain 5000 > out/chain.txt
	cut -c1-128 out/chain.txt | sed 's/$$/0000000000000000000000000000000000000000000000000000000000000003/' > out/chain3.txt
	$(EVMRUN) diff $(OUT)/Theirs.json artifacts/climb8.hex 10 0 $(CLIMB8) in:out/climb8.txt
	$(EVMRUN) diff $(OUT)/Looped.json artifacts/climb.hex 6 0 $(CLIMB) in:out/climb.txt
	$(EVMRUN) diff $(OUT)/Theirs.json artifacts/chain.hex 3 0 $(CHAIN) in:out/chain.txt
	$(EVMRUN) diff $(OUT)/Theirs.json artifacts/chain3.hex 3 0 $(CHAIN) in:out/chain3.txt
	$(INPUTS) leaf 5000 > out/leaf.txt
	$(EVMRUN) diff $(OUT)/Leaf.json artifacts/leaf.hex 38 0 $(LEAF) in:out/leaf.txt

# The whole verifier against the verifier's own code, each call with what
# both must do where that is known (`sphincs-rs`): the six known answers,
# which both accept; the first of them with one digit of its signature
# changed, eight times, which both refuse; the same answer laid out the
# ways the verifier's checks tell apart, a revert with no data, with
# `Error("Invalid sig length")` or with `Error("Invalid public key")`, and
# the signature at another place in the data; the known answers with a
# value sent; a call of three bytes, and one of the selector alone; and
# 5,000 calls of a signature's shape with any bytes, which both refuse (the
# verifier at its first encoding, no codeword). Then the same behind a
# Solidity contract that asks a verifier at an address.
whole: tools harness
	mkdir -p out
	$(INPUTS) calls baseline/kat.txt 1 > out/verify-known.txt
	$(INPUTS) forged baseline/kat.txt > out/forged.txt
	$(INPUTS) calls out/forged.txt 0 > out/verify-forged.txt
	$(INPUTS) refused baseline/kat.txt > out/verify-refused.txt
	$(INPUTS) shaped 5000 > out/verify-shaped.txt
	sed 's/ .*/ revert/' out/verify-known.txt > out/verify-sent.txt
	echo "ed revert" > out/verify-three.txt
	echo "a8 revert" > out/verify-bare.txt
	[ $$(wc -l < out/verify-known.txt) -eq 6 ] && [ $$(wc -l < out/verify-forged.txt) -eq 8 ] && [ $$(wc -l < out/verify-refused.txt) -eq 24 ]
	for f in known forged refused shaped; do $(EVMRUN) diff $(VERIFIER) artifacts/verify.hex 0 0 $(VERIFY) in:out/verify-$$f.txt || exit 1; done
	$(EVMRUN) diff $(VERIFIER) artifacts/verify.hex 0 0 $(VERIFY) in:out/verify-sent.txt value:1
	$(EVMRUN) diff $(VERIFIER) artifacts/verify.hex 0 0 2bf6 in:out/verify-three.txt
	$(EVMRUN) diff $(VERIFIER) artifacts/verify.hex 0 0 2bf6ed in:out/verify-bare.txt
	for f in known forged refused shaped; do $(EVMRUN) diff $(CALLERS)/VerifierCaller.json $(CALLERS)/KernelCaller.json 0 0 $(CHECK) $(VERIFIER_AT)=$(VERIFIER) $(KERNEL_AT)=artifacts/verify.hex in:out/verify-$$f.txt || exit 1; done
	$(EVMRUN) diff $(CALLERS)/VerifierCaller.json $(CALLERS)/KernelCaller.json 0 0 $(CHECK) $(VERIFIER_AT)=$(VERIFIER) $(KERNEL_AT)=artifacts/verify.hex in:out/verify-sent.txt value:1

# The optimizer's cost model beside revm. `adder` writes beside each code
# what its model says a call costs (`<name>.gas`: the costlier path with one
# turn of each loop, and a turn of each loop), and the dearest call run,
# counted as one turn of each loop, must cost exactly that, and every turn
# run after a call's first what the model says of a turn. The leaf's
# costlier path is three steps left in every chain, which no call of
# `diff` takes: it is run on the one call that does. The whole verifier is
# not compared: its costlier path is three steps left in every chain of
# every layer, and the encodings are hashes, so no call can be made to
# take it.
cost: tools
	mkdir -p out
	$(INPUTS) climb8 5000 > out/climb8.txt
	$(INPUTS) climb 5000 > out/climb.txt
	$(INPUTS) chain 5000 > out/chain.txt
	cut -c1-128 out/chain.txt | sed 's/$$/0000000000000000000000000000000000000000000000000000000000000003/' > out/chain3.txt
	$(INPUTS) leafone 0 > out/leaf-dearest.txt
	$(EVMRUN) cost artifacts/climb8.hex artifacts/climb8.gas 10 0 $(CLIMB8) in:out/climb8.txt
	$(EVMRUN) cost artifacts/climb.hex artifacts/climb.gas 6 0 $(CLIMB) in:out/climb.txt
	$(EVMRUN) cost artifacts/chain.hex artifacts/chain.gas 3 0 $(CHAIN) in:out/chain.txt
	$(EVMRUN) cost artifacts/chain3.hex artifacts/chain3.gas 3 0 $(CHAIN) in:out/chain3.txt
	$(EVMRUN) cost artifacts/leaf.hex artifacts/leaf.gas 38 0 $(LEAF) in:out/leaf-dearest.txt

# `baseline/kat.txt` holds the verifier's six known answers, a line each:
# the public key (root, then P), the message and the signature. The
# definition must say true of each, and the verifier's code return 1 for the
# call Solidity would make: P and the root each in the high half of a word,
# the message, then the signature as `bytes`. Then the first of them with
# one hex digit of its signature changed, at eight places from its first
# bytes to its last (`sphincs-rs forged`): the definition must say false of
# each, and the verifier's code return 0.
spec: tools harness
	cd spec && lake build EthLib.Cryptography.Sphincs.Verify EthLib.Cryptography.Sphincs.Serialization
	while read key message sig; do \
	  said=$$(cd spec && lake env lean --run Run.lean $$key $$message $$sig); \
	  zeros=00000000000000000000000000000000; root=$$(echo $$key | cut -c1-32); seed=$$(echo $$key | cut -c33-64); \
	  call=$(VERIFY)$$seed$$zeros$$root$$zeros$$message$$(printf '%064x%064x' 128 7740)$${sig}00000000; \
	  ran=$$($(EVMRUN) call $(VERIFIER) $$call); \
	  echo "definition $$said, verifier $${ran#ret=}" | cut -c1-110; \
	  [ "$$said" = true ] || exit 1; \
	  case "$$ran" in ret=0000000000000000000000000000000000000000000000000000000000000001\ *) ;; *) exit 1;; esac; \
	done < baseline/kat.txt
	mkdir -p out
	$(INPUTS) forged baseline/kat.txt > out/forged.txt
	while read key message sig; do \
	  said=$$(cd spec && lake env lean --run Run.lean $$key $$message $$sig); \
	  zeros=00000000000000000000000000000000; root=$$(echo $$key | cut -c1-32); seed=$$(echo $$key | cut -c33-64); \
	  call=$(VERIFY)$$seed$$zeros$$root$$zeros$$message$$(printf '%064x%064x' 128 7740)$${sig}00000000; \
	  ran=$$($(EVMRUN) call $(VERIFIER) $$call); \
	  echo "forged: definition $$said, verifier $${ran#ret=}" | cut -c1-110; \
	  [ "$$said" = false ] || exit 1; \
	  case "$$ran" in ret=0000000000000000000000000000000000000000000000000000000000000000\ *) ;; *) exit 1;; esac; \
	done < out/forged.txt

# `model/Cases.lean` runs the model on short codes that take the ways
# through memory no artifact takes: stores that overlap, loads of what was
# never written, hashes, copies of code and reverts at places and lengths
# that are no multiples of 32. The model's hash is EthLib's Keccak-256 in
# Lean. Each code is then run in revm, which must return or revert with
# the same bytes.
model: tools
	$(MAKE) -C $(ROOT) lean
	cd spec && lake build EthLib.Cryptography.Hash.Keccak
	mkdir -p out
	cd model && lake env lean --run Cases.lean > ../out/model.txt
	[ $$(wc -l < out/model.txt) -ge 25 ]
	while read name code data said; do \
	  echo $$code > out/model.hex; \
	  ran=$$($(EVMRUN) call out/model.hex $$data | sed 's/ gas=[0-9]*//'); \
	  if [ "$$ran" = "$$said" ]; then echo "$$name: the model and revm agree"; \
	  else echo "$$name: the model says $$said, revm $$ran"; exit 1; fi; \
	done < out/model.txt

# A chain with 0 to 3 steps left, and its three steps in a line; eight
# levels written out, and four of the verifier's (a call of the four goes
# through one more test of the selector than a call of the eight, so the
# difference of the two is not four levels'); the loop at heights 0, 8
# and 16; the leaf where every chain has three steps left, one, and none.
gas: tools harness
	@mkdir -p out; $(INPUTS) climb8 1 > out/one8.txt; \
	  a=abcdefabcdefabcdefabcdefabcdefab112233445566778899aabbccddeeff01; \
	  v=1111111111111111111111111111111122222222222222222222222222222222; \
	  w() { printf "%064x" $$1; }; \
	  echo "chain, 0 to 3 steps left: verifier $$(for n in 0 1 2 3; do printf '%s ' $$($(EVMRUN) gas $(OUT)/Theirs.json $(CHAIN)$$a$$v$$(w $$n)); done), ours $$(for n in 0 1 2 3; do printf '%s ' $$($(EVMRUN) gas artifacts/chain.hex $(CHAIN)$$a$$v$$(w $$n)); done), three in a line $$($(EVMRUN) gas artifacts/chain3.hex $(CHAIN)$$a$$v$$(w 3))"; \
	  echo "levels written out: verifier 8 $$($(EVMRUN) gas $(OUT)/Theirs.json $(CLIMB8)$$(cat out/one8.txt)), 4 $$($(EVMRUN) gas $(OUT)/Theirs.json $(CLIMB4)$$(cat out/one8.txt)); ours 8 $$($(EVMRUN) gas artifacts/climb8.hex $(CLIMB8)$$(cat out/one8.txt))"; \
	  echo "leaf, 3 1 0 steps a chain: verifier's statements $$(for b in 0 170 255; do printf '%s ' $$($(EVMRUN) gas $(OUT)/Leaf.json $(LEAF)$$($(INPUTS) leafone $$b)); done), ours $$(for b in 0 170 255; do printf '%s ' $$($(EVMRUN) gas artifacts/leaf.hex $(LEAF)$$($(INPUTS) leafone $$b)); done)"; \
	  echo "loop, heights 0 8 16: verifier's statements $$(for h in 0 8 16; do printf '%s ' $$($(EVMRUN) gas $(OUT)/Looped.json $(CLIMB)$$($(INPUTS) one $$h)); done), ours $$(for h in 0 8 16; do printf '%s ' $$($(EVMRUN) gas artifacts/climb.hex $(CLIMB)$$($(INPUTS) one $$h)); done)"

# The whole verifier beside the verifier's own code, a line each: the gas
# of every known answer by stretch (`CUTS`) and in all, then of each call
# of `sphincs-rs refused`, with the first bytes of what the call must do.
	@$(INPUTS) calls baseline/kat.txt 1 > out/verify-known.txt; $(INPUTS) refused baseline/kat.txt > out/verify-refused.txt; \
	  echo "verify, by stretch: the entry and the digest, the FORS trees and the bottom encoding, the bottom layer, the middle, the top; all"; \
	  n=0; while read call answer; do n=$$((n + 1)); \
	    echo "known answer $$n: verifier $$($(EVMRUN) stretches $(VERIFIER) $(VERIFY)$$call KECCAK256 $(CUTS)); $$($(EVMRUN) gas $(VERIFIER) $(VERIFY)$$call)"; \
	    echo "known answer $$n: ours     $$($(EVMRUN) stretches artifacts/verify.hex $(VERIFY)$$call KECCAK256 $(CUTS)); $$($(EVMRUN) gas artifacts/verify.hex $(VERIFY)$$call)"; \
	  done < out/verify-known.txt; \
	  n=0; while read call answer; do n=$$((n + 1)); \
	    spent() { $(EVMRUN) call $$1 $(VERIFY)$$call | sed 's/.* gas=\([0-9]*\) .*/\1/'; }; \
	    echo "refused $$n ($$(echo $$answer | cut -c1-23)): verifier $$(spent $(VERIFIER)), ours $$(spent artifacts/verify.hex)"; \
	  done < out/verify-refused.txt

# The kernels whose loop may be taken several turns at a time: each is read
# as written and 4 and 8 turns at a time, all are laid out, and the cheapest
# is kept by gas at $(TURNS) turns over the calls expected plus 200 a byte.
# `<name>.form` says which, for the proof to be written against.
LOOPS   := climb
TURNS   := 16

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Sphincs.Pieces Sphincs.Verify
	cd formal && for k in $(KERNELS); do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	cd formal && for k in $(LOOPS); do for f in by4 by8; do $(EXPORT) $$k-$$f > ../out/$$k-$$f.graph || exit 1; done; done
	for k in $(filter-out $(LOOPS),$(KERNELS)); do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	for k in $(LOOPS); do $(ADDER) lean out/$$k.graph artifacts $$k --as by1 --form by4=out/$$k-by4.graph --form by8=out/$$k-by8.graph --turns $(TURNS) || exit 1; done
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Sphincs.Pieces Sphincs.Verify
	cd formal && $(GEN) climb-$$(cat ../artifacts/climb.form) structured Sphincs.ClimbArtifact ../artifacts/climb.hex ../artifacts/climb.ir ../artifacts/climb.facts ../artifacts/climb.plan Sphincs/ClimbArtifact.lean
	cd formal && for pair in climb8:Climb8 chain:Chain chain3:Chain3 leaf:Leaf verify:Verify; do \
	  k=$${pair%%:*}; m=$${pair##*:}; \
	  $(GEN) $$k structured Sphincs.$${m}Artifact ../artifacts/$$k.hex ../artifacts/$$k.ir ../artifacts/$$k.facts ../artifacts/$$k.plan Sphincs/$${m}Artifact.lean || exit 1; done

# The leanSPHINCS verifier, whole: one function, proved, beside the
# verifier's own code.
#
# check   Lean proofs, tamper rejection and EVM comparison of the proved artifact.
# cost    the optimizer's cost model beside the runs of `diff`.
# regen   rebuild it from the Lean source.
# proofs  rewrite only the Lean file that proves it.
# gas     each known answer by stretch, and each call the checks refuse,
#         beside the verifier's own code.
# spec    EthLib's definition, kept in `spec/`, and the verifier's bytecode on
#         the verifier's known answers, and on eight signatures that are not.
# model   the model of `Evm.lean` beside revm, on codes assembled by hand.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
INPUTS  := $(ROOT)/target/release/sphincs-rs
CALLERS := baseline/out-r200/Callers.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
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
# And by unit, a stretch each: the second FORS tree, ten hashes (13 to 22);
# the 64 steps of the bottom layer's chains (244 to 307), with what its 64
# chains do beside them; the hash of their ends (308), with the chains
# after the last step, which have none left; the first level of that
# layer's tree (309) and a level after it (311). The sum of the encoding's
# digits is a stretch of its own, which the two codes have at different
# places: the verifier's own after the encoding's hash, from the JUMPDEST
# its hash returns to up to the JUMPI that tests the sum, in what would
# be the steps'; the code here after the hash of the chains' ends, up to
# the AND that follows its MUL, in what would be the first level's, with
# its test (6 gas) where the eight levels end. A cut by opcodes takes
# what the code has between them: a store laid among the sum's
# instructions is counted with the sum.
UNITS_VERIFIER := 12 22 243 243+JUMPDEST 243+MUL+JUMPI 307 308 309 310 311
UNITS   := 12 22 243 307 308 308+MUL+AND 309 310 311

.PHONY: check lean tamper diff cost gas regen proofs tools harness spec model

check: lean tamper diff cost spec model

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build

# The verifier with its own settings: solc 0.8.33, via-IR, 200 runs. With
# it `Callers.sol`, written here.
harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted copy must be refused: of the facts about the kernel of
# words, by the upper check, a revert with other data among them; and of
# the code, each requirement never tested or going on where it fails.
# The corrupted calls (`Gen.tamperCalls`) are not written for this code:
# each of its thirteen cases is one a kernel of `tests/control` has, and
# here each brought the whole code's table with it
# (`docs/design/testing.md` names the test for each).
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) verify tamper-facts Sphincs.VerifyFactsTamper Sphincs.VerifyArtifact ../artifacts/verify.hex ../artifacts/verify.ir ../artifacts/verify.facts VerifyFactsTamper.lean
	cd formal && $(GEN) verify tamper Sphincs.VerifyTamper Sphincs.VerifyArtifact ../artifacts/verify.hex ../artifacts/verify.ir ../artifacts/verify.plan VerifyTamper.lean
	grep -q "a requirement that reverts with other data" formal/VerifyFactsTamper.lean
	cd formal && for m in VerifyFacts Verify; do lake env lean $${m}Tamper.lean || exit 1; done

# Against the verifier's own code, each call with what both must do where
# that is known (`sphincs-rs`): the six known answers, which both accept;
# the first of them with one digit of its signature changed, eight times,
# which both refuse; the same answer laid out the ways the verifier's
# checks tell apart, a revert with no data, with `Error("Invalid sig
# length")` or with `Error("Invalid public key")`, and the signature at
# another place in the data; the known answers with a value sent; a call
# of three bytes, and one of the selector alone. Then 200 signatures made
# here, 8 keys signing 25 messages each, which both accept, and each of
# them 24 times with one bit changed, which both refuse: in a FORS tree's
# secret and its path, in each layer's counter, chain values and path, in
# the root and in the message, so that the verifier's code stops at each of
# its encodings and at its end. The signer is the crate's and is trusted
# for nothing: that the verifier's code accepts what it signs is the check
# of it, and its tests sign the six known answers again from their seeds.
# Then the same behind a Solidity contract that asks a verifier at an
# address.
diff: tools harness
	mkdir -p out
	$(INPUTS) calls baseline/kat.txt 1 > out/verify-known.txt
	$(INPUTS) forged baseline/kat.txt > out/forged.txt
	$(INPUTS) calls out/forged.txt 0 > out/verify-forged.txt
	$(INPUTS) refused baseline/kat.txt > out/verify-refused.txt
	$(INPUTS) signed 8 25 > out/signed.txt
	$(INPUTS) calls out/signed.txt 1 > out/verify-signed.txt
	$(INPUTS) changed out/signed.txt > out/changed.txt
	$(INPUTS) calls out/changed.txt 0 > out/verify-changed.txt
	sed 's/ .*/ revert/' out/verify-known.txt > out/verify-sent.txt
	echo "ed revert" > out/verify-three.txt
	echo "a8 revert" > out/verify-bare.txt
	[ $$(wc -l < out/verify-known.txt) -eq 6 ] && [ $$(wc -l < out/verify-forged.txt) -eq 8 ] && [ $$(wc -l < out/verify-refused.txt) -eq 24 ]
	[ $$(wc -l < out/verify-signed.txt) -eq 200 ] && [ $$(wc -l < out/verify-changed.txt) -eq 4800 ]
	for f in known forged refused signed changed; do $(EVMRUN) diff $(VERIFIER) artifacts/verify.hex 0 0 $(VERIFY) in:out/verify-$$f.txt || exit 1; done
	$(EVMRUN) diff $(VERIFIER) artifacts/verify.hex 0 0 $(VERIFY) in:out/verify-sent.txt value:1
	$(EVMRUN) diff $(VERIFIER) artifacts/verify.hex 0 0 2bf6 in:out/verify-three.txt
	$(EVMRUN) diff $(VERIFIER) artifacts/verify.hex 0 0 2bf6ed in:out/verify-bare.txt
	for f in known forged refused signed changed; do $(EVMRUN) diff $(CALLERS)/VerifierCaller.json $(CALLERS)/KernelCaller.json 0 0 $(CHECK) $(VERIFIER_AT)=$(VERIFIER) $(KERNEL_AT)=artifacts/verify.hex in:out/verify-$$f.txt || exit 1; done
	$(EVMRUN) diff $(CALLERS)/VerifierCaller.json $(CALLERS)/KernelCaller.json 0 0 $(CHECK) $(VERIFIER_AT)=$(VERIFIER) $(KERNEL_AT)=artifacts/verify.hex in:out/verify-sent.txt value:1

# The optimizer's cost model beside revm. `adder` writes beside the code what
# its model says a call costs (`verify.gas`), and `diff` holds each call of
# the code to it at the price of the way the call took, a revert among them.
# Here the most a call pays for memory must also be the model's, and every
# way of the four jumps by a table is counted. `path:any`: the costlier path
# is three steps left in every chain of every layer, and the encodings are
# hashes, so no call can be made to take it.
cost: diff
	$(EVMRUN) cost artifacts/verify.hex artifacts/verify.gas 0 0 $(VERIFY) path:any $(foreach f,known forged refused signed changed,in:out/verify-$(f).txt)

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

# The verifier's own code and the code here, a line each: the gas of every
# known answer by stretch (`CUTS`, with `evmrun stretches`) and in all,
# and by unit (`UNITS`, the sum of the digits apart); then of each call of `sphincs-rs refused`, with
# what the call must do, and of each forged signature.
gas: tools harness
	@mkdir -p out; $(INPUTS) calls baseline/kat.txt 1 > out/verify-known.txt; $(INPUTS) refused baseline/kat.txt > out/verify-refused.txt; \
	  $(INPUTS) forged baseline/kat.txt > out/forged.txt; $(INPUTS) calls out/forged.txt 0 > out/verify-forged.txt; \
	  spent() { $(EVMRUN) call $$1 $(VERIFY)$$2 | sed 's/.* gas=\([0-9]*\) .*/\1/'; }; \
	  echo "verify, by stretch: the entry and the digest, the FORS trees and the bottom encoding, the bottom layer, the middle, the top; all"; \
	  n=0; while read call answer; do n=$$((n + 1)); \
	    echo "known answer $$n: verifier $$($(EVMRUN) stretches $(VERIFIER) $(VERIFY)$$call KECCAK256 $(CUTS)); $$(spent $(VERIFIER) $$call)"; \
	    echo "known answer $$n: ours     $$($(EVMRUN) stretches artifacts/verify.hex $(VERIFY)$$call KECCAK256 $(CUTS)); $$(spent artifacts/verify.hex $$call)"; \
	  done < out/verify-known.txt; \
	  units() { echo "a FORS tree $$1, the sum of an encoding's digits $$2, the 64 steps of a layer's chains $$3, the hash of their ends $$4, the first level of its tree $$5, a level after it $$6"; }; \
	  theirs() { set -- $$($(EVMRUN) stretches $(VERIFIER) $(VERIFY)$$1 KECCAK256 $(UNITS_VERIFIER)); units $$2 $$5 $$(($$4 + $$6)) $$7 $$8 $${10}; }; \
	  ours() { set -- $$($(EVMRUN) stretches artifacts/verify.hex $(VERIFY)$$1 KECCAK256 $(UNITS)); units $$2 $$6 $$4 $$5 $$7 $$9; }; \
	  n=0; while read call answer; do n=$$((n + 1)); \
	    echo "known answer $$n, by unit: verifier $$(theirs $$call)"; \
	    echo "known answer $$n, by unit: ours     $$(ours $$call)"; \
	  done < out/verify-known.txt; \
	  n=0; while read call answer; do n=$$((n + 1)); \
	    case $$answer in revert) what="a revert with no data";; *736967206c656e677468*) what="Invalid sig length";; revert:*) what="Invalid public key";; *1) what="accepted";; *) what="refused";; esac; \
	    echo "laid out another way $$n ($$what): verifier $$(spent $(VERIFIER) $$call), ours $$(spent artifacts/verify.hex $$call)"; \
	  done < out/verify-refused.txt; \
	  n=0; while read call answer; do n=$$((n + 1)); \
	    echo "forged $$n: verifier $$(spent $(VERIFIER) $$call), ours $$(spent artifacts/verify.hex $$call)"; \
	  done < out/verify-forged.txt; \
	  echo "sizes: verifier $$($(EVMRUN) diff $(VERIFIER) artifacts/verify.hex 0 0 $(VERIFY) in:out/verify-known.txt | sed 's/.*sizes A=\([0-9]*\)B B=\([0-9]*\)B.*/\1 B, ours \2 B/')"

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Sphincs.Verify
	cd formal && $(EXPORT) verify > ../out/verify.graph
	$(ADDER) lean out/verify.graph artifacts verify
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Sphincs.Verify
	cd formal && $(GEN) verify structured Sphincs.VerifyArtifact ../artifacts/verify.hex ../artifacts/verify.ir ../artifacts/verify.facts ../artifacts/verify.plan Sphincs/VerifyArtifact.lean

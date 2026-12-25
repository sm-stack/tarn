# All certificates come from the structured optimizer. Keep artifacts
# under out/ and put only the Lake inputs in formal/.
ROOT := ../..
TARN := $(ROOT)/target/release/tarn

.PHONY: check regen tamper audit gas osaka

check: tamper osaka ordered

regen:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate +Pipeline
	$(TARN) build --no-verify
	cd formal && lake env lean --run Export.lean sh -ec 'cd ..; \
	  $(TARN) lean out/spend.graph out Spend --verify-ir; \
	  $(TARN) lean out/transfer.graph out Single --verify-ir; \
	  $(TARN) lean out/effects.graph out Effects --verify-ir'
	$(TARN) build --proof-only
	cd formal && lake build +ExtraProofs

tamper: regen
	cd formal && lake build +Reject
	cd formal && lake env lean ../Dependencies.lean
	cd formal && ! ../$(TARN) audit --tx dispatch 0x00 --raw-entry > ../out/mismatch.log 2>&1
	grep -q 'runtime mismatch at byte 0' out/mismatch.log
	cd formal && ! ../$(TARN) audit --tx dispatch.read Witness.hex --raw-entry > ../out/type.log 2>&1
	grep -q 'expected a single Tx entry' out/type.log
	cd formal && ! ../$(TARN) audit --tx transfer Witness.hex --raw-entry > ../out/entry.log 2>&1
	grep -q 'wrong kernel type' out/entry.log

audit: regen
	$(TARN) audit

gas: osaka

osaka: regen
	cd $(ROOT) && cargo test --offline --release -p evmrun --test tx -- --ignored --nocapture --test-threads=1

.PHONY: ordered
ordered:
	mkdir -p out
	cd formal && lake build +Ordered +Tarn.Tx.Build +Pipeline
	cd formal && lake env lean --run OrderedExport.lean sh -ec 'cd ..; while read n counted; do \
	  $(TARN) lean out/$$n.graph out "$$n" --verify-ir --counted-return $$counted > out/$$n.trace; done < out/entries'
	cd formal && lake build +OrderedProofs
	cd $(ROOT) && cargo test --offline --release -p evmrun --test phaseb -- ordered --ignored --nocapture --test-threads=1
include ../external.mk

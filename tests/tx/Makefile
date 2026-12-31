# All certificates come from the structured optimizer. Keep artifacts
# under out/ and put only the Lake inputs in src/.
ROOT := ../..
TARN := $(ROOT)/target/release/tarn

.PHONY: check regen tamper audit gas osaka

check: tamper osaka ordered

regen:
	mkdir -p out
	cd src && lake build +Main +Tarn.Tx.Generate +Pipeline
	$(TARN) build --no-verify
	cd src && lake env lean --run Export.lean sh -ec 'cd ..; \
	  $(TARN) lean out/spend.graph out Spend --verify-ir; \
	  $(TARN) lean out/transfer.graph out Single --verify-ir; \
	  $(TARN) lean out/effects.graph out Effects --verify-ir'
	$(TARN) build --proof-only
	cd src && lake build +ExtraProofs

tamper: regen
	cd src && lake build +Reject
	cd src && lake env lean ../Dependencies.lean
	cd src && ! ../$(TARN) audit --entry dispatch 0x00 --raw-entry > ../out/mismatch.log 2>&1
	grep -q 'runtime mismatch at byte 0' out/mismatch.log
	cd src && ! ../$(TARN) audit --entry dispatch.read Witness.hex --raw-entry > ../out/type.log 2>&1
	grep -q 'expected a single Tx entry' out/type.log
	cd src && ! ../$(TARN) audit --entry transfer Witness.hex --raw-entry > ../out/entry.log 2>&1
	grep -q 'wrong kernel type' out/entry.log

audit: regen
	$(TARN) audit

gas: osaka

osaka: regen
	cd $(ROOT) && cargo test --offline --release -p evmrun --test tx -- --ignored --nocapture --test-threads=1

.PHONY: ordered
ordered:
	mkdir -p out
	cd src && lake build +Ordered +Tarn.Tx.Build +Tarn.Tx.PageSegments +Tarn.Tx.Relay +Tarn.Tx.RemoteData +Tarn.Tx.Transport +Pipeline
	cd src && lake env lean ../PureLink.lean
	cd src && lake env lean ../SourceChunks.lean
	cd src && lake env lean ../SourceStages.lean
	cd src && lake env lean ../OrderedBuffers.lean
	cd src && lake env lean ../Remote.lean
	cd src && lake env lean --run OrderedExport.lean sh -ec 'cd ..; while read n counted; do \
	  $(TARN) lean out/$$n.graph out "$$n" --verify-ir --counted-return $$counted > out/$$n.trace; done < out/entries'
	cd src && lake build +OrderedProofs
	cd $(ROOT) && cargo test --offline --release -p evmrun --test phaseb -- ordered --ignored --nocapture --test-threads=1
include ../external.mk

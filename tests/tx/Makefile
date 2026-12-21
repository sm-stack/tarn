# All certificates come from the structured optimizer. Keep artifacts
# under out/ and put only the Lake inputs in formal/.
ROOT := ../..
TARN := $(ROOT)/target/release/tarn

.PHONY: check regen tamper audit gas osaka

check: tamper osaka ordered

regen:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate
	$(TARN) build
	cd formal && lake env lean --run Export.lean transfer > ../out/transfer.graph
	cd formal && lake env lean --run Export.lean effects > ../out/effects.graph
	cd formal && lake env lean --run Export.lean spend > ../out/spend.graph
	$(TARN) lean out/spend.graph out Spend --verify-ir
	$(TARN) lean out/transfer.graph out Single --verify-ir
	$(TARN) lean out/effects.graph out Effects --verify-ir
	cd formal && lake env lean --run Export.lean cert
	sed 's/^namespace Verified$$/namespace Single/;s/^end Verified$$/end Single/' out/Single.lean > formal/Single.lean
	sed 's/^namespace Verified$$/namespace Effects/;s/^end Verified$$/end Effects/' out/Effects.lean > formal/Effects.lean
	sed 's/^namespace Verified$$/namespace Spend/;s/^end Verified$$/end Spend/' out/Spend.lean > formal/Spend.lean
	$(TARN) verify
	cd formal && lake build +ExtraProofs

tamper: regen
	cd formal && lake env lean Reject.lean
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
	cd formal && lake build +Ordered +Tarn.Tx.Generate
	cd formal && lake env lean --run OrderedExport.lean graph
	set -e; while read n counted; do $(TARN) lean out/$$n.graph out "$$n" --verify-ir --counted-return $$counted > out/$$n.trace; done < out/entries
	cd formal && lake env lean --run OrderedExport.lean
	cd formal && lake build +OrderedProofs
	cd $(ROOT) && cargo test --offline --release -p evmrun --test phaseb -- ordered --ignored --nocapture --test-threads=1
include ../external.mk

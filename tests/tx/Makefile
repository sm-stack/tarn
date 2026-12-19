# All certificates come from the structured optimizer. Keep artifacts
# under out/ and put only the Lake inputs in formal/.
ROOT := ../..
TARN := $(ROOT)/target/release/tarn

.PHONY: check regen tamper audit gas osaka

check: tamper osaka

regen:
	mkdir -p out
	cd formal && lake build +Main
	cd formal && lake env lean --run Export.lean > ../out/dispatch.graph
	cd formal && lake env lean --run Export.lean transfer > ../out/transfer.graph
	cd formal && lake env lean --run Export.lean effects > ../out/effects.graph
	cd formal && lake env lean --run Export.lean spend > ../out/spend.graph
	$(TARN) lean out/spend.graph out Spend
	$(TARN) lean out/dispatch.graph out Witness
	$(TARN) lean out/transfer.graph out Single
	$(TARN) lean out/effects.graph out Effects
	cp out/Witness.lean out/Witness.hex formal/
	sed 's/^namespace Verified$$/namespace Single/;s/^end Verified$$/end Single/' out/Single.lean > formal/Single.lean
	sed 's/^namespace Verified$$/namespace Effects/;s/^end Verified$$/end Effects/' out/Effects.lean > formal/Effects.lean
	sed 's/^namespace Verified$$/namespace Spend/;s/^end Verified$$/end Spend/' out/Spend.lean > formal/Spend.lean
	cd formal && lake build Statements

tamper: regen
	cd formal && lake env lean Reject.lean
	cd formal && ! ../$(TARN) audit --tx dispatch 0x00 > ../out/mismatch.log 2>&1
	grep -q 'runtime mismatch at byte 0' out/mismatch.log
	cd formal && ! ../$(TARN) audit --tx dispatch.read Witness.hex > ../out/type.log 2>&1
	grep -q 'expected a single Tx entry' out/type.log
	cd formal && ! ../$(TARN) audit --tx transfer Witness.hex > ../out/entry.log 2>&1
	grep -q 'wrong kernel type' out/entry.log

audit: regen
	cd formal && ../$(TARN) audit --tx dispatch Witness.hex

gas: osaka

osaka: regen
	cd $(ROOT) && cargo test --offline --release -p evmrun --test tx -- --ignored --nocapture --test-threads=1

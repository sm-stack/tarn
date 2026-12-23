# check   the layout lock, the build, the theorems, Negative, and every
#         method, `receive` and selectors of no method in revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 2000
TARN := ../../target/release/tarn

.PHONY: check layout regen audit

check: regen
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test hybrid -- --ignored

layout:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

regen: layout
	$(TARN) build --runs $(RUNS)
	$(TARN) verify

audit: check
	$(TARN) inspect
	$(TARN) audit

# check   the layout lock, the build, the theorems, Negative, and the
#         runtime against initcode of every kind in revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 2000
TARN := ../../target/release/tarn

.PHONY: check layout regen audit

check: regen
	cd src && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test create -- --ignored

layout:
	mkdir -p out
	cd src && lake build +Main +Tarn.Tx.Generate
	cd src && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

regen: layout
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit

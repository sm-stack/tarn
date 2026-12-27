# check   the layout lock, the build, the theorems, Spec, Negative and the
#         runtime in revm beside what solc makes of baseline/ with 2,000 runs
#         and with the most.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 2000
TARN := ../../target/release/tarn

.PHONY: check layout regen baseline audit

check: regen baseline
	cd formal && lake build +Spec +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test vector -- --ignored

layout:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

baseline:
	cd baseline && forge build && FOUNDRY_PROFILE=most forge build

regen: layout
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit

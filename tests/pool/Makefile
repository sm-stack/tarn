# check   the layout lock, the build, both theorems, Negative, and the pool
#         in revm against its model.
# audit   check, then `tarn audit` of the runtime and of a deployed code.
RUNS ?= 2000
TARN := ../../target/release/tarn

.PHONY: check layout regen audit

check: regen
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test pool -- --ignored

layout:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

regen: layout
	$(TARN) build --runs $(RUNS)
	$(TARN) verify

# A deployed code is the runtime with the three words after it.
audit: check
	$(TARN) inspect
	$(TARN) audit
	printf '%s%064x%064x%064x' "$$(tr -d '\n' < out/Witness.hex)" 4660 86 7 > out/Deployed.hex
	$(TARN) audit out/Deployed.hex

# check   the layout lock, the builds, the theorems, both Negative, and every
#         method, `receive` and selectors of no method in revm.
# audit   check, then `tarn audit` of both runtimes.
RUNS ?= 2000
TARN := ../../target/release/tarn

# The table of ends is searched by halves too, or it shows nothing.
.PHONY: check layout regen ends audit

check: regen ends
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test hybrid -- --ignored

layout:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

regen: layout
	$(TARN) build --runs $(RUNS)

ends:
	cd ends && ../$(TARN) build
	grep -q 'fork' ends/formal/Witness.lean
	cd ends/formal && lake build +Negative

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd ends && ../$(TARN) audit

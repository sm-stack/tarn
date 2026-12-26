# check   the layout lock, the build, the theorems, Negative and the
#         runtime in revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check layout regen carried audit

check: regen carried
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test ticks -- --ignored

layout:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

regen: layout
	$(TARN) build --runs $(RUNS)

# A loop with eight words. Its build takes 18 s from an empty cache, 9 of them
# in the optimizer and under 1 in the search for the head state.
carried:
	cd carried && ../$(TARN) build --runs $(RUNS)
	cd carried/formal && lake build +Negative

audit: check
	$(TARN) audit --summary
	$(TARN) audit

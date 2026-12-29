# check   the layout lock, the build, the theorems, Negative and the
#         runtime in revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check layout regen carried zeros audit

check: regen carried zeros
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
# in the optimizer.
carried:
	cd carried && ../$(TARN) build --runs $(RUNS)
	cd carried/formal && lake build +Negative

# A loop with ten words that all start as zero.
zeros:
	cd zeros && ../$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit

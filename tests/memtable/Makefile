# check   the build, the theorems, Negative and Parts, and the runtime in revm.
# audit   check, then `tarn audit`.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen audit

check: regen
	cd formal && lake build +Negative
	cd formal && lake env lean ../Parts.lean
	cd ../.. && cargo test --offline --release -p evmrun --test memtable -- --ignored

regen:
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit

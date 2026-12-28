# check   the builds of this and of mixed, the theorems and Negative, the witness
#         checked in parts, and both runtimes in revm.
# audit   check, then `tarn audit` of each.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen audit

check: regen
	cd formal && lake build +Negative
	cd formal && lake env lean ../Parts.lean
	cd ../.. && cargo test --offline --release -p evmrun --test nested -- --ignored

regen:
	$(TARN) build --runs $(RUNS)
	cd mixed && ../$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd mixed && ../$(TARN) audit

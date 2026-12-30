# check   the build, the theorems, Negative and Parts, and the runtime in revm.
# audit   check, then `tarn audit`.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen tidy audit

check: regen tidy
	cd formal && lake build +Negative
	cd formal && lake env lean ../Parts.lean
	cd ../.. && cargo test --offline --release -p evmrun --test memtable -- --ignored

# Both orders of a handover keep the store and drop the remainder test.
tidy:
	cd tidy && ../$(TARN) build --runs $(RUNS)
	test "$$(grep -c '^effect SStore ' tidy/out/Witness.graph)" = 2
	! grep -q '^U a$$' tidy/out/Witness.graph

regen:
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit

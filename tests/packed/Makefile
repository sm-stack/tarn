# check   the build of both contracts, the theorems, Negative and the runtimes
#         in revm. The build of `cross` has to be one that the optimizer
#         rewrote: the other layouts do not need what the test is about.
# audit   check, then `tarn audit` of both runtimes.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen carry audit

check: regen carry
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test packed -- --ignored

regen:
	rm -f out/Witness.rewrite
	$(TARN) build --runs $(RUNS)
	test -s out/Witness.rewrite

carry:
	cd carry && ../$(TARN) build --runs $(RUNS)
	cd carry/formal && lake build +Negative

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd carry && ../$(TARN) audit

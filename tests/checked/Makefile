# check   the build, the theorems and the runtime in revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 2000
TARN := ../../target/release/tarn

.PHONY: check regen audit

check: regen
	cd ../.. && cargo test --offline --release -p evmrun --test checked -- --ignored

regen:
	$(TARN) build --runs $(RUNS)
	$(TARN) verify

audit: check
	$(TARN) inspect
	$(TARN) audit

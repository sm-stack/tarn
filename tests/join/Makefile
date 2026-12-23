# check   the build with the key `join_after`, the theorems, Negative and the
#         runtime in revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen audit

check: regen
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test join -- --ignored

regen:
	$(TARN) build --runs $(RUNS)
	$(TARN) verify

audit: check
	$(TARN) inspect
	$(TARN) audit

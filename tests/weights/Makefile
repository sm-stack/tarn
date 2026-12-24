# check   the build as Tarn.toml says and its theorem, Negative, and the
#         runtime in revm beside builds without its keys and over a limit.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 5000
TARN := ../../target/release/tarn

.PHONY: check regen audit

check: regen
	test -f out/Witness.sites
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test weights -- --ignored

regen:
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit

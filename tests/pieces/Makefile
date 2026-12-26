# check   the build, the theorems and Negative, those of marked too, and both
#         runtimes in revm.
# audit   check, then `tarn audit` of each.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen marked audit

check: regen marked
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test pieces -- --ignored

regen:
	$(TARN) build --runs $(RUNS)

marked:
	cd marked && ../$(TARN) build --runs $(RUNS)
	cd marked/formal && lake build +Negative

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd marked && ../$(TARN) audit

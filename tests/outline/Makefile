# check   the build for gas, then the one for size and its theorem, Negative,
#         the witness checked in parts, and both runtimes side by side in revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen audit

check: regen
	cd formal && lake build +Negative
	cd formal && lake env lean ../Parts.lean
	cd ../.. && cargo test --offline --release -p evmrun --test outline -- --ignored

# The build for gas comes first: the other leaves its witness.
regen:
	$(TARN) build --runs $(RUNS) --opt gas
	cp out/Witness.hex out/Gas.hex
	$(TARN) build --runs $(RUNS)
	$(TARN) verify

audit: check
	$(TARN) inspect
	$(TARN) audit

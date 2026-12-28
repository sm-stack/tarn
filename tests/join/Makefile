# check   the build with the key `join_after`, the theorems, Negative, the
#         witness checked in parts and over three modules, and the runtime in
#         revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen audit

check: regen
	cd formal && lake build +Negative +Wrong
	cd formal && lake env lean ../Parts.lean
	cd formal && lake env lean ../Resumed.lean
	cd ../.. && cargo test --offline --release -p evmrun --test join -- --ignored

regen:
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit

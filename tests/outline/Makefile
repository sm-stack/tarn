# check   the build for gas, then the one for size and its theorem, Negative,
#         the witness checked in parts, and both runtimes side by side in revm.
#         The same for meet, whose shared code has joins.
# audit   check, then `tarn audit` of both runtimes.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen meet audit

check: regen meet
	cd formal && lake build +Negative
	cd formal && lake env lean ../Parts.lean
	cd ../.. && cargo test --offline --release -p evmrun --test outline -- --ignored

# The build for gas comes first: the other leaves its witness.
regen:
	$(TARN) build --runs $(RUNS) --opt gas
	cp out/Witness.hex out/Gas.hex
	$(TARN) build --runs $(RUNS)
	$(TARN) verify

# A build that the checker refuses leaves the one for gas, and no sites.
meet:
	cd meet && ../$(TARN) build --runs $(RUNS) --opt gas
	cp meet/out/Witness.hex meet/out/Gas.hex
	cd meet && ../$(TARN) build --runs $(RUNS)
	test -f meet/out/Witness.sites
	cd meet && ../$(TARN) verify
	cd meet/formal && lake build +Negative

audit: check
	$(TARN) inspect
	$(TARN) audit
	cd meet && ../$(TARN) audit

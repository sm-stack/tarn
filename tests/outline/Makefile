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
	$(TARN) build --runs $(RUNS) --opt gas --no-verify
	cp out/Witness.hex out/Gas.hex
	$(TARN) build --runs $(RUNS)

# A build that the checker refuses leaves the one for gas, and no sites. A
# region that it refuses leaves no Shared.
meet:
	cd meet && ../$(TARN) build --runs $(RUNS) --opt gas --no-verify
	cp meet/out/Witness.hex meet/out/Gas.hex
	cd meet && ../$(TARN) build --runs $(RUNS)
	test -f meet/out/Witness.sites
	test -f meet/out/Shared.region.graph
	cd meet/formal && lake build +Negative

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd meet && ../$(TARN) audit

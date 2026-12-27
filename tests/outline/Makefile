# check   the build for gas, then the one for size and its theorem, Negative,
#         the witness checked in parts, and both runtimes side by side in revm.
#         The same for meet, whose shared code has joins, and for depths,
#         whose copies lie at other depths of the stack.
# audit   check, then `tarn audit` of both runtimes.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen meet depths audit

check: regen meet depths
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

# The limit is made up here, so the script that `tarn build` leaves is run by
# hand. Only with one body for all three copies does the code fit. A body that
# the checker does not follow leaves no sites.
depths:
	cd depths && ../$(TARN) build --runs $(RUNS) --opt gas --no-verify
	cp depths/out/Witness.hex depths/out/Gas.hex
	cd depths/formal && lake env lean --run .lake/TxExport.lean $(abspath $(TARN)) lean ../out/Witness.graph ../out Witness --verify-ir --runs $(RUNS) --byte-gas 1530 --fit 1100 > ../out/fit.log
	grep -q "over the limit of 1100 B. What a call that returns pays at most" depths/out/fit.log
	test -f depths/out/Witness.sites
	cp depths/out/Witness.lean depths/formal/Witness.lean
	cp depths/out/Witness.hex depths/formal/Witness.hex
	cd depths/formal && lake build +Statements

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd meet && ../$(TARN) audit

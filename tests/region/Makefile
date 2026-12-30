# check   the build for gas, then the one for size and its theorem, Negative,
#         changed witnesses and both runtimes side by side in revm. For pay,
#         which calls a contract after its region, the build and Mutants. For
#         many, where halves of the selectors find what enters it, and bytes,
#         whose other methods write a buffer, the build. For bytes Mutants too.
#         For loop, where a method has one, a build under a limit made up here,
#         which revm runs beside one for gas, and its witness in parts.
# audit   check, then `tarn audit` of each.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen pay many bytes loop audit

check: regen pay many bytes loop
	cd formal && lake build +Negative
	cd formal && lake env lean ../Mutants.lean
	cd ../.. && cargo test --offline --release -p evmrun --test region -- --ignored

# Under this limit only the region saves the code: the scout has 767 B without
# it, over 700 B, and the build with it 544 B. So it may not be split.
SAVED := 560

# The build for gas comes first: the other leaves its witness. A region that
# fails or is not kept leaves no Shared.
regen:
	TARN_SPLIT_LIMIT=$(SAVED) $(TARN) build --runs $(RUNS) --no-verify
	test -f out/Shared.region.graph
	test ! -f out/facets.json
	$(TARN) build --runs $(RUNS) --opt gas --no-verify
	cp out/Witness.hex out/Gas.hex
	$(TARN) build --runs $(RUNS)
	test -f out/Shared.region.graph

pay:
	cd pay && ../$(TARN) build --runs $(RUNS)
	test -f pay/out/Shared.region.graph
	cd pay/formal && lake env lean ../Mutants.lean

many:
	cd many && ../$(TARN) build --runs $(RUNS)
	test -f many/out/Shared.region.graph
	grep -q '^def asks' many/formal/Witness.lean

bytes:
	cd bytes && ../$(TARN) build --runs $(RUNS)
	test -f bytes/out/Shared.region.graph
	grep -q '^effect ZeroWords ' bytes/out/Shared.graph
	grep -q '^def asks' bytes/formal/Witness.lean
	cd bytes/formal && lake env lean ../Mutants.lean

# Within the limit an entry with a loop has no region, and the build says why.
# Under 500 B, which no other build of it meets, the script that `tarn build`
# leaves finds one. The same script under 450 B says what takes the bytes.
FITTED = cd loop/formal && lake env lean --run .lake/TxExport.lean $(abspath $(TARN)) lean ../out/Witness.graph ../out Witness --verify-ir --runs $(RUNS) --byte-gas 1530

loop:
	cd loop && ../$(TARN) build --runs $(RUNS) --opt size --no-verify
	grep -q "region. none: a loop in 0x" loop/out/Witness.trace
	$(FITTED) --fit 450 > ../out/over.log
	grep -q "B before any code is shared" loop/out/over.log
	$(FITTED) --fit 500
	test -f loop/out/Shared.region.graph
	cp loop/out/Witness.lean loop/formal/Witness.lean
	cd loop/formal && lake build +Statements && lake env lean ../Mutants.lean
	cd loop/formal && lake env lean ../Parts.lean

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd pay && ../$(TARN) audit
	cd many && ../$(TARN) audit
	cd bytes && ../$(TARN) audit

# check   the build for gas, then the one for size and its theorem, Negative,
#         changed witnesses and both runtimes side by side in revm. For pay,
#         which calls a contract after its region, the build and Mutants. For
#         many, where halves of the selectors find what enters it, and bytes,
#         whose other methods write a buffer, the build. For bytes Mutants too.
# audit   check, then `tarn audit` of each.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen pay many bytes audit

check: regen pay many bytes
	cd formal && lake build +Negative
	cd formal && lake env lean ../Mutants.lean
	cd ../.. && cargo test --offline --release -p evmrun --test region -- --ignored

# The build for gas comes first: the other leaves its witness. A region that
# fails or is not kept leaves no Shared.
regen:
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
	grep -q '^def asks' bytes/formal/Witness.lean
	cd bytes/formal && lake env lean ../Mutants.lean

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd pay && ../$(TARN) audit
	cd many && ../$(TARN) audit
	cd bytes && ../$(TARN) audit

# The low limits exercise placement on small, kernel-checked programs.
TARN := ../../../target/release/tarn

.NOTPARALLEL:
.PHONY: check steps nested accounts
check: steps nested accounts
	cd ../.. && cargo run --offline --release -p bench -- stress --check
	cd ../.. && cargo test --offline --release -p evmrun --test steps -- --ignored

steps:
	cd steps && TARN_SPLIT_LIMIT=260 $(TARN) build --no-verify --fast
	grep -F '[effects] 1 bodies, 8 calls' steps/out/Witness.trace
	test -s steps/out/Witness.gas
	cd steps && TARN_SPLIT_LIMIT=260 $(TARN) build --proof-only
	cd steps/src && lake env lean ../../refuse/Steps.lean

nested:
	cd nested && TARN_SPLIT_LIMIT=390 $(TARN) build --no-verify --fast
	grep -F '[effects] 3 bodies, 8 calls' nested/out/Witness.trace
	cd nested && TARN_SPLIT_LIMIT=390 $(TARN) build --proof-only
	cd nested/src && lake env lean ../../refuse/Inner.lean

accounts:
	cd accounts && TARN_SPLIT_LIMIT=361 $(TARN) build --no-verify --fast
	test -s accounts/out/Witness.sites
	grep -E '^array .* [0-9]+:[0-9]+ ' accounts/out/Witness.satellites > /dev/null
	cd accounts && TARN_SPLIT_LIMIT=361 $(TARN) build --proof-only
	cd accounts/src && lake env lean ../../refuse/Child.lean
	cd accounts && $(TARN) lean out/Witness.graph out Reference --verify-ir --unify 0 --fast 1 --zero-offset 16777215

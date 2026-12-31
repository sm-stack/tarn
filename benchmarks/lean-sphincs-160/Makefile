# Targets:
#   check-composition  Build and leanchecker-verify the Level 3 EthLib composition bridge.
export LEAN_NUM_THREADS := 1
export CHECK_JOBS := 1
export CARGO_BUILD_JOBS := 2
export RAYON_NUM_THREADS := 2

TARN := ../../target/release/tarn

.PHONY: gate check-composition
gate:
	$(TARN) build --fast
	$(TARN) build --proof-only
	$(TARN) audit --claim Statements.Verified.bytecode --strict-axioms
	forge test -j 1 -vv

check-composition:
	cd bridge && lake build Composition && lake env leanchecker --fresh Composition

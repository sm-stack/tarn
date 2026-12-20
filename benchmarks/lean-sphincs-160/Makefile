# Targets:
#   check-composition  Build and leanchecker-verify the Level 3 EthLib composition bridge.
export LEAN_NUM_THREADS := 2
export CHECK_JOBS := 2
export CARGO_BUILD_JOBS := 2
export RAYON_NUM_THREADS := 2

.PHONY: check-composition
check-composition:
	cd bridge && lake build Composition && lake env leanchecker --fresh Composition

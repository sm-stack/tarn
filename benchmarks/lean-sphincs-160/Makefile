export LEAN_NUM_THREADS := 2
export CHECK_JOBS := 2
export CARGO_BUILD_JOBS := 2
export RAYON_NUM_THREADS := 2

.PHONY: check-composition
check-composition:
	cd bridge && lake build Composition && lake env leanchecker --fresh Composition

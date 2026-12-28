# check-composition  what a frame of EthLib that runs the raw verifier returns,
#                    and a replay of the modules in ethlib/ by the kernel. Needs
#                    the proof that `tarn build` leaves in .tarn and the sources
#                    that bridges/ethlib/fetch.sh gets. One Lean at a time, below
#                    3 GB. Neither `make check` nor CI runs it.
export LEAN_NUM_THREADS := 1
export CHECK_JOBS := 1
export CARGO_BUILD_JOBS := 2
export RAYON_NUM_THREADS := 2

.NOTPARALLEL:
.PHONY: check-composition
check-composition:
	cd ethlib && lake build Composition
	cd ethlib && for m in Guarded Satellite Composition Negative; do lake env leanchecker $$m || exit 1; done

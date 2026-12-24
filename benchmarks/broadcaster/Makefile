# Run make build at the repository root first.
export LEAN_NUM_THREADS := 2
export CHECK_JOBS := 1
export CARGO_BUILD_JOBS := 2
ROOT := ../..
TARN := $(ROOT)/target/release/tarn
BENCH := $(or $(TMPDIR),/tmp)/tarn-bench
UP := $(BENCH)/broadcaster-upstream
REV := 5963b463446797461491b3262172f91e4214c11c
.NOTPARALLEL:
.PHONY: check fetch reference build verify audit vectors bench profile

check: fetch reference build verify audit vectors bench profile

fetch:
	cargo run --release -p bench -- broadcaster-fetch

reference:
	test "$$(git -C "$(UP)" rev-parse HEAD)" = "$(REV)"
	cp Reference.sol "$(UP)/"
	cd "$(UP)" && forge build Reference.sol
	cd "$(UP)" && forge build Reference.sol --evm-version osaka --out out-osaka --cache-path cache-osaka

build:
	$(TARN) build --no-verify -j 2

verify:
	$(TARN) build --proof-only -j 2

audit:
	$(TARN) audit -j 2
	cargo run --release -p bench -- check-integrity broadcaster

vectors:
	cargo run --release -p bench -- broadcaster-vectors
	cd .tarn && lake env lean ../Replay.lean

bench:
	bash bench.sh

profile:
	bash profile.sh

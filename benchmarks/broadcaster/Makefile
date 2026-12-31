# Run make build at the repository root first.
export LEAN_NUM_THREADS ?= 1
export CHECK_JOBS ?= 1
export CARGO_BUILD_JOBS ?= 2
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
	$(TARN) build

verify:
	forge test

audit:
	$(TARN) audit --claim Statements.Verified.bytecode --strict-axioms
	cargo run --release -p bench -- check-integrity broadcaster

vectors:
	cargo run --release -p bench -- broadcaster-vectors
	cd src && lake env lean ../Replay.lean

bench:
	bash bench.sh

profile:
	bash profile.sh

# Run make build at the repository root first.
export LEAN_NUM_THREADS := 2
export CHECK_JOBS := 1
export CARGO_BUILD_JOBS := 2
ROOT := ../..
ADDER := $(ROOT)/target/release/adder
BENCH := $(or $(TMPDIR),/tmp)/adder-bench
UP := $(BENCH)/broadcaster-upstream
REV := 5963b463446797461491b3262172f91e4214c11c
.NOTPARALLEL:
.PHONY: check fetch reference build verify audit vectors bench profile

check: fetch reference build verify audit vectors bench profile

fetch:
	mkdir -p "$(BENCH)"
	test -d "$(UP)/.git" || git clone https://github.com/openintentsframework/broadcaster "$(UP)"
	cd "$(UP)" && git checkout --detach $(REV) && git submodule update --init --depth 1 lib/openzeppelin-contracts
	cd "$(UP)" && npm ci --ignore-scripts --no-audit --no-fund

reference:
	test "$$(git -C "$(UP)" rev-parse HEAD)" = "$(REV)"
	cp Reference.sol "$(UP)/"
	cd "$(UP)" && forge build Reference.sol
	cd "$(UP)" && forge build Reference.sol --evm-version osaka --out out-osaka --cache-path cache-osaka

build:
	$(ADDER) build -j 2

verify:
	$(ADDER) verify -j 2

audit:
	$(ADDER) audit -j 2
	python3 tamper.py

vectors:
	node vectors.cjs
	cd .adder && lake env lean ../Replay.lean

bench:
	bash bench.sh

profile:
	bash profile.sh

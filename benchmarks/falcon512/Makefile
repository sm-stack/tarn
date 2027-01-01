# From the repository root run make build. Here, run make fetch once,
# then make check. The SHAKE gas probe is separate.
export LEAN_NUM_THREADS := 1
export RAYON_NUM_THREADS := 2
export CHECK_JOBS := 1
export CARGO_BUILD_JOBS := 2
ROOT := ../..
BIN := $(ROOT)/target/release
TARN := $(BIN)/tarn
BENCH := $(or $(TMPDIR),/tmp)/tarn-bench
ETH ?= $(BENCH)/ethfalcon-p1
UPSTREAM := https://raw.githubusercontent.com/ZKNoxHQ/ETHFALCON/70ba38a006fd1d4b7cb916cdc6cc13b898fe02a3
.NOTPARALLEL:
.PHONY: check verify vectors audit tamper fetch shake rom

BUILD_FLAGS ?= --fast
.PHONY: check-fast check-release
check: check-fast check-release

check-fast:
	$(MAKE) BUILD_FLAGS=--fast verify vectors audit tamper

check-release:
	$(MAKE) BUILD_FLAGS= verify vectors audit tamper

fetch:
	mkdir -p "$(ETH)/test" "$(ETH)/src"
	set -e; while read sum file; do \
		curl -fsSL --retry 3 "$(UPSTREAM)/$$file" -o "$(ETH)/$$file"; \
	done < upstream.sha256
	cd "$(ETH)" && shasum -a 256 -c "$(CURDIR)/upstream.sha256"

verify:
	$(TARN) check
	$(TARN) build --no-verify $(BUILD_FLAGS)
	$(TARN) build --proof-only
	if test -z "$(BUILD_FLAGS)"; then cd src && lake env lean ../$(ROOT)/tests/tx/OrderedClosure.lean; fi
	forge test --gas-report
	cd src && lake env lean -R .. -o .lake/build/lib/lean/Parameters.olean ../Parameters.lean
	cd src && lake env leanchecker Parameters

vectors:
	mkdir -p .tarn
	cd "$(ETH)" && shasum -a 256 -c "$(CURDIR)/upstream.sha256"
	rustc --edition=2021 -O -L dependency=$(BIN)/deps \
		--extern evmrun=$(BIN)/libevmrun.rlib vectors.rs -o .tarn/vectors
	.tarn/vectors "$(ETH)/test/ethfalcon512-KAT.rsp"
	cd src && lake env lean ../Replay.lean
	cargo run --release -p bench -- falcon-measure

audit:
	$(TARN) audit .tarn/deployed.hex
	cd $(ROOT)/formal && lake env leanchecker Tarn.Tx.Segments

tamper:
	@set -e; for file in short flip; do \
		if $(TARN) audit .tarn/$$file.hex > .tarn/$$file.log 2>&1; then exit 1; fi; \
		grep 'runtime mismatch at byte' .tarn/$$file.log; \
	done

shake:
	cd "$(ETH)" && shasum -a 256 -c "$(CURDIR)/upstream.sha256"
	cargo run --release -p bench -- falcon-measure "$(ETH)"

# Exercise automatic ROM placement with a table that cannot stay inline.
rom:
	cd $(ROOT) && cargo test --release -p tarn-lang --features project-tests --test project a_table_that_reads_as_a_copy_needs_a_rom -- --ignored --test-threads=1

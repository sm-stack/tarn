# From the repository root run make build. Here, run make fetch once,
# then make check. The SHAKE gas probe and external ROM are separate.
export LEAN_NUM_THREADS := 2
export CHECK_JOBS := 1
export CARGO_BUILD_JOBS := 2
ROOT := ../..
BIN := $(ROOT)/target/release
ADDER := $(BIN)/adder
BENCH := $(or $(TMPDIR),/tmp)/adder-bench
ETH ?= $(BENCH)/ethfalcon-p1
UPSTREAM := https://raw.githubusercontent.com/ZKNoxHQ/ETHFALCON/70ba38a006fd1d4b7cb916cdc6cc13b898fe02a3
ROM := $(BENCH)/falcon512-rom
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
	$(ADDER) check
	$(ADDER) build $(BUILD_FLAGS)
	$(ADDER) profile
	$(ADDER) verify
	cd .adder && lake env lean -R .. -o .lake/build/lib/lean/Parameters.olean ../Parameters.lean
	cd .adder && lake env leanchecker Parameters

vectors:
	cd "$(ETH)" && shasum -a 256 -c "$(CURDIR)/upstream.sha256"
	rustc --edition=2021 -O -L dependency=$(BIN)/deps \
		--extern evmrun=$(BIN)/libevmrun.rlib vectors.rs -o .adder/vectors
	.adder/vectors "$(ETH)/test/ethfalcon512-KAT.rsp"
	cd .adder && lake env lean ../Replay.lean
	cargo run --release -p bench -- falcon-measure

audit:
	$(ADDER) audit .adder/deployed.hex
	cd $(ROOT)/formal && lake env leanchecker Adder.GenArr

tamper:
	@set -e; for file in short flip; do \
		if $(ADDER) audit .adder/$$file.hex > .adder/$$file.log 2>&1; then exit 1; fi; \
		grep 'runtime mismatch at byte' .adder/$$file.log; \
	done

shake:
	cd "$(ETH)" && shasum -a 256 -c "$(CURDIR)/upstream.sha256"
	cargo run --release -p bench -- falcon-measure "$(ETH)"

rom:
	mkdir -p "$(ROM)/src" "$(ROM)/fixtures"
	cp fixtures/kat16.bin "$(ROM)/fixtures/"
	cp src/Main.lean src/Tables.lean "$(ROM)/src/"
	sed "s|^adder_path = .*|adder_path = \"$(abspath $(ROOT))\"|" Adder.toml > "$(ROM)/Adder.toml"
	printf '\n[build]\nexternal_rom = true\n' >> "$(ROM)/Adder.toml"
	cd "$(ROM)" && "$(abspath $(ADDER))" build --fast && "$(abspath $(ADDER))" profile

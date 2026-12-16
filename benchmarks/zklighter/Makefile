export LEAN_NUM_THREADS := 2
export CHECK_JOBS := 1
export CARGO_BUILD_JOBS := 2
ADDER := $(abspath ../../target/release/adder)
UP := /tmp/adder-dx/zklighter/upstream
REV := 83e1fb3bc9eb457cf34e13fd4a4010f04d2ae6a8
VERIFIER := 0xc3c3fcb808df22f817261d1f1e60250e0bf79b6c
SOLC ?= $(HOME)/Library/Application Support/svm/0.8.25/solc-0.8.25
FLAGS := --via-ir --evm-version cancun --optimize --optimize-runs 1000 --bin --overwrite

.NOTPARALLEL:
.PHONY: check reference build vectors verify audit bench
check: vectors bench verify audit

.adder/reference/mainnet.json:
	mkdir -p $(@D)
	curl -fsSL --retry 3 https://eth.blockscout.com/api/v2/smart-contracts/$(VERIFIER) -o $@.tmp
	mv $@.tmp $@

reference: .adder/reference/mainnet.json
	mkdir -p $(dir $(UP))
	test -d $(UP)/.git || git clone --depth 1 https://github.com/elliottech/lighter-contracts.git $(UP)
	git -C $(UP) cat-file -e $(REV) || git -C $(UP) fetch --depth 1 origin $(REV)
	git -C $(UP) archive $(REV) contracts/ZkLighterVerifier.sol contracts/interfaces/IZkLighterVerifier.sol | tar -x -C .adder/reference
	cargo run --release -p bench -- zklighter-mainnet
	sed 's/^returns = \[0\] # GitHub key$$/returns = [1] # Ethereum key/' .adder/mainnet/Adder.toml > .adder/mainnet/Adder.toml.tmp
	mv .adder/mainnet/Adder.toml.tmp .adder/mainnet/Adder.toml
	"$(SOLC)" --version | grep 'Version: 0.8.25+'
	cd .adder/reference && "$(SOLC)" $(FLAGS) -o . contracts/ZkLighterVerifier.sol
	cd .adder/reference && "$(SOLC)" $(FLAGS) -o mainnet contracts/Mainnet.sol

vectors: build
	forge test -vv --gas-report
build: reference
	$(ADDER) build -j 2 --opt-jobs 2
	cd .adder/mainnet && $(ADDER) build -j 2 --opt-jobs 2
verify: build
	$(ADDER) verify -j 2
	cd .adder/mainnet && $(ADDER) verify -j 2
audit: verify
	$(ADDER) audit -j 2
	cd .adder/mainnet && $(ADDER) audit -j 2
bench: vectors
	cargo run --release -p bench -- zklighter-traces

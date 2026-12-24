export LEAN_NUM_THREADS := 2
export CHECK_JOBS := 1
export CARGO_BUILD_JOBS := 2
TARN := $(abspath ../../target/release/tarn)
UP := /tmp/tarn-dx/zklighter/upstream
REV := 83e1fb3bc9eb457cf34e13fd4a4010f04d2ae6a8
VERIFIER := 0xc3c3fcb808df22f817261d1f1e60250e0bf79b6c
SOLC ?= $(HOME)/Library/Application Support/svm/0.8.25/solc-0.8.25
FLAGS := --via-ir --evm-version cancun --optimize --optimize-runs 1000 --bin --overwrite

.NOTPARALLEL:
.PHONY: check reference build vectors verify audit bench
check: vectors bench verify audit

.tarn/reference/mainnet.json:
	mkdir -p $(@D)
	curl -fsSL --retry 3 https://eth.blockscout.com/api/v2/smart-contracts/$(VERIFIER) -o $@.tmp
	mv $@.tmp $@

reference: .tarn/reference/mainnet.json
	mkdir -p $(dir $(UP))
	test -d $(UP)/.git || git clone --depth 1 https://github.com/elliottech/lighter-contracts.git $(UP)
	git -C $(UP) cat-file -e $(REV) || git -C $(UP) fetch --depth 1 origin $(REV)
	git -C $(UP) archive $(REV) contracts/ZkLighterVerifier.sol contracts/interfaces/IZkLighterVerifier.sol | tar -x -C .tarn/reference
	cargo run --release -p bench -- zklighter-mainnet
	sed 's/^returns = \[0\] # GitHub key$$/returns = [1] # Ethereum key/' .tarn/mainnet/Tarn.toml > .tarn/mainnet/Tarn.toml.tmp
	mv .tarn/mainnet/Tarn.toml.tmp .tarn/mainnet/Tarn.toml
	"$(SOLC)" --version | grep 'Version: 0.8.25+'
	cd .tarn/reference && "$(SOLC)" $(FLAGS) -o . contracts/ZkLighterVerifier.sol
	cd .tarn/reference && "$(SOLC)" $(FLAGS) -o mainnet contracts/Mainnet.sol

vectors: build
	forge test -vv --gas-report
build: reference
	$(TARN) build --no-verify -j 2 --opt-jobs 2
	cd .tarn/mainnet && $(TARN) build --no-verify -j 2 --opt-jobs 2
verify: build
	$(TARN) build --proof-only -j 2
	cd .tarn/mainnet && $(TARN) build --proof-only -j 2
audit: verify
	$(TARN) audit -j 2
	cd .tarn/mainnet && $(TARN) audit -j 2
bench: vectors
	cargo run --release -p bench -- zklighter-traces

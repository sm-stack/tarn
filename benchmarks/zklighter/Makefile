export LEAN_NUM_THREADS := 1
export CHECK_JOBS := 1
export CARGO_BUILD_JOBS := 2
TARN := $(abspath ../../target/release/tarn)
export RAYON_NUM_THREADS := 2
REV := 83e1fb3bc9eb457cf34e13fd4a4010f04d2ae6a8
VERIFIER := 0xc3c3fcb808df22f817261d1f1e60250e0bf79b6c
SOLC ?= $(HOME)/Library/Application Support/svm/0.8.25/solc-0.8.25
FLAGS := --via-ir --evm-version cancun --optimize --optimize-runs 1000 --bin --overwrite

.NOTPARALLEL:
.PHONY: check reference build vectors verify audit bench
check: vectors bench verify audit

.tarn/reference/sourcify.json:
	mkdir -p $(@D)
	curl -fsSL --retry 3 'https://sourcify.dev/server/v2/contract/1/$(VERIFIER)?fields=sources' -o $@.tmp
	mv $@.tmp $@

reference: .tarn/reference/sourcify.json
	mkdir -p .tarn/reference/contracts/interfaces
	for file in ZkLighterVerifier.sol interfaces/IZkLighterVerifier.sol; do \
	  curl -fsSL --retry 3 "https://raw.githubusercontent.com/elliottech/lighter-contracts/$(REV)/contracts/$$file" -o ".tarn/reference/contracts/$$file" || exit 1; \
	done
	cargo run --release -p bench -- zklighter-mainnet
	"$(SOLC)" --version | grep 'Version: 0.8.25+'
	cd .tarn/reference && "$(SOLC)" $(FLAGS) -o . contracts/ZkLighterVerifier.sol
	cd .tarn/reference && "$(SOLC)" $(FLAGS) -o mainnet contracts/Mainnet.sol

vectors: build
	forge test -vv --gas-report
build: reference
	$(TARN) build
	cd .tarn/mainnet && $(TARN) build
verify: build
audit: verify
	$(TARN) audit --claim Statements.Verified.bytecode --strict-axioms
	cd .tarn/mainnet && $(TARN) audit --claim Statements.Verified.bytecode --strict-axioms
bench: vectors
	cargo run --release -p bench -- zklighter-traces

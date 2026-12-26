# check      the build and its theorems, then the proof that `mulDiv` is exact
#            and Spec.lean, which says it of the bytes. Fails where the build
#            asks for the methods in the order of the source. Needs no network.
# fetch      the pool as deployed (B0: the package @uniswap/v3-core 1.0.1) and
#            the source of the `0.8` branch (B1), compared with the hashes here
#            and in reference/upstream.sha256. Needs the network once. Fails
#            where the creation code of B0 is not the one that the factory on
#            mainnet hashes into the address of a pool.
# reference  B1 from solc 0.8.34, the pool and Harness.sol, and the sizes of
#            both baselines.
# baseline   B0 and B1 on the same calls of a pool, with the gas of each.
# compare    Tarn's math beside that of B1, function by function: what
#            README.md names, chosen edges and fuzzed inputs.
# entry      Gas that Tarn's code and both builds of B1 spend up to the jump to
#            each method, to take it off the figures of compare.
# audit      check, then `tarn audit` of the runtime and what the theorems about
#            `mulDiv` say and rest on.
TARN := ../../target/release/tarn
EVMRUN := ../../target/release/evmrun
PIN  := 6562c52e8f75f0c10f9deaf44861847585fc8129
RAW  := https://raw.githubusercontent.com/Uniswap/v3-core/$(PIN)
NPM  := https://registry.npmjs.org/@uniswap/v3-core/-/v3-core-1.0.1.tgz
NPM_SHA256 := 141b001e2a376fff867cb24e0713b2834095cb1250c13aae263d9a646446d329
# POOL_INIT_CODE_HASH of v3-periphery's PoolAddress.sol.
INIT := 0xe34f199b19b2b4f47f68442619d555527d244f78a3297ea89325f843f87b8b54
UP   := reference/upstream
OUT  := $(UP)/out
SVM  ?= $(HOME)/Library/Application Support/svm
SOLC ?= $(SVM)/0.8.34/solc-0.8.34
RUNS := 200 625 800

.PHONY: check fetch reference baseline compare entry audit

check:
	$(TARN) build
	grep -q '^def asks' formal/Witness.lean
	cd formal && lake build +Spec

fetch:
	@mkdir -p $(UP)/b0 $(UP)/b1 $(OUT)
	@cd $(UP)/b0 && echo "$(NPM_SHA256)  core.tgz" > core.sha256 && \
	  { shasum -a 256 -c --status core.sha256 2>/dev/null || curl -fsSL -o core.tgz "$(NPM)"; } && \
	  shasum -a 256 -c --quiet core.sha256
	@cd $(UP)/b1 && shasum -a 256 -c --status ../../upstream.sha256 2>/dev/null || { \
	  while read -r _ file; do \
	    mkdir -p "$$(dirname $$file)"; \
	    curl -fsSL -o "$$file" "$(RAW)/$$file" || exit 1; \
	  done < ../../upstream.sha256; \
	  shasum -a 256 -c --quiet ../../upstream.sha256; }
	@tar xzOf $(UP)/b0/core.tgz package/artifacts/contracts/UniswapV3Pool.sol/UniswapV3Pool.json > $(UP)/b0/pool.json
	@perl -ne 'print $$1 if /^  "bytecode": "(0x[0-9a-f]+)"/' $(UP)/b0/pool.json > $(OUT)/b0.creation.hex
	@perl -ne 'print $$1 if /^  "deployedBytecode": "(0x[0-9a-f]+)"/' $(UP)/b0/pool.json > $(OUT)/b0.runtime.hex
	@test "$$(cast keccak "$$(cat $(OUT)/b0.creation.hex)")" = $(INIT) || { echo "B0: not the creation code of the pools on mainnet"; exit 1; }

# B1 pins solc 0.8.12, so what is built is a copy with another pragma. It has
# no metadata, as Tarn writes none. B0 is as published, with its metadata.
FLAGS := --via-ir --optimize --evm-version osaka --metadata-hash none --no-cbor-metadata --bin --bin-runtime --overwrite

reference: fetch
	@mkdir -p $(UP)/src && cp -R $(UP)/b1/contracts $(UP)/src/ && cp reference/src/Harness.sol $(UP)/src/
	@perl -pi -e 's/pragma solidity =0\.8\.12;/pragma solidity 0.8.34;/' $$(find $(UP)/src/contracts -name '*.sol')
	@for runs in $(RUNS); do \
	  "$(SOLC)" --base-path $(UP)/src $(FLAGS) --optimize-runs $$runs -o $(OUT)/b1-$$runs \
	    $(UP)/src/contracts/UniswapV3Pool.sol $(UP)/src/Harness.sol 2> $(OUT)/b1-$$runs.log || { cat $(OUT)/b1-$$runs.log; exit 1; }; done
	@size() { tr -d '\n' < $$1 | sed 's/^0x//' | wc -c | awk '{print $$1/2}'; }; \
	  echo "pool: creation runtime"; \
	  echo "B0, solc 0.7.6, 800 runs: $$(size $(OUT)/b0.creation.hex) $$(size $(OUT)/b0.runtime.hex)"; \
	  for runs in $(RUNS); do echo "B1, solc 0.8.34 via IR, $$runs runs: $$(size $(OUT)/b1-$$runs/UniswapV3Pool.bin) $$(size $(OUT)/b1-$$runs/UniswapV3Pool.bin-runtime)"; done

baseline: reference
	forge test --match-path "test/upstream/Baseline.t.sol" -vv

compare: reference check
	forge test --match-path "test/upstream/Math.t.sol" -vv

# The words of a call are 0: the entry reads the selector alone. The jump is the
# first JUMPI after a PUSH of it, and a PUSH leaves out zeros in front.
METHODS := mulDiv(uint256,uint256,uint256) mulDivRoundingUp(uint256,uint256,uint256) \
  divRoundingUp(uint256,uint256) mostSignificantBit(uint256) leastSignificantBit(uint256) \
  getSqrtRatioAtTick(int24) getTickAtSqrtRatio(uint160) \
  getNextSqrtPriceFromInput(uint160,uint128,uint256,bool) \
  getNextSqrtPriceFromOutput(uint160,uint128,uint256,bool) \
  getAmount0Delta(uint160,uint160,uint128,bool) getAmount1Delta(uint160,uint160,uint128,bool) \
  getAmount0Delta(uint160,uint160,int128) getAmount1Delta(uint160,uint160,int128) \
  addDelta(uint128,int128) computeSwapStep(uint160,uint160,uint128,int256,uint24)
CODES := out/Witness.hex $(OUT)/b1-200/Harness.bin-runtime $(OUT)/b1-800/Harness.bin-runtime

entry: reference check
	@echo "| Method | Tarn | B1, 200 | B1, 800 |"; echo "| --- | ---: | ---: | ---: |"
	@zeros=$$(printf '%0320d' 0); for method in $(foreach m,$(METHODS),'$(m)'); do \
	  sel=$$(cast sig "$$method" | cut -c3-); row="| $$method |"; \
	  for code in $(CODES); do \
	    gas=$$($(EVMRUN) trace $$code $$sel$$zeros | awk -v code="$$(tr -d '\n' < $$code | sed 's/^0x//')" -v sel=$$sel ' \
	      { gas += $$3 } \
	      $$2 ~ /^PUSH[1-4]$$/ { n = 2 * substr($$2, 5); found = found || substr("00000000", n + 1) substr(code, 2 * $$1 + 3, n) == sel } \
	      $$2 == "JUMPI" && found { print gas; exit }'); \
	    test -n "$$gas" || { echo "$$code: no jump to $$method"; exit 1; }; row="$$row $$gas |"; done; \
	  echo "$$row"; done

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	$(TARN) audit --claim FullMathProof.FullMath.mulDiv_exact --strict-axioms
	$(TARN) audit --claim Spec.MathSpec.runtime_mulDiv --strict-axioms

UPSTREAM := https://github.com/ethereum/leanxmss-evm-verifier
REV := b3aedfbdd0dce6d40bcbd21a1e9099ae4c3c941f
REPO ?= .upstream/repo
ADDER := ../../target/release/adder
export LEAN_NUM_THREADS := 2
export CHECK_JOBS := 2
export CARGO_BUILD_JOBS := 2
export RAYON_NUM_THREADS := 2

.PHONY: fetch fast gate
fetch:
	@test -d $(REPO)/.git || git init -q $(REPO)
	@git -C $(REPO) cat-file -e $(REV)^{commit} 2>/dev/null || git -C $(REPO) fetch --depth=1 $(UPSTREAM) $(REV)
	@mkdir -p .upstream/inputs
	git -C $(REPO) archive $(REV) vectors contracts/src/LeanXmss.sol contracts/test/helpers/LeanXmssReference.sol contracts/test/sys-asm/leanxmss_test/main.hex | tar -x -C .upstream
	ruby fixtures.rb

fast: fetch
	$(ADDER) test
	XMSS_DIR=test forge test -vv

gate: fetch
	$(ADDER) test
	$(ADDER) build -j 2 --opt-jobs 2
	$(ADDER) inspect
	$(ADDER) verify -j 2
	$(ADDER) audit -j 2
	forge test -vv

UPSTREAM := https://github.com/ethereum/lean-xmss
REV := 3b90ffe0b12ca3686240cb4024d1c30a3e7bc345
REPO ?= .upstream/repo
TARN := ../../target/release/tarn
export LEAN_NUM_THREADS := 2
export CHECK_JOBS := 2
export CARGO_BUILD_JOBS := 2
export RAYON_NUM_THREADS := 2

.PHONY: fetch fast gate check-composition
fetch:
	@test -d $(REPO)/.git || git init -q $(REPO)
	@git -C $(REPO) cat-file -e $(REV)^{commit} 2>/dev/null || git -C $(REPO) fetch --depth=1 $(UPSTREAM) $(REV)
	@mkdir -p .upstream/inputs
	git -C $(REPO) archive $(REV) evm/test/LeanXmss.t.sol evm/bytecode/leanxmss.hex | tar -x -C .upstream
	ruby fixtures.rb

fast: fetch
	$(TARN) test
	XMSS_DIR=test forge test -j 2 -vv

gate: fetch
	$(TARN) test
	$(TARN) build -j 2 --opt-jobs 2
	$(TARN) inspect
	$(TARN) verify -j 2
	$(TARN) audit -j 2
	forge test -j 2 -vv

check-composition:
	cd bridge && lake build Composition && lake env leanchecker --fresh Composition

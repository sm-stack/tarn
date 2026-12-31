UPSTREAM := https://github.com/ethereum/lean-xmss
REV := 3b90ffe0b12ca3686240cb4024d1c30a3e7bc345
REPO ?= .upstream/repo
TARN := ../../target/release/tarn
export LEAN_NUM_THREADS := 1
export CHECK_JOBS := 1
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
	$(TARN) build --fast
	forge test -j 1 -vv

gate: fetch
	$(TARN) build
	$(TARN) audit --claim Statements.Verified.bytecode --strict-axioms
	forge test -j 1 -vv

check-composition:
	cd bridge && lake build Composition && lake env leanchecker --fresh Composition

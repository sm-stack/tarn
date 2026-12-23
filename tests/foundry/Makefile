# check   the Solidity export of eight stateful projects: `tarn export --sol`
#         in each, the calls of test/Export.t.sol through what it wrote, and
#         each JSON ABI against the one that solc gives for the interface.
#
# The root Makefile checks the projects first. Alone, an export builds
# what is missing.
TARN := ../../target/release/tarn
PROJECTS := erc20 errors calls vault deployer factory/factory market flash

.PHONY: check

check:
	rm -rf out
	mkdir -p out/src
	for p in $(PROJECTS); do (cd ../$$p && $(abspath $(TARN)) export --sol) || exit 1; done
	for p in $(PROJECTS); do cp ../$$p/out/*.abi.json ../$$p/out/*.sol out/src || exit 1; done
	forge test
	cd ../.. && cargo test --offline --release -p evmrun --test foundry -- --ignored

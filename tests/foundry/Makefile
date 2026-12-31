# check   the Solidity export of thirteen stateful projects: `tarn build` of the
#         bytes in each, the calls of test/ through what it wrote, and each
#         JSON ABI against the one that solc gives for the interface.
# Router and facet deployments are tested by tests/facets.
TARN := ../../target/release/tarn
PROJECTS := erc20 errors calls vault deployer factory/factory market flash signed ticks places zones replies

.PHONY: check

check:
	rm -rf out
	mkdir -p out/src
	for p in $(PROJECTS); do (cd ../$$p && $(abspath $(TARN)) build --proof-only) || exit 1; done
	for p in $(PROJECTS); do cp ../$$p/out/*.abi.json ../$$p/out/*.sol out/src || exit 1; done
	forge test
	cd ../.. && cargo test --offline --release -p evmrun --test foundry -- --ignored

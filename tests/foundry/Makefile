# check   the Solidity export of thirteen stateful projects: `tarn build` of the
#         bytes in each, the calls of test/ through what it wrote, and each
#         JSON ABI against the one that solc gives for the interface. Then a
#         stateless bundle and the check of its codes.
# bundle  build that bundle and copy its exports alone.
#
# The root Makefile checks the projects first. Alone, an export builds
# what is missing.
TARN := ../../target/release/tarn
PROJECTS := erc20 errors calls vault deployer factory/factory market flash signed ticks places zones replies

# A bundle with one satellite. The copy keeps `out/` out of the fixture.
BUNDLE := ../fixtures/satellite-loop

.PHONY: check bundle

check:
	rm -rf out
	mkdir -p out/src
	for p in $(PROJECTS); do (cd ../$$p && $(abspath $(TARN)) build --proof-only) || exit 1; done
	for p in $(PROJECTS); do cp ../$$p/out/*.abi.json ../$$p/out/*.sol out/src || exit 1; done
	$(MAKE) bundle
	forge test
	cd ../.. && cargo test --offline --release -p evmrun --test foundry -- --ignored

bundle:
	rm -rf out/bundle
	mkdir -p out/src out/bundle
	cp -R $(BUNDLE)/src out/bundle/
	sed 's|^tarn_path = .*|tarn_path = "../../../.."|' $(BUNDLE)/Tarn.toml > out/bundle/Tarn.toml
	cd out/bundle && $(abspath $(TARN)) build --no-verify
	cp out/bundle/.tarn/out/*TableSums*.sol out/src

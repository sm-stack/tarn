# check      the build and its theorems, the storage lock, then `digest`. Needs
#            no network.
# digest     fails unless out/ has the bytes of proved.sha256 and README.md
#            names them. What compares or measures runs it first, so that no
#            figure is of code that was not proved.
# record     the build and its theorems, then proved.sha256 from their bytes.
#            For a change that is meant to change the code.
# fetch      Safe v1.4.1 as its authors published it on npm, compared with
#            reference/upstream.sha256. Needs the network once.
# reference  the code that is deployed, taken from that package and compared
#            with its hash on chain, and the same source from solc 0.8.34.
# compare    all builds behind the original SafeProxy: answers, logs, storage
#            and gas. Writes out/gas.md and fails where README.md has another
#            figure.
# audit      check, then `tarn audit` of the runtime.
TARN := ../../target/release/tarn
PACK := https://registry.npmjs.org/@safe-global/safe-contracts/-/safe-contracts-1.4.1.tgz
UP   := reference/upstream
SVM  ?= $(HOME)/Library/Application Support/svm
SOLC ?= $(SVM)/0.8.34/solc-0.8.34

.PHONY: check digest record fetch reference compare audit layout

check:
	$(TARN) build
	@$(MAKE) --no-print-directory layout digest

layout:
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

digest:
	@shasum -a 256 -c --quiet proved.sha256 || { echo "out/ is not the code that was proved. Run make check"; exit 1; }
	@while read -r sum file; do grep -q "$$sum" README.md || \
	  { echo "README.md has the figures of another $$file than proved.sha256"; exit 1; }; done < proved.sha256

record:
	$(TARN) build
	@$(MAKE) --no-print-directory layout
	shasum -a 256 out/Witness.hex out/Creation.hex > proved.sha256

fetch:
	@mkdir -p $(UP) && cd $(UP) && shasum -a 256 -c --status ../upstream.sha256 2>/dev/null || \
	  { curl -fsSL -o safe-contracts-1.4.1.tgz "$(PACK)" && shasum -a 256 -c --quiet ../upstream.sha256; }
	rm -rf $(UP)/package && tar xzf $(UP)/safe-contracts-1.4.1.tgz -C $(UP)

# No solc 0.7.6 runs on an ARM Mac, so the original is what its authors
# compiled. ON_CHAIN is the hash of the code at
# 0x41675C099F32341bf84BFc5382aF534df5C7461a, as safe-deployments has it.
ON_CHAIN := 0x1fe2df852ba3299d6534ef416eefa406e56ced995bca886ab7a553e6d0c5e1c4
BUILT := $(UP)/package/build/artifacts/contracts
field = perl -0ne 'print $$1 if /"$(1)":\s*"(0x[0-9a-f]+)"/' $(BUILT)/$(2) > $(UP)/out/$(3)
FLAGS := --optimize --metadata-hash none --no-cbor-metadata --bin-runtime --overwrite

# solc 0.8.34 has no layout for the source by way of its IR: the assembly in it
# does not say that it is memory-safe. The copy in ir/ says so and is otherwise
# the same. Without the IR the source compiles as it is.
reference: fetch
	mkdir -p $(UP)/out
	$(call field,deployedBytecode,Safe.sol/Safe.json,original.hex)
	$(call field,bytecode,Safe.sol/Safe.json,original.creation.hex)
	$(call field,bytecode,proxies/SafeProxy.sol/SafeProxy.json,proxy.creation.hex)
	test "$$(cast keccak $$(cat $(UP)/out/original.hex))" = $(ON_CHAIN)
	rm -rf $(UP)/ir && mkdir $(UP)/ir && cp -R $(UP)/package/contracts $(UP)/ir/
	grep -rl 'assembly {' $(UP)/ir | xargs perl -pi -e 's/\bassembly \{/assembly ("memory-safe") {/'
	for runs in 200 999999; do \
	  (cd $(UP)/ir && "$(SOLC)" --base-path . --via-ir $(FLAGS) --optimize-runs $$runs -o ../out/ir-$$runs contracts/Safe.sol) && \
	  (cd $(UP)/package && "$(SOLC)" --base-path . $(FLAGS) --optimize-runs $$runs -o ../out/legacy-$$runs contracts/Safe.sol) || exit 1; done

compare: digest reference
	rm -f out/gas-*.md
	forge test --match-path "test/upstream/*"
	cat out/gas-*.md > out/gas.md
	@while read -r row; do grep -qF "$$row" README.md || { echo "README.md has no such row: $$row"; exit 1; }; done < out/gas.md

audit: check
	$(TARN) audit --summary
	$(TARN) audit

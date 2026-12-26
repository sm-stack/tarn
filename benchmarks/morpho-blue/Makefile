# check      the build and its theorems, Spec.lean, then the storage lock. Fails
#            where the build has no region, asks for the methods in the order of
#            the source or takes more bytes than below.
#            Needs no network. `make check-morpho` at the root runs it.
# fetch      Morpho Blue at the revisions below, compared with
#            reference/upstream.sha256. Needs the network once. Fails where
#            the code of the pinned main is not the code of v1.0.0.
# reference  the original from both compilers that README.md names.
# suite      the original's own Foundry tests, on the proved bytes.
# compare    the tables of README.md and random calls beside the original from
#            three builds, under Osaka and Glamsterdam, then the storage after
#            each call. Fails where README.md has another figure.
# audit      check, then `tarn audit` of the runtime.
TARN := ../../target/release/tarn
RAW  := https://raw.githubusercontent.com
MAIN := morpho-org/morpho-blue/019087435a57416792e0d6f074f65ca01c394a90
V1   := morpho-org/morpho-blue/55d2d99304fb3fb930c688462ae2ccabb1d533ad
STD  := foundry-rs/forge-std/0844d7e1fc5e60d77b68e469bff60265f236c398
UP   := reference/upstream

# Solidity without comments, pragma and white space: what is left is code.
CODE := perl -0pe 's{/\*.*?\*/|//[^\n]*}{}gs; s/pragma solidity[^;]*;//g; s/\s+//g'

.PHONY: check fetch reference suite compare audit

# The most that the runtime may have without its immutable word. A build that
# loses the region has 15,316 bytes and would pass for the rest.
MOST := 12000

check:
	$(TARN) build
	test -f out/Shared.region.graph
	grep -q '^def asks' formal/Witness.lean
	test $$(($$(tr -d '[:space:]' < out/Witness.hex | wc -c) / 2)) -le $(MOST)
	cd formal && lake build +Spec
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

fetch:
	@mkdir -p $(UP) && cd $(UP) && shasum -a 256 -c --status ../upstream.sha256 2>/dev/null || { \
	  while read -r _ file; do \
	    case $$file in \
	      main/*) from=$(MAIN)/$${file#main/} ;; \
	      v1.0.0/*) from=$(V1)/$${file#v1.0.0/} ;; \
	      forge-std/*) from=$(STD)/$${file#forge-std/} ;; \
	    esac; \
	    mkdir -p "$$(dirname $$file)"; \
	    curl -fsSL -o "$$file" "$(RAW)/$$from" || exit 1; \
	  done < ../upstream.sha256; \
	  shasum -a 256 -c --quiet ../upstream.sha256; }
	@cd $(UP)/v1.0.0 && for file in src/Morpho.sol src/libraries/*.sol; do \
	  test "$$($(CODE) $$file)" = "$$($(CODE) ../main/$$file)" || \
	    { echo "$$file: the pinned main is not v1.0.0"; exit 1; }; done

# The original pins solc 0.8.19, so the second build has a copy with another
# pragma. Neither has metadata, as Tarn writes none.
FLAGS := --via-ir --optimize --metadata-hash none --no-cbor-metadata --bin --bin-runtime --storage-layout --overwrite
SVM   ?= $(HOME)/Library/Application Support/svm

reference: fetch
	mkdir -p $(UP)/b1 && cp -R $(UP)/main/src $(UP)/b1/
	perl -pi -e 's/pragma solidity 0\.8\.19;/pragma solidity 0.8.34;/' $(UP)/b1/src/Morpho.sol
	"$(SVM)/0.8.19/solc-0.8.19" --base-path $(UP)/main $(FLAGS) --optimize-runs 999999 --evm-version paris -o $(UP)/out/b0 $(UP)/main/src/Morpho.sol
	for runs in 200 999999; do "$(SVM)/0.8.34/solc-0.8.34" --base-path $(UP)/b1 $(FLAGS) --optimize-runs $$runs -o $(UP)/out/b1-$$runs $(UP)/b1/src/Morpho.sol || exit 1; done
	"$(SVM)/0.8.34/solc-0.8.34" --optimize --metadata-hash none --no-cbor-metadata --bin-runtime --overwrite -o $(UP)/out/mocks reference/Mocks.sol

# The original's own tests, on a copy: Morpho is made of CREATION, and what
# reads storage through `extSloads` reads it by a cheat code. The one test of
# `extSloads` itself has nothing to test and is left out.
SUITE := $(UP)/suite
CREATION ?= out/Creation.hex

suite: reference
	rm -rf $(SUITE)/src $(SUITE)/test && mkdir -p $(SUITE)/lib
	cp -R $(UP)/b1/src $(UP)/main/test $(SUITE)/ && cp -R $(UP)/forge-std $(SUITE)/lib/
	cp test/upstream/Made.sol $(SUITE)/src/ && cp test/upstream/suite.toml $(SUITE)/foundry.toml
	cd $(SUITE) && for file in $$(grep -rl 'new Morpho(\|morpho\.extSloads(' src/libraries test); do \
	  perl -0pi -e 's/new Morpho\(/Made.morpho(/g; s/morpho\.extSloads\(/Made.load(address(morpho), /g; s/(pragma solidity[^\n]*\n)/$$1import {Made} from "made\/Made.sol";\n/' $$file; done
	cd $(SUITE) && CREATION=$(abspath $(CREATION)) forge test --no-match-test testExtSloads

compare: reference check
	cd ../.. && cargo run --release -p evmrun --example morpho_bench -- --against benchmarks/morpho-blue/README.md
	forge test --match-path "test/upstream/*"

audit: check
	$(TARN) audit --summary
	$(TARN) audit

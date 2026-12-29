# check      the build and its theorems, the proofs of Spec.lean, the storage
#            lock, then `digest`. Needs no network.
# digest     fails unless out/ has the bytes of proved.sha256 and README.md
#            names them. What compares or measures runs it first, so that no
#            figure is of code that was not proved.
# record     the build and its theorems, then proved.sha256 from their bytes.
#            For a change that is meant to change the code.
# fetch      the files of Seaport 1.6 that the builds below read, at the
#            commits of PINS, compared with the hashes of
#            reference/upstream.sha256. Needs the network once.
# reference  Seaport 1.6 as its authors build it, and reference/P1.sol from the
#            same compiler and from solc 0.8.34, with their sizes.
# compare    all builds with the conduits of the original: answers, logs,
#            storage, ether and gas. Writes out/gas.md and fails where README.md
#            has another figure.
# audit      check, `tarn audit` of the runtime, what each theorem of CLAIMS says
#            and rests on, and a fresh replay of Spec.lean.
TARN := ../../target/release/tarn
UP   := reference/upstream
OUT  := $(UP)/out
SVM  ?= $(HOME)/Library/Application Support/svm

.PHONY: check digest record fetch reference compare audit layout

check:
	$(TARN) build
	cd formal && lake build +Spec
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

# The two libraries are at the commits that the first repository names as its
# submodules.
RAW  := https://raw.githubusercontent.com/ProjectOpenSea
PINS := seaport:e9c5a9f17cb5ee658ccc9cb1a8eeab02c1f5a4cd \
        seaport-core:1a0a4758cced1d3de962817cd37c2387fb290eea \
        seaport-types:b72493221ee1d2f2fb30ed94a3cc535a9028d09f
fetch:
	@mkdir -p $(UP)
	@cd $(UP) && shasum -a 256 -c --status ../upstream.sha256 2>/dev/null || { \
	  for pin in $(PINS); do repo=$${pin%%:*}; \
	    sed -n "s#^[0-9a-f]*  $$repo/##p" ../upstream.sha256 | while read -r file; do \
	      mkdir -p "$$repo/$$(dirname $$file)"; \
	      curl -fsSL -o "$$repo/$$file" "$(RAW)/$$repo/$${pin##*:}/$$file" || exit 1; \
	    done || exit 1; done; \
	  shasum -a 256 -c --quiet ../upstream.sha256; }

# `full` has the settings of the authors: solc 0.8.24, Cancun, via IR and the
# most runs. No build has metadata, as Tarn writes none.
MAPS  := seaport-core/=$(UP)/seaport-core/ seaport-types/=$(UP)/seaport-types/
FLAGS := --via-ir --optimize --metadata-hash none --no-cbor-metadata --bin --bin-runtime --overwrite
reference: fetch
	mkdir -p $(OUT)
	"$(SVM)/0.8.24/solc-0.8.24" $(MAPS) $(FLAGS) --evm-version cancun --optimize-runs 4294967295 -o $(OUT)/full $(UP)/seaport/contracts/Seaport.sol
	"$(SVM)/0.8.24/solc-0.8.24" $(MAPS) $(FLAGS) --evm-version cancun --optimize-runs 4294967295 -o $(OUT)/authors reference/P1.sol
	"$(SVM)/0.8.34/solc-0.8.34" $(MAPS) $(FLAGS) --evm-version osaka --optimize-runs 200 -o $(OUT)/runs-200 reference/P1.sol
	@for file in full/Seaport authors/SeaportP1 runs-200/SeaportP1; do \
	  echo "$$file: $$(($$(tr -d '\n' < $(OUT)/$$file.bin-runtime | wc -c) / 2)) bytes"; done

compare: digest reference
	rm -f out/gas-*.md
	forge test --match-path "test/upstream/*"
	cat out/gas-*.md > out/gas.md
	@while read -r row; do grep -qF "$$row" README.md || { echo "README.md has no such row: $$row"; exit 1; }; done < out/gas.md

CLAIMS := $(addprefix Spec.SeaportSpec.runtime_,effects guarded spent counter increment increment_guarded)

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	@for claim in $(CLAIMS); do $(TARN) audit --claim $$claim --strict-axioms || exit 1; done
	cd formal && lake env leanchecker --fresh Spec

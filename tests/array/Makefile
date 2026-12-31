# Retain the EVM differential and gas tests on the reference bytecode.
# The ordered compiler's proof tests run in the project suite.
ROOT    := ../..
EVMRUN  := $(ROOT)/target/release/evmrun
CALLS   := $(ROOT)/target/release/array-rs
SORT    := 54ab6f1c
LAYER   := 5be0e822
BATCH   := b9e82f1c
MAX     := 001b1f1c
PACK    := f9032d85
WINDOW  := d37837b6
BASE    := baseline/out-r500/Array.sol

.PHONY: check diff cost tools
check: cost

tools:
	$(MAKE) -C $(ROOT) build
	cd baseline && forge build

diff: tools
	$(EVMRUN) diff $(BASE)/Window.json artifacts/window.hex 4 5000 $(WINDOW)
	mkdir -p out
	$(CALLS) sort 5000 > out/sort.txt
	$(CALLS) words 5000 > out/words.txt
	$(CALLS) long >> out/sort.txt
	$(CALLS) long >> out/words.txt
	$(EVMRUN) diff $(BASE)/SortUnique.json artifacts/sort-unique.hex 1 0 $(SORT) in:out/sort.txt
	$(EVMRUN) diff $(BASE)/SortUnique.json artifacts/sort-unique.hex 1 0 $(SORT) in:out/words.txt
	$(EVMRUN) diff $(BASE)/Layer.json artifacts/layer.hex 1 0 $(LAYER) in:out/words.txt
	$(EVMRUN) diff $(BASE)/BatchInv.json artifacts/batch-inv.hex 1 0 $(BATCH) in:out/words.txt
	$(EVMRUN) diff $(BASE)/RunMax.json artifacts/run-max.hex 1 0 $(MAX) in:out/words.txt
	$(EVMRUN) diff $(BASE)/RunMax.json artifacts/run-max.hex 1 0 $(MAX) in:out/sort.txt
	$(EVMRUN) diff $(BASE)/PackRuns.json artifacts/pack-runs.hex 1 0 $(PACK) in:out/sort.txt
	$(EVMRUN) diff $(BASE)/PackRuns.json artifacts/pack-runs.hex 1 0 $(PACK) in:out/words.txt

# `batchInv`'s costlier path multiplies on every turn of its power, which
# no exponent's bits ask of it here: `path:any`.
cost: diff
	$(EVMRUN) cost artifacts/window.hex artifacts/window.gas 4 1000 $(WINDOW)
	$(EVMRUN) cost artifacts/sort-unique.hex artifacts/sort-unique.gas 1 0 $(SORT) in:out/sort.txt
	$(EVMRUN) cost artifacts/layer.hex artifacts/layer.gas 1 0 $(LAYER) in:out/words.txt
	$(EVMRUN) cost artifacts/batch-inv.hex artifacts/batch-inv.gas 1 0 $(BATCH) in:out/words.txt path:any
	$(EVMRUN) cost artifacts/run-max.hex artifacts/run-max.gas 1 0 $(MAX) in:out/words.txt
	$(EVMRUN) cost artifacts/pack-runs.hex artifacts/pack-runs.gas 1 0 $(PACK) in:out/sort.txt

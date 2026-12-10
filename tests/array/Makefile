# Kernels that keep arrays in regions of memory: `sortUnique` (an insertion
# sort, its inner loop a function that stops, duplicates dropped into a
# second array), `layer` (a Merkle layer: an array hashed two words at a
# time into a new one), `batchInv` (the inverses of an array's words by one
# power, the power a function) and `runMax` (a loop that stops, a store
# under a choice). Each is written by hand as a kernel of `Kernel.lean`
# beside the Lean function it is of, and held to Solidity written here
# (`baseline/`).
# A test of the rules for regions (`formal/Adder/Region.lean`,
# `ArrLoop.lean`, `carr` in `Check.lean`) and of the generator for them
# (`GenArr.lean`), not an example. The upper check is that the nodes the
# checks ran against are the kernel's: nothing is shared or rewritten.
#
# check   Lean proofs, tamper rejection, the EVM comparison and the cost
#         model.
# regen   rebuild the artifacts from the Lean sources.
# proofs  rewrite only the Lean files that prove them.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
CALLS   := $(ROOT)/target/release/array-rs
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# sortUnique(uint256[]), layer(bytes32[]), batchInv(uint256[]) and
# runMax(uint256[])
SORT    := 54ab6f1c
LAYER   := 5be0e822
BATCH   := b9e82f1c
MAX     := 001b1f1c
KERNELS := sort-unique layer batch-inv run-max
BASE    := baseline/out-r500/Array.sol
# The rules every one of the four takes, each with a mutant refused.
EACH    := zeroOk newOk asegOk aforkValOk arevertOk aentryOk aforkOk astepOk aexitOk alastOk "the hash of a region" "size: 32 times a length"
# A store under a choice and a loop that stops: `sortUnique`, `runMax`.
CHOICE  := ctest "an address under a choice's test" "a word to store under a choice's test" "a store under a choice" aleaveOk readOk signOf achooseOk
# A function: `sortUnique`, `batchInv`.
CALL    := aenterOk abackOk
# A second region after one whose length is no literal: `sortUnique`, `layer`.
SECOND  := "the end of a region, where the next starts"

.PHONY: check lean tamper diff cost regen proofs tools

check: lean tamper diff cost

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build
	cd baseline && forge build

lean:
	cd formal && lake build

# Each mutant is a check of the artifact with one thing wrong, the code
# and its table the artifact's: the generator keeps those the checker
# refuses, fails where a rule named here has none, and Lean's kernel
# refuses each again.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) sort-unique tamper Arr.SortTamper Arr.SortArtifact ../artifacts/sort-unique.hex ../artifacts/sort-unique.facts ../artifacts/sort-unique.plan SortTamper.lean $(EACH) $(CHOICE) $(CALL) $(SECOND)
	cd formal && $(GEN) layer tamper Arr.LayerTamper Arr.LayerArtifact ../artifacts/layer.hex ../artifacts/layer.facts ../artifacts/layer.plan LayerTamper.lean $(EACH) $(SECOND)
	cd formal && $(GEN) batch-inv tamper Arr.BatchTamper Arr.BatchArtifact ../artifacts/batch-inv.hex ../artifacts/batch-inv.facts ../artifacts/batch-inv.plan BatchTamper.lean $(EACH) $(CALL) achooseOk
	cd formal && $(GEN) run-max tamper Arr.MaxTamper Arr.MaxArtifact ../artifacts/run-max.hex ../artifacts/run-max.facts ../artifacts/run-max.plan MaxTamper.lean $(EACH) $(CHOICE)
	cd formal && lake env lean SortTamper.lean && lake env lean LayerTamper.lean && lake env lean BatchTamper.lean && lake env lean MaxTamper.lean

# Calls laid out as the ABI lays out one array, and one whose array is said
# to be 2^32 words long, on which code and baseline revert alike.
diff: tools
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

# `batchInv`'s costlier path multiplies on every turn of its power, which
# no exponent's bits ask of it here: `path:any`.
cost: diff
	$(EVMRUN) cost artifacts/sort-unique.hex artifacts/sort-unique.gas 1 0 $(SORT) in:out/sort.txt
	$(EVMRUN) cost artifacts/layer.hex artifacts/layer.gas 1 0 $(LAYER) in:out/words.txt
	$(EVMRUN) cost artifacts/batch-inv.hex artifacts/batch-inv.gas 1 0 $(BATCH) in:out/words.txt path:any
	$(EVMRUN) cost artifacts/run-max.hex artifacts/run-max.gas 1 0 $(MAX) in:out/words.txt

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Arr.Kernels
	cd formal && for k in $(KERNELS); do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	for k in $(KERNELS); do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Arr.Kernels
	cd formal && $(GEN) sort-unique structured Arr.SortArtifact ../artifacts/sort-unique.hex ../artifacts/sort-unique.facts ../artifacts/sort-unique.plan Arr/SortArtifact.lean
	cd formal && $(GEN) layer structured Arr.LayerArtifact ../artifacts/layer.hex ../artifacts/layer.facts ../artifacts/layer.plan Arr/LayerArtifact.lean
	cd formal && $(GEN) batch-inv structured Arr.BatchArtifact ../artifacts/batch-inv.hex ../artifacts/batch-inv.facts ../artifacts/batch-inv.plan Arr/BatchArtifact.lean
	cd formal && $(GEN) run-max structured Arr.MaxArtifact ../artifacts/run-max.hex ../artifacts/run-max.facts ../artifacts/run-max.plan Arr/MaxArtifact.lean

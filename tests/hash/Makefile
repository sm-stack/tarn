# Retain the EVM differential and gas tests on the reference bytecode.
# The ordered compiler's proof tests run in the project suite.
ROOT    := ../..
EVMRUN  := $(ROOT)/target/release/evmrun
INPUTS  := $(ROOT)/target/release/hash-rs
OUT     := baseline/out-r200/Pieces.sol
CLIMB8  := 92d3d58d
CLIMB4  := a24e7abf
CLIMB   := fa08470a
CHAIN   := e0ec66a8
LEAF4   := 6184460f
OUT4    := baseline/out-r200/Leaf4.sol
LEAVES  := leaf4 leaf4-called leaf4-walk
HOPS    := 72e8c175
OUTH    := baseline/out-r200/Hops.sol
STRETCH := ce5970d5
OUTS    := baseline/out-r200/Stretch.sol
WINDOWS := my @n = ((map { sprintf "%064x", $$_ } 0..10), "f" x 64, "8" . "0" x 63, "08" . "0" x 62, sprintf "%064x", 1 << 59); \
	for my $$s (@n) { for my $$c (@n) { print $$s, $$c, "0123456789abcdef" x 4, "\n" } }

.PHONY: check diff cost tools harness
check: cost

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

diff: tools harness
	mkdir -p out
	$(INPUTS) climb8 5000 > out/climb8.txt
	$(INPUTS) climb 5000 > out/climb.txt
	$(INPUTS) chain 5000 > out/chain3.txt
	$(EVMRUN) diff $(OUT)/Theirs.json artifacts/climb8.hex 10 0 $(CLIMB8) in:out/climb8.txt
	$(EVMRUN) diff $(OUT)/Looped.json artifacts/climb.hex 6 0 $(CLIMB) in:out/climb.txt
	$(EVMRUN) diff $(OUT)/Theirs.json artifacts/chain3.hex 3 0 $(CHAIN) in:out/chain3.txt
	for k in $(LEAVES); do $(EVMRUN) diff $(OUT4)/Leaf4.json artifacts/$$k.hex 6 5000 $(LEAF4) || exit 1; done
	$(EVMRUN) diff $(OUTH)/Hops.json artifacts/hops.hex 4 5000 $(HOPS)
	perl -e '$(WINDOWS)' > out/stretch.txt
	$(EVMRUN) diff $(OUTS)/Stretch.json artifacts/stretch.hex 3 5000 $(STRETCH) in:out/stretch.txt

# The optimizer's cost model beside revm. `tarn` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's.
cost: diff
	mkdir -p out
	$(INPUTS) climb8 5000 > out/climb8.txt
	$(INPUTS) climb 5000 > out/climb.txt
	$(INPUTS) chain 5000 > out/chain3.txt
	$(EVMRUN) cost artifacts/climb8.hex artifacts/climb8.gas 10 0 $(CLIMB8) in:out/climb8.txt
	$(EVMRUN) cost artifacts/climb.hex artifacts/climb.gas 6 0 $(CLIMB) in:out/climb.txt
	$(EVMRUN) cost artifacts/chain3.hex artifacts/chain3.gas 3 0 $(CHAIN) in:out/chain3.txt
	for k in $(LEAVES); do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 6 5000 $(LEAF4) || exit 1; done
	$(EVMRUN) cost artifacts/hops.hex artifacts/hops.gas 4 5000 $(HOPS)
	perl -e '$(WINDOWS)' > out/stretch.txt
	$(EVMRUN) cost artifacts/stretch.hex artifacts/stretch.gas 3 5000 $(STRETCH) in:out/stretch.txt

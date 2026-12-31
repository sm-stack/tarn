# Retain the EVM differential and gas tests on the reference bytecode.
# The ordered compiler's proof tests run in the project suite.
ROOT    := ../..
EVMRUN  := $(ROOT)/target/release/evmrun
OUT     := baseline/out-r500/Straight.sol
MIX     := 9cba0885
SIXTEEN := 667999ac
WIDE    := 0c992426

.PHONY: check diff cost tools harness
check: cost

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

diff: tools harness
	$(EVMRUN) diff $(OUT)/Mix.json artifacts/mix.hex 4 5000 $(MIX)
	$(EVMRUN) diff $(OUT)/Sixteen.json artifacts/sixteen.hex 2 5000 $(SIXTEEN)
	$(EVMRUN) diff $(OUT)/Sixteen.json artifacts/sixteen-loop.hex 2 5000 $(SIXTEEN)
	$(EVMRUN) diff $(OUT)/Wide.json artifacts/wide.hex 2 5000 $(WIDE)
	cmp artifacts/sixteen.hex artifacts/sixteen-build.hex

# The optimizer's cost model beside revm. `tarn` writes beside each code what
# its model says a call costs (`<name>.gas`), and `diff` holds each call of a
# code to it at the price of the way the call took, a revert and every turn of
# a loop among them. Here some call must also return on the costlier path,
# each loop be taken a turn, and the most a call pays for memory be the
# model's.
cost: diff
	$(EVMRUN) cost artifacts/mix.hex artifacts/mix.gas 4 1000 $(MIX)
	for k in sixteen sixteen-loop; do $(EVMRUN) cost artifacts/$$k.hex artifacts/$$k.gas 2 1000 $(SIXTEEN) || exit 1; done
	$(EVMRUN) cost artifacts/wide.hex artifacts/wide.gas 2 1000 $(WIDE)

# check   Lean proofs, tamper rejection and EVM comparison of the proved artifact,
#         then `pack`.
# regen   rebuild it from the Lean source (seconds).
# proofs  rewrite only the Lean file that proves it.
# pack    what a Solidity project takes of the code, and `pack/`, a project
#         that takes it, run in forge on no chain.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
OUT     := baseline/out-r500/Pow.sol
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# pow(uint128,uint128,uint128)
POW     := fc58222a
# Where the comparison puts the code compiled here, for `Asks` to ask.
HERE_AT := 0x00000000000000000000000000000000000A11b5
# Arguments that a `uint128` holds: each below 2^128.
U128    := cap:0:0x100000000000000000000000000000000 cap:1:0x100000000000000000000000000000000 cap:2:0x100000000000000000000000000000000
# Words at the edges of a `uint128` and of a word: 0, 1, 2, 2^64, 2^127,
# 2^128 - 1, 2^128, 2^256 - 1.
EDGES   := 0000000000000000000000000000000000000000000000000000000000000000 \
           0000000000000000000000000000000000000000000000000000000000000001 \
           0000000000000000000000000000000000000000000000000000000000000002 \
           0000000000000000000000000000000000000000000000010000000000000000 \
           0000000000000000000000000000000080000000000000000000000000000000 \
           00000000000000000000000000000000ffffffffffffffffffffffffffffffff \
           0000000000000000000000000000000100000000000000000000000000000000 \
           ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

.PHONY: check lean tamper diff cost regen proofs pack tools harness

check: lean tamper diff cost pack

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build

harness:
	cd baseline && forge build

lean:
	cd formal && lake build

# Each corrupted artifact must be refused: its code by the lower check (a
# branch on the first requirement and its revert), and the facts about its
# kernel of words by the upper one.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) pow tamper Exp64.PowTamper Exp64.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.plan PowTamper.lean
	cd formal && $(GEN) pow tamper-facts Exp64.PowFactsTamper Exp64.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.facts PowFactsTamper.lean
	cd formal && lake env lean PowTamper.lean && lake env lean PowFactsTamper.lean

# The baseline is the library's file, unchanged, behind one external
# function (`baseline/src/Pow.sol`). Called directly: the edges before any
# words, which solc's decoder refuses almost always; words of every size;
# small numbers; arguments a `uint128` holds, which is where the function
# computes; and a value sent, which both refuse. Then asked from Solidity:
# the library compiled into its caller beside a contract that calls the
# code here at an address.
diff: tools harness
	mkdir -p out
	for a in $(EDGES); do for b in $(EDGES); do for c in $(EDGES); do echo "$$a$$b$$c"; done; done; done > out/edges3.txt
	$(EVMRUN) diff $(OUT)/Pow.json artifacts/pow.hex 3 5000 $(POW) in:out/edges3.txt
	$(EVMRUN) diff $(OUT)/Pow.json artifacts/pow.hex 3 5000 $(POW) bits:0 bits:1 bits:2
	$(EVMRUN) diff $(OUT)/Pow.json artifacts/pow.hex 3 5000 $(POW) cap:0:3 cap:1:3 cap:2:3
	$(EVMRUN) diff $(OUT)/Pow.json artifacts/pow.hex 3 5000 $(POW) $(U128)
	$(EVMRUN) diff $(OUT)/Pow.json artifacts/pow.hex 3 1000 $(POW) $(U128) value:1
	$(EVMRUN) diff $(OUT)/Pow.json $(OUT)/Asks.json 3 5000 $(POW) $(HERE_AT)=artifacts/pow.hex $(U128) in:out/edges3.txt

# The optimizer's cost model beside revm. `adder` writes beside the code what
# its model says a call costs (`pow.gas`), and `diff` holds each call of the
# code to it. The costlier path is one way of 2^121, each of the function's
# tests going its dearer way: no call was found that takes it (`path:any`).
cost: diff
	$(EVMRUN) cost artifacts/pow.hex artifacts/pow.gas 3 5000 $(POW) $(U128) in:out/edges3.txt path:any

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Exp64.Pow
	cd formal && $(EXPORT) pow > ../out/pow.graph
	$(ADDER) lean out/pow.graph artifacts pow
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Exp64.Pow
	cd formal && $(GEN) pow structured Exp64.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.facts ../artifacts/pow.plan Exp64/PowArtifact.lean

# The function as the library declares it.
SIGNATURE := pow(uint128 x, uint128 y, uint128 z)(uint128)

# `evmrun deploy` sends the init code through the deployment proxy's code in
# revm and prints the address and the code's hash; `adder pack` writes them
# into the tree a project copies; the second `deploy` holds the init code
# written to that address. Then `pack/`, a contract that calls the code and
# its test beside the library (its two files copied from `baseline/src`),
# with the tree beside it: in forge's own EVM the init code puts the code
# at the address the file names, the check reverts on any other code, and
# a contract that checks gets the library's answer. The script is run
# against no chain and sends nothing (`docs/design/packaging.md`).
pack: tools
	rm -rf out/pack && mkdir -p out && cp -R pack out/pack
	cp baseline/src/Exp64x64.sol baseline/src/Math64x64.sol out/pack/src/
	$(EVMRUN) deploy artifacts/pow.hex > out/pack/deployed.txt
	$(ADDER) pack artifacts/pow.hex '$(SIGNATURE)' Exp64Pow out/pack \
	  $$(awk '/^codehash/ {h = $$2} /^address/ {a = $$2} END {print h, a}' out/pack/deployed.txt) \
	  --theorem pow_bytecode --statements examples/exp64/formal/Exp64/Statements.lean
	$(EVMRUN) deploy artifacts/pow.hex init:out/pack/adder/Exp64Pow.init.hex \
	  at:$$(awk '/^address/ {print $$2}' out/pack/deployed.txt)
	cd out/pack && forge test && forge script script/DeployExp64Pow.s.sol

export LEAN_NUM_THREADS := 1
export CHECK_JOBS := 1
export CARGO_BUILD_JOBS := 2
export RAYON_NUM_THREADS := 2
export ELAN_TOOLCHAIN ?= $(shell cat ../../formal/lean-toolchain)
TARN ?= $(abspath ../../target/release/tarn)
REV := 0ea0d12366b4fa44f9e07e4755f2ad36561cb674
BASE := https://raw.githubusercontent.com/base/nitro-validator/$(REV)
SOURCES := LICENSE src/P384Verifier.sol src/IP384Verifier.sol src/ECDSA384Curve.sol \
           src/vendor/ECDSA384.sol src/vendor/MemoryUtils.sol

.NOTPARALLEL:
.PHONY: check fetch layout hinted jacobian bench
check: hinted jacobian bench
	cmp hinted/src/Field384.lean jacobian/src/Field384.lean
	cd jacobian/src && lake env lean ../../test/Field384Test.lean

fetch: $(addprefix .upstream/,$(SOURCES))
	cd .upstream && shasum -a 256 -c ../upstream.sha256

.upstream/%:
	mkdir -p $(@D)
	curl -fsSL --retry 3 "$(BASE)/$*" -o "$@.tmp"
	mv "$@.tmp" "$@"

layout:
	cd test/layout && $(TARN) build
	cd test/layout && $(TARN) audit --claim Statements.Verified.bytecode --strict-axioms

hinted jacobian:
	cd $@ && $(TARN) build --fast
	cd $@ && $(TARN) build --proof-only
	cd $@ && $(TARN) audit --claim Statements.Verified.bytecode --strict-axioms

bench: fetch
	forge test -vv

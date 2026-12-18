export LEAN_NUM_THREADS := 1
export CHECK_JOBS := 1
export CARGO_BUILD_JOBS := 1
export RAYON_NUM_THREADS := 1
export ELAN_TOOLCHAIN ?= $(shell cat ../../formal/lean-toolchain)
TARN ?= $(abspath ../../target/release/tarn)
REV := 0ea0d12366b4fa44f9e07e4755f2ad36561cb674
BASE := https://raw.githubusercontent.com/base/nitro-validator/$(REV)
SOURCES := LICENSE src/P384Verifier.sol src/IP384Verifier.sol src/ECDSA384Curve.sol \
           src/vendor/ECDSA384.sol src/vendor/MemoryUtils.sol

.NOTPARALLEL:
.PHONY: check fetch layout hinted jacobian bench
check: hinted jacobian bench
	cd jacobian/.tarn && lake env lean ../../test/Field384Test.lean

fetch: $(addprefix .upstream/,$(SOURCES))
	cd .upstream && shasum -a 256 -c ../upstream.sha256

.upstream/%:
	mkdir -p $(@D)
	curl -fsSL --retry 3 "$(BASE)/$*" -o "$@.tmp"
	mv "$@.tmp" "$@"

layout:
	cd test/layout && $(TARN) build -j 1 --opt-jobs 1
	cd test/layout && $(TARN) verify -j 1

hinted jacobian:
	cd $@ && $(TARN) test
	cd $@ && $(TARN) build -j 1 --opt-jobs 1
	cd $@ && $(TARN) inspect
	cd $@ && $(TARN) verify -j 1
	cd $@ && $(TARN) audit -j 1

bench: fetch
	forge test -vv

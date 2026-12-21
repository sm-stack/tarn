# build   the optimizer, the EVM runner and the example crates.
# test    Rust unit tests.
# lean    the checker, its soundness proof and the Lean test suite.
# rules   test, lean, then the check of every kernel under tests/: those
#         written to take a rule of the checker or a path of the optimizer.
# check   rules, then every example's own check.
# rerun   every graph laid out again by the optimizer as it is, each by
#         the lines of its directory's `regen` that run `tarn lean`, and
#         any artifact that differs said. Needs the graphs a `regen` left
#         under `out/`. A directory with no such line has nothing the
#         optimizer lays out (`tests/meaning`). `DIRS="tests/do tests/hash"`
#         for some. Not part of check.
#
# The directories of `rules` and of `check` are checked `CHECK_JOBS` at a
# time (2) and those of `rerun` laid out `RERUN_JOBS` at a time (4), each
# into a log of its own, `target/check/<directory>.log` and
# `target/rerun/<directory>.out`. One that fails ends the run, after
# those already started, with the end of its log.

EXAMPLES := $(patsubst %/Makefile,%,$(wildcard examples/*/Makefile))
# Require the ordered pipeline even if its Makefile is accidentally removed.
TX_TESTS := tests/tx tests/erc20 tests/phaseb
TESTS    := $(filter-out tests/fixtures $(TX_TESTS),$(patsubst %/Makefile,%,$(wildcard tests/*/Makefile))) $(TX_TESTS)
ALL      := $(TESTS) $(EXAMPLES)

CHECK_JOBS ?= 2
RERUN_JOBS ?= 4
# Each `lake build` starts several of Lean: with two directories at once
# the threads of each are held to this.
export LEAN_NUM_THREADS ?= 2

.PHONY: build test check-smoke check-abi check-bridge lean rules check rerun $(addprefix check@,$(ALL)) $(addprefix rerun@,$(ALL))

build:
	cargo build --release --workspace

test:
	cargo test --release --workspace

# Prebuild shared imports. The example Makefiles run the three full suites by name.
check-smoke: lean
	TARN_STRICT_TRIALS=1 LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 cargo test --release --test project -- --ignored --test-threads=4 --skip highlevel_frontend --skip osaka_clz --skip osaka_rom

check-abi:
	cd bridges/abi && lake build && lake env leanchecker --fresh SolidityABI.Proofs

check-bridge:
	@if [ ! -d bridges/ethlib/.upstream ]; then \
	  echo "Missing EthLib sources. Run bridges/ethlib/fetch.sh to fetch the pinned sources." >&2; \
	  exit 1; \
	fi
	cd bridges/ethlib && lake build
	cd bridges/ethlib && lake env leanchecker --fresh --verbose AxiomsCheck

lean:
	cd formal && lake build Tarn Test tarn-gen-worker

# The opcodes `tarn pack` reads a code by are the model's.
rules: build test lean
	./target/release/tarn opcodes > target/opcodes.txt
	cd formal && lake env lean --run scripts/Opcodes.lean | diff ../target/opcodes.txt -
	@$(MAKE) -j$(CHECK_JOBS) $(addprefix check@,$(TESTS))

check: rules check-abi
	@$(MAKE) -j$(CHECK_JOBS) $(addprefix check@,$(EXAMPLES))

# One directory's check, into its log. The directory's own make is given
# one job, so that what its `check` lists runs in the order written.
# Recursive make still runs under -n, while mkdir does not. Print the
# subcommands directly in that case and leave existing logs untouched.
dry_run := $(findstring n,$(filter-out --%,$(firstword $(MAKEFLAGS))))
$(addprefix check@,$(ALL)): check@%:
ifneq ($(dry_run),)
	@$(MAKE) -j1 -C $* check
else
	@mkdir -p target/check
	@echo "$*: check started"
	@$(MAKE) -j1 -C $* check > target/check/$(subst /,-,$*).log 2>&1 \
	  || { echo "failed in $*, the end of target/check/$(subst /,-,$*).log:"; tail -30 target/check/$(subst /,-,$*).log; exit 1; }
	@echo "$*: check passed"
endif

# A directory whose Lake package requires another's by a path is checked
# after that one, where both are of the tests or both of the examples:
# two builds of one package at once may each write its files.
requires = $(patsubst $(CURDIR)/%/formal,%,$(abspath $(addprefix $(1)/formal/,$(if $(wildcard $(1)/formal/lakefile.toml),$(shell sed -n 's/^path *= *"\(.*\)"/\1/p' $(1)/formal/lakefile.toml)))))
beside   = $(if $(filter $(1),$(TESTS)),$(TESTS),$(EXAMPLES))
$(foreach d,$(ALL),$(eval check@$(d): $(addprefix check@,$(filter $(call beside,$(d)),$(call requires,$(d))))))

rerun: build
	@$(MAKE) -j$(RERUN_JOBS) $(addprefix rerun@,$(or $(DIRS),$(ALL)))
	@if git status --short -- $(or $(DIRS),$(ALL)) | grep -E '^.[MD] .*artifacts/'; \
	  then echo "an artifact differs"; exit 1; else echo "every artifact is rebuilt byte for byte"; fi

# The lines are read from each Makefile, so a kernel added to a `regen`
# is rerun here with the options it is built with. An artifact that is
# new, not yet committed, is none that differs.
$(addprefix rerun@,$(ALL)): rerun@%:
ifneq ($(dry_run),)
	@$(MAKE) -j1 -n -C $* regen 2>/dev/null | grep -E 'tarn lean|^rm -f artifacts/' || true
else
	@mkdir -p target/rerun
	@$(MAKE) -j1 -n -C $* regen 2>/dev/null | sed -e ':a' -e '/\$$/N; s/\\n//; ta' \
	  | grep -E 'tarn lean|^rm -f artifacts/' > target/rerun/$(subst /,-,$*).sh; true
	@echo "$*: $$(grep -c 'tarn lean' target/rerun/$(subst /,-,$*).sh) lines of the optimizer"
	@(cd $* && sh -e $(CURDIR)/target/rerun/$(subst /,-,$*).sh) > target/rerun/$(subst /,-,$*).out 2>&1 \
	  || { echo "failed in $*, the end of target/rerun/$(subst /,-,$*).out:"; tail -10 target/rerun/$(subst /,-,$*).out; exit 1; }
endif

# Comma-separated seeds, or an inclusive range such as SEEDS=0..31.
.PHONY: stress
stress: lean
	TARN_STRESS_SEEDS="$(SEEDS)" cargo test --release --test stress -- --ignored --nocapture

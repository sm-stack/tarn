# build   the optimizer, the EVM runner and the example crates.
# test    Rust unit tests.
# lean    the checker, its soundness proof and the Lean test suite.
# rules   test, lean, then the check of every kernel under tests/: those
#         written to take a rule of the checker or a path of the optimizer.
# check   what rules runs and every example's own check, in one queue.
# check-tx  the stateful projects alone, for a change to `formal/Tarn/Tx`
#         or to one of them. It runs no Rust unit test, no other suite and no
#         example, so `check` still has to pass. At the end a call that
#         costs more than docs/design/tx-gas.md says, under Osaka or
#         Glamsterdam, fails: by any gas if it succeeds, by over 16 if not.
# check-bridge  the bridge to EthLib and its examples, built and replayed
#         with `leanchecker --fresh`, one fork after the other so that no
#         replay holds both. Not part of check.
# check-ethlib  `tarn audit --ethlib` on four stateful projects, their
#         theorems against types written by hand, and what it refuses.
#         Run check-bridge first. Not part of check.
# check-ethlib-glamsterdam  the same with `--fork glamsterdam`, and on
#         tests/pool as well.
# check-morpho  the build and the proofs of benchmarks/morpho-blue, some 25
#         minutes on one thread. Not part of check: CI has a job of its own
#         for it.
# rerun   every graph laid out again by the optimizer as it is, each by
#         the lines of its directory's `regen` that run `tarn lean`, and
#         any artifact that differs said. Needs the graphs a `regen` left
#         under `out/`. A directory with no such line has nothing the
#         optimizer lays out (`tests/meaning`). `DIRS="tests/do tests/hash"`
#         for some. Not part of check.
#
# The directories of `rules` and of `check` are checked `CHECK_JOBS` at a
# time (2) and those of `rerun` laid out `RERUN_JOBS` at a time (4). The
# queue of `check` holds the ABI proofs and the tutorial as well. Each
# goes into a log of its own, `target/check/<directory>.log` and
# `target/rerun/<directory>.out`. One that fails ends the run, after
# those already started, with the errors and the end of its log.

EXAMPLES := $(patsubst %/Makefile,%,$(wildcard examples/*/Makefile))
# Require the ordered pipeline even if its Makefile is accidentally removed.
TX_TESTS := tests/tx tests/erc20 tests/phaseb tests/vault tests/batch tests/erc721 tests/permit \
  tests/calls tests/router tests/evm tests/create tests/factory tests/deployer tests/payouts \
  tests/errors tests/checked tests/hybrid tests/market tests/flash tests/signed tests/ticks tests/join tests/outline tests/std tests/pool tests/foundry
# What a large table costs to check. It takes no rule that the others do not,
# so `check` alone runs it.
WIDE     := tests/wide
TESTS    := $(filter-out tests/fixtures $(WIDE) $(TX_TESTS),$(patsubst %/Makefile,%,$(wildcard tests/*/Makefile))) $(TX_TESTS)
# The one benchmark that `check` builds and proves.
BENCHES  := benchmarks/erc20
ALL      := $(TESTS) $(WIDE) $(EXAMPLES) $(BENCHES)
# Goals of this file that `check` queues beside the directories.
GOALS    := check-abi check-tutorial
# The longest first, so that none is left to run alone at the end. The
# order decides only the time: what is not listed runs last.
LONGEST  := test tests/pool tests/ticks examples/highlevel check-tutorial tests/array examples/clz examples/vault \
  tests/wide tests/control \
  examples/rom tests/tx check-abi tests/do tests/phaseb tests/erc20 \
  tests/hash benchmarks/erc20 tests/batch tests/permit tests/erc721 tests/straight \
  tests/vault tests/router tests/factory tests/calls tests/evm tests/create \
  tests/payouts tests/errors tests/hybrid tests/checked tests/market tests/flash tests/signed tests/join tests/outline tests/std tests/deployer tests/meaning
QUEUE    := $(filter $(ALL) $(GOALS),$(LONGEST)) $(filter-out $(LONGEST),$(GOALS) $(ALL))

CHECK_JOBS ?= 2
RERUN_JOBS ?= 4
# Each `lake build` starts several of Lean: with two directories at once
# the threads of each are held to this.
export LEAN_NUM_THREADS ?= 2

.PHONY: build test check-tx check-smoke check-abi check-tutorial check-bridge check-ethlib check-ethlib-glamsterdam check-morpho lean opcodes prepare rules check rerun $(addprefix check@,$(ALL) $(GOALS)) $(addprefix rerun@,$(ALL))

build:
	cargo build --release --workspace

test:
	cargo test --release --workspace

# Prebuild shared imports. The example Makefiles run the three full suites by
# name, and check-tutorial the fourth.
check-smoke: lean
	TARN_STRICT_TRIALS=1 LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 cargo test --release --test project -- --ignored --test-threads=4 --skip highlevel_frontend --skip osaka_clz --skip osaka_rom --skip the_tutorial_works_to_the_letter

check-abi:
	cd bridges/abi && lake build && lake env leanchecker --fresh SolidityABI.Proofs

# The tutorial of docs/user-guide.md, command by command.
check-tutorial:
	cargo test --release --workspace --test project -- --ignored --exact --nocapture lifecycle::the_tutorial_works_to_the_letter

check-bridge:
	@if [ ! -d bridges/ethlib/.upstream ]; then \
	  echo "Missing EthLib sources. Run bridges/ethlib/fetch.sh to fetch the pinned sources." >&2; \
	  exit 1; \
	fi
	$(MAKE) build
	for p in erc20 router factory; do $(MAKE) -C tests/$$p regen || exit 1; done
	cd bridges/ethlib && lake build
	cd bridges/ethlib/examples && lake build
	cd bridges/ethlib/examples && lake env leanchecker --fresh --verbose ExamplesCheck
	cd bridges/ethlib/examples && lake env leanchecker --fresh --verbose ExamplesCheckGlamsterdam

# `tarn audit --ethlib` on four projects, each beside the types that
# bridges/ethlib/audit writes by hand, and what it has to refuse. The other
# witnesses are those that check-bridge builds.
ETHLIB_AUDITS := erc20:Erc20 router/vault:Vault factory/factory:Factory deployer:Deployer
check-ethlib: build
	for p in deployer permit; do $(MAKE) -C tests/$$p regen || exit 1; done
	set -e; for p in $(ETHLIB_AUDITS); do d=tests/$${p%%:*}; \
	  (cd $$d && $(CURDIR)/target/release/tarn audit --ethlib); \
	  (cd $$d/out/ethlib && lake env lean -M4096 $(CURDIR)/bridges/ethlib/audit/$${p##*:}.lean); done
	cd tests/permit && ! ../../target/release/tarn audit --ethlib > out/ethlib.log 2>&1
	grep -q 'closed STATICCALL' tests/permit/out/ethlib.log
	cd tests/permit && ../../target/release/tarn audit --ethlib=assume
	cd tests/erc20 && ! ../../target/release/tarn audit --ethlib 0x00 > out/ethlib.log 2>&1
	grep -q 'runtime mismatch at byte 0' tests/erc20/out/ethlib.log

# Both forks have a package of their own, so neither audit undoes the other.
check-ethlib-glamsterdam: build
	for p in deployer permit pool; do $(MAKE) -C tests/$$p regen || exit 1; done
	set -e; for p in $(ETHLIB_AUDITS) pool:Pool; do d=tests/$${p%%:*}; \
	  (cd $$d && $(CURDIR)/target/release/tarn audit --ethlib --fork glamsterdam); \
	  (cd $$d/out/ethlib-glamsterdam && lake env lean -M4096 $(CURDIR)/bridges/ethlib/audit/glamsterdam/$${p##*:}.lean); done
	cd tests/permit && ! ../../target/release/tarn audit --ethlib --fork glamsterdam > out/ethlib.log 2>&1
	grep -q 'closed STATICCALL' tests/permit/out/ethlib.log
	cd tests/permit && ../../target/release/tarn audit --ethlib=assume --fork glamsterdam
	cd tests/erc20 && ! ../../target/release/tarn audit --ethlib --fork glamsterdam 0x00 > out/ethlib.log 2>&1
	grep -q 'runtime mismatch at byte 0' tests/erc20/out/ethlib.log

lean:
	cd formal && lake build Tarn Test tarn-gen-worker +Tarn.Tx.Generate +Tarn.Tx.Constructor

# The opcodes `tarn pack` reads a code by are the model's.
opcodes: build lean
	./target/release/tarn opcodes > target/opcodes.txt
	cd formal && lake env lean --run scripts/Opcodes.lean | diff ../target/opcodes.txt -

rules: build test lean opcodes
	@$(MAKE) -j$(CHECK_JOBS) $(addprefix check@,$(TESTS))

# Build first what several of the queue use, so that no two write it at
# once: the binaries, the library, the test programs, and the packages
# under tests/fixtures/legacy that both tests/do and tests/fixtures require.
prepare: build test lean opcodes
	cd tests/fixtures && lake build

check: prepare
	@$(MAKE) -j$(CHECK_JOBS) $(addprefix check@,$(QUEUE))

check-tx: build lean
	@$(MAKE) -j$(CHECK_JOBS) $(addprefix check@,$(filter $(TX_TESTS),$(QUEUE)))
	cargo run --release -p evmrun --example txgas -- --against docs/design/tx-gas.md

check-morpho: build lean
	$(MAKE) -C benchmarks/morpho-blue check

# What a failed log says: a panic with what follows it, the other lines
# that name an error, then the end. Tests that expect errors print some too.
report = echo "failed in $(1), the errors in $(2):"; \
  grep -nE -A8 "panicked at" $(2) | cut -c1-400 | tail -60; \
  grep -nE "FAILED|timed out|did not finish|error(\\[|:)|No such file|[Kk]illed|\\*\\*\\* " $(2) | cut -c1-400 | tail -40; \
  echo "the end of $(2):"; tail -80 $(2)

# One directory's check, or one goal of this file, into its log. Its make
# is given one job, so that what it lists runs in the order written.
# Recursive make still runs under -n, while mkdir does not. Print the
# subcommands directly in that case and leave existing logs untouched.
dry_run := $(findstring n,$(filter-out --%,$(firstword $(MAKEFLAGS))))
queued = $(if $(filter $(GOALS),$*),$*,-C $* check)
$(addprefix check@,$(ALL) $(GOALS)): check@%:
ifneq ($(dry_run),)
	@$(MAKE) -j1 $(queued)
else
	@mkdir -p target/check
	@echo "$*: check started"
	@$(MAKE) -j1 $(queued) > target/check/$(subst /,-,$*).log 2>&1 \
	  || { $(call report,$*,target/check/$(subst /,-,$*).log); exit 1; }
	@echo "$*: check passed"
endif

# A directory whose Lake package requires another's by a path is checked
# after that one: two builds of one package at once may each write its files.
requires = $(patsubst $(CURDIR)/%/formal,%,$(abspath $(addprefix $(1)/formal/,$(if $(wildcard $(1)/formal/lakefile.toml),$(shell sed -n 's/^path *= *"\(.*\)"/\1/p' $(1)/formal/lakefile.toml)))))
$(foreach d,$(ALL),$(eval check@$(d): $(addprefix check@,$(filter $(ALL),$(call requires,$(d))))))

# This one exports what the checks of ten others built.
check@tests/foundry: $(addprefix check@tests/,erc20 errors calls vault deployer factory market flash signed ticks)

# The two that take the most memory, never side by side. Where both are
# queued the second waits, and alone it does not ask for the first.
ifneq ($(filter check@tests/pool,$(MAKECMDGOALS)),)
check@tests/wide: check@tests/pool
endif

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

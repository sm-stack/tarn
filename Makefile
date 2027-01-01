# build   the optimizer, the EVM runner and the example crates.
# test    Workspace tests including the CLI suites. Requires Lean and Forge.
# test-units  Fast default Rust tests of the root crate, as in cargo test.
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
# check-ethlib  `tarn audit --ethlib` on six small stateful projects, their
#         theorems against types written by hand, and what it refuses.
#         Run check-bridge first. Not part of check: CI runs it at night.
# check-ethlib-glamsterdam  the same with `--fork glamsterdam`, and on
#         tests/pool as well, built for gas and for size.
# check-ethlib-shared  the last of these alone.
# check-ethlib-mutants  seven changes to the code of tests/permit around its
#         call of ecrecover, which the kernel and `tarn audit --ethlib` refuse.
#         Run check-ethlib first.
# check-ethlib-morpho, check-ethlib-morpho-glamsterdam  the same audit of
#         benchmarks/morpho-blue, 35 minutes each. Run check-bridge and
#         check-morpho first. No job of CI runs them.
# check-morpho  the build and the proofs of benchmarks/morpho-blue, some 25
#         minutes on one thread. Not part of check: CI has a job of its own
#         for a change of the benchmark, and the nightly audits it.
# check-morpho-code, check-morpho-proof  the same in two steps, for the job
#         that skips the second where nothing it reads has changed.
# check-safe  the build and the proofs of benchmarks/safe, some 22 minutes. Of
#         CI only the nightly and the release run it.
# check-seaport  the build and the proofs of benchmarks/seaport, some 22 minutes.
#         Of CI only the nightly and the release run it.
# audit-seaport  the same, its audit and the claims of its Spec, some two hours.
#         The nightly calls `make audit` there.
# check-univ3, check-univ3-code, check-univ3-proof  the same three for
#         benchmarks/uniswap-v3. They need no network: its `make compare`
#         fetches the original.
# check-solady  the builds and the proofs of the fourteen contracts of
#         benchmarks/solady, about twenty minutes. Not part of check: CI has a job of
#         its own for a change of them, and the nightly audits them.
# check-desk  the build and the proofs of tests/desk, a contract too large for one
#         code, some two hours and a half. No CI job runs it.
# check-smith  every case of tests/smith/ledger.txt read and laid out again, and
#         those that it gives a peak of memory proved and run: some four minutes.
#         Not part of check: test-ci-units has a slice of it and the nightly all.
# smith-ledger  the same, which writes the ledger. It refuses to where a case
#         that proved no longer does. smith-show SMITH=table/for prints cases.
# check-tx-gas  the comparison at the end of check-tx alone. Every stateful
#         project has to be built.
# check-scout  what `src/scout.rs` says of each stateful project that is built,
#         beside the full search: about a minute for those up to 1,300 nodes.
#         SCOUT_NODES=5000 takes the large ones in, for half an hour more.
# check-queue  check without running the Rust tests: it only builds them.
# check-shard-tx-a1, -tx-a2, -tx-b1, -tx-b2, -runtime, -fixtures  a part of
#         that queue each, for the jobs of CI. With test-ci-units and test-project
#         they are what check runs. -tx-a and -tx-b are two of them each, for the
#         release.
# test-ci-units  Workspace tests except project, plus the Smith slice.
# test-project  The project integration suite, excluding ignored cases.
# test-project-a1, -a2, -b1, -b2  test-project in four parts of about the same
#         time, for the jobs of CI. The last skips what the others name, so that
#         each test is in one of them. test-project-a and -b are two of them
#         each, for the release.
# check-shards  that each entry of the queue is in one shard and no more.
#         Builds nothing. `list-shards` prints them for the path filter of CI.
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
  tests/errors tests/checked tests/hybrid tests/market tests/flash tests/signed tests/ticks tests/join tests/nested tests/names tests/arms tests/sides tests/flags tests/refund tests/pieces tests/stacked tests/pair tests/lists tests/memtable tests/zero-fill tests/counts tests/tables tests/raw tests/places tests/zones tests/replies tests/packed tests/unread tests/witness tests/outline tests/region tests/facets tests/weights tests/std tests/dynamic tests/encode tests/vector tests/pool tests/foundry
# What a large table costs to check. It takes no rule that the others do not,
# so `check` alone runs it.
WIDE     := tests/wide
TESTS    := $(filter-out tests/desk $(WIDE) $(TX_TESTS),$(patsubst %/Makefile,%,$(wildcard tests/*/Makefile))) $(TX_TESTS)
# The one benchmark that `check` builds and proves.
BENCHES  := benchmarks/erc20
ALL      := $(TESTS) $(WIDE) $(EXAMPLES) $(BENCHES)
# Goals of this file that `check` queues beside the directories.
GOALS    := check-abi check-tutorial
# The longest first, by the times of three runs of CI, so that none is left to
# run alone at the end. The order decides only the time: what is not listed runs
# last.
LONGEST  := test tests/fixtures examples/highlevel check-tutorial tests/zones tests/lists tests/memtable tests/replies \
  tests/stacked tests/pieces tests/region examples/vault tests/array tests/outline tests/join tests/hybrid \
  tests/pool tests/encode tests/ticks tests/nested tests/erc20 tests/signed tests/control tests/dynamic \
  tests/do tests/wide tests/places tests/pair tests/flags tests/tables tests/counts tests/vault tests/factory tests/payouts \
  examples/rom tests/witness tests/router tests/names tests/batch tests/phaseb tests/checked tests/tx \
  examples/clz check-abi tests/vector tests/market tests/std tests/straight tests/calls tests/hash \
  tests/facets tests/refund tests/errors tests/flash benchmarks/erc20 tests/permit tests/raw tests/weights \
  tests/deployer tests/erc721 tests/evm tests/packed tests/arms tests/create tests/sides tests/meaning tests/unread
QUEUE    := $(filter $(ALL) $(GOALS),$(LONGEST)) $(filter-out $(LONGEST),$(GOALS) $(ALL))

# What tests/foundry exports, and so has to be checked before it.
FOUNDRY_READS := $(addprefix tests/,erc20 errors calls vault deployer factory market flash signed ticks places zones replies)
# The queue in six parts, for CI. Written out, so that a new directory fails
# `check-shards` until someone says where it runs. One that needs another's
# check goes beside it: tests/do reads tests/control. Of the four of the stateful
# projects the first has all that tests/foundry reads, and takes the longest.
SHARD_TX_A1     := $(FOUNDRY_READS) tests/foundry
SHARD_TX_A2     := tests/lists tests/outline tests/pool tests/dynamic tests/pair tests/tables tests/router \
  tests/tx tests/facets tests/refund tests/evm tests/arms tests/sides
SHARD_TX_B1     := tests/memtable tests/zero-fill tests/region tests/join tests/nested tests/wide tests/payouts tests/batch \
  tests/phaseb tests/std tests/raw tests/weights tests/create tests/unread
SHARD_TX_B2     := tests/stacked tests/pieces tests/hybrid tests/encode tests/flags tests/witness tests/names \
  tests/checked tests/counts tests/vector tests/permit tests/erc721 tests/packed
SHARD_RUNTIME := tests/array tests/control tests/do tests/hash tests/straight tests/meaning \
  examples/clz examples/rom examples/vault check-abi benchmarks/erc20
SHARD_FIXTURES  := tests/fixtures tests/stress examples/highlevel check-tutorial
SHARDED         := $(SHARD_TX_A1) $(SHARD_TX_A2) $(SHARD_TX_B1) $(SHARD_TX_B2) $(SHARD_RUNTIME) $(SHARD_FIXTURES)

# Every integration test of the workspace: those that Cargo.toml names and
# those that Cargo finds in the other packages.
ROOT_TESTS   := $(shell sed -n '/^\[\[test\]\]/{n;s/^name = "\(.*\)"$$/\1/p;}' Cargo.toml)
MEMBER_TESTS := $(notdir $(basename $(wildcard $(addsuffix /tests/*.rs,evmrun tools/bench tests/*/rust tests/fixtures/legacy/*/rust))))

SHARD_GOALS   := $(addprefix check-shard-,tx-a1 tx-a2 tx-b1 tx-b2 runtime fixtures)
PROJECT_PARTS := $(addprefix test-project-,a1 a2 b1 b2)

CHECK_JOBS ?= 2
RERUN_JOBS ?= 4
# Each `lake build` starts several of Lean: with two directories at once
# the threads of each are held to this.
export LEAN_NUM_THREADS ?= 2

.PHONY: test-units test-ci-units test-project test-project-a test-project-b test-programs prepare-queue check-queue check-shard-tx-a check-shard-tx-b \
  $(PROJECT_PARTS) $(SHARD_GOALS) \
  check-shards list-shards check-tx-gas check-scout check-morpho-code check-morpho-proof check-safe check-seaport audit-seaport \
  check-univ3-code check-univ3-proof check-solady check-desk
.PHONY: build test check-tx check-smoke check-abi check-tutorial check-bridge check-ethlib check-ethlib-glamsterdam check-ethlib-shared check-ethlib-mutants check-ethlib-morpho check-ethlib-morpho-glamsterdam check-morpho check-univ3 lean opcodes prepare rules check rerun $(addprefix check@,$(ALL) $(GOALS)) $(addprefix rerun@,$(ALL))

build:
	cargo build --release --workspace

CLI_TEST := cargo test --release --features project-tests

test:
	$(CLI_TEST) --workspace

test-units:
	cargo test --release

# Keep the full non-project CI shard, including regression and differential.
test-ci-units:
	$(CLI_TEST) --workspace --lib --bins --examples $(addprefix --test ,$(filter-out project,$(ROOT_TESTS)) $(MEMBER_TESTS))
	$(CLI_TEST) --workspace --doc
	$(CLI_TEST) --test smith -- --ignored --test-threads=1 slice

test-project:
	$(CLI_TEST) --workspace --test project

# Most of these tests wait for one lock, so more runners cut the time and more
# threads do not. A part takes each test whose name has one of its words in it.
# Compare the four jobs in CI before you move one.
PROJECT_A1 := divided:: security::tx_
PROJECT_A2 := bundled:: security::nothing_ security::strict_
PROJECT_B1 := security::a_ security::an_audit security::an_embedded security::audit_ security::the_compilers

test-project-a1 test-project-a2 test-project-b1: test-project-%:
	$(CLI_TEST) --workspace --test project -- $(PROJECT_$(shell echo $* | tr a-z A-Z))

test-project-b2:
	$(CLI_TEST) --workspace --test project -- $(addprefix --skip ,$(PROJECT_A1) $(PROJECT_A2) $(PROJECT_B1))

test-project-a: test-project-a1 test-project-a2
test-project-b: test-project-b1 test-project-b2

test-programs:
	$(CLI_TEST) --workspace --no-run

# Prebuild shared imports. check-tutorial and check-ethlib have separate targets.
check-smoke: lean
	cargo build --release --bin tarn
	cargo test --release --bin tarn -- --ignored --exact project::parts::tests::native_flat_schedule_matches_the_interpreted_certificate
	cargo test --release --bin tarn -- --ignored --exact project::tx::tests::native_exporter_relinks_after_source_or_library_changes
	cargo test --release --bin tarn -- --ignored --exact project::tx::tests::exporter_restores_the_original_graph_after_a_refused_or_costlier_redraw
	TARN_STRICT_TRIALS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 $(CLI_TEST) --test project -- --ignored --test-threads=$(CHECK_JOBS) --skip ethlib_invariant --skip the_tutorial_works_to_the_letter

check-abi:
	cd bridges/abi && lake build && lake env leanchecker --fresh SolidityABI.Proofs

# The tutorial of docs/user-guide.md, command by command.
check-tutorial:
	$(CLI_TEST) --workspace --test project -- --ignored --exact --nocapture lifecycle::the_tutorial_works_to_the_letter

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

# `tarn audit --ethlib` on six projects, each beside the types that
# bridges/ethlib/audit writes by hand, and what it has to refuse. The other
# witnesses are those that check-bridge builds.
# `ETHLIB_AUDITS=tests/permit:Permit` for one. The assumed audit of permit
# comes first, since the other one has to leave its table for the mutants.
# A third part names an invariant, whose types are in <Types>Invariant.lean.
ETHLIB_AUDITS := tests/erc20:Erc20 tests/router/vault:Vault:SafeSpec.Safe.open_upheld tests/factory/factory:Factory \
  tests/deployer:Deployer tests/permit:Permit tests/outline:Outline

# $(1) projects, $(2) flags, $(3) package under out/, $(4) types.
define ethlib_audit
	set -e; for p in $(1); do d=$${p%%:*}; t=$${p#*:}; i=; \
	  case $$t in *:*) i=$${t#*:}; t=$${t%%:*};; esac; \
	  (cd $$d && $(CURDIR)/target/release/tarn audit --ethlib $(2) $${i:+--invariant $$i}); \
	  for types in $$t $${i:+$${t}Invariant}; do \
	    (cd $$d/out/$(3) && lake env lean -M4096 $(CURDIR)/bridges/ethlib/$(4)/$$types.lean); done; done
endef

# A theorem of the vault that is no `Upholds` of its entry has to be refused.
define ethlib_no_invariant
	cd tests/router/vault/out/$(1) && sed 's/open_upheld/locks/g' EthlibInvariant.lean > Refused.lean
	cd tests/router/vault/out/$(1) && ! lake env lean -M4096 Refused.lean > refused.log 2>&1
	grep -q 'has to end in Tarn.Tx.Upholds ok I Safe.dispatch' tests/router/vault/out/$(1)/refused.log
endef

check-ethlib: build
	for p in deployer permit outline; do $(MAKE) -C tests/$$p regen || exit 1; done
	cd tests/permit && ../../target/release/tarn audit --ethlib=assume
	$(call ethlib_audit,$(ETHLIB_AUDITS),,ethlib,audit)
	$(if $(findstring open_upheld,$(ETHLIB_AUDITS)),$(call ethlib_no_invariant,ethlib))
	$(CLI_TEST) --test project -- --ignored --test-threads=1 ethlib_invariant
	cd tests/erc20 && ! ../../target/release/tarn audit --ethlib 0x00 > out/ethlib.log 2>&1
	grep -q 'runtime mismatch at byte 0' tests/erc20/out/ethlib.log

# Both forks have a package of their own, so neither audit undoes the other.
check-ethlib-glamsterdam: build
	for p in deployer permit outline pool; do $(MAKE) -C tests/$$p regen || exit 1; done
	cd tests/permit && ../../target/release/tarn audit --ethlib=assume --fork glamsterdam
	$(call ethlib_audit,$(ETHLIB_AUDITS) tests/pool:Pool,--fork glamsterdam,ethlib-glamsterdam,audit/glamsterdam)
	$(if $(findstring open_upheld,$(ETHLIB_AUDITS)),$(call ethlib_no_invariant,ethlib-glamsterdam))
	$(MAKE) check-ethlib-shared
	cd tests/erc20 && ! ../../target/release/tarn audit --ethlib --fork glamsterdam 0x00 > out/ethlib.log 2>&1
	grep -q 'runtime mismatch at byte 0' tests/erc20/out/ethlib.log

# The pool once more, built for size: shared parts that return through the
# stack, words behind the code and no closed call. Its types are the same.
# The build for gas is put back however this ends.
check-ethlib-shared: build
	trap 'code=$$?; trap - EXIT; $(MAKE) -C tests/pool regen || code=1; exit $$code' EXIT; trap 'exit 1' HUP INT TERM; \
	$(MAKE) check-ethlib-shared-audit

.PHONY: check-ethlib-shared-audit
check-ethlib-shared-audit:
	cd tests/pool && ../../target/release/tarn build --runs 2000 --opt size
	$(call ethlib_audit,tests/pool:Pool,--fork glamsterdam,ethlib-glamsterdam,audit/glamsterdam)
	grep -q 'flowCode labels false _root_.Verified.code (makes := false) (calls := false) = true' \
	  tests/pool/out/ethlib-glamsterdam/EthlibAudit.lean

check-ethlib-mutants: build
	cd tests/permit && ../../bridges/ethlib/audit/mutants.sh

check-ethlib-morpho: build
	$(call ethlib_audit,benchmarks/morpho-blue:Morpho:Spec.MorphoSpec.solid_upheld,,ethlib,audit)

check-ethlib-morpho-glamsterdam: build
	$(call ethlib_audit,benchmarks/morpho-blue:Morpho:Spec.MorphoSpec.solid_upheld,--fork glamsterdam,ethlib-glamsterdam,audit/glamsterdam)

# The modules by name are those that no root of the two libraries imports.
lean:
	cd formal && lake build Tarn Test +Tarn.Tx.Generate +Tarn.Tx.Constructor \
	  +Tarn.Tx.Build +Tarn.Tx.Std +Tarn.Tx.Countdown +Tarn.Tx.Timer +Test.Tx.Measure

# The opcodes `tarn pack` reads a code by are the model's.
opcodes: build lean
	./target/release/tarn opcodes > target/opcodes.txt
	cd formal && lake env lean --run scripts/Opcodes.lean | diff ../target/opcodes.txt -

rules: build test lean opcodes
	@$(MAKE) -j$(CHECK_JOBS) $(addprefix check@,$(TESTS))

# Each fixture owns its Lake package. Build shared tools before the queue.
prepare: build test lean opcodes

check: prepare
	@$(MAKE) -j$(CHECK_JOBS) $(addprefix check@,$(QUEUE))

# `prepare` and `check` where the Rust tests run elsewhere. The test programs
# are still built first, since several of the queue run them.
prepare-queue: build test-programs lean opcodes

check-queue: prepare-queue
	@$(MAKE) -j$(CHECK_JOBS) $(addprefix check@,$(QUEUE))

$(SHARD_GOALS): check-shard-%: prepare-queue
	@$(MAKE) -j$(CHECK_JOBS) $(addprefix check@,$(filter $(SHARD_$(shell echo $* | tr a-z- A-Z_)),$(QUEUE)))

check-shard-tx-a: check-shard-tx-a1 check-shard-tx-a2
check-shard-tx-b: check-shard-tx-b1 check-shard-tx-b2

check-shards:
	@twice="$$(printf '%s\n' $(SHARDED) | sort | uniq -d | xargs)"; \
	missing="$(strip $(filter-out $(SHARDED),$(ALL) $(GOALS)))"; \
	unknown="$(strip $(filter-out $(ALL) $(GOALS),$(SHARDED)))"; \
	if [ -n "$$twice$$missing$$unknown" ]; then \
	  echo "in no shard: $$missing"; echo "in two shards or twice in one: $$twice"; \
	  echo "in a shard and not in the queue: $$unknown"; exit 1; \
	fi
	@test $(words $(ROOT_TESTS)) = "$$(grep -c '^\[\[test\]\]' Cargo.toml)" \
	  || { echo "test-ci-units does not see every [[test]] of Cargo.toml"; exit 1; }
	@echo "$(words $(SHARDED)) entries in six shards, $(words $(sort $(ALL) $(GOALS))) in the queue"

list-shards:
	@printf 'tx_a1 %s\n' $(SHARD_TX_A1)
	@printf 'tx_a2 %s\n' $(SHARD_TX_A2)
	@printf 'tx_b1 %s\n' $(SHARD_TX_B1)
	@printf 'tx_b2 %s\n' $(SHARD_TX_B2)
	@printf 'runtime %s\n' $(SHARD_RUNTIME)
	@printf 'fixtures %s\n' $(SHARD_FIXTURES)

check-tx: build lean
	@$(MAKE) -j$(CHECK_JOBS) $(addprefix check@,$(filter $(TX_TESTS),$(QUEUE)))
	@$(MAKE) check-tx-gas
	@$(MAKE) check-scout

check-scout:
	cargo test --release --test corpus -- --ignored --nocapture

check-tx-gas:
	cargo run --release -p evmrun --example txgas -- --against docs/design/tx-gas.md

check-morpho: build lean
	$(MAKE) -C benchmarks/morpho-blue check

# One code: a router and facets would have no refinement for EthLib. Its first
# layout is over the limit, and the one with a region is half of that.
check-morpho-code: build lean
	cd benchmarks/morpho-blue && ../../target/release/tarn build --no-verify
	test ! -f benchmarks/morpho-blue/out/facets.json
	! grep -q '^  .split. scout' benchmarks/morpho-blue/out/Witness.trace
	cd benchmarks/morpho-blue/src && lake env lean --run Export.lean > ../out/storage.lock.json
	cd benchmarks/morpho-blue && diff -u storage.lock.json out/storage.lock.json

check-morpho-proof:
	cd benchmarks/morpho-blue && ../../target/release/tarn build --proof-only
	cd benchmarks/morpho-blue/src && lake build +Spec

check-safe: build lean
	$(MAKE) -C benchmarks/safe check

check-seaport: build lean
	$(MAKE) -C benchmarks/seaport check

audit-seaport: build lean
	$(MAKE) -C benchmarks/seaport audit

check-desk: build lean
	$(MAKE) -C tests/desk check

check-univ3: build lean
	$(MAKE) -C benchmarks/uniswap-v3 check

check-univ3-code: build lean
	cd benchmarks/uniswap-v3 && ../../target/release/tarn build --no-verify

check-univ3-proof:
	cd benchmarks/uniswap-v3 && ../../target/release/tarn build --proof-only
	cd benchmarks/uniswap-v3/src && lake build +Spec

check-solady: build lean
	$(MAKE) -C benchmarks/solady check

.PHONY: check-smith smith-ledger smith-show
SMITH_TEST = cargo test --release --test smith -- --ignored --nocapture
check-smith: build lean
	$(SMITH_TEST) every_case_ends_as_the_ledger_says

smith-ledger: build lean
	$(SMITH_TEST) record

smith-show: build lean
	SMITH="$(SMITH)" $(SMITH_TEST) show

# What a failed log says: a panic with what follows it, the other lines
# that name an error, then the end. Tests that expect errors print some too.
report = echo "failed in $(1), the errors in $(2):"; \
  grep -nE -A8 "panicked at" $(2) | cut -c1-400 | tail -60; \
  grep -nE "FAILED|timed out|did not finish|error(\\[|:)|No such file|[Kk]illed|\\*\\*\\* " $(2) | cut -c1-400 | tail -40; \
  echo "the end of $(2):"; tail -80 $(2)

# Fail the queue if a proof refusal made a project choose a costlier layout.
not_cheapest := Not the cheapest layout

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
	@TARN_STRICT_TRIALS=1 $(MAKE) -j1 $(queued) > target/check/$(subst /,-,$*).log 2>&1 \
	  && ! grep -n "$(not_cheapest)" target/check/$(subst /,-,$*).log \
	  || { $(call report,$*,target/check/$(subst /,-,$*).log); exit 1; }
	@echo "$*: check passed"
endif

# A directory whose Lake package requires another's by a path is checked
# after that one: two builds of one package at once may each write its files.
requires = $(patsubst $(CURDIR)/%/src,%,$(abspath $(addprefix $(1)/src/,$(if $(wildcard $(1)/src/lakefile.toml),$(shell sed -n 's/^path *= *"\(.*\)"/\1/p' $(1)/src/lakefile.toml)))))
$(foreach d,$(ALL),$(eval check@$(d): $(addprefix check@,$(filter $(ALL),$(call requires,$(d))))))

# This one exports what the checks of ten others built.
check@tests/foundry: $(addprefix check@,$(FOUNDRY_READS))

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

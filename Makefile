# build   the optimizer, the EVM runner and the example crates.
# test    Rust unit tests.
# lean    the checker and its soundness proof.
# rules   test, lean, then the check of every kernel under tests/: those
#         written to take a rule of the checker or a path of the optimizer.
# check   rules, then every example's own check.
# heldout check in each directory held out that has a Makefile; not part
#         of check.
# rerun   every graph laid out again by the optimizer as it is, each by
#         the lines of its directory's `regen` that run `adder lean`, and
#         any artifact that differs said. Needs the graphs a `regen` left
#         under `out/`. A directory with no such line has nothing the
#         optimizer lays out (`tests/meaning`). About half an hour;
#         `DIRS="tests/do tests/hash"` for some. Not part of check.

EXAMPLES := $(wildcard examples/*)
TESTS    := $(wildcard tests/*)
HELDOUT  := $(patsubst %/Makefile,%,$(wildcard .context/heldout/*/Makefile))

.PHONY: build test lean rules check heldout rerun

build:
	cargo build --release --workspace

test:
	cargo test --release --workspace

lean:
	cd formal && lake build

# The opcodes `adder pack` reads a code by are the model's.
rules: build test lean
	./target/release/adder opcodes > target/opcodes.txt
	cd formal && lake env lean --run Opcodes.lean | diff ../target/opcodes.txt -
	for dir in $(TESTS); do $(MAKE) -C $$dir check || exit 1; done

check: rules
	for dir in $(EXAMPLES); do $(MAKE) -C $$dir check || exit 1; done

heldout: build
	for dir in $(HELDOUT); do $(MAKE) -C $$dir check || exit 1; done

# The lines are read from each Makefile, so a kernel added to a `regen`
# is rerun here with the options it is built with. An artifact that is
# new, not yet committed, is none that differs.
rerun: build
	@for dir in $(or $(DIRS),$(TESTS) $(EXAMPLES)); do \
	  $(MAKE) -n -C $$dir regen 2>/dev/null | sed -e ':a' -e '/\$$/N; s/\\n//; ta' \
	    | grep -E 'adder lean|^rm -f artifacts/' > target/rerun.sh; \
	  echo "$$dir: $$(grep -c 'adder lean' target/rerun.sh) lines of the optimizer"; \
	  (cd $$dir && sh -e $(CURDIR)/target/rerun.sh > $(CURDIR)/target/rerun.out 2>&1) \
	    || { echo "failed in $$dir:"; tail -3 target/rerun.out; exit 1; }; \
	done
	@if git status --short -- $(or $(DIRS),$(TESTS) $(EXAMPLES)) | grep -E '^.[MD] .*artifacts/'; \
	  then echo "an artifact differs"; exit 1; else echo "every artifact is rebuilt byte for byte"; fi

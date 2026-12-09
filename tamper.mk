# `make tamper` in a directory, run again only where what it reads has
# changed. Each directory's Makefile includes this file and names its
# recipe `tamper-run`: the mutants written and each refused, as before.
#
# What a run reads is hashed, name and contents: the artifacts; every Lean
# file, toolchain and lake file of the package and of each package its
# lakefile requires by a path, the library and its `Gen` among them, less
# what lake built; the mutants as the last run wrote them; the directory's
# Makefile and this file. `out/tamper.sum` holds the hash, written after a
# run in which every mutant was refused and removed before one starts.
# `tamper` runs `tamper-run` unless the hash now is the one held, so a
# change to any of those, or a mutant edited or removed, runs it all again;
# a file only touched does not. Nothing is tracked finer than a package:
# a library file no artifact here imports runs it again too.
#
# `make tamper-run` runs it whatever the hash. Not read, and so not seen: a
# lean or lake binary replaced under the same toolchain name.

TAMPER_PACKAGES = formal $(addprefix formal/,$(shell sed -n 's/^path *= *"\(.*\)"/\1/p' formal/lakefile.toml))
TAMPER_READ = { find $(TAMPER_PACKAGES) -type f \( -name '*.lean' -o -name lean-toolchain -o -name lakefile.toml -o -name lake-manifest.json \) \
	  -not -path '*/.lake/*' -print0; find artifacts -type f -print0; printf '%s\0' Makefile $(ROOT)/tamper.mk; } \
	| LC_ALL=C sort -z | xargs -0 shasum -a 256 | shasum -a 256

.PHONY: tamper tamper-run

tamper: lean
	@if [ -f out/tamper.sum ] && [ "$$($(TAMPER_READ))" = "$$(cat out/tamper.sum)" ]; then \
	  echo "tamper: nothing it reads has changed since every mutant was refused"; \
	else \
	  rm -f out/tamper.sum && $(MAKE) tamper-run && mkdir -p out && $(TAMPER_READ) > out/tamper.sum; \
	fi

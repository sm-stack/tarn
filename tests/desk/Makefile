# check   the build, which has to split at the limit of a deployed code with
#         nothing set in its environment, the proofs, the exported library under
#         Foundry and `tarn audit`. Slow, and so not part of the `make check` at
#         the root: README.md has the times.
TARN := ../../target/release/tarn

.PHONY: check
check:
	mkdir -p out
	$(TARN) build > out/build.log 2>&1 || { tail -n 40 out/build.log; exit 1; }
	grep "\[facets\]" out/build.log
	test -f out/facets.json
	$(TARN) test
	$(TARN) audit > out/audit.log 2>&1 || { cat out/audit.log; exit 1; }
	! grep "In one process" out/audit.log
	tail -n 12 out/audit.log

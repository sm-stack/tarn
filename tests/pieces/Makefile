# check   the build, the theorems and Negative, those of marked too, the build of
#         crowded, and the three runtimes in revm.
# audit   check, then `tarn audit` of each.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen marked crowded audit

check: regen marked crowded
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test pieces -- --ignored

regen:
	$(TARN) build --runs $(RUNS)

marked:
	cd marked && ../$(TARN) build --runs $(RUNS)
	cd marked/formal && lake build +Negative

# The words of its loop leave the stack in no schedule but the one that keeps the
# fewest, so a build without that schedule has no layout.
crowded:
	cd crowded && ../$(TARN) build --runs $(RUNS)
	grep -q 'with the fewest words at a time: [0-9]* B' crowded/out/Witness.trace

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd marked && ../$(TARN) audit
	cd crowded && ../$(TARN) audit

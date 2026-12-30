# check   the build, the theorems and Negative, those of marked, words, kept and lengths
#         too, the build of crowded, and the six runtimes in revm.
# audit   check, then `tarn audit` of each.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen marked words crowded kept lengths audit

check: regen marked words crowded kept lengths
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test pieces -- --ignored

regen:
	$(TARN) build --runs $(RUNS)

marked:
	cd marked && ../$(TARN) build --runs $(RUNS)
	cd marked/formal && lake build +Negative

words:
	cd words && ../$(TARN) build --runs $(RUNS)
	cd words/formal && lake build +Negative

# The words of its loop leave the stack in no schedule but the one that keeps the
# fewest, so a build without that schedule has no layout.
crowded:
	cd crowded && ../$(TARN) build --runs $(RUNS)
	grep -q 'with the fewest words at a time: [0-9]* B' crowded/out/Witness.trace

# No word of its loop has a place until the list starts higher, and the log says so.
kept:
	cd kept && ../$(TARN) build --runs $(RUNS)
	grep -q '\[room\] the buffers start at' kept/out/Witness.trace
	cd kept/formal && lake build +Negative

# A length and its test are two nodes of the source each.
lengths:
	cd lengths && ../$(TARN) build --runs $(RUNS)
	cd lengths/formal && lake build +Negative

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd marked && ../$(TARN) audit
	cd words && ../$(TARN) audit
	cd crowded && ../$(TARN) audit
	cd kept && ../$(TARN) audit
	cd lengths && ../$(TARN) audit

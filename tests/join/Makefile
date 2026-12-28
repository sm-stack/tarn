# check   the build with the key `join_after`, the theorems, Negative, the
#         witness checked in parts and over three modules, the build of turns and
#         both runtimes in revm.
# audit   check, then `tarn audit` of each.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen turns audit

check: regen turns
	cd formal && lake build +Negative +Wrong
	cd formal && lake env lean ../Parts.lean
	cd formal && lake env lean ../Resumed.lean
	cd ../.. && cargo test --offline --release -p evmrun --test join -- --ignored

regen:
	$(TARN) build --runs $(RUNS)

# No order of the stack is enough for its loop. The log has to say that single
# stretches went through memory. The bound fails for a layout with every word there.
turns:
	cd turns && ../$(TARN) build --runs $(RUNS)
	grep -q 'the deepest words through memory' turns/out/Witness.trace
	test `wc -c < turns/out/Witness.hex` -lt 2000

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd turns && ../$(TARN) audit

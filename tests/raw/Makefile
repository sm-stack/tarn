# check   the build, the theorems, Negative, what the summary and the claim of
#         encodedCall say of the two raw methods, and the runtime in revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen audit

check: regen
	cd formal && lake build +Negative
	test "$$($(TARN) audit --summary | grep -c ", no argument decoded")" = 2
	$(TARN) audit --claim Statements.Verified.encodedCall > out/claim.txt
	test "$$(grep -c "none decoded" out/claim.txt)" = 1
	grep -q " 0x1b1207b5, 0x7378db85: none decoded" out/claim.txt
	cd ../.. && cargo test --offline --release -p evmrun --test raw -- --ignored

regen:
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit

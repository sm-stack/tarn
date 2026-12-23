# check   the build and its theorems, Spec.lean, and the Foundry tests of the
#         export. The root Makefile runs it.
# audit   check, then `tarn audit` of the runtime.
TARN := ../../target/release/tarn

.PHONY: check audit

check:
	$(TARN) build
	$(TARN) verify
	cd formal && lake build +Spec
	$(TARN) inspect --claim Spec.VaultSpec.redeem_open --strict-axioms
	$(TARN) export --sol
	forge test

audit: check
	$(TARN) inspect
	$(TARN) audit

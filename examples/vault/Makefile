# check   the commands of the tutorial in docs/user-guide.md, as they stand
#         there: the build, its theorems and their audit, the Foundry tests of
#         the export and Spec.lean. The root Makefile runs it.

.PHONY: check commands

# The make of macOS looks for a command on the path that it was started with.
check:
	@PATH="$(abspath ../../target/release):$$PATH" $(MAKE) commands

commands:
	tarn check
	tarn ship
	tarn export --sol && forge test
	(cd formal && lake build +Spec)
	tarn inspect --claim Spec.VaultSpec.redeem_open --strict-axioms

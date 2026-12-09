# Kernels of `Kernel.lean`'s language written by hand, each beside the
# ordinary function it is to mean: a test of that meaning, not an example.
# Nothing is compiled from them, so there is no code, no tamper and no gas.
#
# check   the Lean file: each kernel's outcomes on sample calls are the
#         function's, by `decide`, and `asksAll` takes the four and refuses
#         them without their questions.

.PHONY: check lean

check: lean

lean:
	cd formal && lake build

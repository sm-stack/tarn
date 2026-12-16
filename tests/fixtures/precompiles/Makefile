ADDER := $(abspath ../../../target/release/adder)
PROJECTS := bn254Add bn254Mul modexp blake2f kzgPointEval bls12G1Add bls12G2Add bls12G1Msm bls12G2Msm bls12MapFpToG1 bls12MapFp2ToG2 identity memory pairWords powerWords groth bls ripemd .

.PHONY: check
check:
	@set -e; for p in $(PROJECTS); do (cd $$p && $(ADDER) test && $(ADDER) build -j 2 && $(ADDER) verify -j 2 && $(ADDER) audit -j 2); done
	forge test

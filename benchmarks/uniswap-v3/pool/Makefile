# sources    Copy the shared math into this project's src/ tree.
# check      Build and prove the bundle, then check the spec, hashes and storage.
# digest     Compare the built hex files with proved.sha256 and README.md.
# record     Refresh the hashes after a successful proof. Remeasure the gas
#            and update README.md before running compare or gas.
# compare    Compare calls against B1. Requires make reference in the parent.
# gas        Build the Solidity baselines and measure all five deployments.
# audit      Replay the proof, report all four claims and replay Spec.
TARN := ../../../target/release/tarn

.PHONY: sources check digest record compare gas audit

sources:
	@mkdir -p src/V3
	@cp ../src/FullMath.lean src/
	@cp ../src/V3/*.lean src/V3/

check: sources
	$(TARN) build
	cd src && lake build +Spec
	@$(MAKE) --no-print-directory digest
	cd src && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

digest:
	@test -s proved.sha256 || { echo "No code was proved yet: make record proves it and writes proved.sha256"; exit 1; }
	@shasum -a 256 -c --quiet proved.sha256 || { echo "out/ is not the code that was proved. Run make check"; exit 1; }
	@while read -r hash file; do grep -qF "$$hash" README.md || \
	  { echo "README.md has the figures of another $$file than proved.sha256"; exit 1; }; done < proved.sha256

record: sources
	$(TARN) build
	cd src && lake build +Spec
	shasum -a 256 out/Witness.hex out/Facet*.hex out/Creation.hex > proved.sha256

compare: digest
	forge test --match-path "test/upstream/Pool.t.sol" -vv

gas: digest
	$(MAKE) -C .. reference RUNS="200 2000 999999"
	forge test --match-path "test/upstream/Gas.t.sol" -vv

CLAIMS := $(addprefix Spec.PoolSpec.runtime_,guarded initialize_once owner_only slot0)

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	$(TARN) audit --strict-axioms $(addprefix --claim ,$(CLAIMS))
	cd src && lake env leanchecker --fresh Spec

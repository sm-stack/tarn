# The low limits exercise placement on small, kernel-checked programs.
TARN := ../../../target/release/tarn

PROBES := scratch fills hashes forks results

.NOTPARALLEL:
.PHONY: check steps nested accounts $(PROBES)
check: steps nested accounts $(PROBES)
	cd ../.. && cargo run --offline --release -p bench -- stress --check
	cd ../.. && cargo test --offline --release -p evmrun --test steps -- --ignored

steps:
	cd steps && TARN_SPLIT_LIMIT=260 $(TARN) build --no-verify --fast
	grep -F '[effects] 1 bodies, 8 calls' steps/out/Witness.trace
	test -s steps/out/Witness.gas
	cd steps && TARN_SPLIT_LIMIT=260 $(TARN) build --proof-only
	cd steps/src && lake env lean ../../refuse/Steps.lean

nested:
	cd nested && TARN_SPLIT_LIMIT=390 $(TARN) build --no-verify --fast
	grep -F '[effects] 3 bodies, 8 calls' nested/out/Witness.trace
	cd nested && TARN_SPLIT_LIMIT=390 $(TARN) build --proof-only
	cd nested/src && lake env lean ../../refuse/Inner.lean

accounts:
	cd accounts && TARN_SPLIT_LIMIT=361 $(TARN) build --no-verify --fast
	test -s accounts/out/Witness.sites
	grep -E '^array .* [0-9]+:[0-9]+ ' accounts/out/Witness.satellites > /dev/null
	cd accounts && TARN_SPLIT_LIMIT=361 $(TARN) build --proof-only
	cd accounts/src && lake env lean ../../refuse/Child.lean
	cd accounts && $(TARN) lean out/Witness.graph out Reference --verify-ir --unify 0 --fast 1 --zero-offset 16777215

scratch: LIMIT := 690
fills: LIMIT := 650
hashes: LIMIT := 300
forks: LIMIT := 260
results: LIMIT := 320

$(PROBES):
	cd $@ && TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) build --no-verify --fast --strict-trials
	grep -E '^  \[effects\] [1-9][0-9]* bodies, ([2-9]|[1-9][0-9]+) calls' $@/out/Witness.trace
	if [ "$@" = results ]; then grep -E '^FN [0-9]+ [0-9]+ [0-9]+ 1$$' results/out/Witness.plan; fi
	if [ "$@" = scratch ]; then grep -F '[unit] room for' scratch/out/Witness.trace; fi
	cd $@ && TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) build --proof-only --strict-trials

# L0. Two PUSH1 arguments, distinct return sites and a shared loop entry.
.PHONY: l0 multiplier tripcount
l0: multiplier tripcount
multiplier: FIRST := 07
multiplier: SECOND := 0b
tripcount: FIRST := 1d
tripcount: SECOND := 1f
multiplier tripcount:
	cd $@ && TARN_SPLIT_LIMIT=130 $(TARN) build --no-verify --fast --strict-trials
	grep -F '[effects] 1 bodies, 2 calls' $@/out/Witness.trace
	grep -q '60$(FIRST)61....61\(....\)565b60$(SECOND)61....61\156' $@/out/Witness.hex
	cd $@ && TARN_SPLIT_LIMIT=130 $(TARN) build --proof-only --strict-trials

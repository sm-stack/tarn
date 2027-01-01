# The low limits exercise placement on small, kernel-checked programs.
TARN := ../../../target/release/tarn

PROBES := scratch fills hashes forks results condition

.NOTPARALLEL:
.PHONY: check steps nested accounts reads tables countdown branches flowtable borrow $(PROBES)
check: steps nested accounts reads tables countdown branches flowtable borrow $(PROBES)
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

reads:
	cd reads && TARN_SPLIT_LIMIT=130 $(TARN) build --no-verify --fast
	grep -F '[local] 1 bodies, 2 calls' reads/out/Witness.trace
	grep '^read ' reads/out/Witness.local
	grep '^size' reads/out/Witness.local
	grep '^W 0' reads/out/Witness.local
	# Only the second dynamic load sees the last byte. Both calls add the length.
	../../target/release/evmrun call reads/out/Witness.hex "$$(printf '%074x' 1)" | grep -F "ret=$$(printf '%064x' 75) "
	cd reads && TARN_SPLIT_LIMIT=130 $(TARN) build --proof-only

branches:
	cd branches && $(TARN) build --no-verify --fast
	test "$$(grep -c '^effect Select ' branches/out/Witness.graph)" = 4
	! grep -Ei '^U (dead|beef|1111|2222|3333)$$' branches/out/Witness.graph
	! grep -Ei '61(dead|beef|1111|2222|3333)' branches/out/Witness.hex
	../../target/release/evmrun call branches/out/Witness.hex '' | grep -F "ret=$$(printf '%064x' 17) "
	../../target/release/evmrun call branches/out/Witness.hex "$$(printf '%064x' 1)" | grep -F "ret=$$(printf '%064x' 23) "
	../../target/release/evmrun call branches/out/Witness.hex "$$(printf '%064x' 3)" | grep -F "ret=$$(printf '%064x' 28) "
	../../target/release/evmrun call branches/out/Witness.hex "$$(printf '%064x' 4)" | grep -F "ret=$$(printf '%064x' 35) "
	cd branches && $(TARN) build --proof-only

borrow:
	cd borrow && $(TARN) build --no-verify --fast
	grep '^effect HashOver ' borrow/out/Witness.graph
	# With multiplier one, the seed and x2 each add 37 to keccak256 of 64 zero bytes.
	../../target/release/evmrun call borrow/out/Witness.hex "$$(printf '%064x%064x%064x%064x' 37 1 2 2)" | \
		grep -F "ret=$$(printf '%064x' 0)ad3228b676f7d3cd4284a5443f17f1962b36e491b30a40b2405849e597ba5fff "
	cd borrow && $(TARN) build --proof-only

flowtable:
	cd flowtable && $(TARN) build --no-verify --fast
	grep '^effect Data(3,5,7,11,13,0) ' flowtable/out/Witness.graph
	grep '^wmod ' flowtable/out/Witness.graph
	../../target/release/evmrun call flowtable/out/Witness.hex '' | grep -F "ret=$$(printf '%064x' 39) "
	../../target/release/evmrun prof flowtable/out/Witness.hex cd: | grep -E ' CODECOPY +n=1 '
	cd flowtable && $(TARN) build --proof-only

countdown:
	cd countdown && $(TARN) build --no-verify --fast
	../../target/release/evmrun call countdown/out/Witness.hex '' | grep -F "ret=$$(printf '%064x%064x%064x' 2 5 0) "
	../../target/release/evmrun call countdown/out/Witness.hex "$$(printf '%064x' 3)" | grep -F "ret=$$(printf '%064x%064x%064x' 2 1 7) "
	cd countdown && $(TARN) build --proof-only

tables:
	cd tables && TARN_SPLIT_LIMIT=220 $(TARN) build --no-verify --fast
	test -s tables/out/Witness.packed
	cd tables && sat="0x$$(jq -r '.satellites[0].address' out/bundle.json)=out/sat_0.hex" && \
		../../../target/release/evmrun call out/tables.hex '' "$$sat" | grep -F "ret=$$(printf '%064x' 481) " && \
		../../../target/release/evmrun prof out/tables.hex cd: "$$sat" > out/profile
	grep -E ' EXTCODECOPY +n=1 ' tables/out/profile
	grep -E ' CODECOPY +n=65 ' tables/out/profile
	cd tables && TARN_SPLIT_LIMIT=220 $(TARN) build --proof-only

scratch: LIMIT := 680
fills: LIMIT := 650
hashes: LIMIT := 300
forks: LIMIT := 260
results condition: LIMIT := 320

$(PROBES):
	cd $@ && TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) build --no-verify --fast --strict-trials
	grep -E '^  \[effects\] [1-9][0-9]* bodies, ([2-9]|[1-9][0-9]+) calls' $@/out/Witness.trace
	if [ "$@" = results ] || [ "$@" = condition ]; then grep -E '^FN [0-9]+ [0-9]+ [0-9]+ 1$$' $@/out/Witness.plan; fi
	if [ "$@" = scratch ]; then grep -F '[unit] room for' scratch/out/Witness.trace; fi
	cd $@ && TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) build --proof-only --strict-trials

# check   the build for gas, then the one for size and its theorem, Negative,
#         the witness checked in parts, and both runtimes side by side in revm.
#         The same for meet, whose shared code has joins, and for depths,
#         whose copies lie at other depths of the stack, and for turns, whose
#         loops start with a JUMP into shared code.
# audit   check, then `tarn audit` of both runtimes.
RUNS ?= 200
TARN := ../../target/release/tarn

# The code of turns has 583 B, and 493 B with all shared. No chain has this limit.
TURNS := 493

.PHONY: check regen meet depths turns audit

check: regen meet depths turns
	cd formal && lake build +Negative
	cd formal && lake env lean ../Parts.lean
	cd ../.. && cargo test --offline --release -p evmrun --test outline -- --ignored

# The build for gas comes first: the other leaves its witness.
regen:
	$(TARN) build --runs $(RUNS) --opt gas --no-verify
	cp out/Witness.hex out/Gas.hex
	$(TARN) build --runs $(RUNS)

# A build that the checker refuses leaves the one for gas, and no sites. A
# region that it refuses leaves no Shared.
meet:
	cd meet && ../$(TARN) build --runs $(RUNS) --opt gas --no-verify
	cp meet/out/Witness.hex meet/out/Gas.hex
	cd meet && ../$(TARN) build --runs $(RUNS)
	test -f meet/out/Witness.sites
	test -f meet/out/Shared.region.graph
	cd meet/formal && lake build +Negative

# The limits are made up here, so the script that `tarn build` leaves is run by
# hand. Under 1,550 B it is enough to share what is alike. Under 1,100 B the
# code fits only with one body for all three copies. With an optimizer that
# says something wrong of that body the build has to end without it, which is
# the build for gas here, and a strict one has to fail. `make check` is strict.
FIT = cd depths/formal && env $(3) TARN=$(abspath $(TARN)) lake env lean --run .lake/TxExport.lean $(1) lean ../out/Witness.graph ../out Witness --verify-ir --runs $(RUNS) --byte-gas 1530 --fit $(2)

depths:
	cd depths && ../$(TARN) build --runs $(RUNS) --opt gas --no-verify
	cp depths/out/Witness.hex depths/out/Gas.hex
	$(call FIT,$(abspath $(TARN)),1550) > ../out/alike.log
	test -f depths/out/Witness.sites && test ! -f depths/out/Witness.unified
	cp depths/out/Witness.hex depths/out/Alike.hex
	if $(call FIT,$(abspath depths/unfollowed.sh),1100,TARN_STRICT_TRIALS=1) > ../out/strict.log 2>&1; then exit 1; fi
	grep -q "uncaught exception: the checker did not follow the shared code, and a strict build takes no other code" depths/out/strict.log
	$(call FIT,$(abspath depths/unfollowed.sh),1100,-u TARN_STRICT_TRIALS) > ../out/unfollowed.log
	grep -q "without bodies for copies laid out in different ways. The checker did not follow" depths/out/unfollowed.log
	test ! -f depths/out/Witness.unified && cmp depths/out/Witness.hex depths/out/Gas.hex
	$(call FIT,$(abspath $(TARN)),1100) > ../out/fit.log
	grep -q "over the limit of 1100 B. What a call that returns pays at most" depths/out/fit.log
	test -f depths/out/Witness.unified
	cp depths/out/Witness.lean depths/formal/Witness.lean
	cp depths/out/Witness.hex depths/formal/Witness.hex
	cd depths/formal && lake build +Statements

# Where the checker does not follow the shared code there are no sites.
turns:
	cd turns && ../$(TARN) build --runs $(RUNS) --opt gas --no-verify
	cp turns/out/Witness.hex turns/out/Gas.hex
	cd turns && TARN_SPLIT_LIMIT=$(TURNS) ../$(TARN) build --runs $(RUNS) > out/fit.log
	grep -q "over the limit of $(TURNS) B. What a call that returns pays at most" turns/out/fit.log
	test -f turns/out/Witness.sites

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd meet && ../$(TARN) audit
	cd turns && TARN_SPLIT_LIMIT=$(TURNS) ../$(TARN) audit

# check   the layout lock, the builds, the theorems, each Negative, and every
#         method, `receive` and selectors of no method in revm.
# audit   check, then `tarn audit` of the four runtimes and of a split contract.
RUNS ?= 2000
TARN := ../../target/release/tarn

# The table of ends is searched by halves too, or it shows nothing.
.PHONY: check layout regen ends last zero split audit

check: regen ends last zero split
	cd src && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test hybrid -- --ignored

layout:
	mkdir -p out
	cd src && lake build +Main +Tarn.Tx.Generate
	cd src && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

regen: layout
	$(TARN) build --runs $(RUNS)

ends:
	cd ends && ../$(TARN) build
	grep -q 'fork' ends/src/Witness.lean
	cd ends/src && lake build +Negative

# The same of a table whose last method goes several ways.
last:
	cd last && ../$(TARN) build
	grep -q 'fork' last/src/Witness.lean
	cd last/src && lake build +Negative

# And of one with a method whose selector is 0.
zero:
	cd zero && ../$(TARN) build
	grep -q 'fork' zero/src/Witness.lean
	cd zero/src && lake build +Negative

# A router with a facet, over a limit made up here. In the first build the method
# with the selector 0 is the first of the table and stays in the router. In the
# second it is inside the table and leaves with `mix`.
LIMIT := 430
INSIDE := out/inside
split:
	cd zero/split && TARN_SPLIT_LIMIT=$(LIMIT) ../../$(TARN) build > out.log && mv out.log out/split.log
	grep -q "Facet0 at .*: 0xb4bb58fb$$" zero/split/out/split.log
	rm -rf $(INSIDE) && mkdir -p $(INSIDE)/src
	sed "s/^wycpnbqcyf = 2/wycpnbqcyf = 1/; s/^mix = 1/mix = 2/" zero/split/Tarn.toml > $(INSIDE)/Tarn.toml
	sed "s/\[wycpnbqcyf, mix, fold\]/[mix, wycpnbqcyf, fold]/" zero/split/src/Main.lean > $(INSIDE)/src/Main.lean
	cp zero/split/src/Statements.lean zero/split/src/lean-toolchain $(INSIDE)/src/
	for f in lakefile.toml lake-manifest.json; do \
	  sed "s#\"[./]*/src\"#\"$(abspath ../../formal)\"#" zero/split/src/$$f > $(INSIDE)/src/$$f; done
	cd $(INSIDE) && TARN_SPLIT_LIMIT=$(LIMIT) $(abspath $(TARN)) build > out.log && mv out.log out/split.log
	grep -q "Facet0 at .*, 0x00000000$$" $(INSIDE)/out/split.log

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd ends && ../$(TARN) audit
	cd last && ../$(TARN) audit
	cd zero && ../$(TARN) audit
	cd zero/split && TARN_SPLIT_LIMIT=$(LIMIT) ../../$(TARN) audit

# check   the layout lock, the builds, the theorems, each Negative, and every
#         method, `receive` and selectors of no method in revm.
# audit   check, then `tarn audit` of the four runtimes and of a split contract.
RUNS ?= 2000
TARN := ../../target/release/tarn

# The table of ends is searched by halves too, or it shows nothing.
.PHONY: check layout regen ends last zero split audit

check: regen ends last zero split
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test hybrid -- --ignored

layout:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

regen: layout
	$(TARN) build --runs $(RUNS)

ends:
	cd ends && ../$(TARN) build
	grep -q 'fork' ends/formal/Witness.lean
	cd ends/formal && lake build +Negative

# The same of a table whose last method goes several ways.
last:
	cd last && ../$(TARN) build
	grep -q 'fork' last/formal/Witness.lean
	cd last/formal && lake build +Negative

# And of one with a method whose selector is 0.
zero:
	cd zero && ../$(TARN) build
	grep -q 'fork' zero/formal/Witness.lean
	cd zero/formal && lake build +Negative

# A router with a facet, over a limit made up here. In the first build the method
# with the selector 0 is the first of the table and stays in the router. In the
# second it is inside the table and leaves with `mix`.
LIMIT := 430
INSIDE := out/inside
split:
	cd zero/split && TARN_SPLIT_LIMIT=$(LIMIT) ../../$(TARN) build > out.log && mv out.log out/split.log
	grep -q "Facet0 at .*: 0xb4bb58fb$$" zero/split/out/split.log
	rm -rf $(INSIDE) && mkdir -p $(INSIDE)/formal
	sed "s/^wycpnbqcyf = 2/wycpnbqcyf = 1/; s/^mix = 1/mix = 2/" zero/split/Tarn.toml > $(INSIDE)/Tarn.toml
	sed "s/\[wycpnbqcyf, mix, fold\]/[mix, wycpnbqcyf, fold]/" zero/split/formal/Main.lean > $(INSIDE)/formal/Main.lean
	cp zero/split/formal/Statements.lean zero/split/formal/lean-toolchain $(INSIDE)/formal/
	for f in lakefile.toml lake-manifest.json; do \
	  sed "s#\"[./]*/formal\"#\"$(abspath ../../formal)\"#" zero/split/formal/$$f > $(INSIDE)/formal/$$f; done
	cd $(INSIDE) && TARN_SPLIT_LIMIT=$(LIMIT) $(abspath $(TARN)) build > out.log && mv out.log out/split.log
	grep -q "Facet0 at .*, 0x00000000$$" $(INSIDE)/out/split.log

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd ends && ../$(TARN) audit
	cd last && ../$(TARN) audit
	cd zero && ../$(TARN) audit
	cd zero/split && TARN_SPLIT_LIMIT=$(LIMIT) ../../$(TARN) audit

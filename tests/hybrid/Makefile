# check   the layout lock, the builds, the theorems, each Negative, and every
#         method, `receive` and selectors of no method in revm.
# audit   check, then `tarn audit` of the four runtimes.
RUNS ?= 2000
TARN := ../../target/release/tarn

# The table of ends is searched by halves too, or it shows nothing.
.PHONY: check layout regen ends last zero audit

check: regen ends last zero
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

audit: check
	$(TARN) audit --summary
	$(TARN) audit
	cd ends && ../$(TARN) audit
	cd last && ../$(TARN) audit
	cd zero && ../$(TARN) audit

# check   the layout lock, the build, the theorems with the arms named by
#         `tx_segments` itself, and Negative.
# scale   what each stage takes with the first 8, the first 16 and all 32
#         methods, under `out/scale`. Minutes long, and not part of check.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 2000
TARN := $(abspath ../../target/release/tarn)
TIME := /usr/bin/time $(if $(filter Darwin,$(shell uname)),-l,-v)

.PHONY: check layout regen audit scale scale@%

check: regen
	cd formal && lake build +Negative

layout:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

regen: layout
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit

scale:
	$(MAKE) scale@8
	$(MAKE) scale@16
	$(MAKE) scale@32

# A row of the table is a line of 8 methods, so its first lines are a smaller
# table. The last line kept closes the list.
scale@%:
	rm -rf out/scale/$* && mkdir -p out/scale/$*/formal
	cp Tarn.toml storage.lock.json out/scale/$*/
	cp formal/Export.lean formal/Statements.lean formal/lean-toolchain out/scale/$*/formal/
	awk -v rows=$$(($*/8)) '/^tx_dispatch/ {on=1; print; next} \
	  on && n<rows {n++; if (n==rows) {sub(/[],]*$$/,"]"); on=0; cut=1} print; next} \
	  cut && /^  / {next} {cut=0; print}' formal/Main.lean > out/scale/$*/formal/Main.lean
	for f in lakefile.toml lake-manifest.json; do \
	  sed 's#"\.\./\.\./\.\./formal"#"$(abspath ../../formal)"#' formal/$$f > out/scale/$*/formal/$$f; done
	cd out/scale/$*/formal && $(TIME) lake build +Main
	cd out/scale/$* && $(TIME) $(TARN) build --no-verify --runs $(RUNS)
	cd out/scale/$*/formal && $(TIME) lake build +Witness
	cd out/scale/$*/formal && $(TIME) lake build +Statements
	cd out/scale/$* && $(TIME) $(TARN) build --proof-only

# A factory and the wallet it makes. wallet/ is a Tx project with a
# constructor, and factory/ embeds the initcode that it builds to.
# check   for each: the layout lock, the build, the theorems, Spec and
#         Negative. The factory's copy of the initcode and the bridge's
#         copies of the witnesses have to be the same. Then both in revm.
# code    write that copy of the initcode again, after a change of wallet/.
# audit   check, then `tarn audit` of both.
RUNS ?= 2000
TARN := ../../../target/release/tarn
BRIDGE := ../../bridges/ethlib

.PHONY: check layout wallet code regen audit

check: regen
	cd wallet/formal && lake build +WalletSpec +Negative
	cd factory/formal && lake build +FactorySpec +Negative
	sed -E "s/^(namespace|end) Verified/\\1 WalletRun/" wallet/out/Witness.lean | cmp - $(BRIDGE)/WalletWitness.lean
	sed -E "s/^(namespace|end) Created/\\1 WalletMade/" wallet/out/Prologue.lean | cmp - $(BRIDGE)/WalletCreation.lean
	sed -E "s/^(namespace|end) Verified/\\1 FactoryRun/" factory/out/Witness.lean | cmp - $(BRIDGE)/FactoryWitness.lean
	cd ../.. && cargo test --offline --release -p evmrun --test factory -- --ignored

layout:
	mkdir -p wallet/out factory/out
	cd wallet/formal && lake build +Main +Tarn.Tx.Generate
	cd factory/formal && lake build +Main +Tarn.Tx.Generate
	cd wallet/formal && lake env lean --run Export.lean > ../out/storage.lock.json
	cd factory/formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u wallet/storage.lock.json wallet/out/storage.lock.json
	diff -u factory/storage.lock.json factory/out/storage.lock.json

wallet: layout
	cd wallet && $(TARN) build --runs $(RUNS)
	cd wallet && $(TARN) verify

code: wallet
	sh code.sh > factory/formal/WalletCode.lean

regen: wallet
	sh code.sh | cmp - factory/formal/WalletCode.lean
	cd factory && $(TARN) build --runs $(RUNS)
	cd factory && $(TARN) verify

audit: check
	cd wallet && $(TARN) inspect
	cd wallet && $(TARN) audit
	cd factory && $(TARN) inspect
	cd factory && $(TARN) audit

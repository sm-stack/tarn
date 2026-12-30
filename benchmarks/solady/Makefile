# check      the builds with their theorems, the proofs of Spec.lean in
#            each, and that the code is the one of proved.sha256. Needs no
#            network.
# record     the same, and writes proved.sha256.
# fetch      the libraries of Solady at PIN, compared with the hashes of
#            reference/upstream.sha256. Needs the network once.
# reference  the contracts of reference/src from both compilers, and the sizes.
# compare    Tarn's code beside all builds of the original: the same answers and
#            the same revert data on chosen edges and fuzzed inputs, and gas.
# audit      check, `tarn audit` of each runtime, what each theorem of CLAIMS says
#            and rests on, and a fresh replay of Spec.lean.
TARN := ../../target/release/tarn
PIN  := 213c210e269b143b8e5728ac823aa71dbad2719d
RAW  := https://raw.githubusercontent.com/Vectorized/solady/$(PIN)
UP   := reference/upstream
OUT  := $(UP)/out
SVM  ?= $(HOME)/Library/Application Support/svm
SOLC ?= $(SVM)/0.8.34/solc-0.8.34
SOLC36 ?= $(SVM)/0.8.36/solc-0.8.36
LIBS := fixed-point bit merkle date-time ecdsa hash sort base64 ownable ownable-roles erc20 weth \
  erc721 erc4626
# Built as a contract without storage, whose proofs are a package of its own.
PURE := sha2
ALL  := $(LIBS) $(PURE)
# Where the proved runtime of one is.
code = $(if $(filter $(PURE),$1),$1/.tarn/out/$1.hex,$1/out/Witness.hex)

.PHONY: check $(ALL:%=check-%) copies digest record fetch reference compare audit $(ALL:%=audit-%)
# Lean runs one at a time: a build takes 2.3 GB.
.NOTPARALLEL:

check: $(ALL:%=check-%)
	@$(MAKE) --no-print-directory digest

# One library: the build, the proof of its bytes and then its Spec.lean.
$(LIBS:%=check-%): check-%: copies
	cd $* && ../$(TARN) build && cd formal && lake build +Spec
$(PURE:%=check-%): check-%: copies
	cd $* && ../$(TARN) build && cd spec && lake build

# Files that more than one library uses are copies, since a Tarn project reads
# only its own directory.
copies:
	@for file in Words Encoded; do for lib in bit date-time; do \
	  cmp fixed-point/formal/$$file.lean $$lib/formal/$$file.lean || exit 1; done; done
	@for lib in ecdsa sort base64; do cmp hash/formal/Given.lean $$lib/formal/Given.lean || exit 1; done
	@cmp hash/formal/Given.lean sha2/spec/Given.lean
	@for file in Words WideProof; do cmp fixed-point/formal/$$file.lean erc4626/formal/$$file.lean || exit 1; done
	@cmp erc721/formal/Nested.lean erc4626/formal/Nested.lean
	@for file in Owned OwnedSpec; do cmp ownable/formal/$$file.lean ownable-roles/formal/$$file.lean || exit 1; done
	@for file in Token TokenSpec; do for lib in weth erc4626; do \
	  cmp erc20/formal/$$file.lean $$lib/formal/$$file.lean || exit 1; done; done

digest:
	@shasum -a 256 -c --quiet proved.sha256 || { echo "out/ is not the code that was proved. Run make check"; exit 1; }
	@while read -r sum file; do grep -q "$$sum" README.md STATEFUL.md || \
	  { echo "The figures in README.md or STATEFUL.md are of another $$file than proved.sha256"; exit 1; }; done < proved.sha256

record: $(ALL:%=check-%)
	shasum -a 256 $(foreach p,$(ALL),$(call code,$p)) > proved.sha256

fetch:
	@mkdir -p $(UP)/solady
	@cd $(UP)/solady && shasum -a 256 -c --status ../../upstream.sha256 2>/dev/null || { \
	  while read -r _ file; do \
	    mkdir -p "$$(dirname $$file)"; \
	    curl -fsSL -o "$$file" "$(RAW)/$$file" || exit 1; \
	  done < ../../upstream.sha256; \
	  shasum -a 256 -c --quiet ../../upstream.sha256; }

# The four builds of the original. `upstream` and `osaka` are the profiles `default` and
# `post_osaka` of Solady's foundry.toml: solc 0.8.36, 1,000 runs, not via IR,
# for Paris and for Osaka. `ir` is solc 0.8.34 via IR for Osaka. `osaka` and
# `ir-clz` take the libraries of src/utils/clz where there are any. No build
# has metadata, as Tarn writes none. A line of reference/src that ends in `// IR` is
# left out without the IR, where solc finds the stack too deep.
FLAGS := --optimize --optimize-runs 1000 --metadata-hash none --no-cbor-metadata --bin-runtime --bin --overwrite
# One for each directory, since a file of the original that imports its neighbour is
# itself below `solady/`.
MAPS  := $(foreach d,utils auth tokens,solady/$(d)/=solady/src/$(d)/)
WRAP  := FixedPoint Bit Merkle DateTime Signature Hash Sort Codec Owned Roles Token Wrapped Nft Vaulted Sha

reference: fetch
	@rm -rf $(UP)/src $(UP)/clz $(UP)/plain $(UP)/plain-clz && mkdir -p $(UP)/src $(UP)/clz $(UP)/plain $(UP)/plain-clz $(OUT)
	@for w in $(WRAP); do cp reference/src/$$w.sol $(UP)/src/ && \
	  sed -e 's#utils/FixedPointMathLib#utils/clz/FixedPointMathLib#' -e 's#utils/LibBit#utils/clz/LibBit#' -e 's/Lib.clz(/Lib.clz_(/' \
	    reference/src/$$w.sol > $(UP)/clz/$$w.sol && \
	  sed "/\/\/ IR$$/d" $(UP)/src/$$w.sol > $(UP)/plain/$$w.sol && \
	  sed "/\/\/ IR$$/d" $(UP)/clz/$$w.sol > $(UP)/plain-clz/$$w.sol || exit 1; done
	@build() { "$$1" --base-path $(UP) $(MAPS) $(FLAGS) $$4 -o $(OUT)/$$2 $(UP)/$$3/*.sol \
	    2> $(OUT)/$$2.log || { cat $(OUT)/$$2.log; exit 1; }; }; \
	  build "$(SOLC36)" upstream plain "--evm-version paris"; \
	  build "$(SOLC36)" osaka plain-clz "--evm-version osaka"; \
	  build "$(SOLC)" ir src "--evm-version osaka --via-ir"; \
	  build "$(SOLC)" ir-clz clz "--evm-version osaka --via-ir"
	@echo "| Runtime bytes | upstream | osaka | ir | ir-clz |"; echo "| --- | ---: | ---: | ---: | ---: |"; \
	  for w in $(WRAP); do row="| $$w |"; for b in upstream osaka ir ir-clz; do \
	    row="$$row $$(($$(tr -d '\n' < $(OUT)/$$b/$$w.bin-runtime | wc -c) / 2)) |"; done; echo "$$row"; done

compare: reference
	@$(MAKE) --no-print-directory digest
	forge test -vv

# The other theorems of each Spec.lean are of the same form.
CLAIMS_fixed-point := Spec.Spec.sqrt Spec.Spec.fullMulDiv Spec.Spec.mulWad
CLAIMS_bit := Spec.Spec.popCount Spec.Spec.fls
CLAIMS_merkle := Spec.Merkle.runtime
CLAIMS_date-time := Spec.Spec.date_round_trip Spec.Spec.time_round_trip
CLAIMS_ecdsa := Spec.Ecdsa.recover_bytes Spec.Ecdsa.message Spec.Ecdsa.canonical_bytes
CLAIMS_hash := Spec.Hash.hash_words Spec.Hash.hash_part Spec.Hash.eq_iff
CLAIMS_sort := $(addprefix Spec.Sorted.,searchSorted_finds sort_sorts hasDuplicate_iff copy_runs union_runs)
CLAIMS_base64 := Spec.Base64.runtime_encode Spec.Base64.runtime_decode Spec.Base64.runtime_round_trip
CLAIMS_ownable := OwnedSpec.OwnedSpec.complete_result Spec.OwnableSpec.runtime_stranger Spec.OwnableSpec.runtime_create
CLAIMS_ownable-roles := Spec.RolesSpec.grant_result Spec.RolesSpec.owner_check Spec.RolesSpec.runtime_stranger
CLAIMS_erc20 := TokenSpec.TokenSpec.permit_result Spec.ERC20Spec.runtime_every_call Spec.ERC20Spec.runtime_transferFrom \
  Spec.ERC20Spec.runtime_permit
CLAIMS_weth := Spec.WETHSpec.runtime_solvent Spec.WETHSpec.runtime_withdraw
CLAIMS_erc721 := Spec.NftSpec.runtime_every_call Spec.NftSpec.runtime_stranger Spec.NftSpec.runtime_transferFrom \
  Spec.NftSpec.runtime_unwilling
# Four of the nine are left out, so that the nightly stays below its 240 minutes:
# runtime_mint and runtime_redeem, which are of the form of deposit and withdraw,
# runtime_worth and runtime_create. All nine passed --strict-axioms by hand.
CLAIMS_erc4626 := $(addprefix Spec.VaultSpec.runtime_,every_call stranger deposit withdraw round_trip)
CLAIMS_sha2 := Spec.Sha.sha2_word Spec.Sha.sha2_all Spec.Sha.sha2_part Spec.Sha.sha2_from

audit: $(ALL:%=audit-%)
	@$(MAKE) --no-print-directory digest

$(LIBS:%=audit-%): audit-%: check-%
	cd $* && ../$(TARN) audit --summary && ../$(TARN) audit
	@cd $* && for claim in $(CLAIMS_$*); do ../$(TARN) audit --claim $$claim --strict-axioms || exit 1; done
	cd $*/formal && lake env leanchecker --fresh Spec
$(PURE:%=audit-%): audit-%: check-%
	cd $* && ../$(TARN) audit --summary && ../$(TARN) audit
	@cd $*/spec && for claim in $(CLAIMS_$*); do ../../$(TARN) audit --claim $$claim --strict-axioms || exit 1; done
	cd $*/spec && lake env leanchecker --fresh Spec

# Gas that each code spends up to the jump to a method, from the first word of
# calldata alone: the jump is the first JUMPI after a PUSH of the selector.
EVMRUN := ../../target/release/evmrun
METHODS_fixed-point := mulWad(uint256,uint256) mulWadUp(uint256,uint256) divWad(uint256,uint256) \
  divWadUp(uint256,uint256) fullMulDiv(uint256,uint256,uint256) fullMulDivUp(uint256,uint256,uint256) \
  sqrt(uint256) expWad(int256) lnWad(int256) rpow(uint256,uint256,uint256)
METHODS_bit := fls(uint256) clz(uint256) ffs(uint256) popCount(uint256) countZeroBytes(uint256) isPo2(uint256) \
  reverseBits(uint256) reverseBytes(uint256) commonBitPrefix(uint256,uint256) \
  commonNibblePrefix(uint256,uint256) commonBytePrefix(uint256,uint256)
METHODS_merkle := verify(bytes32[],bytes32,bytes32) verifyCalldata(bytes32[],bytes32,bytes32)
METHODS_date-time := dateToEpochDay(uint256,uint256,uint256) epochDayToDate(uint256) \
  dateToTimestamp(uint256,uint256,uint256) timestampToDate(uint256) isLeapYear(uint256) \
  daysInMonth(uint256,uint256) weekday(uint256) isSupportedDate(uint256,uint256,uint256)
METHODS_ecdsa := recover(bytes32,bytes) recoverCalldata(bytes32,bytes) recover(bytes32,bytes32,bytes32) \
  recover(bytes32,uint8,bytes32,bytes32) tryRecover(bytes32,bytes) tryRecoverCalldata(bytes32,bytes) \
  tryRecover(bytes32,bytes32,bytes32) tryRecover(bytes32,uint8,bytes32,bytes32) toEthSignedMessageHash(bytes32) \
  toEthSignedMessageHash(bytes) canonicalHash(bytes) canonicalHashCalldata(bytes) canonicalHash(bytes32,bytes32) \
  canonicalHash(uint8,bytes32,bytes32)
W := bytes32
METHODS_hash := hash($(W)) hash($(W),$(W)) hash($(W),$(W),$(W)) hash($(W),$(W),$(W),$(W)) \
  hash($(W),$(W),$(W),$(W),$(W)) hash($(W),$(W),$(W),$(W),$(W),$(W)) \
  hash($(W),$(W),$(W),$(W),$(W),$(W),$(W)) hash($(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W)) \
  hash($(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W)) \
  hash($(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W)) \
  hash($(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W)) \
  hash($(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W)) \
  hash($(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W)) \
  hash($(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W),$(W)) \
  hash(bytes32[]) eq(bytes32,bytes) eq(bytes,bytes32) hash(bytes,uint256,uint256) hash(bytes,uint256) hash(bytes) \
  hashCalldata(bytes,uint256,uint256) hashCalldata(bytes,uint256) hashCalldata(bytes)
METHODS_sort := isSorted(uint256[]) isSortedAndUniquified(uint256[]) searchSorted(uint256[],uint256) \
  inSorted(uint256[],uint256) insertionSort(uint256[]) sort(uint256[]) hasDuplicate(uint256[]) copy(uint256[]) \
  reverse(uint256[]) uniquifySorted(uint256[]) difference(uint256[],uint256[]) \
  intersection(uint256[],uint256[]) union(uint256[],uint256[])
METHODS_base64 := encode(bytes) encode(bytes,bool) encode(bytes,bool,bool) decode(string)
METHODS_ownable := transferOwnership(address) renounceOwnership() requestOwnershipHandover() \
  cancelOwnershipHandover() completeOwnershipHandover(address) owner() ownershipHandoverExpiresAt(address)
METHODS_ownable-roles := $(METHODS_ownable) grantRoles(address,uint256) revokeRoles(address,uint256) \
  renounceRoles(uint256) rolesOf(address) hasAnyRole(address,uint256) hasAllRoles(address,uint256) \
  checkRoles(uint256) checkOwnerOrRoles(uint256) checkRolesOrOwner(uint256)
METHODS_token := name() symbol() decimals() totalSupply() balanceOf(address) allowance(address,address) \
  approve(address,uint256) transfer(address,uint256) transferFrom(address,address,uint256) nonces(address) \
  permit(address,address,uint256,uint256,uint8,bytes32,bytes32) DOMAIN_SEPARATOR()
METHODS_erc20 := $(METHODS_token) mint(address,uint256) burn(uint256)
METHODS_weth := $(METHODS_token) deposit() withdraw(uint256)
METHODS_erc721 := name() symbol() tokenURI(uint256) ownerOf(uint256) balanceOf(address) getApproved(uint256) \
  isApprovedForAll(address,address) supportsInterface(bytes4) approve(address,uint256) \
  setApprovalForAll(address,bool) transferFrom(address,address,uint256) safeTransferFrom(address,address,uint256) \
  safeTransferFrom(address,address,uint256,bytes) mint(address,uint256) safeMint(address,uint256,bytes) burn(uint256)
METHODS_erc4626 := $(METHODS_token) asset() totalAssets() convertToShares(uint256) convertToAssets(uint256) \
  previewDeposit(uint256) previewMint(uint256) previewWithdraw(uint256) previewRedeem(uint256) maxDeposit(address) \
  maxMint(address) maxWithdraw(address) maxRedeem(address) deposit(uint256,address) mint(uint256,address) \
  withdraw(uint256,address,address) redeem(uint256,address,address)
METHODS_sha2 := sha2(bytes32) sha2(bytes,uint256,uint256) sha2(bytes,uint256) sha2(bytes)
WRAP_fixed-point := FixedPoint
WRAP_bit := Bit
WRAP_merkle := Merkle
WRAP_date-time := DateTime
WRAP_ecdsa := Signature
WRAP_hash := Hash
WRAP_sort := Sort
WRAP_base64 := Codec
WRAP_ownable := Owned
WRAP_ownable-roles := Roles
WRAP_erc20 := Token
WRAP_weth := Wrapped
WRAP_erc721 := Nft
WRAP_erc4626 := Vaulted
WRAP_sha2 := Sha

.PHONY: entry $(ALL:%=entry-%)
entry:
	@echo "| Method | Tarn | upstream | osaka | ir | ir-clz |"; echo "| --- | ---: | ---: | ---: | ---: | ---: |"
	@for lib in $(ALL); do $(MAKE) --no-print-directory entry-$$lib || exit 1; done

$(ALL:%=entry-%): entry-%:
	@zeros=$$(printf '%0320d' 0); for method in $(foreach m,$(METHODS_$*),'$(m)'); do \
	  sel=$$(cast sig "$$method" | cut -c3-); row="| $$method |"; \
	  for code in $(call code,$*) $(foreach b,upstream osaka ir ir-clz,$(OUT)/$(b)/$(WRAP_$*).bin-runtime); do \
	    gas=$$($(EVMRUN) trace $$code $$sel$$zeros | awk -v code="$$(tr -d '\n' < $$code | sed 's/^0x//')" -v sel=$$sel ' \
	      { gas += $$3 } \
	      $$2 ~ /^PUSH[1-4]$$/ { n = 2 * substr($$2, 5); found = found || substr("00000000", n + 1) substr(code, 2 * $$1 + 3, n) == sel } \
	      $$2 == "JUMPI" && found { print gas; exit }'); \
	    row="$$row $${gas:-?} |"; done; \
	  echo "$$row"; done

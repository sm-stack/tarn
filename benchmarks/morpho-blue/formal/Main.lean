-- SPDX-License-Identifier: GPL-2.0-or-later
/- Morpho Blue, a port of src/Morpho.sol and its libraries
   (https://github.com/morpho-org/morpho-blue, Morpho Labs, GPL-2.0-or-later).
   Every method has the checks, their order, the arithmetic, the calls, the
   events and the revert strings of the original.

   Not here yet: `supply`, `withdraw`, `borrow`, `repay`,
   `withdrawCollateral`, `liquidate`, `accrueInterest`, `setFee` and
   `setAuthorizationWithSig`. `extSloads(bytes32[])` stays out: a method of
   Tarn returns no array. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

/-! ### Types -/

abi_struct! MarketParams {
  loanToken : Address,
  collateralToken : Address,
  oracle : Address,
  irm : Address,
  lltv : U256
}

struct! Position {
  supplyShares : U256,
  borrowShares : U128,
  collateral : U128
}

struct! Market {
  totalSupplyAssets : U128,
  totalSupplyShares : U128,
  totalBorrowAssets : U128,
  totalBorrowShares : U128,
  lastUpdate : U128,
  fee : U128
}

-- `Market` where a rate model takes it.
abi_struct! MarketState {
  totalSupplyAssets : U128,
  totalSupplyShares : U128,
  totalBorrowAssets : U128,
  totalBorrowShares : U128,
  lastUpdate : U128,
  fee : U128
}

-- `MarketParams` where it lies in storage.
struct! Params {
  loanToken : Address,
  collateralToken : Address,
  oracle : Address,
  irm : Address,
  lltv : U256
}

storage! Morpho {
  owner : Address,
  feeRecipient : Address,
  position : Mapping Bytes32 (Mapping Address Position),
  market : Mapping Bytes32 Market,
  isIrmEnabled : Mapping Address Bool,
  isLltvEnabled : Mapping U256 Bool,
  isAuthorized : Mapping Address (Mapping Address Bool),
  nonce : Mapping Address U256,
  idToMarketParams : Mapping Bytes32 Params
}

immutables! Config { DOMAIN_SEPARATOR : U256 }

interface! IIrm {
  "borrowRate((address,address,address,address,uint256),(uint128,uint128,uint128,uint128,uint128,uint128))(uint256)"
    (marketParams : MarketParams) (market : MarketState) : U256
}

interface! ICallbacks {
  "onMorphoSupplyCollateral(uint256,bytes)()" (assets : U256) (data : CallBytes) : Unit
  "onMorphoFlashLoan(uint256,bytes)()" (assets : U256) (data : CallBytes) : Unit
}

event! SetOwner (indexed newOwner : Address)
event! SetFeeRecipient (indexed newFeeRecipient : Address)
event! EnableIrm (indexed irm : Address)
event! EnableLltv (lltv : U256)
event! CreateMarket (indexed id : Bytes32) (marketParams : MarketParams)
event! SupplyCollateral (indexed id : Bytes32) (indexed caller : Address) (indexed onBehalf : Address) (assets : U256)
event! FlashLoan (indexed caller : Address) (indexed token : Address) (assets : U256)
event! SetAuthorization (indexed caller : Address) (indexed authorizer : Address)
  (indexed authorized : Address) (newIsAuthorized : Bool)

/-! ### Constants -/

abbrev WAD : U256 := 1000000000000000000

/-- `keccak256("EIP712Domain(uint256 chainId,address verifyingContract)")` -/
abbrev DOMAIN_TYPEHASH := 0x47e79534a245952e8b16893a336b85a3d9ea9fa8c573f3d803afb92a79469218

/-! ### Libraries -/

abbrev MAX128 : U256 := 0xffffffffffffffffffffffffffffffff

/-- `Panic(0x11)`, for a sum of two `uint128` that is none. -/
abbrev overflow : List Nat := callData 0x4e487b71 [0x11]

/-- `a + b` of two `uint128`. -/
def add128 (a b : U256) : Tx U256 := do
  let c ← a + b
  Core.req (c ≤ MAX128) overflow
  return c

/-- `UtilsLib.toUint128`. -/
def toUint128 (x : U256) : Tx U256 := do
  Core.req (x ≤ MAX128) (stringPayload "max uint128 exceeded")
  return x

/-- `uint128(block.timestamp)`. -/
def now128 : Tx U256 := do return Word256.ofNat (wand (← timestamp) (2^128-1))

/-- `MarketParamsLib.id`: `keccak256(abi.encode(marketParams))`. -/
def MarketParams.id (p : MarketParams) : Tx Bytes32 := do
  let digest ← Core.hashPacked [(p.loanToken.val,0,32), (p.collateralToken.val,0,32), (p.oracle.val,0,32),
    (p.irm.val,0,32), (p.lltv.val,0,32)]
  return Word256.ofNat digest

/-- `returndata.length == 0 || abi.decode(returndata, (bool))`. -/
def answered (data refused : List Nat) : Tx Unit := do
  let size ← replySize data
  if size ≠ 0 then
    Core.req (decide (32 ≤ size)) []
    let w ← replyWord data 0
    Core.req (decide (w.val ≤ 1)) []
    Core.req (decide (w.val = 1)) refused

/-- `SafeTransferLib.safeTransfer`. -/
def safeTransfer (token to : Address) (value : U256) : Tx Unit := do
  Core.req (decide ((← Tx.codeSize token.val) ≠ 0)) (stringPayload "no code")
  let r ← Tx.call token.val 0 (← gas) (callData 0xa9059cbb [to.val,value.val])
  Core.req r.1 (stringPayload "transfer reverted")
  answered r.2 (stringPayload "transfer returned false")

/-- `SafeTransferLib.safeTransferFrom`, to this contract. -/
def safeTransferFrom (token src : Address) (value : U256) : Tx Unit := do
  Core.req (decide ((← Tx.codeSize token.val) ≠ 0)) (stringPayload "no code")
  let self ← address
  let r ← Tx.call token.val 0 (← gas) (callData 0x23b872dd [src.val,self,value.val])
  Core.req r.1 (stringPayload "transferFrom reverted")
  answered r.2 (stringPayload "transferFrom returned false")

/-- The market in slots from `m` on, as the rate model takes it. -/
def Market.state (m : At Market) : Tx MarketState := do
  return ⟨← Market.totalSupplyAssets.getAt m,← Market.totalSupplyShares.getAt m,← Market.totalBorrowAssets.getAt m,
    ← Market.totalBorrowShares.getAt m,← Market.lastUpdate.getAt m,← Market.fee.getAt m⟩

/-! ### The owner -/

def onlyOwner : Tx Unit := do
  Core.req (Address.ofWord (← caller) = (← Morpho.owner.get)) (stringPayload "not owner")

@[external "setOwner(address)"]
def setOwner (newOwner : Address) : Tx Unit := do
  onlyOwner
  Core.req (newOwner ≠ (← Morpho.owner.get)) (stringPayload "already set")
  Morpho.owner.set newOwner
  SetOwner.emit newOwner

@[external "enableIrm(address)"]
def enableIrm (irm : Address) : Tx Unit := do
  onlyOwner
  Core.req (!(← Morpho.isIrmEnabled.get irm)) (stringPayload "already set")
  Morpho.isIrmEnabled.set irm true
  EnableIrm.emit irm

@[external "enableLltv(uint256)"]
def enableLltv (lltv : U256) : Tx Unit := do
  onlyOwner
  Core.req (!(← Morpho.isLltvEnabled.get lltv)) (stringPayload "already set")
  Core.req (lltv < WAD) (stringPayload "max LLTV exceeded")
  Morpho.isLltvEnabled.set lltv true
  EnableLltv.emit lltv

@[external "setFeeRecipient(address)"]
def setFeeRecipient (newFeeRecipient : Address) : Tx Unit := do
  onlyOwner
  Core.req (newFeeRecipient ≠ (← Morpho.feeRecipient.get)) (stringPayload "already set")
  Morpho.feeRecipient.set newFeeRecipient
  SetFeeRecipient.emit newFeeRecipient

/-! ### Markets -/

@[external "createMarket((address,address,address,address,uint256))"]
def createMarket (marketParams : MarketParams) : Tx Unit := do
  let id ← marketParams.id
  Core.req (← Morpho.isIrmEnabled.get marketParams.irm) (stringPayload "IRM not enabled")
  Core.req (← Morpho.isLltvEnabled.get marketParams.lltv) (stringPayload "LLTV not enabled")
  let m ← Morpho.market.at id
  Core.req ((← Market.lastUpdate.getAt m) = 0) (stringPayload "market already created")
  Market.lastUpdate.setAt m (← now128)
  let p ← Morpho.idToMarketParams.at id
  Params.loanToken.setAt p marketParams.loanToken
  Params.collateralToken.setAt p marketParams.collateralToken
  Params.oracle.setAt p marketParams.oracle
  Params.irm.setAt p marketParams.irm
  Params.lltv.setAt p marketParams.lltv
  CreateMarket.emit id marketParams
  if marketParams.irm ≠ 0 then
    let _ ← IIrm.borrowRate marketParams.irm marketParams (← Market.state m)

/-! ### Collateral -/

@[external "supplyCollateral((address,address,address,address,uint256),uint256,address,bytes)"]
def supplyCollateral (marketParams : MarketParams) (assets : U256) (onBehalf : Address) (data : CallBytes) : Tx Unit := do
  let id ← marketParams.id
  Core.req ((← Morpho.market.lastUpdate.get id) ≠ 0) (stringPayload "market not created")
  Core.req (assets ≠ 0) (stringPayload "zero assets")
  Core.req (onBehalf ≠ 0) (stringPayload "zero address")
  let p ← Morpho.position.at id onBehalf
  let more ← toUint128 assets
  Position.collateral.setAt p (← add128 (← Position.collateral.getAt p) more)
  let sender := Address.ofWord (← caller)
  SupplyCollateral.emit id sender onBehalf assets
  if data.len ≠ 0 then ICallbacks.onMorphoSupplyCollateral sender assets data
  safeTransferFrom marketParams.collateralToken sender assets

/-! ### Flash loans -/

@[external "flashLoan(address,uint256,bytes)"]
def flashLoan (token : Address) (assets : U256) (data : CallBytes) : Tx Unit := do
  Core.req (assets ≠ 0) (stringPayload "zero assets")
  let sender := Address.ofWord (← caller)
  FlashLoan.emit sender token assets
  safeTransfer token sender assets
  ICallbacks.onMorphoFlashLoan sender assets data
  safeTransferFrom token sender assets

/-! ### Authorization -/

@[external "setAuthorization(address,bool)"]
def setAuthorization (authorized : Address) (newIsAuthorized : Bool) : Tx Unit := do
  let sender := Address.ofWord (← caller)
  Core.req (boolWord newIsAuthorized ≠ boolWord (← Morpho.isAuthorized.get sender authorized)) (stringPayload "already set")
  Morpho.isAuthorized.set sender authorized newIsAuthorized
  SetAuthorization.emit sender sender authorized newIsAuthorized

/-! ### What anyone can read -/

@[external "DOMAIN_SEPARATOR()(bytes32)"]
def domainSeparator : View (List Nat) := do return [(← Config.DOMAIN_SEPARATOR).val]

@[external "owner()(address)"]
def owner : View Address := Morpho.owner.get

@[external "feeRecipient()(address)"]
def feeRecipient : View Address := Morpho.feeRecipient.get

@[external "position(bytes32,address)(uint256,uint128,uint128)"]
def position (id : Bytes32) (user : Address) : View (List Nat) := do
  let p ← Morpho.position.at id user
  return [(← Position.supplyShares.getAt p).val,(← Position.borrowShares.getAt p).val,(← Position.collateral.getAt p).val]

@[external "market(bytes32)(uint128,uint128,uint128,uint128,uint128,uint128)"]
def market (id : Bytes32) : View (List Nat) := do
  let m ← Morpho.market.at id
  return [(← Market.totalSupplyAssets.getAt m).val,(← Market.totalSupplyShares.getAt m).val,
    (← Market.totalBorrowAssets.getAt m).val,(← Market.totalBorrowShares.getAt m).val,
    (← Market.lastUpdate.getAt m).val,(← Market.fee.getAt m).val]

@[external "isIrmEnabled(address)(bool)"]
def isIrmEnabled (irm : Address) : View Bool := Morpho.isIrmEnabled.get irm

@[external "isLltvEnabled(uint256)(bool)"]
def isLltvEnabled (lltv : U256) : View Bool := Morpho.isLltvEnabled.get lltv

@[external "isAuthorized(address,address)(bool)"]
def isAuthorized (authorizer authorized : Address) : View Bool := Morpho.isAuthorized.get authorizer authorized

@[external "nonce(address)(uint256)"]
def nonce (authorizer : Address) : View U256 := Morpho.nonce.get authorizer

@[external "idToMarketParams(bytes32)(address,address,address,address,uint256)"]
def idToMarketParams (id : Bytes32) : View (List Nat) := do
  let p ← Morpho.idToMarketParams.at id
  return [(← Params.loanToken.getAt p).val,(← Params.collateralToken.getAt p).val,(← Params.oracle.getAt p).val,
    (← Params.irm.getAt p).val,(← Params.lltv.getAt p).val]

tx_dispatch dispatch [supplyCollateral, flashLoan, createMarket, setAuthorization, setOwner, enableIrm,
  enableLltv, setFeeRecipient, owner, feeRecipient, position, market, isIrmEnabled, isLltvEnabled, isAuthorized,
  nonce, idToMarketParams, domainSeparator]
  hybrid 2

/-! ### Deployment -/

def construct (newOwner : Address) : Tx (List Nat) := do
  Core.req (newOwner ≠ 0) (stringPayload "zero address")
  let separator ← Core.hashPacked [(DOMAIN_TYPEHASH,0,32), (← Tx.chainid,0,32), (← address,0,32)]
  Morpho.owner.set newOwner
  SetOwner.emit newOwner
  return Config.words (Word256.ofNat separator)

tx_constructor create := construct

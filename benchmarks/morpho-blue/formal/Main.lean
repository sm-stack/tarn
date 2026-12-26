-- SPDX-License-Identifier: GPL-2.0-or-later
/- Morpho Blue, a port of src/Morpho.sol and its libraries
   (https://github.com/morpho-org/morpho-blue, Morpho Labs, GPL-2.0-or-later).
   Every method has the checks, their order, the arithmetic, the calls, the
   events and the revert strings of the original.

   README.md says what is compared with the original, and how. -/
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

abi_struct! Authorization {
  authorizer : Address,
  authorized : Address,
  isAuthorized : Bool,
  nonce : U256,
  deadline : U256
}

abi_struct! Signature {
  v : U8,
  r : Bytes32,
  s : Bytes32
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

interface! IOracle {
  "price()(uint256)" view : U256
}

interface! ICallbacks {
  "onMorphoSupply(uint256,bytes)()" (assets : U256) (data : CallBytes) : Unit
  "onMorphoRepay(uint256,bytes)()" (assets : U256) (data : CallBytes) : Unit
  "onMorphoSupplyCollateral(uint256,bytes)()" (assets : U256) (data : CallBytes) : Unit
  "onMorphoLiquidate(uint256,bytes)()" (assets : U256) (data : CallBytes) : Unit
  "onMorphoFlashLoan(uint256,bytes)()" (assets : U256) (data : CallBytes) : Unit
}

event! SetOwner (indexed newOwner : Address)
event! SetFeeRecipient (indexed newFeeRecipient : Address)
event! EnableIrm (indexed irm : Address)
event! EnableLltv (lltv : U256)
event! CreateMarket (indexed id : Bytes32) (marketParams : MarketParams)
event! SetFee (indexed id : Bytes32) (newFee : U256)
event! AccrueInterest (indexed id : Bytes32) (prevBorrowRate : U256) (interest : U256) (feeShares : U256)
event! Supply (indexed id : Bytes32) (indexed caller : Address) (indexed onBehalf : Address) (assets : U256) (shares : U256)
event! Withdraw (indexed id : Bytes32) (caller : Address) (indexed onBehalf : Address) (indexed receiver : Address)
  (assets : U256) (shares : U256)
event! Borrow (indexed id : Bytes32) (caller : Address) (indexed onBehalf : Address) (indexed receiver : Address)
  (assets : U256) (shares : U256)
event! Repay (indexed id : Bytes32) (indexed caller : Address) (indexed onBehalf : Address) (assets : U256) (shares : U256)
event! SupplyCollateral (indexed id : Bytes32) (indexed caller : Address) (indexed onBehalf : Address) (assets : U256)
event! WithdrawCollateral (indexed id : Bytes32) (caller : Address) (indexed onBehalf : Address)
  (indexed receiver : Address) (assets : U256)
event! Liquidate (indexed id : Bytes32) (indexed caller : Address) (indexed borrower : Address) (repaidAssets : U256)
  (repaidShares : U256) (seizedAssets : U256) (badDebtAssets : U256) (badDebtShares : U256)
event! FlashLoan (indexed caller : Address) (indexed token : Address) (assets : U256)
event! IncrementNonce (indexed caller : Address) (indexed authorizer : Address) (usedNonce : U256)
event! SetAuthorization (indexed caller : Address) (indexed authorizer : Address)
  (indexed authorized : Address) (newIsAuthorized : Bool)

/-! ### Constants -/

abbrev WAD : U256 := 1000000000000000000

abbrev MAX_FEE : U256 := 250000000000000000

/-- A market has this many shares and one asset more than it says, so that no
    first supplier can set the price of a share. -/
abbrev VIRTUAL_SHARES : U256 := 1000000

/-- The oracle's price of a unit of collateral has 36 decimals. -/
abbrev ORACLE_PRICE_SCALE : U256 := 1000000000000000000000000000000000000

/-- A liquidator gets the lesser of `1/(1 - cursor*(1 - lltv))` and the maximum
    of what it repays. -/
abbrev LIQUIDATION_CURSOR : U256 := 300000000000000000

abbrev MAX_LIQUIDATION_INCENTIVE_FACTOR : U256 := 1150000000000000000

/-- `keccak256("Authorization(address authorizer,address authorized,bool isAuthorized,uint256 nonce,uint256 deadline)")` -/
abbrev AUTHORIZATION_TYPEHASH := 0x81d0284fb0e2cde18d0553b06189d6f7613c96a01bb5b5e7828eade6a0dcac91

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

/-- `UtilsLib.zeroFloorSub`. -/
def zeroFloorSub (x y : U256) : Tx U256 := do
  if y < x then x - y else return 0

/-- `UtilsLib.min`. -/
def least (x y : U256) : U256 := if y < x then y else x

/-- `UtilsLib.toUint128`. -/
def toUint128 (x : U256) : Tx U256 := do
  Core.req (x ≤ MAX128) (stringPayload "max uint128 exceeded")
  return x

/-- The time as a word that the checked arithmetic takes. -/
def now : Tx U256 := do return ⟨wadd (← timestamp) 0, Nat.mod_lt _ (by decide)⟩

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

def mulDivDown (x y d : U256) : Tx U256 := do (← x * y) / d

def mulDivUp (x y d : U256) : Tx U256 := do (← (← x * y) + (← d - (1 : U256))) / d

def wMulDown (x y : U256) : Tx U256 := mulDivDown x y WAD

def wDivDown (x y : U256) : Tx U256 := mulDivDown x WAD y

def wDivUp (x y : U256) : Tx U256 := mulDivUp x WAD y

/-- The first three terms of `e^(x*n) - 1`. -/
def wTaylorCompounded (x n : U256) : Tx U256 := do
  let first ← x * n
  let second ← mulDivDown first first (2000000000000000000 : U256)
  let third ← mulDivDown second first (3000000000000000000 : U256)
  (← first + second) + third

def toSharesDown (assets totalAssets totalShares : U256) : Tx U256 := do
  mulDivDown assets (← totalShares + VIRTUAL_SHARES) (← totalAssets + (1 : U256))

def toAssetsDown (shares totalAssets totalShares : U256) : Tx U256 := do
  mulDivDown shares (← totalAssets + (1 : U256)) (← totalShares + VIRTUAL_SHARES)

def toSharesUp (assets totalAssets totalShares : U256) : Tx U256 := do
  mulDivUp assets (← totalShares + VIRTUAL_SHARES) (← totalAssets + (1 : U256))

def toAssetsUp (shares totalAssets totalShares : U256) : Tx U256 := do
  mulDivUp shares (← totalAssets + (1 : U256)) (← totalShares + VIRTUAL_SHARES)

/-- The market in slots from `m` on, as the rate model takes it. -/
def Market.state (m : At Market) : Tx MarketState := do
  return ⟨← Market.totalSupplyAssets.getAt m,← Market.totalSupplyShares.getAt m,← Market.totalBorrowAssets.getAt m,
    ← Market.totalBorrowShares.getAt m,← Market.lastUpdate.getAt m,← Market.fee.getAt m⟩

/-! ### Interest -/

/-- `_accrueInterest`, for the market in slots from `m` on. -/
def accrue (marketParams : MarketParams) (id : Bytes32) (m : At Market) : Tx Unit := do
  let elapsed ← (← now) - (← Market.lastUpdate.getAt m)
  if elapsed ≠ 0 then
    if marketParams.irm ≠ 0 then
      let rate ← IIrm.borrowRate marketParams.irm marketParams (← Market.state m)
      let growth ← wTaylorCompounded rate elapsed
      let borrowed ← Market.totalBorrowAssets.getAt m
      let interest ← wMulDown borrowed growth
      let added ← toUint128 interest
      Market.totalBorrowAssets.setAt m (← add128 borrowed added)
      let supplied ← add128 (← Market.totalSupplyAssets.getAt m) added
      Market.totalSupplyAssets.setAt m supplied
      let fee ← Market.fee.getAt m
      if fee ≠ 0 then
        let feeAmount ← wMulDown interest fee
        let shares ← Market.totalSupplyShares.getAt m
        let feeShares ← toSharesDown feeAmount (← supplied - feeAmount) shares
        let p ← Morpho.position.at id (← Morpho.feeRecipient.get)
        Position.supplyShares.setAt p (← (← Position.supplyShares.getAt p) + feeShares)
        Market.totalSupplyShares.setAt m (← add128 shares (← toUint128 feeShares))
        AccrueInterest.emit id rate interest feeShares
      else
        AccrueInterest.emit id rate interest 0
    Market.lastUpdate.setAt m (← now128)

/-- `_isSenderAuthorized`. -/
def senderAuthorized (sender onBehalf : Address) : Tx Unit := do
  let allowed ← if sender = onBehalf then pure true else Morpho.isAuthorized.get onBehalf sender
  Core.req allowed (stringPayload "unauthorized")

@[external "accrueInterest((address,address,address,address,uint256))"]
def accrueInterest (marketParams : MarketParams) : Tx Unit := do
  let id ← marketParams.id
  let m ← Morpho.market.at id
  Core.req ((← Market.lastUpdate.getAt m) ≠ 0) (stringPayload "market not created")
  accrue marketParams id m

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

@[external "setFee((address,address,address,address,uint256),uint256)"]
def setFee (marketParams : MarketParams) (newFee : U256) : Tx Unit := do
  onlyOwner
  let id ← marketParams.id
  let m ← Morpho.market.at id
  Core.req ((← Market.lastUpdate.getAt m) ≠ 0) (stringPayload "market not created")
  Core.req (newFee ≠ (← Market.fee.getAt m)) (stringPayload "already set")
  Core.req (newFee ≤ MAX_FEE) (stringPayload "max fee exceeded")
  accrue marketParams id m
  Market.fee.setAt m newFee
  SetFee.emit id newFee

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

/-! ### Supply -/

/-- `supply` once both amounts are known. -/
def supplied (m : At Market) (id : Bytes32) (marketParams : MarketParams) (onBehalf : Address) (data : CallBytes)
    (totalAssets totalShares assets shares : U256) : Tx (List Nat) := do
  let p ← Morpho.position.at id onBehalf
  Position.supplyShares.setAt p (← (← Position.supplyShares.getAt p) + shares)
  Market.totalSupplyShares.setAt m (← add128 totalShares (← toUint128 shares))
  Market.totalSupplyAssets.setAt m (← add128 totalAssets (← toUint128 assets))
  let sender := Address.ofWord (← caller)
  Supply.emit id sender onBehalf assets shares
  if data.len ≠ 0 then ICallbacks.onMorphoSupply sender assets data
  safeTransferFrom marketParams.loanToken sender assets
  return [assets.val,shares.val]

/-- `withdraw` once both amounts are known. -/
def withdrawn (m : At Market) (id : Bytes32) (marketParams : MarketParams) (onBehalf receiver : Address)
    (totalAssets totalShares assets shares : U256) : Tx (List Nat) := do
  let p ← Morpho.position.at id onBehalf
  Position.supplyShares.setAt p (← (← Position.supplyShares.getAt p) - shares)
  Market.totalSupplyShares.setAt m (← totalShares - (← toUint128 shares))
  let left ← totalAssets - (← toUint128 assets)
  Market.totalSupplyAssets.setAt m left
  Core.req ((← Market.totalBorrowAssets.getAt m) ≤ left) (stringPayload "insufficient liquidity")
  Withdraw.emit id (Address.ofWord (← caller)) onBehalf receiver assets shares
  safeTransfer marketParams.loanToken receiver assets
  return [assets.val,shares.val]

@[external "supply((address,address,address,address,uint256),uint256,uint256,address,bytes)(uint256,uint256)"]
def supply (marketParams : MarketParams) (assets shares : U256) (onBehalf : Address) (data : CallBytes) :
    Tx (List Nat) := do
  let id ← marketParams.id
  let m ← Morpho.market.at id
  Core.req ((← Market.lastUpdate.getAt m) ≠ 0) (stringPayload "market not created")
  Core.req (boolWord (assets = 0) ≠ boolWord (shares = 0)) (stringPayload "inconsistent input")
  Core.req (onBehalf ≠ 0) (stringPayload "zero address")
  accrue marketParams id m
  let totalAssets ← Market.totalSupplyAssets.getAt m
  let totalShares ← Market.totalSupplyShares.getAt m
  let both ← if assets ≠ 0 then do pure (assets,← toSharesDown assets totalAssets totalShares)
    else do pure (← toAssetsUp shares totalAssets totalShares,shares)
  supplied m id marketParams onBehalf data totalAssets totalShares both.1 both.2

@[external "withdraw((address,address,address,address,uint256),uint256,uint256,address,address)(uint256,uint256)"]
def withdraw (marketParams : MarketParams) (assets shares : U256) (onBehalf receiver : Address) : Tx (List Nat) := do
  let id ← marketParams.id
  let m ← Morpho.market.at id
  Core.req ((← Market.lastUpdate.getAt m) ≠ 0) (stringPayload "market not created")
  Core.req (boolWord (assets = 0) ≠ boolWord (shares = 0)) (stringPayload "inconsistent input")
  Core.req (receiver ≠ 0) (stringPayload "zero address")
  senderAuthorized (Address.ofWord (← caller)) onBehalf
  accrue marketParams id m
  let totalAssets ← Market.totalSupplyAssets.getAt m
  let totalShares ← Market.totalSupplyShares.getAt m
  let both ← if assets ≠ 0 then do pure (assets,← toSharesUp assets totalAssets totalShares)
    else do pure (← toAssetsDown shares totalAssets totalShares,shares)
  withdrawn m id marketParams onBehalf receiver totalAssets totalShares both.1 both.2

/-! ### Health -/

/-- `_isHealthy` at a price: what the collateral lets the account borrow is no
    less than what it owes. -/
def healthyAt (marketParams : MarketParams) (m : At Market) (p : At Position) (shares price : U256) : Tx Bool := do
  let borrowed ← toAssetsUp shares (← Market.totalBorrowAssets.getAt m) (← Market.totalBorrowShares.getAt m)
  let maxBorrow ← wMulDown (← mulDivDown (← Position.collateral.getAt p) price ORACLE_PRICE_SCALE) marketParams.lltv
  return decide (borrowed ≤ maxBorrow)

/-- `require(_isHealthy(..), "insufficient collateral")`. An account that owes
    nothing is healthy, and nobody asks the oracle. -/
def requireHealthy (marketParams : MarketParams) (m : At Market) (p : At Position) : Tx Unit := do
  let shares ← Position.borrowShares.getAt p
  if shares ≠ 0 then
    let price ← IOracle.price marketParams.oracle
    Core.req (← healthyAt marketParams m p shares price) (stringPayload "insufficient collateral")

/-! ### Borrow -/

/-- `borrow` once both amounts are known. -/
def borrowed (m : At Market) (id : Bytes32) (marketParams : MarketParams) (onBehalf receiver : Address)
    (totalAssets totalShares assets shares : U256) : Tx (List Nat) := do
  let p ← Morpho.position.at id onBehalf
  let more ← toUint128 shares
  Position.borrowShares.setAt p (← add128 (← Position.borrowShares.getAt p) more)
  Market.totalBorrowShares.setAt m (← add128 totalShares more)
  Market.totalBorrowAssets.setAt m (← add128 totalAssets (← toUint128 assets))
  requireHealthy marketParams m p
  Core.req ((← Market.totalBorrowAssets.getAt m) ≤ (← Market.totalSupplyAssets.getAt m)) (stringPayload "insufficient liquidity")
  Borrow.emit id (Address.ofWord (← caller)) onBehalf receiver assets shares
  safeTransfer marketParams.loanToken receiver assets
  return [assets.val,shares.val]

/-- `repay` once both amounts are known. -/
def repaid (m : At Market) (id : Bytes32) (marketParams : MarketParams) (onBehalf : Address) (data : CallBytes)
    (totalAssets totalShares assets shares : U256) : Tx (List Nat) := do
  let p ← Morpho.position.at id onBehalf
  let less ← toUint128 shares
  Position.borrowShares.setAt p (← (← Position.borrowShares.getAt p) - less)
  Market.totalBorrowShares.setAt m (← totalShares - less)
  Market.totalBorrowAssets.setAt m (← zeroFloorSub totalAssets assets)
  let sender := Address.ofWord (← caller)
  Repay.emit id sender onBehalf assets shares
  if data.len ≠ 0 then ICallbacks.onMorphoRepay sender assets data
  safeTransferFrom marketParams.loanToken sender assets
  return [assets.val,shares.val]

@[external "borrow((address,address,address,address,uint256),uint256,uint256,address,address)(uint256,uint256)"]
def borrow (marketParams : MarketParams) (assets shares : U256) (onBehalf receiver : Address) : Tx (List Nat) := do
  let id ← marketParams.id
  let m ← Morpho.market.at id
  Core.req ((← Market.lastUpdate.getAt m) ≠ 0) (stringPayload "market not created")
  Core.req (boolWord (assets = 0) ≠ boolWord (shares = 0)) (stringPayload "inconsistent input")
  Core.req (receiver ≠ 0) (stringPayload "zero address")
  senderAuthorized (Address.ofWord (← caller)) onBehalf
  accrue marketParams id m
  let totalAssets ← Market.totalBorrowAssets.getAt m
  let totalShares ← Market.totalBorrowShares.getAt m
  let both ← if assets ≠ 0 then do pure (assets,← toSharesUp assets totalAssets totalShares)
    else do pure (← toAssetsDown shares totalAssets totalShares,shares)
  borrowed m id marketParams onBehalf receiver totalAssets totalShares both.1 both.2

@[external "repay((address,address,address,address,uint256),uint256,uint256,address,bytes)(uint256,uint256)"]
def repay (marketParams : MarketParams) (assets shares : U256) (onBehalf : Address) (data : CallBytes) :
    Tx (List Nat) := do
  let id ← marketParams.id
  let m ← Morpho.market.at id
  Core.req ((← Market.lastUpdate.getAt m) ≠ 0) (stringPayload "market not created")
  Core.req (boolWord (assets = 0) ≠ boolWord (shares = 0)) (stringPayload "inconsistent input")
  Core.req (onBehalf ≠ 0) (stringPayload "zero address")
  accrue marketParams id m
  let totalAssets ← Market.totalBorrowAssets.getAt m
  let totalShares ← Market.totalBorrowShares.getAt m
  let both ← if assets ≠ 0 then do pure (assets,← toSharesDown assets totalAssets totalShares)
    else do pure (← toAssetsUp shares totalAssets totalShares,shares)
  repaid m id marketParams onBehalf data totalAssets totalShares both.1 both.2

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

@[external "withdrawCollateral((address,address,address,address,uint256),uint256,address,address)"]
def withdrawCollateral (marketParams : MarketParams) (assets : U256) (onBehalf receiver : Address) : Tx Unit := do
  let id ← marketParams.id
  let m ← Morpho.market.at id
  Core.req ((← Market.lastUpdate.getAt m) ≠ 0) (stringPayload "market not created")
  Core.req (assets ≠ 0) (stringPayload "zero assets")
  Core.req (receiver ≠ 0) (stringPayload "zero address")
  senderAuthorized (Address.ofWord (← caller)) onBehalf
  accrue marketParams id m
  let p ← Morpho.position.at id onBehalf
  let less ← toUint128 assets
  Position.collateral.setAt p (← (← Position.collateral.getAt p) - less)
  requireHealthy marketParams m p
  WithdrawCollateral.emit id (Address.ofWord (← caller)) onBehalf receiver assets
  safeTransfer marketParams.collateralToken receiver assets

/-! ### Liquidation -/

/-- The liquidation incentive factor of a market. -/
def incentive (lltv : U256) : Tx U256 := do
  let cut ← wMulDown LIQUIDATION_CURSOR (← WAD - lltv)
  return least MAX_LIQUIDATION_INCENTIVE_FACTOR (← wDivDown WAD (← WAD - cut))

/-- What an account without collateral still owes, which the suppliers lose:
    the assets and the shares. -/
def writeOff (m : At Market) (p : At Position) : Tx (U256 × U256) := do
  if (← Position.collateral.getAt p) = 0 then
    let shares ← Position.borrowShares.getAt p
    let totalAssets ← Market.totalBorrowAssets.getAt m
    let totalShares ← Market.totalBorrowShares.getAt m
    let assets := least totalAssets (← toAssetsUp shares totalAssets totalShares)
    Market.totalBorrowAssets.setAt m (← totalAssets - assets)
    Market.totalSupplyAssets.setAt m (← (← Market.totalSupplyAssets.getAt m) - assets)
    Market.totalBorrowShares.setAt m (← totalShares - shares)
    Position.borrowShares.setAt p 0
    return (assets,shares)
  else return (0,0)

/-- `liquidate` once both amounts are known. -/
def liquidated (m : At Market) (p : At Position) (id : Bytes32) (marketParams : MarketParams) (borrower : Address)
    (data : CallBytes) (totalAssets totalShares seizedAssets repaidShares : U256) : Tx (List Nat) := do
  let repaidAssets ← toAssetsUp repaidShares totalAssets totalShares
  let less ← toUint128 repaidShares
  Position.borrowShares.setAt p (← (← Position.borrowShares.getAt p) - less)
  Market.totalBorrowShares.setAt m (← totalShares - less)
  Market.totalBorrowAssets.setAt m (← zeroFloorSub totalAssets repaidAssets)
  Position.collateral.setAt p (← (← Position.collateral.getAt p) - (← toUint128 seizedAssets))
  let bad ← writeOff m p
  let sender := Address.ofWord (← caller)
  Liquidate.emit id sender borrower repaidAssets repaidShares seizedAssets bad.1 bad.2
  safeTransfer marketParams.collateralToken sender seizedAssets
  if data.len ≠ 0 then ICallbacks.onMorphoLiquidate sender repaidAssets data
  safeTransferFrom marketParams.loanToken sender repaidAssets
  return [seizedAssets.val,repaidAssets.val]

@[external "liquidate((address,address,address,address,uint256),address,uint256,uint256,bytes)(uint256,uint256)"]
def liquidate (marketParams : MarketParams) (borrower : Address) (seizedAssets repaidShares : U256) (data : CallBytes) :
    Tx (List Nat) := do
  let id ← marketParams.id
  let m ← Morpho.market.at id
  Core.req ((← Market.lastUpdate.getAt m) ≠ 0) (stringPayload "market not created")
  Core.req (boolWord (seizedAssets = 0) ≠ boolWord (repaidShares = 0)) (stringPayload "inconsistent input")
  accrue marketParams id m
  let price ← IOracle.price marketParams.oracle
  let p ← Morpho.position.at id borrower
  Core.req (!(← healthyAt marketParams m p (← Position.borrowShares.getAt p) price)) (stringPayload "position is healthy")
  let factor ← incentive marketParams.lltv
  let totalAssets ← Market.totalBorrowAssets.getAt m
  let totalShares ← Market.totalBorrowShares.getAt m
  let both ← if seizedAssets ≠ 0 then do
      let quoted ← mulDivUp seizedAssets price ORACLE_PRICE_SCALE
      let shares ← toSharesUp (← wDivUp quoted factor) totalAssets totalShares
      pure (seizedAssets,shares)
    else do
      let quoted ← wMulDown (← toAssetsDown repaidShares totalAssets totalShares) factor
      let assets ← mulDivDown quoted ORACLE_PRICE_SCALE price
      pure (assets,repaidShares)
  liquidated m p id marketParams borrower data totalAssets totalShares both.1 both.2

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

@[external "setAuthorizationWithSig((address,address,bool,uint256,uint256),(uint8,bytes32,bytes32))"]
def setAuthorizationWithSig (authorization : Authorization) (signature : Signature) : Tx Unit := do
  Core.req ((← now) ≤ authorization.deadline) (stringPayload "signature expired")
  let used ← Morpho.nonce.get authorization.authorizer
  let next ← used + (1 : U256)
  Core.req (authorization.nonce = used) (stringPayload "invalid nonce")
  Morpho.nonce.set authorization.authorizer next
  let body ← Core.hashPacked [(AUTHORIZATION_TYPEHASH,0,32), (authorization.authorizer.val,0,32),
    (authorization.authorized.val,0,32), (boolWord authorization.isAuthorized,0,32), (authorization.nonce.val,0,32),
    (authorization.deadline.val,0,32)]
  let digest ← Core.hashPacked [(0x1901,30,2), ((← Config.DOMAIN_SEPARATOR).val,0,32), (body,0,32)]
  let signatory ← Tx.recover digest signature.v.val signature.r.val signature.s.val
  Core.req (decide (signatory ≠ 0) && decide (authorization.authorizer.val = signatory)) (stringPayload "invalid signature")
  let sender := Address.ofWord (← caller)
  IncrementNonce.emit sender authorization.authorizer authorization.nonce
  Morpho.isAuthorized.set authorization.authorizer authorization.authorized authorization.isAuthorized
  SetAuthorization.emit sender authorization.authorizer authorization.authorized authorization.isAuthorized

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

@[external "extSloads(bytes32[])(bytes32[])"]
def extSloads (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  Core.req (decide (slots.len < 2^64)) []
  let mut res : List Nat := []
  for i in [0:slots.len] do
    let slot ← slots.item i
    let word ← readSlot slot.val
    res := res ++ [word.val]
  returnBytes (encoded [.ofWords res])

set_option maxRecDepth 65536 in
tx_dispatch dispatch [supply, withdraw, borrow, repay, supplyCollateral, withdrawCollateral, liquidate, flashLoan,
  accrueInterest, createMarket, setFee, setAuthorization, setAuthorizationWithSig, setOwner, enableIrm, enableLltv, setFeeRecipient,
  owner, feeRecipient, position, market, isIrmEnabled, isLltvEnabled, isAuthorized, nonce, idToMarketParams,
  domainSeparator, extSloads]

/-! ### Deployment -/

def construct (newOwner : Address) : Tx (List Nat) := do
  Core.req (newOwner ≠ 0) (stringPayload "zero address")
  let separator ← Core.hashPacked [(DOMAIN_TYPEHASH,0,32), (← Tx.chainid,0,32), (← address,0,32)]
  Morpho.owner.set newOwner
  SetOwner.emit newOwner
  return Config.words (Word256.ofNat separator)

tx_constructor create := construct

/- Markets that are named by the hash of a struct, as a lending contract has
   them. The struct comes as an argument, goes into a hash, an event and an
   error, and `Bytes32` is a key, a field and an argument. What is held lies
   in two mappings to structs, at the slots where Morpho Blue has them. A
   supplier that sends bytes is called back with them, as there. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

abi_struct! MarketParams {
  loanToken : Address,
  collateralToken : Address,
  oracle : Address,
  irm : Address,
  lltv : U256
}

struct! Market {
  totalSupplyAssets : U128,
  totalSupplyShares : U128,
  totalBorrowAssets : U128,
  totalBorrowShares : U128,
  lastUpdate : U128,
  fee : U128
}

struct! Position {
  supplyShares : U256,
  borrowShares : U128,
  collateral : U128
}

storage! Morpho {
  owner : Address,
  feeRecipient : Address,
  position : Mapping Bytes32 (Mapping Address Position),
  market : Mapping Bytes32 Market,
  latest : Bytes32
}

interface! IMorphoSupplyCallback {
  "onMorphoSupply(uint256,bytes)()" (assets : U256) (data : CallBytes) : Unit
}

interface! IOracle {
  "price()(uint256)" view : U256
}

interface! IIrm {
  "borrowRate((address,address,address,address,uint256),uint256)(uint256)"
    (marketParams : MarketParams) (borrowed : U256) : U256
}

event! CreateMarket (indexed id : Bytes32) (marketParams : MarketParams)
event! Supply (indexed id : Bytes32) (indexed caller : Address) (indexed onBehalf : Address)
  (assets : U256) (shares : U256)

error! NotCreated (id : Bytes32)
error! AlreadyCreated (marketParams : MarketParams)

/-- `keccak256(abi.encode(marketParams))`. -/
def MarketParams.id (p : MarketParams) : Tx Bytes32 := do
  let digest ← Core.hashPacked [(p.loanToken.val,0,32), (p.collateralToken.val,0,32), (p.oracle.val,0,32),
    (p.irm.val,0,32), (p.lltv.val,0,32)]
  return Word256.ofNat digest

@[external "createMarket((address,address,address,address,uint256))()"]
def createMarket (marketParams : MarketParams) : Tx (List Nat) := do
  let id ← marketParams.id
  Core.req ((← Morpho.market.lastUpdate.get id) = 0) (AlreadyCreated marketParams)
  Morpho.market.lastUpdate.set id (Word256.ofNat (← timestamp))
  Morpho.latest.set id
  CreateMarket.emit id marketParams
  return []

/-- The shares for `assets`, rounded down. As in Morpho Blue, a market counts a
    million shares and one asset more than it has. -/
def sharesFor (assets total shares : U256) : Tx U256 := do
  (← assets * (← shares + (1000000 : U256))) / (← total + (1 : U256))

@[external "supply((address,address,address,address,uint256),uint256,address,bytes)(uint256)"]
def supply (marketParams : MarketParams) (assets : U256) (onBehalf : Address) (data : CallBytes) : Tx U256 := do
  let id ← marketParams.id
  -- One hash for each struct, whatever is read or written of it.
  let market ← Morpho.market.at id
  Core.req ((← Market.lastUpdate.getAt market) ≠ 0) (NotCreated id)
  let total ← Market.totalSupplyAssets.getAt market
  let issued ← Market.totalSupplyShares.getAt market
  let shares ← sharesFor assets total issued
  let position ← Morpho.position.at id onBehalf
  Position.supplyShares.setAt position (← (← Position.supplyShares.getAt position) + shares)
  Market.totalSupplyShares.setAt market (← issued + shares)
  Market.totalSupplyAssets.setAt market (← total + assets)
  let sender := Address.ofWord (← caller)
  Supply.emit id sender onBehalf assets shares
  if data.len ≠ 0 then IMorphoSupplyCallback.onMorphoSupply sender assets data
  return shares

@[external "supplyCollateral((address,address,address,address,uint256),uint256,address)()"]
def supplyCollateral (marketParams : MarketParams) (assets : U256) (onBehalf : Address) : Tx (List Nat) := do
  let id ← marketParams.id
  Core.req ((← Morpho.market.lastUpdate.get id) ≠ 0) (NotCreated id)
  let held ← Morpho.position.collateral.get id onBehalf
  Morpho.position.collateral.set id onBehalf (← held + assets)
  return []

@[external "market(bytes32)(uint128,uint128,uint128,uint128,uint128,uint128)"]
def market (id : Bytes32) : View (List Nat) := do
  let m ← Morpho.market.at id
  let supplyAssets ← Market.totalSupplyAssets.getAt m
  let supplyShares ← Market.totalSupplyShares.getAt m
  let borrowAssets ← Market.totalBorrowAssets.getAt m
  let borrowShares ← Market.totalBorrowShares.getAt m
  let lastUpdate ← Market.lastUpdate.getAt m
  let fee ← Market.fee.getAt m
  return [supplyAssets.val, supplyShares.val, borrowAssets.val, borrowShares.val, lastUpdate.val, fee.val]

@[external "position(bytes32,address)(uint256,uint128,uint128)"]
def position (id : Bytes32) (who : Address) : View (List Nat) := do
  let p ← Morpho.position.at id who
  let supplyShares ← Position.supplyShares.getAt p
  let borrowShares ← Position.borrowShares.getAt p
  let collateral ← Position.collateral.getAt p
  return [supplyShares.val, borrowShares.val, collateral.val]

/-- The price that the market's oracle has now. -/
@[external "collateralPrice((address,address,address,address,uint256))(uint256)"]
def collateralPrice (marketParams : MarketParams) : Query U256 := IOracle.price marketParams.oracle

/-- What the rate model asks for what is borrowed, and whether it answered. -/
@[external "borrowRate((address,address,address,address,uint256))(bool,uint256)"]
def borrowRate (marketParams : MarketParams) : Tx (List Nat) := do
  let borrowed ← Morpho.market.totalBorrowAssets.get (← marketParams.id)
  IIrm.borrowRate.tryCall marketParams.irm marketParams borrowed
    (fun rate => return [1,rate.val]) (fun _ => return [0,0])

@[external "latest()(bytes32)"]
def latest : View (List Nat) := do
  let id ← Morpho.latest.get
  return [id.val]

tx_dispatch dispatch [createMarket, supply, supplyCollateral, market, position, collateralPrice,
  borrowRate, latest]

/- Markets that are named by the hash of a struct, as a lending contract has
   them. The struct comes as an argument, goes into a hash, an event and an
   error, and `Bytes32` is a key, a field and an argument. A supplier that
   sends bytes is called back with them, as Morpho Blue does. -/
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

storage! Markets {
  owner : Address,
  created : Mapping Bytes32 Bool,
  supplied : Mapping Bytes32 (Mapping Address U256),
  latest : Bytes32
}

event! CreateMarket (indexed id : Bytes32) (marketParams : MarketParams)
event! Supply (indexed id : Bytes32) (indexed caller : Address) (indexed onBehalf : Address) (assets : U256)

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
  Core.req (!(← Markets.created.get id)) (AlreadyCreated marketParams)
  Markets.created.set id true
  Markets.latest.set id
  CreateMarket.emit id marketParams
  return []

/-- `onMorphoSupply(uint256,bytes)` of the caller. -/
def onSupply (assets : U256) (data : CallBytes) : Tx Unit := do
  let input ← Tx.forward 0x2075be03 [assets.val] data
  succeed (← call (← caller) 0 (← gas) input)

@[external "supply((address,address,address,address,uint256),uint256,address,bytes)(uint256)"]
def supply (marketParams : MarketParams) (assets : U256) (onBehalf : Address) (data : CallBytes) : Tx U256 := do
  let id ← marketParams.id
  Core.req (← Markets.created.get id) (NotCreated id)
  let held ← Markets.supplied.get id onBehalf
  Markets.supplied.set id onBehalf (← held + assets)
  Supply.emit id (Address.ofWord (← caller)) onBehalf assets
  if data.len ≠ 0 then onSupply assets data
  return assets

@[external "supplied(bytes32,address)(uint256)"]
def supplied (id : Bytes32) (who : Address) : View U256 := Markets.supplied.get id who

@[external "latest()(bytes32)"]
def latest : View (List Nat) := do
  let id ← Markets.latest.get
  return [id.val]

tx_dispatch dispatch [createMarket, supply, supplied, latest]

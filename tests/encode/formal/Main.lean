/- Bytes and arrays of the calldata that `event!` and `interface!` write, in
   the shapes that Safe v1.4.1 has: the owners of `SafeSetup`, the bytes of
   `SafeMultiSigTransaction`, of a guard and of a contract that signs. The
   methods check nothing else and keep nothing. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

event! SafeSetup (indexed initiator : Address) (owners : CallArray Address) (threshold : U256)
  (initializer : Address) (fallbackHandler : Address)
event! SafeMultiSigTransaction (to : Address) (value : U256) (data : CallBytes) (operation : U8)
  (signatures : CallBytes)
event! Batched (indexed kind : Bytes4) (values : CallArray U256) (targets : CallArray Address)

interface! ISignatureValidator {
  "isValidSignature(bytes,bytes)(bytes4)" view (data : CallBytes) (signature : CallBytes) : Bytes4
}

interface! IERC165 {
  "supportsInterface(bytes4)(bool)" view (id : Bytes4) : Bool
}

interface! IOracle {
  "quote(uint256[],bytes32[])(uint256)" view (amounts : CallArray U256) (ids : CallArray Bytes32) : U256
  "note(bytes)(uint256)" view (path : CallBytes) : U256
}

interface! ITarget {
  "batch(address[],uint256[],bytes)()" (targets : CallArray Address) (values : CallArray U256) (data : CallBytes) : Unit
  "pay(uint8,address[])(bool)" (kind : U8) (targets : CallArray Address) : Bool
}

@[external "setup(address[] owners, uint256 threshold, address initializer, address fallbackHandler)()"]
def setup (owners : CallArray Address) (threshold : U256) (initializer fallbackHandler : Address) : Tx Unit := do
  SafeSetup.emit (Address.ofWord (← caller)) owners threshold initializer fallbackHandler

@[external "execute(address to, uint256 value, bytes data, uint256 operation, bytes signatures)()"]
def execute (to : Address) (value : U256) (data : CallBytes) (operation : U256) (signatures : CallBytes) : Tx Unit := do
  SafeMultiSigTransaction.emit to value data operation signatures

@[external "batched(bytes32 kind, uint256[] values, address[] targets)()"]
def batched (kind : Bytes32) (values : CallArray U256) (targets : CallArray Address) : Tx Unit := do
  Batched.emit kind values targets

/-- What the contract `owner` says of a signature, as it answers. -/
@[external "approved(address owner, bytes data, bytes signature)(bytes32)"]
def approved (owner : Address) (data signature : CallBytes) : Query Bytes32 := do
  let magic ← ISignatureValidator.isValidSignature owner data signature
  return magic

@[external "knows(address who, bytes32 id)(bool)"]
def knows (who : Address) (id : Bytes32) : Query Bool := do
  let yes ← IERC165.supportsInterface who id
  return yes

@[external "quote(address oracle, uint256[] amounts, bytes32[] ids)(uint256)"]
def quote (oracle : Address) (amounts : CallArray U256) (ids : CallArray Bytes32) : Query U256 := do
  let price ← IOracle.quote oracle amounts ids
  return price

/-- One `bytes` at the end of a view, and what a call that failed says. -/
@[external "noted(address oracle, bytes path)(uint256)"]
def noted (oracle : Address) (path : CallBytes) : Tx U256 := do
  let x ← IOracle.note oracle path
  IOracle.note.tryCall oracle path (fun y => do return ← x + y) (fun _ => do return x)

@[external "batch(address target, address[] targets, uint256[] values, bytes data)()"]
def batch (target : Address) (targets : CallArray Address) (values : CallArray U256) (data : CallBytes) : Tx Unit := do
  ITarget.batch target targets values data

@[external "pay(address target, uint256 kind, address[] targets)(bool)"]
def pay (target : Address) (kind : U256) (targets : CallArray Address) : Tx Bool := do
  let ok ← ITarget.pay target kind targets
  return ok

tx_dispatch dispatch [setup, execute, batched, approved, knows, quote, noted, batch, pay]

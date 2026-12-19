/- Layout and log declarations elaborate to literal slots, mapping paths
   and event signatures. The structural reader checks the resulting terms. -/
import Tarn.TxProto.Actions
import Tarn.Surface.PreludeABI

namespace Tarn.TxProto
open Lean Elab Command

private structure Field where
  sol : String
  size : Nat
  depth : Nat := 0

private partial def field (t : Term) : CommandElabM Field := do
  match t with
  | `(($inner:term)) => field inner
  | `($m:ident $key:ident $value:term) =>
    unless m.getId == `Mapping && key.getId == `Address do
      throwErrorAt t "expected Mapping Address value"
    let v ← field value
    return ⟨"mapping(address=>" ++ v.sol ++ ")", 32, v.depth + 1⟩
  | `($id:ident) =>
    match id.getId with
    | `Bool => return ⟨"bool", 1, 0⟩
    | `Address => return ⟨"address", 20, 0⟩
    | _ =>
      let name := id.getId.toString
      if name.startsWith "U" then
        if let some w := (name.drop 1).toString.toNat? then
          if 0 < w && w ≤ 256 && w % 8 == 0 then return ⟨s!"uint{w}", w / 8, 0⟩
      throwErrorAt t "expected Bool, Address or a byte-aligned U8 through U256"
  | _ => throwErrorAt t "unsupported storage type"

-- Solidity's low-end packing within one slot. This surface exposes
-- whole-word access only, so reject any adjacent packed fields for now.
elab "storage! " ns:ident " {" fields:(ident " : " term),* "}" : command => do
  let mut slots := #[]
  let mut slot := 0
  let mut offset := 0
  for pair in fields.getElems do
    let id := pair.raw[0].getId
    let ty ← field ⟨pair.raw[2]⟩
    if offset + ty.size > 32 then
      slot := slot + 1
      offset := 0
    if offset != 0 then throwErrorAt pair "packed neighbours require masked writes"
    let name := mkIdent (ns.getId ++ id)
    let n := quote slot
    if ty.depth == 0 then
      elabCommand (← `(abbrev $name : Nat := $n))
    else
      let args := (Array.range ty.depth).map fun i => mkIdent (.mkSimple s!"key{i}")
      elabCommand (← `(def $name $[($args : Nat)]* : Tx Nat := mappingSlot [$args,*] $n))
    slots := slots.push <| Json.mkObj [
      ("name", toJson id.toString), ("type", toJson ty.sol), ("slot", toJson slot),
      ("offset", toJson offset), ("bytes", toJson ty.size),
      ("mappingBase", if ty.depth > 0 then toJson slot else Json.null)]
    offset := offset + ty.size
  let lock := mkIdent (ns.getId ++ `layout)
  let json := Json.mkObj [("version", toJson 1), ("fields", Json.arr slots)]
  elabCommand (← `(def $lock : String := $(quote (json.pretty ++ "\n"))))

-- A single static data word and up to three indexed addresses.
elab "event! " id:ident args:("(" (&"indexed")? (ident <|> &"from" <|> &"to") " : " ident ")")+ : command => do
  unless args.size ≤ 4 do throwErrorAt id "expected at most three indexed addresses"
  let mut names := #[]
  for arg in args, i in [:args.size] do
    let indexed := !arg.raw[1].isNone
    if i+1 == args.size then
      unless !indexed && arg.raw[4].getId == `U256 do throwErrorAt arg "expected a U256 data word"
    else
      unless indexed && arg.raw[4].getId == `Address do throwErrorAt arg "expected indexed Address"
      names := names.push (mkIdent (.mkSimple s!"topic{i}"))
  let sig := id.getId.toString ++ "(" ++ String.join (List.replicate names.size "address,") ++ "uint256)"
  let digest := ABI.keccak256 (sig.toUTF8.data.toList.map UInt8.toNat)
  let topic := mkIdent (id.getId ++ `topic)
  elabCommand (← `(abbrev $topic : Nat := $(quote digest)))
  elabCommand (← `(def $id $[($names : Nat)]* (data : U256) : Tx Unit :=
    logWord [$topic, $names,*] data))

end Tarn.TxProto

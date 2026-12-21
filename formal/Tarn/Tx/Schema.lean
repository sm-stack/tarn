/- Layout and log declarations elaborate to literal slots, mapping paths
   and event signatures. The structural reader checks the resulting terms. -/
import Tarn.Tx.Actions
import Tarn.Surface.PreludeABI

namespace Tarn.Tx
open Lean Elab Command

initialize events : SimplePersistentEnvExtension (String × Name) (Array (String × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

initialize accessors : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

private def expose (id : Ident) : CommandElabM Unit := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  modifyEnv fun env => accessors.addEntry env n

/-- Expose a helper when specializing ordered external handlers. -/
elab "tx_inline " id:ident : command => expose id

private def encode (ty : String) (x : Ident) : CommandElabM Term := do
  if ty == "bool" then `(boolWord $x) else `(($x).val)

private def scalarType (ty : String) : CommandElabM Term := do
  match ty with
  | "bool" => `(Bool)
  | "address" => `(Address)
  | "uint256" => `(U256)
  | _ => throwError "expected Address, Bool or U256"

private structure Field where
  sol : String
  leaf : String
  size : Nat
  depth : Nat := 0

private partial def field (t : Term) : CommandElabM Field := do
  match t with
  | `(($inner:term)) => field inner
  | `($m:ident $key:ident $value:term) =>
    unless m.getId == `Mapping && key.getId == `Address do
      throwErrorAt t "expected Mapping Address value"
    let v ← field value
    return ⟨"mapping(address=>" ++ v.sol ++ ")", v.leaf, 32, v.depth + 1⟩
  | `($id:ident) =>
    match id.getId with
    | `Bool => return ⟨"bool", "bool", 1, 0⟩
    | `Address => return ⟨"address", "address", 20, 0⟩
    | _ =>
      let name := id.getId.toString
      if name.startsWith "U" then
        if let some w := (name.drop 1).toString.toNat? then
          if 0 < w && w ≤ 256 && w % 8 == 0 then return ⟨s!"uint{w}", s!"uint{w}", w / 8, 0⟩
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
    -- Retain the raw slot/path for specifications about storage layout.
    if ["uint256", "bool", "address"].contains ty.leaf then
      let getId := mkIdent (name.getId ++ `get)
      let setId := mkIdent (name.getId ++ `set)
      let args := (Array.range ty.depth).map fun i => mkIdent (.mkSimple s!"key{i}")
      let keys ← args.mapM (encode "address")
      let t ← scalarType ty.leaf
      let x := mkIdent `newValue
      let v ← encode ty.leaf x
      let load (key : Term) : CommandElabM Term := do
        match ty.leaf with
        -- Only canonical 1 is true. Inherited dirty slots may differ from
        -- Solidity's nonzero test, so validate inherited storage separately.
        | "bool" => `(View.readSlot $key >>= fun w => pure (decide (w.val = 1)))
        | "address" => `(View.readSlot $key >>= fun w => pure (Address.ofWord w.val))
        | _ => `(View.readSlot $key)
      let key := mkIdent `slotKey
      let read ← if args.isEmpty then load n else
        `(View.mappingSlot [$keys,*] $n >>= fun $key => $(← load key))
      let write ← if args.isEmpty then `(sstore $n $v) else
        `(mappingSlot [$keys,*] $n >>= fun $key => sstore $key $v)
      elabCommand (← `(def $getId $[($args : Address)]* : View $t := $read))
      elabCommand (← `(def $setId $[($args : Address)]* ($x : $t) : Tx Unit := $write))
      expose getId
      expose setId
    slots := slots.push <| Json.mkObj [
      ("name", toJson id.toString), ("type", toJson ty.sol), ("slot", toJson slot),
      ("offset", toJson offset), ("bytes", toJson ty.size),
      ("mappingBase", if ty.depth > 0 then toJson slot else Json.null)]
    offset := offset + ty.size
  let lock := mkIdent (ns.getId ++ `layout)
  let json := Json.mkObj [("version", toJson 1), ("fields", Json.arr slots)]
  elabCommand (← `(def $lock : String := $(quote (json.pretty ++ "\n"))))

-- Solidity static event fields. The signature follows declaration order,
-- while indexed and non-indexed words form two separate ordered streams.
elab "event! " id:ident args:("(" (&"indexed")? (ident <|> &"from" <|> &"to") " : " ident ")")+ : command => do
  let mut types := #[]
  let mut params := #[]
  let mut names := #[]
  let mut topics := #[]
  let mut data := #[]
  let mut legacy := true
  for arg in args, i in [:args.size] do
    let indexed := !arg.raw[1].isNone
    let f ← field ⟨arg.raw[4]⟩
    let x := mkIdent (.mkSimple s!"field{i}")
    types := types.push f.sol
    params := params.push (← scalarType f.sol)
    names := names.push x
    let v ← encode f.sol x
    if indexed then topics := topics.push v else data := data.push v
    legacy := legacy && (if i+1 == args.size then !indexed && f.sol == "uint256"
                         else indexed && f.sol == "address")
  unless topics.size ≤ 3 && data.size ≤ 7 do throwErrorAt id "expected ≤3 indexed and ≤7 data words"
  let sig := id.getId.getString! ++ "(" ++ String.intercalate "," types.toList ++ ")"
  let digest := ABI.keccak256 (sig.toUTF8.data.toList.map UInt8.toNat)
  let topic := mkIdent (id.getId ++ `topic)
  elabCommand (← `(abbrev $topic : Nat := $(quote digest)))
  let topicName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo topic
  modifyEnv fun env => events.addEntry env (sig, topicName)
  let send := mkIdent (id.getId ++ `emit)
  let ts := #[(topic : Term)] ++ topics
  elabCommand (← `(def $send $[($names : $params)]* : Tx Unit := logWords [$ts,*] [$data,*]))
  expose send
  if legacy then
    let raw := names.pop
    elabCommand (← `(def $id $[($raw : Nat)]* (word : U256) : Tx Unit :=
      logWord [$topic, $raw,*] word))

-- A single dynamic string has a fixed offset, byte length and padded body.
elab "abiString! " s:str : term => do
  let bs := s.getString.toUTF8
  let mut words := #[32, bs.size]
  for i in [:bs.size:32] do
    let mut n := 0
    for j in [i:i+32] do
      n := n * 256 + (if h : j < bs.size then bs[j].toNat else 0)
    words := words.push n
  return toExpr words.toList

end Tarn.Tx

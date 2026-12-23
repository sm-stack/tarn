/- Layout, log and error declarations elaborate to literal slots, mapping
   paths and signatures. The structural reader checks the resulting terms. -/
import Tarn.Tx.Calls
import Tarn.Surface.PreludeABI

namespace Tarn.Tx
open Lean Elab Command

/-- For `who = owner` as a test. Words have this from `Types`. -/
instance : DecidableEq Address := fun a b =>
  decidable_of_iff (a.val = b.val) (by cases a; cases b; simp)

initialize events : SimplePersistentEnvExtension (String × Name) (Array (String × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

/-- The signature of each `error!`, the definition and its selector. -/
initialize errors : SimplePersistentEnvExtension (String × Name × Name) (Array (String × Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

initialize accessors : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

def expose (id : Ident) : CommandElabM Unit := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  modifyEnv fun env => accessors.addEntry env n

/-- Expose a helper when specializing ordered external handlers. -/
elab "tx_inline " id:ident : command => expose id

def fieldWord (ty : String) (x : Ident) : CommandElabM Term := do
  if ty == "bool" then `(boolWord $x) else `(($x).val)

def scalarType (ty : String) : CommandElabM Term := do
  match ty with
  | "bool" => `(Bool)
  | "address" => `(Address)
  | "uint256" => `(U256)
  | _ => throwError "expected Address, Bool or U256"

private structure Field where
  sol : String
  leaf : String
  size : Nat
  /-- The key types of a mapping, the outermost first. -/
  keys : List String := []

-- How a getter and a setter see one field: a word of its own, or bits
-- `shift` up to `shift + 8*size` of a word it shares.
private structure Place where
  shift : Nat := 0
  shared : Bool := false

def fieldValue (ty : String) (w : Term) : CommandElabM Term := do
  -- Only canonical 1 is true. Inherited dirty slots may differ from
  -- Solidity's nonzero test, so validate inherited storage separately.
  match ty with
  | "bool" => `(decide ($w = 1))
  | "address" => `(Address.ofWord $w)
  | _ => throwError "expected Address or Bool"

private def getField (ty : Field) (p : Place) (w : Ident) : CommandElabM Term := do
  let mask := quote (2^(8*ty.size)-1)
  let sh := quote p.shift
  match ty.leaf with
  | "uint256" => `($w)
  -- Spelled out, so that the instance of `decide` names the same word.
  | "bool" => fieldValue "bool" (← if p.shared then `(wand (wshr $sh ($w).val) $mask) else `(($w).val))
  | "address" => fieldValue "address" (← if p.shared then `(wshr $sh ($w).val) else `(($w).val))
  | _ => `(U256.field $sh $mask $w)

-- A narrow integer that does not fit reverts with empty data.
private def putField (ty : Field) (p : Place) (key : Term) (x : Ident) : CommandElabM Term := do
  let v ← fieldWord ty.leaf x
  let ones := 2^(8*ty.size)-1
  let write ← if p.shared then
      `(Tx.readSlot $key >>= fun old =>
        sstore $key (withField $(quote p.shift) $(quote (W-1-ones*2^p.shift)) old.val $v))
    else `(sstore $key $v)
  if ["uint256","bool","address"].contains ty.leaf then return write
  `(Core.req (decide ($v ≤ $(quote ones))) [] >>= fun _ => $write)

private partial def field (t : Term) : CommandElabM Field := do
  match t with
  | `(($inner:term)) => field inner
  | `($m:ident $key:ident $value:term) =>
    let k ← match m.getId, key.getId with
      | `Mapping, `Address => pure "address"
      | `Mapping, `U256 => pure "uint256"
      | _, _ => throwErrorAt t "expected Mapping Address value or Mapping U256 value"
    let v ← field value
    return ⟨"mapping(" ++ k ++ "=>" ++ v.sol ++ ")", v.leaf, 32, k :: v.keys⟩
  | `($id:ident) =>
    match id.getId with
    | `Bool => return ⟨"bool", "bool", 1, []⟩
    | `Address => return ⟨"address", "address", 20, []⟩
    | _ =>
      let name := id.getId.toString
      if name.startsWith "U" then
        if let some w := (name.drop 1).toString.toNat? then
          if 0 < w && w ≤ 256 && w % 8 == 0 then return ⟨s!"uint{w}", s!"uint{w}", w / 8, []⟩
      throwErrorAt t "expected Bool, Address or a byte-aligned U8 through U256"
  | _ => throwErrorAt t "unsupported storage type"

-- Solidity's low-end packing. A field alone in its slot is written as a
-- whole word. Fields that share one are read and written under a mask.
elab "storage! " ns:ident " {" fields:(ident " : " term),* "}" : command => do
  let mut slots := #[]
  let mut places := #[]
  let mut next := 0
  let mut used := 0
  for pair in fields.getElems do
    let ty ← field ⟨pair.raw[2]⟩
    if used + ty.size > 32 then
      next := next + 1
      used := 0
    places := places.push (ty,next,used)
    used := used + ty.size
  for pair in fields.getElems, (ty,slot,offset) in places do
    let id := pair.raw[0].getId
    let place : Place := ⟨8*offset,(places.filter (·.2.1 == slot)).size > 1⟩
    let name := mkIdent (ns.getId ++ id)
    let n := quote slot
    let args := ty.keys.toArray.mapIdx fun i _ => mkIdent (.mkSimple s!"key{i}")
    if args.isEmpty then
      elabCommand (← `(abbrev $name : Nat := $n))
    else
      elabCommand (← `(def $name $[($args : Nat)]* : Tx Nat := mappingSlot [$args,*] $n))
    -- Retain the raw slot/path for specifications about storage layout.
    if place.shared then
      let of_ := mkIdent (name.getId ++ `of)
      elabCommand (← `(abbrev $of_ (word : Nat) : Nat :=
        fieldOf $(quote place.shift) $(quote (2^(8*ty.size)-1)) word))
    do
      let getId := mkIdent (name.getId ++ `get)
      let setId := mkIdent (name.getId ++ `set)
      let keys ← args.mapM (fieldWord "address")
      let kinds ← ty.keys.toArray.mapM scalarType
      let t ← if ["bool","address"].contains ty.leaf then scalarType ty.leaf else `(U256)
      let x := mkIdent `newValue
      let load (key : Term) : CommandElabM Term := do
        if ty.leaf == "uint256" then `(View.readSlot $key) else
          let w := mkIdent `w
          `(View.readSlot $key >>= fun $w => pure $(← getField ty place w))
      let key := mkIdent `slotKey
      let read ← if args.isEmpty then load n else
        `(View.mappingSlot [$keys,*] $n >>= fun $key => $(← load key))
      let write ← if args.isEmpty then putField ty place n x else
        `(mappingSlot [$keys,*] $n >>= fun $key => $(← putField ty place key x))
      elabCommand (← `(def $getId $[($args : $kinds)]* : View $t := $read))
      elabCommand (← `(def $setId $[($args : $kinds)]* ($x : $t) : Tx Unit := $write))
      expose getId
      expose setId
    slots := slots.push <| Json.mkObj [
      ("name", toJson id.toString), ("type", toJson ty.sol), ("slot", toJson slot),
      ("offset", toJson offset), ("bytes", toJson ty.size),
      ("mappingBase", if !ty.keys.isEmpty then toJson slot else Json.null)]
  let lock := mkIdent (ns.getId ++ `layout)
  let json := Json.mkObj [("version", toJson 1), ("fields", Json.arr slots)]
  elabCommand (← `(def $lock : String := $(quote (json.pretty ++ "\n"))))

/-- The name of a parameter as the source has it, for named arguments and for
    the ABI. `from` and `to` are tokens of Lean and no identifiers. Solidity
    takes no name twice, and here the second would hide the first. -/
private def paramName (x : Syntax) (before : Array Ident) : CommandElabM Ident := do
  let name := if x.isIdent then x.getId.eraseMacroScopes else .mkSimple x[0].getAtomVal
  if before.any (·.getId == name) then throwErrorAt x "two parameters are called {name}"
  return mkIdentFrom x name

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
    let x ← paramName arg.raw[2] names
    types := types.push f.sol
    params := params.push (← scalarType f.sol)
    names := names.push x
    let v ← fieldWord f.sol x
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
  -- A parameter can have the name of the event, which would hide the topic.
  let topic := mkIdent (`_root_ ++ topicName)
  let ts := #[(topic : Term)] ++ topics
  elabCommand (← `(def $send $[($names : $params)]* : Tx Unit := logWords [$ts,*] [$data,*]))
  expose send
  if legacy then
    let raw := names.pop
    elabCommand (← `(def $id $[($raw : Nat)]* (word : U256) : Tx Unit :=
      logWord [$topic, $raw,*] word))

/-- A Solidity error of static values. `Short a b` is the bytes to revert
    with, for `throw` and `Core.req`: the selector, then a word for each. -/
elab "error! " id:ident args:("(" (ident <|> &"from" <|> &"to") " : " ident ")")* : command => do
  let short := id.getId.getString!
  if short == "Error" || short == "Panic" then throwErrorAt id "Solidity reserves the name {short}"
  let mut types := #[]
  let mut params := #[]
  let mut names := #[]
  let mut data := #[]
  for arg in args do
    let f ← field ⟨arg.raw[3]⟩
    let x ← paramName arg.raw[1] names
    types := types.push f.sol
    params := params.push (← scalarType f.sol)
    names := names.push x
    data := data.push (← fieldWord f.sol x)
  let sig := short ++ "(" ++ String.intercalate "," types.toList ++ ")"
  let digest := ABI.keccak256 (sig.toUTF8.data.toList.map UInt8.toNat)
  let sel := mkIdent (id.getId ++ `selector)
  elabCommand (← `(abbrev $sel : Nat := $(quote (digest >>> 224))))
  let name (x : Ident) := liftCoreM <| realizeGlobalConstNoOverloadWithInfo x
  let sel := mkIdent (`_root_ ++ (← name sel))
  elabCommand (← `(def $id $[($names : $params)]* : List Nat := callData $sel [$data,*]))
  expose id
  let entry := (sig,← name id,← name sel)
  modifyEnv fun env => errors.addEntry env entry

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

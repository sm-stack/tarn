/- Layout, log and error declarations elaborate to literal slots, mapping
   paths and signatures. The structural reader checks the resulting terms. -/
import Tarn.Tx.Query
import Tarn.Tx.Signed
import Tarn.Tx.Tables
import Tarn.Surface.SurfaceAbi

namespace Tarn.Tx
open Lean Elab Command

-- `Error(string)` of a written text, for `throw` and `Core.req`.
export Surface (stringPayload)

/-- For `who = owner` as a test. Words have this from `Types`. -/
instance : DecidableEq Address := fun a b =>
  decidable_of_iff (a.val = b.val) (by cases a; cases b; simp)

initialize accessors : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

/-- Each struct of `abi_struct!`, with the name and the ABI type of its fields. -/
initialize structs : SimplePersistentEnvExtension (Name × Array (String × String)) (Array (Name × Array (String × String))) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

/-- A field of a `struct!`: its name, its type in Lean and in Solidity, and
    where it lies from the first slot on. `size` and `offset` are bytes. -/
structure Member where
  name : String
  leaf : String
  slot : Nat
  offset : Nat
  size : Nat

/-- Where a struct of `struct!` starts in storage. `S` names the struct, so
    that a handle of one is no handle of another, and no slot is one. -/
structure At (S : Type) where
  base : Nat

/-- Each struct of `struct!`: how many slots it has, and its fields. -/
initialize records : SimplePersistentEnvExtension (Name × Nat × Array Member) (Array (Name × Nat × Array Member)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

def expose (id : Ident) : CommandElabM Unit := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  modifyEnv fun env => accessors.addEntry env n

/-- Expose a helper when specializing ordered external handlers. -/
elab "tx_inline " id:ident : command => expose id

/-- The width of `int24` and of `I24`. -/
private def signedType? (name : String) : Option Nat :=
  if name.startsWith "I" then ABI.signedBits? ("int" ++ (name.drop 1).toString) else none

/-- The width of `uint24`. -/
def unsignedBits? (ty : String) : Option Nat := do
  let bits ← (← ty.dropPrefix? "uint").toString.toNat?
  if 0 < bits && bits ≤ 256 && bits % 8 == 0 && ty == s!"uint{bits}" then some bits else none

/-- The type of the ABI that a name of Lean stands for, one word each. -/
private def wordType? (name : Name) : Option String :=
  [(`Address,"address"),(`Bool,"bool"),(`U256,"uint256"),(`Bytes32,"bytes32")].lookup name <|>
    (signedType? name.toString).map (s!"int{·}") <|>
    ((name.toString.dropPrefix? "U").bind fun w => unsignedBits? ("uint" ++ w.toString)).map (s!"uint{·}")

def fieldWord (ty : String) (x : Term) : CommandElabM Term := do
  if ty == "bool" then `(boolWord $x) else `(($x).val)

def scalarType (ty : String) : CommandElabM Term := do
  match ty with
  | "bool" => `(Bool)
  | "address" => `(Address)
  | "uint256" => `(U256)
  | "bytes32" => `(Bytes32)
  | _ =>
    if let some bits := ABI.signedBits? ty then `(IntN $(quote bits))
    else throwError "expected Address, Bool, U256, Bytes32 or I8 through I256"

private def leafType (leaf : String) : CommandElabM Term :=
  if ["bool","address","bytes32"].contains leaf || (ABI.signedBits? leaf).isSome then scalarType leaf else `(U256)

/-- A struct of the ABI whose members are all static: a tuple in a signature.
    A method takes it as a word for each member, checked as an argument of that
    type is, and an event or an error writes it the same way. A U8 to a U248
    is a U256 that is tested wherever the struct is read or written. -/
elab "abi_struct! " id:ident " {" fields:(ident " : " term),* "}" : command => do
  let mut names : Array Ident := #[]
  let mut types := #[]
  let mut members := #[]
  for pair in fields.getElems do
    let name : Ident := ⟨pair.raw[0]⟩
    let type : Term := ⟨pair.raw[2]⟩
    let some ty := wordType? type.raw.getId
      | throwErrorAt type "a member of abi_struct! is Address, Bool, Bytes32, U8 through U256 or I8 through I256, not {type}. A tuple with a dynamic member is not supported"
    names := names.push name
    types := types.push (← leafType ty)
    members := members.push (name.getId.toString,ty)
  if members.isEmpty then throwErrorAt id "a struct has a member"
  elabCommand (← `(structure $id where $[$names:ident : $types]*))
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  modifyEnv fun env => structs.addEntry env (name,members)

private structure Field where
  sol : String
  leaf : String
  size : Nat
  /-- The key types of a mapping, the outermost first. -/
  keys : List String := []
  /-- The `struct!` that a mapping leads to. -/
  record : Option Name := none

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
  | "bytes32" => `((⟨($w).val,($w).bound⟩ : Bytes32))
  -- Spelled out, so that the instance of `decide` names the same word.
  | "bool" => fieldValue "bool" (← if p.shared then `(wand (wshr $sh ($w).val) $mask) else `(($w).val))
  | "address" => fieldValue "address" (← if p.shared then `(wshr $sh ($w).val) else `(($w).val))
  | "int256" => `((⟨($w).val,($w).bound⟩ : I256))
  | leaf =>
    if let some bits := ABI.signedBits? leaf then `(IntN.field $(quote bits) $sh $w)
    else `(U256.field $sh $mask $w)

-- A narrow integer without a sign that does not fit reverts with empty data.
-- One with a sign has a type of its width, and its low bits are stored.
private def putField (ty : Field) (p : Place) (key : Term) (x : Ident) : CommandElabM Term := do
  let v ← fieldWord ty.leaf x
  let ones := 2^(8*ty.size)-1
  let signed := (ABI.signedBits? ty.leaf).isSome
  let v ← if signed && ty.size < 32 then `(wand $v $(quote ones)) else pure v
  let write ← if p.shared then
      `(Tx.readSlot $key >>= fun old =>
        sstore $key (withField $(quote p.shift) $(quote (W-1-ones*2^p.shift)) old.val $v))
    else `(sstore $key $v)
  if signed || ["uint256","bool","address","bytes32"].contains ty.leaf then return write
  `(Core.req (decide ($v ≤ $(quote ones))) [] >>= fun _ => $write)

private partial def field (t : Term) : CommandElabM Field := do
  match t with
  | `(($inner:term)) => field inner
  | `($m:ident $key:ident $value:term) =>
    let k ← match m.getId, key.getId with
      | `Mapping, `Address => pure "address"
      | `Mapping, `U256 => pure "uint256"
      | `Mapping, `Bytes32 => pure "bytes32"
      | `Mapping, k =>
        let some bits := signedType? k.toString
          | throwErrorAt t "a key of Mapping is Address, U256, Bytes32 or I8 through I256, not {key}"
        pure s!"int{bits}"
      | _, _ => throwErrorAt t "expected Mapping key value, as in Mapping Address U256"
    let v ← field value
    return ⟨"mapping(" ++ k ++ "=>" ++ v.sol ++ ")", v.leaf, 32, k :: v.keys, v.record⟩
  | `($id:ident) =>
    match id.getId with
    | `Bool => return ⟨"bool", "bool", 1, [], none⟩
    | `Address => return ⟨"address", "address", 20, [], none⟩
    | `Bytes32 => return ⟨"bytes32", "bytes32", 32, [], none⟩
    | _ =>
      let name := id.getId.toString
      if name.startsWith "U" then
        if let some w := (name.drop 1).toString.toNat? then
          if 0 < w && w ≤ 256 && w % 8 == 0 then return ⟨s!"uint{w}", s!"uint{w}", w / 8, [], none⟩
      if let some w := signedType? name then return ⟨s!"int{w}", s!"int{w}", w / 8, [], none⟩
      let env ← getEnv
      if let some n ← liftCoreM <| try some <$> realizeGlobalConstNoOverload id catch _ => pure none then
        if (records.getState env).any (·.1 == n) then return ⟨s!"struct {n}", "", 32, [], some n⟩
        if (structs.getState env).any (·.1 == n) then
          throwErrorAt t "declare {n} with struct! to keep it in storage: abi_struct! is for arguments, events and errors"
      throwErrorAt t "expected Bool, Address, Bytes32 or a byte-aligned U8 through U256 or I8 through I256"
  | _ => throwErrorAt t "unsupported storage type"

/-- Solidity's low-end packing in the order of the declaration: the slot of
    each field and its first byte there. A field alone in its slot is written
    as a whole word. Fields that share one are read and written under a mask. -/
private def pack (tys : Array Field) : Array (Field × Nat × Nat) := Id.run do
  let mut places := #[]
  let mut next := 0
  let mut used := 0
  for ty in tys do
    if used + ty.size > 32 then
      next := next + 1
      used := 0
    places := places.push (ty,next,used)
    used := used + ty.size
  return places

/-- What a getter reads at `key`. -/
private def loadField (ty : Field) (place : Place) (key : Term) : CommandElabM Term := do
  if ty.leaf == "uint256" then `(View.readSlot $key) else
    let w := mkIdent `w
    `(View.readSlot $key >>= fun $w => pure $(← getField ty place w))

/-- A struct in storage, for the values of a mapping. For a field `fee`,
    `Market.fee.getAt m` and `Market.fee.setAt m x` read and write it, where
    `m : At Market` is what `market.at key` gives, and `Market.fee base` is its
    slot in the struct that starts at slot `base`, for a Spec. No value of the
    whole struct exists, so the name is a type without any. -/
elab "struct! " id:ident " {" fields:(ident " : " term),* "}" : command => do
  let mut tys := #[]
  for pair in fields.getElems do
    let ty ← field ⟨pair.raw[2]⟩
    if !ty.keys.isEmpty || ty.record.isSome then
      throwErrorAt pair.raw[2] "give a field of struct! the type Bool, Address, Bytes32, U8 through U256 or I8 through I256, not {ty.sol}"
    tys := tys.push ty
  if tys.isEmpty then throwErrorAt id "give the struct a field"
  elabCommand (← `(inductive $id : Type))
  let places := pack tys
  let base := mkIdent `base
  let handle := mkIdent `handle
  let x := mkIdent `newValue
  let mut members := #[]
  for pair in fields.getElems, (ty,slot,offset) in places do
    let place : Place := ⟨8*offset,(places.filter (·.2.1 == slot)).size > 1⟩
    let name := mkIdentFrom pair.raw[0] (id.getId ++ pair.raw[0].getId)
    let key (base : Term) : CommandElabM Term := if slot == 0 then pure base else `(wadd $base $(quote slot))
    let t ← leafType ty.leaf
    elabCommand (← `(abbrev $name ($base : Nat) : Nat := $(← key base)))
    let own ← key (← `(($handle).base))
    if place.shared then
      elabCommand (← `(abbrev $(mkIdent (name.getId ++ `of)) (word : Nat) : Nat :=
        fieldOf $(quote place.shift) $(quote (2^(8*ty.size)-1)) word))
    let getId := mkIdent (name.getId ++ `getAt)
    let setId := mkIdent (name.getId ++ `setAt)
    elabCommand (← `(def $getId ($handle : At $id) : View $t := $(← loadField ty place own)))
    elabCommand (← `(def $setId ($handle : At $id) ($x : $t) : Tx Unit := $(← putField ty place own x)))
    expose getId
    expose setId
    members := members.push ⟨pair.raw[0].getId.toString,ty.leaf,slot,offset,ty.size⟩
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  modifyEnv fun env => records.addEntry env (name,(places.back?.map (·.2.1 + 1)).getD 0,members)

/-- For each field of a struct in a mapping: `m.fee.get key` and
    `m.fee.set key x`. `m.at key` is where the struct of a key starts, for
    `getAt` and `setAt`, so that several fields take one hash. -/
private def recordAccessors (name : Ident) (n : Term) (args : Array Ident) (keys kinds : Array Term)
    (record : Name) (members : Array Member) : CommandElabM Unit := do
  let at_ := mkIdent (name.getId ++ `at)
  let base := mkIdent `slotKey
  elabCommand (← `(def $at_ $[($args : $kinds)]* : View (At $(mkIdent (`_root_ ++ record))) :=
    View.mappingSlot [$keys,*] $n >>= fun $base => pure ⟨$base⟩))
  expose at_
  let x := mkIdent `newValue
  for m in members do
    let own (s : Name) := mkIdent (`_root_ ++ record ++ .mkSimple m.name ++ s)
    let getId := mkIdent (name.getId ++ .mkSimple m.name ++ `get)
    let setId := mkIdent (name.getId ++ .mkSimple m.name ++ `set)
    let t ← leafType m.leaf
    elabCommand (← `(def $getId $[($args : $kinds)]* : View $t :=
      View.mappingSlot [$keys,*] $n >>= fun $base => $(own `getAt) ⟨$base⟩))
    elabCommand (← `(def $setId $[($args : $kinds)]* ($x : $t) : Tx Unit :=
      mappingSlot [$keys,*] $n >>= fun $base => $(own `setAt) ⟨$base⟩ $x))
    expose getId
    expose setId

/-- The storage of an account: a slot or a path for each field, with what
    reads and writes it, and `layout`, the text of `storage.lock.json`. -/
elab "storage! " ns:ident " {" fields:(ident " : " term),* "}" : command => do
  let mut slots := #[]
  let mut used : Array Name := #[]
  let places := pack (← fields.getElems.mapM fun pair => field ⟨pair.raw[2]⟩)
  let all := records.getState (← getEnv)
  for pair in fields.getElems, (ty,slot,offset) in places do
    if let some r := ty.record then
      if ty.keys.isEmpty then throwErrorAt pair.raw[2] "declare the struct {r} inside a Mapping, as in Mapping Bytes32 {r}"
      unless used.contains r do used := used.push r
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
    let keys ← args.mapM (fieldWord "address")
    let kinds ← ty.keys.toArray.mapM scalarType
    if let some (r,_,members) := ty.record.bind fun r => all.find? (·.1 == r) then
      recordAccessors name n args keys kinds r members
    else
      let getId := mkIdent (name.getId ++ `get)
      let setId := mkIdent (name.getId ++ `set)
      let t ← leafType ty.leaf
      let x := mkIdent `newValue
      let key := mkIdent `slotKey
      let read ← if args.isEmpty then loadField ty place n else
        `(View.mappingSlot [$keys,*] $n >>= fun $key => $(← loadField ty place key))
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
  -- Version 2 adds the structs. A slot of a member counts from where its
  -- struct starts, and its lowest bit from the low end of that slot.
  let shapes := used.filterMap fun r => (all.find? (·.1 == r)).map fun (_,size,members) => Json.mkObj [
    ("name", toJson r.toString), ("slots", toJson size),
    ("members", Json.arr <| members.map fun m => Json.mkObj [
      ("name", toJson m.name), ("type", toJson m.leaf), ("slot", toJson m.slot),
      ("bit", toJson (8*m.offset)), ("bits", toJson (8*m.size))])]
  let json := if shapes.isEmpty then Json.mkObj [("version", toJson 1), ("fields", Json.arr slots)]
    else Json.mkObj [("version", toJson 2), ("fields", Json.arr slots), ("structs", Json.arr shapes)]
  elabCommand (← `(def $lock : String := $(quote (json.pretty ++ "\n"))))

/-- The name of a parameter as the source has it, for named arguments and for
    the ABI. `from` and `to` are tokens of Lean and no identifiers. Solidity
    takes no name twice, and here the second would hide the first. -/
private def paramName (x : Syntax) (before : Array Ident) : CommandElabM Ident := do
  let name := if x.isIdent then x.getId.eraseMacroScopes else .mkSimple x[0].getAtomVal
  if before.any (·.getId == name) then throwErrorAt x "two parameters are called {name}"
  return mkIdentFrom x name

/-- The test that `x`, a U256, fits an unsigned type narrower than that. -/
private def fits? (sol : String) (x : Term) : CommandElabM (Option Term) := do
  let some bits := unsignedBits? sol | return none
  if bits == 256 then return none
  some <$> `(decide (($x).val ≤ $(quote (2^bits-1))))

/-- What an event or an error writes of parameter `x`: its type in the
    signature, its type in Lean, its words and the tests that its narrow
    numbers fit. A struct is a tuple, and has a word for each member. Without
    `narrow` the caller has no place for a test, and takes no U8 to U248. -/
private def wordsOf (x : Ident) (type : Ident) (narrow := false) : CommandElabM (String × Term × Array Term × Array Term) := do
  let env ← getEnv
  let named ← liftCoreM <| try some <$> realizeGlobalConstNoOverload type catch _ => pure none
  if let some (name,members) := named.bind fun n => (structs.getState env).find? (·.1 == n) then
    let parts ← members.mapM fun (field,ty) => return (ty,← `($(mkIdent (`_root_ ++ name ++ .mkSimple field)) $x))
    let bounds ← parts.filterMapM fun (ty,x) => fits? ty x
    if !narrow && !bounds.isEmpty then
      throwErrorAt type "{name} has a U8 to a U248, which an error cannot test. Give the error its members as U256"
    return ("(" ++ String.intercalate "," (members.map Prod.snd).toList ++ ")",type,← parts.mapM fun (ty,x) => fieldWord ty x,bounds)
  let f ← field type
  if let some r := f.record then
    throwErrorAt type "declare {r} with abi_struct! to use it here: struct! is for storage"
  let type ← if narrow then leafType f.sol else scalarType f.sol
  return (f.sol,type,#[← fieldWord f.sol x],(← fits? f.sol x).toArray)

-- Solidity static event fields. The signature follows declaration order,
-- while indexed and non-indexed words form two separate ordered streams.
-- A U8 to a U248 that does not fit reverts with empty data, as in storage.
elab "event! " id:ident args:("(" (&"indexed")? (ident <|> &"from" <|> &"to") " : " ident ")")+ : command => do
  let mut types := #[]
  let mut params := #[]
  let mut names := #[]
  let mut topics := #[]
  let mut data := #[]
  let mut legacy := true
  let mut bounds := #[]
  for arg in args, i in [:args.size] do
    let indexed := !arg.raw[1].isNone
    let x ← paramName arg.raw[2] names
    let (sol,type,vs,fit) ← wordsOf x ⟨arg.raw[4]⟩ (narrow := true)
    bounds := bounds ++ fit
    -- Solidity puts the hash of a struct there.
    if indexed && sol.startsWith "(" then throwErrorAt arg "an indexed parameter is a word and no struct"
    types := types.push sol
    params := params.push type
    names := names.push x
    if indexed then topics := topics ++ vs else data := data ++ vs
    legacy := legacy && (if i+1 == args.size then !indexed && sol == "uint256"
                         else indexed && sol == "address")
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
  let body ← bounds.foldrM (fun b (body : Term) => `(Core.req $b [] >>= fun _ => $body)) (← `(logWords [$ts,*] [$data,*]))
  elabCommand (← `(def $send $[($names : $params)]* : Tx Unit := $body))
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
    let x ← paramName arg.raw[1] names
    let (sol,type,vs,_) ← wordsOf x ⟨arg.raw[3]⟩
    types := types.push sol
    params := params.push type
    names := names.push x
    data := data ++ vs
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

/-- A value of ABI type `ty` from the word `w` of a reply, as Solidity decodes
    it: a word that is no such value reverts with empty data. -/
private def decoded (ty : String) (w : Ident) : CommandElabM Term := do
  let within (n : Nat) (x : Term) : CommandElabM Term :=
    `(Core.req (decide (($w).val ≤ $(quote n))) [] >>= fun _ => pure $x)
  match ty with
  | "uint256" => `(pure $w)
  | "bytes32" => `(pure (⟨($w).val,($w).bound⟩ : Bytes32))
  | "bool" => within 1 (← `(decide (($w).val = 1)))
  | "address" => within (2^160-1) (← `(Address.ofWord ($w).val))
  | "int256" => `(pure (⟨($w).val,($w).bound⟩ : I256))
  | _ =>
    if let some bits := ABI.signedBits? ty then
      return ← `(Core.req (decide (signExtend $(quote bits) ($w).val = ($w).val)) [] >>= fun _ =>
        pure (⟨($w).val,($w).bound⟩ : IntN $(quote bits)))
    within (2^((ty.drop 4).toString.toNat?.getD 256)-1) w

/-- A method of another contract, called as Solidity calls it: all the gas, no
    value, and what the arguments and the answer are checked for. `view` gives
    a `Query` that sends a STATICCALL.

    `IERC20.transfer token to amount` reverts with the data of a call that
    failed. `IERC20.transfer.tryCall token to amount ok fail` goes on with
    `fail data` there, as `try` does, and what `ok` or the decoder reverts
    with is not caught. An answer that is too short or no value of its type
    reverts with empty data. A method without an answer asks first whether
    the account has code. -/
private def stub (ns : Ident) (sig : TSyntax `str) (view : Bool) (params : Array (Syntax × Ident)) (ret : Ident) :
    CommandElabM Unit := do
  let own := #[mkIdent `callee,mkIdent `ok,mkIdent `fail]
  let mut names : Array Ident := #[]
  let mut kinds : Array Term := #[]
  let mut types := #[]
  let mut words : Array Term := #[]
  let mut bounds := #[]
  let mut last : Option Ident := none
  for (x,type) in params do
    let x ← paramName x (own ++ names)
    if last.isSome then throwErrorAt type "an argument of type bytes comes last"
    if type.getId == `CallBytes then
      last := some x
      types := types.push "bytes"
      kinds := kinds.push (← `(CallBytes))
    else
      let (sol,kind,ws,fit) ← wordsOf x type (narrow := true)
      types := types.push sol
      kinds := kinds.push kind
      words := words ++ ws
      bounds := bounds ++ fit
    names := names.push x
  let named ← liftCoreM <| try some <$> realizeGlobalConstNoOverload ret catch _ => pure none
  let env ← getEnv
  if let some r := named.filter fun n => (structs.getState env).any (·.1 == n) || (records.getState env).any (·.1 == n) then
    throwErrorAt ret "a method answers with one word or with Unit, not with {r}"
  let out ← if ret.getId == `Unit then pure none else some <$> field ret
  let text := sig.getString
  let name := (text.takeWhile (· != '(')).toString
  let inputs := name ++ "(" ++ String.intercalate "," types.toList ++ ")"
  let whole := inputs ++ "(" ++ ((out.map (·.sol)).getD "") ++ ")"
  if name.isEmpty || text != whole then
    throwErrorAt sig "the parameters and the answer are those of {whole}, not of {text}"
  let method := mkIdentFrom sig (ns.getId ++ .mkSimple name)
  let selector := mkIdent (method.getId ++ `selector)
  let digest := ABI.keccak256 (inputs.toUTF8.data.toList.map UInt8.toNat)
  elabCommand (← `(abbrev $selector : Nat := $(quote (digest >>> 224))))
  let sel := mkIdent (`_root_ ++ (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo selector))
  let kind ← match out with
    | none => `(Unit)
    | some f => leafType f.leaf
  -- The same steps in `Query` and in `Tx`.
  let step (query : Bool) (q t : Name) : Ident := mkCIdent (if query then q else t)
  let sent (query : Bool) (go : Term) : CommandElabM Term := do
    -- The rule for a STATICCALL takes a constant, and this one is all the gas.
    let mut body ← if view then
        `($(step query ``Query.static ``static) ($(mkIdent `callee)).val (W - 2) input >>= fun r => $go)
      else `(gas >>= fun left => call ($(mkIdent `callee)).val 0 left input >>= fun r => $go)
    if out.isNone then
      body ← `($(step query ``Query.codeSize ``codeSize) ($(mkIdent `callee)).val >>= fun size =>
        Core.req (decide (size ≠ 0)) [] >>= fun _ => $body)
    body ← match last with
      | some b => `(Tx.forward $sel [$words,*] $b >>= fun input => $body)
      | none => `((fun input => $body) (callData $sel [$words,*]))
    bounds.foldrM (fun b (body : Term) => `(Core.req $b [] >>= fun _ => $body)) body
  let answer (query : Bool) (data : Term) : CommandElabM Term := do
    let some f := out | `(pure ())
    let w := mkIdent `w
    `($(step query ``Query.replySize ``replySize) $data >>= fun size => Core.req (decide (32 ≤ size)) [] >>= fun _ =>
      $(step query ``Query.replyWord ``replyWord) $data 0 >>= fun $w => $(← decoded f.sol w))
  if view && last.isSome then throwErrorAt sig "a view method takes no bytes"
  let callee := mkIdent `callee
  let direct ← sent view (← `($(step view ``Query.succeed ``succeed) r >>= fun _ => $(← answer view (← `(r.2)))))
  let result ← if view then `(Query $kind) else `(Tx $kind)
  elabCommand (← `(def $method ($callee : Address) $[($names : $kinds)]* : $result := $direct))
  expose method
  let tried := mkIdent (method.getId ++ `tryCall)
  let onOk := mkIdent `ok
  let onFail := mkIdent `fail
  let given ← answer false (← `(r.2))
  let body ← sent false (← `(if r.1 then $given >>= $onOk else $onFail r.2))
  elabCommand (← `(def $tried {α : Type} ($callee : Address) $[($names : $kinds)]*
    ($onOk : $kind → Tx α) ($onFail : List Nat → Tx α) : Tx α := $body))
  expose tried

/-- Methods of a contract that is called, each with its signature, its
    parameters and its answer: `"balanceOf(address)(uint256)" view (who :
    Address) : U256`. The selector is computed. `CallBytes` comes last and
    sends bytes of the calldata on, and `Unit` is no answer. -/
elab "interface! " ns:ident " {" methods:(str (&" view")? ("(" (ident <|> &"from" <|> &"to") " : " ident ")")* " : " ident)* "}" : command => do
  for m in methods do
    let params := m.raw[2].getArgs.map fun p => (p[1],(⟨p[3]⟩ : Ident))
    stub ns ⟨m.raw[0]⟩ (!m.raw[1].isNone) params ⟨m.raw[4]⟩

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

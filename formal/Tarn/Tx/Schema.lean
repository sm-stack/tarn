/- Layout declarations elaborate to literal slots and mapping paths. Those of
   the ABI are in `Interface`. What an access to a field means is in `Field`. The
   structural reader checks the resulting terms. -/
import Tarn.Tx.Field
import Tarn.Tx.Interface

namespace Tarn.Tx
open Lean Elab Command Interface

-- `Error(string)` of a written text, for `throw` and `Core.req`.
export Surface (stringPayload)

/-- For `who = owner` as a test. Words have this from `Types`. -/
instance : DecidableEq Address := fun a b =>
  decidable_of_iff (a.val = b.val) (by cases a; cases b; simp)

/-- Where a struct of `struct!` starts in storage. `S` names the struct, so
    that a handle of one is no handle of another, and no slot is one. -/
structure At (S : Type) where
  base : Nat

def fieldValue (ty : String) (w : Term) : CommandElabM Term := do
  match ty with
  | "bool" => `(decide ($w = 1))
  | "address" => `(Address.ofWord $w)
  | _ => throwError "expected Address or Bool"

private def codec (leaf : String) : CommandElabM Term := do
  match leaf with
  | "uint256" => `(Codec.uint256)
  | "bytes32" => `(Codec.bytes32)
  | "bool" => `(Codec.bool)
  | "address" => `(Codec.address)
  | "int256" => `(Codec.int256)
  | _ => match ABI.signedBits? leaf with
    | some bits => `(Codec.int $(quote bits))
    | none => `(Codec.uint)

/-- Solidity's low-end packing in the order of the declaration: the slot of
    each field, its first byte there and whether others share the slot. A field
    of more than 32 bytes is a vector and has its slots for itself. -/
private def pack (tys : Array Ty) : Array (Ty × Nat × Nat × Bool) := Id.run do
  let mut places := #[]
  let mut next := 0
  let mut used := 0
  for ty in tys do
    if used + ty.size > 32 then
      next := next + (used + 31)/32
      used := 0
    places := places.push (ty,next,used)
    used := used + ty.size
  return places.map fun (ty,slot,offset) => (ty,slot,offset,(places.filter (·.2.1 == slot)).size > 1)

/-- What the reader opens of `Field` to see the accesses. -/
def fieldNames : Array Name := #[``Field.get,``Field.set,``Field.update,``Field.add,``Field.sub,``Cell.write,``Cell.flag,``Cell.address,
  ``Codec.uint256,``Codec.bytes32,``Codec.int256,``Codec.bool,``Codec.address,``Codec.uint,``Codec.int,
  ``StorageVector.slot,``StorageVector.get,``StorageVector.set]

/-- Defines `name.field`, a field of type `ty` in the slot `key`, for the
    parameters `args`, and gives it with those applied. -/
private def define (name : Ident) (ty : Ty) (args : Array (Ident × Term)) (key : Term) (offset : Nat) (shared : Bool) :
    CommandElabM Term := do
  let (shift,mask) := (8*offset,2^(8*ty.size)-1)
  if shared then
    elabCommand (← `(abbrev $(mkIdent (name.getId ++ `of)) (word : Nat) : Nat := fieldOf $(quote shift) $(quote mask) word))
  let id := mkIdent (name.getId ++ `field)
  let (xs,types) := args.unzip
  elabCommand (← `(def $id $[($xs : $types)]* : Field $(← leafType ty.leaf) :=
    ⟨⟨$key,$(quote offset),$(quote ty.size),$(quote shared),$(quote shift),$(quote mask),$(quote (W-1-mask*2^shift)),
      by decide +kernel⟩,$(← codec ty.leaf)⟩))
  expose id
  for n in fieldNames do unless (accessors.getState (← getEnv)).contains n do
    modifyEnv fun env => accessors.addEntry env n
  `($id $xs*)

/-- The type of a field and, of a `Vector`, its length, how many slots an
    element has and the type of one. As in Solidity a vector starts a slot,
    and so does each struct in it. -/
private partial def shape (t : Term) : CommandElabM (Ty × Option (Nat × Nat × Ty)) := do
  if let `(($inner:term)) := t then return ← shape inner
  let `($m:ident $element:term $length:term) := t | return (← field t,none)
  unless m.getId == `Vector do return (← field t,none)
  let some len := length.raw.isNatLit? | throwErrorAt length "give the length of a Vector as a number"
  if len == 0 then throwErrorAt length "a Vector has an element"
  let (ty,inner) ← shape element
  unless ty.keys.isEmpty && inner.isNone do throwErrorAt element "an element of a Vector is a word or a struct of struct!, not {ty.sol}"
  if ty.record.isNone && ty.size ≤ 16 then
    throwErrorAt element "Solidity puts several {ty.sol} of an array in one slot, which Vector does not. A struct! with this field has a slot for each"
  let stride := ((records.getState (← getEnv)).find? fun r => some r.1 == ty.record).elim 1 (·.2.1)
  if len*stride > 2^64 then throwErrorAt length "a Vector has at most 2^64 slots"
  return ({ty with sol := s!"{ty.sol}[{len}]",size := 32*len*stride},some (len,stride,ty))

/-- A struct in storage, for a mapping or a vector. For a field `fee`,
    `Market.fee.getAt m` and `Market.fee.setAt m x` read and write it, where
    `m : At Market` is what `market.at key` gives, and `Market.fee base` is its
    slot in the struct that starts at slot `base`, for a Spec. No value of the
    whole struct exists, so the name is a type without any. -/
elab "struct! " id:ident " {" fields:(ident " : " term),* "}" : command => do
  let mut tys := #[]
  for pair in fields.getElems do
    let (ty,vector) ← shape ⟨pair.raw[2]⟩
    if !ty.keys.isEmpty || ty.record.isSome || vector.isSome then
      throwErrorAt pair.raw[2] "give a field of struct! the type Bool, Address, Bytes32, U8 through U256 or I8 through I256, not {ty.sol}"
    tys := tys.push ty
  if tys.isEmpty then throwErrorAt id "give the struct a field"
  elabCommand (← `(inductive $id : Type))
  let places := pack tys
  let base := mkIdent `base
  let handle := mkIdent `handle
  let x := mkIdent `newValue
  let mut members := #[]
  for pair in fields.getElems, (ty,slot,offset,shared) in places do
    let name := mkIdentFrom pair.raw[0] (id.getId ++ pair.raw[0].getId)
    let key (base : Term) : CommandElabM Term := if slot == 0 then pure base else `(wadd $base $(quote slot))
    let t ← leafType ty.leaf
    elabCommand (← `(abbrev $name ($base : Nat) : Nat := $(← key base)))
    let own ← define name ty #[(handle,← `(At $id))] (← key (← `(($handle).base))) offset shared
    let getId := mkIdent (name.getId ++ `getAt)
    let setId := mkIdent (name.getId ++ `setAt)
    elabCommand (← `(def $getId ($handle : At $id) : View $t := Field.get $own))
    elabCommand (← `(def $setId ($handle : At $id) ($x : $t) : Tx Unit := Field.set $own $x))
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

/-- For a vector `xs` of words, `xs.get i` and `xs.set i x`. For one of structs
    `xs.fee.get i`, `xs.fee.set i x` and `xs.at i`, as for a mapping. What
    these do is in `StorageVector`: here they get the fields. -/
private def vectorAccessors (name : Ident) (ty : Ty) (members : Array Member) : CommandElabM Unit := do
  let (i,x,base) := (mkIdent `index,mkIdent `newValue,mkIdent `slotKey)
  let access (path : Name) (leaf : String) (own : Term) : CommandElabM Unit := do
    let (getId,setId,t) := (mkIdent (path ++ `get),mkIdent (path ++ `set),← leafType leaf)
    elabCommand (← `(def $getId ($i : U256) : View $t := StorageVector.get $name (fun $base => $own) $i))
    elabCommand (← `(def $setId ($i : U256) ($x : $t) : Tx Unit := StorageVector.set $name (fun $base => $own) $i $x))
    expose getId
    expose setId
  let some record := ty.record
    | access name.getId ty.leaf (← define name ty #[(base,← `(Nat))] base 0 false)
  let at_ := mkIdent (name.getId ++ `at)
  elabCommand (← `(def $at_ ($i : U256) : View (At $(mkIdent (`_root_ ++ record))) :=
    StorageVector.slot $name $i >>= fun $base => pure ⟨$base⟩))
  expose at_
  for m in members do
    access (name.getId ++ .mkSimple m.name) m.leaf (← `($(mkIdent (`_root_ ++ record ++ .mkSimple m.name ++ `field)) ⟨$base⟩))

/-- The storage of an account: a slot or a path for each field, with what
    reads and writes it, and `layout`, the text of `storage.lock.json`. -/
elab "storage! " ns:ident " {" fields:(ident " : " term),* "}" : command => do
  let mut slots := #[]
  let mut used : Array Name := #[]
  let shapes ← fields.getElems.mapM fun pair => shape ⟨pair.raw[2]⟩
  let places := pack (shapes.map (·.1))
  let all := records.getState (← getEnv)
  for pair in fields.getElems, (ty,slot,offset,shared) in places, (_,vector) in shapes do
    if let some r := ty.record then
      if ty.keys.isEmpty && vector.isNone then
        throwErrorAt pair.raw[2] "declare the struct {r} inside a Mapping or a Vector, as in Mapping Bytes32 {r}"
      unless used.contains r do used := used.push r
    let id := pair.raw[0].getId
    let name := mkIdent (ns.getId ++ id)
    let n := quote slot
    let args := ty.keys.toArray.mapIdx fun i _ => mkIdent (.mkSimple s!"key{i}")
    -- Retain the raw slot/path for specifications about storage layout.
    if let some (len,stride,_) := vector then
      elabCommand (← `(abbrev $name : StorageVector := ⟨$n,$(quote len),$(quote stride),by decide +kernel⟩))
    else if args.isEmpty then
      elabCommand (← `(abbrev $name : Nat := $n))
    else
      elabCommand (← `(def $name $[($args : Nat)]* : Tx Nat := mappingSlot [$args,*] $n))
    let keys ← args.mapM (fieldWord "address")
    let kinds ← ty.keys.toArray.mapM scalarType
    let struct_ := ty.record.bind fun r => all.find? (·.1 == r)
    if let some (_,_,element) := vector then
      vectorAccessors name element (struct_.elim #[] (·.2.2))
    else if let some (r,_,members) := struct_ then
      recordAccessors name n args keys kinds r members
    else
      let getId := mkIdent (name.getId ++ `get)
      let setId := mkIdent (name.getId ++ `set)
      let t ← leafType ty.leaf
      let x := mkIdent `newValue
      let key := mkIdent `slotKey
      let own ← if args.isEmpty then define name ty #[] n offset shared else
        define name ty #[(key,← `(Nat))] key offset shared
      let read ← if args.isEmpty then `(Field.get $own) else
        `(View.mappingSlot [$keys,*] $n >>= fun $key => Field.get $own)
      let write ← if args.isEmpty then `(Field.set $own $x) else
        `(mappingSlot [$keys,*] $n >>= fun $key => Field.set $own $x)
      elabCommand (← `(def $getId $[($args : $kinds)]* : View $t := $read))
      elabCommand (← `(def $setId $[($args : $kinds)]* ($x : $t) : Tx Unit := $write))
      expose getId
      expose setId
    slots := slots.push <| Json.mkObj <| [
      ("name", toJson id.toString), ("type", toJson ty.sol), ("slot", toJson slot),
      ("offset", toJson offset), ("bytes", toJson ty.size),
      ("mappingBase", if !ty.keys.isEmpty then toJson slot else Json.null)] ++
      (vector.elim [] fun (len,stride,_) => [("length", toJson len), ("stride", toJson stride)])
  let lock := mkIdent (ns.getId ++ `layout)
  -- Version 2 adds the structs. A slot of a member counts from where its
  -- struct starts, and its lowest bit from the low end of that slot. Version 3
  -- adds the length of a vector and the slots from one element to the next.
  let structs := used.filterMap fun r => (all.find? (·.1 == r)).map fun (_,size,members) => Json.mkObj [
    ("name", toJson r.toString), ("slots", toJson size),
    ("members", Json.arr <| members.map fun m => Json.mkObj [
      ("name", toJson m.name), ("type", toJson m.leaf), ("slot", toJson m.slot),
      ("bit", toJson (8*m.offset)), ("bits", toJson (8*m.size))])]
  let version := if shapes.any (·.2.isSome) then 3 else if structs.isEmpty then 1 else 2
  let json := Json.mkObj <| [("version", toJson version), ("fields", Json.arr slots)] ++
    if structs.isEmpty then [] else [("structs", Json.arr structs)]
  elabCommand (← `(def $lock : String := $(quote (json.pretty ++ "\n"))))

end Tarn.Tx

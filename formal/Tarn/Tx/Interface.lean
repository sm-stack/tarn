/- ABI declarations elaborate to terms over the actions. -/
import Tarn.Tx.Place
import Tarn.Tx.ActionTypes
import Tarn.Tx.Signed
import Tarn.Tx.Tables
import Tarn.Surface.SurfaceAbi

namespace Tarn.Tx
open Lean Elab Command

initialize accessors : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

/-- Each struct of `abi_struct!`, with the name and the ABI type of its fields. -/
initialize structs : SimplePersistentEnvExtension (Name × Array (String × String)) (Array (Name × Array (String × String))) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

/-- Whether each member is one word, so that the struct has no place. -/
def flat (members : Array (String × String)) : Bool :=
  members.all fun (_,ty) => ty != "bytes" && !ty.endsWith "]" && !ty.endsWith ")"

def tupleType (members : Array (String × String)) : String :=
  "(" ++ String.intercalate "," (members.map Prod.snd).toList ++ ")"

/-- A field of a `struct!`: its name, its type in Lean and in Solidity, and
    where it lies from the first slot on. `size` and `offset` are bytes. -/
structure Member where
  name : String
  leaf : String
  slot : Nat
  offset : Nat
  size : Nat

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

def Interface.leafType (leaf : String) : CommandElabM Term :=
  if ["bool","address","bytes32"].contains leaf || (ABI.signedBits? leaf).isSome then scalarType leaf else `(U256)

open Interface

/-- A member of `abi_struct!`: its type in a signature and as `Place` has it,
    what reads it if it is no place again, and the type that it is read as. -/
private def memberOf (type : Term) : CommandElabM (String × Term × Option Name × Term) := do
  let (t,list) := match type with | `(CallArray $t:ident) => (t.raw,true) | t => (t.raw,false)
  let env ← getEnv
  let named ← liftCoreM <| try some <$> realizeGlobalConstNoOverload t catch _ => pure none
  if let some (name,members) := named.bind fun n => (structs.getState env).find? (·.1 == n) then
    let (ty,abi) := (tupleType members,mkIdent (`_root_ ++ name ++ `abi))
    if list then return (ty ++ "[]",← `(.dynArray (.tuple $abi)),none,← `(Places $abi))
    return (ty,← `(.tuple $abi),none,← if flat members then `(Place (.tuple $abi)) else pure ⟨t⟩)
  let word := if t.getId == `CallBytes then "bytes" else (wordType? t.getId).getD ""
  let (kind,abi) ← match word,unsignedBits? word,ABI.signedBits? word with
    | "bytes32",_,_ => pure (word,← `(.fixedBytes 32))
    | _,some bits,_ => pure (if bits == 256 then word else "uint",← `(.uint $(quote bits)))
    | _,_,some bits => pure ("int",← `(.int $(quote bits)))
    | _,_,_ => pure (word,← `(.$(mkIdent (.mkSimple word))))
  let read := ``Place ++ (if list then `list else .anonymous) ++ .mkSimple kind
  unless env.contains read do throwErrorAt type "a member of abi_struct! is Address, Bool, Bytes32, U8 through U256, I8 through I256, CallBytes, an abi_struct! or a CallArray of Address, U256, Bytes32 or an abi_struct!, not {type}"
  if list then return (word ++ "[]",← `(.dynArray $abi),some read,type)
  return (word,abi,some read,← if word == "bytes" then pure type else leafType word)

/-- The same of a reply, where what is no word stays a place. -/
private def repliedAs (abi : Term) (read : Option Name) (type : Term) : CommandElabM (Term × (Term → CommandElabM Term)) := do
  if let some (.str ``Place kind) := read then
    if kind != "bytes" then return (type,fun p => `($p >>= $(mkCIdent (``ReplyPlace ++ .mkSimple kind))))
  return (← `(ReplyPlace $abi),pure)

/-- A struct of the ABI, a tuple in a signature. If all members are words, a
    method takes it as a word for each, checked as an argument of that type
    is, and an event or an error writes it the same way. A U8 to a U248 is a
    U256 that is tested wherever the struct is read or written.

    With another member it is a `Place`: `Order.offer o` reads one member of
    `o : Order`, and `Places Order.abi` is an array of them. Such a part of a
    struct of words is a `Place (.tuple Item.abi)`, read by `Item.id.getAt p`.

    Of a struct in a reply `Item.id.ofReply p` reads a member, for any struct. -/
elab "abi_struct! " id:ident " {" fields:(ident " : " term),* "}" : command => do
  let parts ← fields.getElems.mapM fun pair => return ((⟨pair.raw[0]⟩ : Ident),← memberOf ⟨pair.raw[2]⟩)
  if parts.isEmpty then throwErrorAt id "a struct has a member"
  let members := parts.map fun (name,ty,_) => (name.getId.toString,ty)
  let words := flat members
  let abi := mkIdent (id.getId ++ `abi)
  let (names,own,types) := (parts.map (·.1),parts.map (·.2.2.1),parts.map (·.2.2.2.2))
  let place ← if words then `(Place (.tuple $abi)) else pure id
  elabCommand (← `(abbrev $abi : List SolidityABI.AbiType := [$own,*]))
  elabCommand (← if words then `(structure $id where $[$names:ident : $types]*) else `(abbrev $id := Place (.tuple $abi)))
  for (name,_,own,read,type) in parts, k in [0:parts.size] do
    let get := mkIdentFrom name (id.getId ++ name.getId ++ if words then `getAt else .anonymous)
    let part ← `(Place.member p $(quote k))
    elabCommand (← `(def $get (p : $place) : View $type := $(← read.elim (pure part) fun f => `($part >>= $(mkCIdent f)))))
    expose get
    let (type,read) ← repliedAs own read type
    let get := mkIdentFrom name (id.getId ++ name.getId ++ `ofReply)
    elabCommand (← `(def $get (p : ReplyPlace (.tuple $abi)) : Tx $type := $(← read (← `(ReplyPlace.member p $(quote k))))))
    expose get
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  modifyEnv fun env => structs.addEntry env (name,members)

/-- A storage type as written. -/
structure Interface.Ty where
  sol : String
  leaf : String
  size : Nat
  /-- The key types of a mapping, the outermost first. -/
  keys : List String := []
  /-- The `struct!` that a mapping leads to. -/
  record : Option Name := none

partial def Interface.field (t : Term) : CommandElabM Ty := do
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

/-- The name of a parameter as the source has it, for named arguments and for
    the ABI. `from` and `to` are tokens of Lean and no identifiers. Solidity
    takes no name twice, and here the second would hide the first. -/
private def paramName (x : Syntax) (before : Array Ident) : CommandElabM Ident := do
  let name := if x.isIdent then x.getId.eraseMacroScopes else .mkSimple x[0].getAtomVal
  if before.any (·.getId == name) then throwErrorAt x "two parameters are called {name}"
  return mkIdentFrom x name

/-- The test that `x`, a U256, fits an unsigned type narrower than that, or
    that `x`, a Bytes32, has nothing behind the bytes of a `bytes4`. -/
private def fits? (sol : String) (x : Term) : CommandElabM (Option Term) := do
  if sol == "bytes4" then return some (← `(decide (wand ($x).val $(quote (2^224-1)) = 0)))
  let some bits := unsignedBits? sol | return none
  if bits == 256 then return none
  some <$> `(decide (($x).val ≤ $(quote (2^bits-1))))

/-- What an event or an error writes of parameter `x`: its type in the
    signature, its type in Lean, its words and the tests that its narrow
    numbers fit. A struct is a tuple, and has a word for each member. Without
    `narrow` the caller has no place for a test, and takes no U8 to U248. -/
private def wordsOf (x : Ident) (type : Term) (narrow := false) : CommandElabM (String × Term × Array Term × Array Term) := do
  unless type.raw.isIdent do throwErrorAt type "expected the name of a type or a CallArray"
  let type : Ident := ⟨type.raw⟩
  let env ← getEnv
  if narrow && type.getId == `Bytes4 then return ("bytes4",← `(Bytes32),#[← `(($x).val)],(← fits? "bytes4" x).toArray)
  let named ← liftCoreM <| try some <$> realizeGlobalConstNoOverload type catch _ => pure none
  if let some (name,members) := named.bind fun n => (structs.getState env).find? (·.1 == n) then
    unless flat members do throwErrorAt type "{name} is a place in the calldata, which an error does not write"
    let parts ← members.mapM fun (field,ty) => return (ty,← `($(mkIdent (`_root_ ++ name ++ .mkSimple field)) $x))
    let bounds ← parts.filterMapM fun (ty,x) => fits? ty x
    if !narrow && !bounds.isEmpty then
      throwErrorAt type "{name} has a U8 to a U248, which an error cannot test. Give the error its members as U256"
    return (tupleType members,type,← parts.mapM fun (ty,x) => fieldWord ty x,bounds)
  let f ← field type
  if let some r := f.record then
    throwErrorAt type "declare {r} with abi_struct! to use it here: struct! is for storage"
  let type ← if narrow then leafType f.sol else scalarType f.sol
  return (f.sol,type,#[← fieldWord f.sol x],(← fits? f.sol x).toArray)

set_option genInjectivity false in set_option genSizeOfSpec false in -- They would use `Classical.choice`.
/-- What is written of a part of the calldata, what goes before it and if a loop does. -/
private structure Lying where
  parts : Array Term
  first : Term → CommandElabM Term := pure
  loops : Bool := false

/-- The types of the words and tails in `sol`. -/
private def leaves (sol : String) : List String :=
  ((sol.split fun c => c == '(' || c == ')' || c == ',').toStringList).filter (· != "")
/-- Whether `sol` has a tail: `bytes` or an array. One of fixed length counts, though it has none. -/
private def tailed (sol : String) : Bool := (leaves sol).any fun ty => ty == "bytes" || ty.endsWith "]"

/-- An array of `n` elements of type `sol` from byte `start` on, copied as it
    lies there. So its length is bounded, and `item i` reads each element once
    if not every word is a value of its type. An element has `each` words. -/
private def copied (sol : String) (start n : Term) (each : Nat) (item : Ident → CommandElabM Term) : CommandElabM Lying := do
  let words := mkIdent (← liftCoreM <| mkFreshUserName `words)
  let loops := !(leaves sol).all ["uint256","bytes32","int256"].contains
  return {parts := #[← `(Arg.ofItems $n $words)],loops,first := fun rest => do
    let rest ← `(liftM (CallArray.bytes ⟨$start,wmul $(quote (32*each)) $n⟩) >>= fun $words => $rest)
    let i := mkIdent (← liftCoreM <| mkFreshUserName `i)
    let rest ← if !loops then pure rest else `(forIn [0:$n] () (fun $i _ => $(← item i)) >>= fun _ => $rest)
    `(Core.req (decide ($n < $(quote (2^59)))) [] >>= fun _ => $rest)}

/-- The value of type `sol` at the place that `p` gives. `Place` reads each word
    of it, and reverts for one that is no value of its type. -/
private partial def lying (sol : String) (p : Term) : CommandElabM Lying := do
  let x := mkIdent (← liftCoreM <| mkFreshUserName `x)
  let bind (p : Term) (l : Lying) : Lying := {l with first := fun rest => do `(liftM $p >>= fun $x => $(← l.first rest))}
  if let some each := (sol.dropSuffix? "[]").map (·.toString) then
    if tailed each then throwError "a call and an event write no array of {each}, whose elements have tails. Write it with `encoded`"
    let element (i : Term) := do lying each (← `(Place.item $x $i))
    let words := (← element (quote 0)).parts.size
    return bind p (← copied each (← `(($x).at_)) (← `(($x).count)) words fun i => do
      (← element i).first (← `(pure (ForInStep.yield ()))))
  if let some (_,members) := (structs.getState (← getEnv)).find? (tupleType ·.2 == sol) then
    let parts ← members.mapIdxM fun k (_,ty) => do lying ty (← `(Place.member $x $(quote k)))
    let args := parts.flatMap (·.parts)
    return bind p {
      parts := ← if tailed sol then pure #[← `(Arg.ofStruct [$args,*])] else pure args
      first := fun rest => parts.foldrM (·.first ·) rest
      loops := parts.any (·.loops)}
  if sol == "bytes" then
    return bind (← `($p >>= Place.bytes >>= CallArray.bytes)) {parts := #[← `(Arg.ofBytes $x)]}
  let kind := if (unsignedBits? sol).any (· < 256) then "uint" else if (ABI.signedBits? sol).isSome then "int" else sol
  return bind (← `($p >>= $(mkCIdent (``Place ++ .mkSimple kind)))) {parts := #[← `(Arg.word $(← fieldWord sol x))]}

/-- A parameter that lies in the calldata, which is an argument of the method:
    its type in the signature and in Lean, and what is written of it. It is
    `CallBytes`, a struct with a tail, or an array of words or of structs. -/
private def tailOf? (x : Ident) (type : Term) : CommandElabM (Option (String × Term × Lying)) := do
  let (t,list) := match type with | `(CallArray $t:ident) => (t.raw,true) | t => (t.raw,false)
  if !list && t.getId == `CallBytes then
    return some ("bytes",type,{parts := #[← `(Arg.ofBytes $x)],first := fun rest => `(liftM (CallArray.bytes $x) >>= fun $x => $rest)})
  let env ← getEnv
  let named ← liftCoreM <| try some <$> realizeGlobalConstNoOverload t catch _ => pure none
  if let some (name,members) := named.bind fun n => (structs.getState env).find? (·.1 == n) then
    let (sol,abi) := (tupleType members,mkIdent (`_root_ ++ name ++ `abi))
    if list then return some (sol ++ "[]",← `(Places $abi),← lying (sol ++ "[]") (← `((pure $x : View (Places $abi)))))
    if flat members then return none
    return some (sol,type,← lying sol (← `((pure $x : View (Place (.tuple $abi))))))
  unless list do return none
  let some sol := [(`Address,"address"),(`U256,"uint256"),(`Bytes32,"bytes32")].lookup t.getId
    | throwErrorAt t "an array to write is one of Address, U256, Bytes32 or an abi_struct!"
  return some (sol ++ "[]",type,← copied sol (← `(($x).off)) (← `(($x).len)) 1 fun i =>
    `(liftM (CallArray.item $x $i) >>= fun _ => pure (ForInStep.yield ())))

-- Solidity event fields. The signature follows declaration order,
-- while indexed and non-indexed words form two separate ordered streams.
-- A U8 to a U248 that does not fit reverts with empty data, as in storage.
-- Words alone are `logWords`, which `logWords_eq` says is the same.
elab "event! " id:ident args:("(" (&"indexed")? (ident <|> &"from" <|> &"to") " : " term ")")+ : command => do
  let mut types := #[]
  let mut params := #[]
  let mut names := #[]
  let mut topics := #[]
  let mut data := #[]
  let mut parts : Array Term := #[]
  let mut tails := #[]
  let mut legacy := true
  let mut bounds := #[]
  for arg in args, i in [:args.size] do
    let indexed := !arg.raw[1].isNone
    let x ← paramName arg.raw[2] names
    let type : Term := ⟨arg.raw[4]⟩
    let tail ← tailOf? x type
    let (sol,type,vs,fit) ← if let some (sol,type,l) := tail then
        parts := parts ++ l.parts
        tails := tails.push l.first
        pure (sol,type,#[],#[])
      else wordsOf x type (narrow := true)
    bounds := bounds ++ fit
    -- Solidity puts the hash of a struct there, and of bytes or an array.
    if indexed && (tail.isSome || sol.startsWith "(") then throwErrorAt arg "an indexed parameter is a word and no struct, no bytes and no array"
    types := types.push sol
    params := params.push type
    names := names.push x
    if indexed then topics := topics ++ vs else
      data := data ++ vs
      parts := parts ++ (← vs.mapM fun w => `(Arg.word $w))
    legacy := legacy && (if i+1 == args.size then !indexed && sol == "uint256"
                         else indexed && sol == "address")
  unless topics.size ≤ 3 && (data.size ≤ 7 || !tails.isEmpty) do throwErrorAt id "expected ≤3 indexed and ≤7 data words"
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
  let body ← if tails.isEmpty then `(logWords [$ts,*] [$data,*]) else `(logBytes [$ts,*] (encoded [$parts,*]))
  let body ← tails.foldrM (fun first body => first body) body
  let body ← bounds.foldrM (fun b (body : Term) => `(Core.req $b [] >>= fun _ => $body)) body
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
  elabCommand (← `(def $id $[($names : $params)]* : List Nat := errorPayload $sel [$data,*]))
  expose id
  let entry := (sig,← name id,← name sel)
  modifyEnv fun env => errors.addEntry env entry
  let fields := types.zipWith (fun ty x => ty ++ " " ++ x.getId.toString) names
  let named := short ++ "(" ++ String.intercalate "," fields.toList ++ ")"
  modifyEnv fun env => ABI.errors.addEntry env (entry.2.1, named)

/-- A value of ABI type `ty` from the word `w` of a reply, as Solidity decodes
    it: a word that is no such value reverts with empty data. -/
private def decoded (ty : String) (w : Ident) : CommandElabM Term := do
  let within (n : Nat) (x : Term) : CommandElabM Term :=
    `(Core.req (decide (($w).val ≤ $(quote n))) [] >>= fun _ => pure $x)
  match ty with
  | "uint256" => `(pure $w)
  | "bytes32" => `(pure (⟨($w).val,($w).bound⟩ : Bytes32))
  | "bytes4" => `(Core.req $((← fits? ty w).get!) [] >>= fun _ => pure (⟨($w).val,($w).bound⟩ : Bytes32))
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
    the account has code.

    Of an answer of several values, or of one that is no word, each word is
    decoded at once, and a struct, an array and `bytes` are a `ReplyPlace`. A
    `view` method with such an answer is a `Tx`: a `Query` reads one word. -/
private def stub (ns : Ident) (sig : TSyntax `str) (view : Bool) (params : Array (Syntax × Term)) (rets : Array Term) :
    CommandElabM Unit := do
  let ret : Ident := ⟨rets[0]!.raw⟩
  let single := rets.size == 1 && ret.raw.isIdent
  let named ← liftCoreM <| try some <$> realizeGlobalConstNoOverload ret catch _ => pure none
  let env ← getEnv
  if let some r := named.filter fun n => single && (records.getState env).any (·.1 == n) then
    throwErrorAt ret "declare {r} with abi_struct! to have it as an answer: struct! is for storage"
  let placed := !single || ret.getId == `CallBytes || named.any fun n => (structs.getState env).any (·.1 == n)
  -- The types of an answer that is read by its places, and what gives each value.
  let answers ← if !placed then pure #[] else rets.mapM fun t => do
    let (sol,abi,read,type) ← memberOf t
    return (sol,abi,← repliedAs abi read type)
  let query := view && !placed
  let own := #[mkIdent `callee,mkIdent `ok,mkIdent `fail]
  let mut names : Array Ident := #[]
  let mut kinds : Array Term := #[]
  let mut types := #[]
  let mut words : Array Term := #[]
  let mut bounds := #[]
  let mut tails := #[]
  let mut parts : Array Term := #[]
  for (x,type) in params do
    let x ← paramName x (own ++ names)
    if let some (sol,kind,l) ← tailOf? x type then
      if query && l.loops then throwErrorAt type "a view method takes no array with an address or a narrow number: a Query has no loop to test them"
      tails := tails.push (sol,x,l.first)
      parts := parts ++ l.parts
      types := types.push sol
      kinds := kinds.push kind
    else
      let (sol,kind,ws,fit) ← wordsOf x type (narrow := true)
      types := types.push sol
      kinds := kinds.push kind
      words := words ++ ws
      parts := parts ++ (← ws.mapM fun w => `(Arg.word $w))
      bounds := bounds ++ fit
    names := names.push x
  let out ← if placed then pure none else match ret.getId with
    | `Unit => pure none
    | `Bytes4 => pure (some ⟨"bytes4","bytes32",4,[],none⟩)
    | _ => some <$> field ret
  let text := sig.getString
  let name := (text.takeWhile (· != '(')).toString
  let inputs := name ++ "(" ++ String.intercalate "," types.toList ++ ")"
  let whole := inputs ++ "(" ++ ((out.map (·.sol)).getD (String.intercalate "," (answers.map (·.1)).toList)) ++ ")"
  if name.isEmpty || text != whole then
    throwErrorAt sig "the parameters and the answer are those of {whole}, not of {text}"
  let method := mkIdentFrom sig (ns.getId ++ .mkSimple name)
  let selector := mkIdent (method.getId ++ `selector)
  let digest := ABI.keccak256 (inputs.toUTF8.data.toList.map UInt8.toNat)
  elabCommand (← `(abbrev $selector : Nat := $(quote (digest >>> 224))))
  -- For the check in Rust, which hashes the text again.
  elabCommand (← `(abbrev $(mkIdent (method.getId ++ `signature)) : String := $(quote inputs)))
  let sel := mkIdent (`_root_ ++ (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo selector))
  let kind ← if let some (_,_,last,_) := answers.back? then answers.pop.foldrM (fun (_,_,t,_) (all : Term) => `($t × $all)) last else match out with
    | none => `(Unit)
    | some f => leafType f.leaf
  -- The same steps in `Query` and in `Tx`.
  let step (query : Bool) (q t : Name) : Ident := mkCIdent (if query then q else t)
  let sent (query : Bool) (go : Term) : CommandElabM Term := do
    -- The rule for a STATICCALL takes a constant, and this one is all the gas.
    let mut body ← if view then
        `($(step query ``Query.static ``static) ($(mkIdent `callee)).val (W - 2) input >>= fun r => $go)
      else `(gas >>= fun left => call ($(mkIdent `callee)).val 0 left input >>= fun r => $go)
    if out.isNone && !placed then
      body ← `($(step query ``Query.codeSize ``codeSize) ($(mkIdent `callee)).val >>= fun size =>
        Core.req (decide (size ≠ 0)) [] >>= fun _ => $body)
    -- One `bytes` at the end of a call is `Tx.forward`, which `forward_eq` says is the same.
    body ← if tails.isEmpty then `((fun input => $body) (callData $sel [$words,*]))
      else if let (false,#[("bytes",x,_)],true) := (view,tails,tails.back?.map (·.2.1) == names.back?) then
        `(Tx.forward $sel [$words,*] $x >>= fun input => $body)
      else do tails.foldrM (fun (_,_,first) body => first body) (← `((fun input => $body) (bytesOf 4 $sel ++ encoded [$parts,*])))
    bounds.foldrM (fun b (body : Term) => `(Core.req $b [] >>= fun _ => $body)) body
  let answer (query : Bool) (data : Term) : CommandElabM Term := do
    if placed then
      let xs := (Array.range answers.size).map fun k => mkIdent (.mkSimple s!"value{k}")
      let mut body ← `(pure ($(xs[0]!),$(xs[1:].toArray),*))
      if xs.size == 1 then body ← `(pure $(xs[0]!))
      for k in (List.range answers.size).reverse do
        body ← `($(← answers[k]!.2.2.2 (← `(ReplyPlace.member whole $(quote k)))) >>= fun $(xs[k]!) => $body)
      return ← `(ReplyPlace.answer (ts := [$(answers.map (·.2.1)),*]) $data >>= fun whole => $body)
    let some f := out | `(pure ())
    let w := mkIdent `w
    `($(step query ``Query.replySize ``replySize) $data >>= fun size => Core.req (decide (32 ≤ size)) [] >>= fun _ =>
      $(step query ``Query.replyWord ``replyWord) $data 0 >>= fun $w => $(← decoded f.sol w))
  let callee := mkIdent `callee
  let direct ← sent query (← `($(step query ``Query.succeed ``succeed) r >>= fun _ => $(← answer query (← `(r.2)))))
  let result ← if query then `(Query $kind) else `(Tx $kind)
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
    Address) : U256`. The selector is computed. `CallBytes`, a
    `CallArray` and an `abi_struct!` with one of these send what lies in the
    calldata on, and `Unit` is no answer. Several values are `A × B`, where
    an array stands in parentheses. -/
elab "interface! " ns:ident " {" methods:(str (&" view")? ("(" (ident <|> &"from" <|> &"to") " : " term ")")* " : " sepBy1(ident <|> ("(" term ")")," × "))* "}" : command => do
  for m in methods do
    let params := m.raw[2].getArgs.map fun p => (p[1],(⟨p[3]⟩ : Term))
    let rets := m.raw[4].getSepArgs.map fun r => (⟨if r.isIdent then r else r[1]⟩ : Term)
    stub ns ⟨m.raw[0]⟩ (!m.raw[1].isNone) params rets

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

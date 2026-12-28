/- Opt-in external table generation. Specialization uses a closed set of
   equalities and the ordinary Tx reader, with no trusted reification. -/
import Tarn.Tx.ExternalProof
import Tarn.Tx.Reader
import Tarn.Tx.Segments

namespace Tarn.Tx.External
open Lean Meta Elab Command

private def isAction (r : Expr) : Bool := r.isAppOf ``Tx || r.isAppOf ``View || r.isAppOf ``Query

initialize payable : TagAttribute ← registerTagAttribute `payable "accept value on a Tx method" fun n => do
  let r := (← getConstInfo n).type.getForallBody
  unless isAction r do throwError "@[payable] requires a Tx, View or Query method"

/-- Whether a handler takes the place of an argument of type `ty`: of a struct
    with a dynamic part, and of an array of structs. -/
private def placed (ty : String) : Bool := ty.startsWith "(" && (ABI.layout ty matches .ok (_,true))

/-- The words that an argument of ABI type `ty` has in the head, and what makes
    a struct of them. A static tuple lies in the head as its members do, so
    the table has a scalar for each (`encodeCall_flat`). -/
private def tuple? (id : Ident) (ty : String) (type : Expr) : CommandElabM (Array String × Option Ident) := do
  unless ty.startsWith "(" && !placed ty do return (#[ty],none)
  let some (name,members) := (structs.getState (← getEnv)).find? (type.isConstOf ·.1)
    | throwErrorAt id "the argument of ABI type {ty} is a struct of `abi_struct!`, not {type}"
  let own := tupleType members
  unless ty == own do throwErrorAt id "the signature has {ty} where {.ofConstName name} is {own}"
  return (members.map Prod.snd,some (mkIdent (`_root_ ++ name ++ `mk)))

/-- The parameter of the table for an argument of ABI type `ty` that a handler
    takes as a `type`: a word, a flag, an array, bytes or a place. -/
private def scalar (id : Syntax) (ty : String) (type : Expr) : CommandElabM Term := match ty with
  | "uint256" => `(Scalar.word)
  | "address" => `(Scalar.addr)
  | "bool" => `(Scalar.flag)
  | "bytes32" => `(Scalar.digest)
  | "uint8" => `(Scalar.byte)
  | "uint256[]" | "bytes32[]" => `(Scalar.words)
  | "address[]" => `(Scalar.addrs)
  | "bytes" => `(Scalar.bytes)
  | _ => match ABI.signedBits? ty with
    | some bits => `(Scalar.int $(quote bits))
    | none => match unsignedBits? ty with
      | some bits => `(Scalar.uint $(quote bits))
      | none => do
        unless placed ty do throwErrorAt id "unsupported Tx argument {ty}"
        for (name,members) in structs.getState (← getEnv) do
          let abi := mkIdent (`_root_ ++ name ++ `abi)
          let (own,place,param) ← if ty.endsWith "[]" then pure ("[]",← `(Places $abi),← `(Scalar.array (.tuple $abi)))
            else pure ("",← `(Place (.tuple $abi)),← `(Scalar.tuple $abi))
          if ty == tupleType members ++ own && (← liftTermElabM do isDefEq (← Term.elabType place) type) then return param
        throwErrorAt id "the signature has {ty}, and {type} is no place of one"

/-- The type of the ABI of a result that is one word, and that word. -/
private def resultWord? (type : Expr) (x : Ident) : CommandElabM (Option (String × Term)) := do
  let same (t : Expr) := liftTermElabM <| isDefEq type t
  if ← same (mkConst ``U256) then return some ("uint256",← `(($x).val))
  if ← same (mkConst ``Address) then return some ("address",← `(($x).val))
  if ← same (mkConst ``Bytes32) then return some ("bytes32",← `(($x).val))
  if ← same (mkConst ``Bool) then return some ("bool",← `(boolWord $x))
  let type ← liftTermElabM <| whnfR type
  unless type.isAppOf ``IntN do return none
  return some (s!"int{← liftTermElabM <| ABI.intWidth type}",← `(($x).val))

/-- A method that reads its calldata itself: the signature gives the selector
    and no argument is decoded, so the handler takes none. -/
syntax rawMethod := &"raw " ident

private def buildMethod (id : Ident) (raw : Bool) : CommandElabM (Name × Term) := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some (_,sig) := (ABI.routes.getState (← getEnv)).find? (·.1 == n)
    | throwErrorAt id "expected @[external]"
  let .ok (sel,_,_) := ABI.route sig | throwErrorAt id "invalid signature"
  let .ok (ins,outs) := ABI.types sig | throwErrorAt id "invalid types"
  if raw && ins.isEmpty then throwErrorAt id "raw is for a method whose signature has arguments"
  let ins := if raw then #[] else ins
  let t := (← getConstInfo n).type
  let result := t.getForallBody
  unless isAction result && t.getNumHeadForalls == ins.size do
    throwErrorAt id "expected Tx, View or Query with {ins.size} arguments"
  let pay := payable.hasTag (← getEnv) n
  let xs := mkIdent `inputs
  let mut params : Array Term := #[]
  let mut rest : Term := xs
  let mut app : Term := id
  let mut next := t
  let mut places := #[]
  for ty in ins do
    let type := next.bindingDomain!
    let (members,make?) ← tuple? id ty type
    next := next.bindingBody!
    let mut taken := #[]
    for ty in members do
      let mut x ← `(($rest).1)
      params := params.push (← scalar id ty type)
      if placed ty || ty.endsWith "[]" || ty == "bytes" then
        places := places.push (← if !placed ty then `(sized $x) else if ty.endsWith "]" then `(Place.array $x) else `(Place.struct $x))
        x := mkIdent (.mkSimple s!"place{places.size}")
      if ty == "uint8" then x ← `(small $x)
      else if (unsignedBits? ty).any (· < 256) then x ← `(narrow (by decide) $x)
      taken := taken.push x
      rest ← `(($rest).2)
    app ← match make? with
      | some make => `($app ($make $taken*))
      | none => `($app $taken*)
  if result.isAppOf ``View then app ← `(View.toTx $app)
  if result.isAppOf ``Query then app ← `(Query.toTx $app)
  let value := result.appArg!
  let given := "(" ++ String.intercalate "," outs.toList ++ ")"
  let x := mkIdent `x
  if let some (ty,word) ← resultWord? value x then
    let bits := if ty == "uint256" && outs.size == 1 then unsignedBits? outs[0]! else none
    unless outs == #[ty] || bits.isSome do throwErrorAt id "a method that returns {value} has the results ({ty}), not {given}"
    -- A U256 for a narrower type is tested as a parameter of an event is.
    app ← match bits.filter (· < 256) with
      | none => `($app >>= fun $x => pure [$word])
      | some bits => `($app >>= fun $x => Core.req (decide ($word ≤ $(quote (2^bits-1)))) [] >>= fun _ => pure [$word])
  else if ← liftTermElabM <| isDefEq value (mkConst ``Unit) then
    unless outs.isEmpty do throwErrorAt id "a method that returns Unit has the results (), not {given}"
    app ← `(quiet $app)
  else unless ← liftTermElabM <| isDefEq value (toTypeExpr (List Nat)) do
    throwErrorAt id "a method returns Unit, one word of the ABI or a List Nat with a word for each result, not {value}"
  -- Outside of all else: the reader opens a method with what it does with the result.
  for whole in places.reverse, i in [0:places.size] do
    app ← `(View.toTx $whole >>= fun $(mkIdent (.mkSimple s!"place{places.size-i}")) => $app)
  return (n, ← `(method $(quote sel) $(quote pay) [$params,*] (fun $xs => $app)))

-- A receive or fallback handler. Only a fallback may lack `payable`.
private def handler (id : Ident) (open_ : Bool) : CommandElabM Term := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let t := (← getConstInfo n).type
  unless t.isAppOf ``Tx do throwErrorAt id "expected a Tx without arguments"
  let f ← if ← liftTermElabM <| isDefEq t.appArg! (mkConst ``Unit) then `(quiet $id)
    else if ← liftTermElabM <| isDefEq t.appArg! (toTypeExpr (List Nat)) then pure (id : Term)
    else throwErrorAt id "expected Tx Unit or Tx (List Nat)"
  if open_ || payable.hasTag (← getEnv) n then return f else `(unpaid $f)

syntax receiveDoor := &" receive " ident
syntax fallbackDoor := &" fallback " ident

/-- `tx_dispatch entry [f, g, ..]` is the entry with these methods. The build
    may ask for them in an order of its own, which `Asking` proves alike. It
    keeps that of the list, where a later method pays for those before it, for
    up to 5 methods of equal weight and for up to 13 if no other is cheaper.
    `raw f` is a method that decodes nothing. `receive r` and `fallback h` come
    last. -/
elab "tx_dispatch " id:ident " [" ms:(atomic(rawMethod) <|> ident),* "]" recv:(receiveDoor)? fall:(fallbackDoor)? : command => Read.withRoom do
  let fs : Array Ident := ms.getElems.map fun m => ⟨if m.raw.isIdent then m else m.raw[1]⟩
  let methods ← (ms.getElems.zip fs).mapM fun (m,f) => buildMethod f (!m.raw.isIdent)
  let doors : List Ident := (recv.map (⟨·.raw[1]⟩)).toList ++ (fall.map (⟨·.raw[1]⟩)).toList
  if methods.isEmpty && doors.isEmpty then throwErrorAt id "an entry has a method, receive or fallback"
  let selectors ← liftTermElabM <| methods.mapM fun (_,m) => do
    let sel ← unsafe Term.evalTerm Nat (mkConst ``Nat) (← `((ABI.MethodOf.selector ($m : Method)).toNat))
    return sel
  let table := mkIdent (id.getId ++ `methods)
  let entries := methods.map Prod.snd
  elabCommand (← `(def $table : List Method := [$entries,*]))
  if doors.isEmpty then elabCommand (← `(def $id : Tx (List Nat) := dispatch $table))
  else
    let receive ← match recv with
      | some x => `(some $(← handler ⟨x.raw[1]⟩ true))
      | none => `(none)
    let miss ← match fall with
      | some x => handler ⟨x.raw[1]⟩ false
      | none => `(throw [])
    elabCommand (← `(def $id : Tx (List Nat) := route $table $receive $miss))
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  modifyEnv fun env => tables.addEntry env (name, methods.map Prod.fst)
  modifyEnv fun env => External.doors.addEntry env (name, recv.isSome, fall.isSome)
  let handlers ← doors.toArray.mapM fun (x : Ident) => return (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo x,x.raw)
  Read.specializeTx name #[name ++ `methods,``list,``sized,``small,``narrow,``cut,``misplaced,``misplacedBytes,``unpaid,``quiet,``routeKey,
      ``dynamic,``dynamic.any,``memberType,``Place.fits,``Place.sized,``Place.struct,``Place.array,``Place.part,``Place.member,``Place.item,``Place.list.uint256,``Place.list.bytes32,``Place.list.address,``Place.bytes,
      ``Place.uint256,``Place.bytes32,``Place.address,``Place.bool,``Place.uint,``Place.int]
    #[``Place.pointer_eq,``Place.elements_eq,``Place.blob_eq,``External.tuple,``External.places,``route_none,``route_some,``tree_nil,``tree_cons,``cons,``nil,``paid,``word,``addr,``flag,``digest,``byte,``words,``addrs,``bytes,``External.int,``External.uint,``empty]
    (methods.zipWith (fun m f => (m.1,f.raw)) fs ++ handlers) (first := #[``int256])
  let sub (n : Name) := mkIdent (`_root_ ++ name ++ n)
  let distinct := sub `distinct
  elabCommand (← `(theorem $distinct : ABI.Distinct $table :=
    List.pairwise_map.mp (show (($table).map ABI.MethodOf.selector).Nodup by decide +kernel)))
  let link := name ++ `link
  let last (n : Name) := link ++ Name.mkSimple n.getString!
  let mut parts := #[]
  for s in selectors, m in methods, f in fs do parts := parts.push ⟨s,last m.1,f⟩
  if let some x := recv then parts := parts.push ⟨0,link ++ `receive,x.raw[1]⟩
  Read.readEntry (sub `specialized) link parts
  unless (← get).messages.hasErrors do
    elabCommand (← `(abbrev $(sub `ap) := $(sub `specialized.ap)))
    elabCommand (← `(abbrev $(sub `read) := $(sub `specialized.read)))
    let run ← liftTermElabM <| DAG.runOf (name ++ `specialized.stdCore) (sub `read)
    elabCommand (← `(theorem $(sub `stdCore) : $id = $run :=
      Eq.trans $(sub `specialized.same) $(sub `specialized.stdCore)))
    elabCommand (← `(theorem $(sub `run_eq) (cd : TxCall) (pre : Own) :
      $run cd pre = $id cd pre :=
        congrFun (congrFun (Eq.symm $(sub `stdCore)) cd) pre))

/-- For a method `f` with a struct among its arguments: what Solidity sends is
    the call that `encodedCall` is about. There the struct's members stand one
    after another, as in the table. `at_` is the method's place in it. -/
private def flattened (table : Ident) (n : Name) (at_ : Nat) : CommandElabM Unit := do
  let some (_,sig) := (ABI.routes.getState (← getEnv)).find? (·.1 == n)
    | throwErrorAt table "{n} has no signature: put @[external] before it"
  let sel ← match ABI.route sig with
    | .ok (sel,_,_) => pure sel
    | .error e => throwErrorAt table "the signature {sig} of {n} has no selector: {e}"
  let ins ← match ABI.types sig with
    | .ok (ins,_) => pure ins
    | .error e => throwErrorAt table "the signature {sig} of {n} has no types: {e}"
  let flat (ty : String) := ty.startsWith "(" && !placed ty
  unless ins.any flat && (← getConstInfo n).type.isForall do return
  let typeOf (type : Expr) (ty : String) : CommandElabM Term := do
    match ty with
    | "uint256" => `(SolidityABI.AbiType.uint256)
    | "address" => `(SolidityABI.AbiType.address)
    | "bool" => `(SolidityABI.AbiType.bool)
    | "bytes32" => `(SolidityABI.AbiType.bytes32)
    | "bytes" => `(SolidityABI.AbiType.bytes)
    | _ => `(ABI.AbiParam.toAbiType (param $(← scalar table ty type)))
  let value := mkCIdent ``SolidityABI.AbiValue
  -- For each argument its name, its types and whether they are a struct's.
  let mut args : Array (Ident × Array Term × Bool) := #[]
  let mut next := (← getConstInfo n).type
  for ty in ins do
    let base := next.bindingName!.eraseMacroScopes.toString
    let name := if args.any (·.1.getId.toString == base) then s!"{base}{args.size}" else base
    let struct := flat ty
    let types := if struct then (((ty.drop 1).dropEnd 1).toString.splitOn ",").toArray else #[ty]
    args := args.push (mkIdent (.mkSimple name),← types.mapM (typeOf next.bindingDomain!),struct)
    next := next.bindingBody!
  let size (x : Ident) := mkIdent (x.getId.appendAfter "_length")
  let binders ← args.mapM fun (x,_,struct) => if struct then
      `(bracketedBinder| ($x : List $value)) else `(bracketedBinder| ($x : $value))
  let sizes ← args.filterMapM fun (x,types,struct) => do
    if struct then some <$> `(bracketedBinder| ($(size x) : ($x).length = $(quote types.size))) else pure none
  -- The types and the values, with the structs before argument `k` taken apart.
  let typesFrom (k i j : Nat) : CommandElabM Term := do
    let parts ← (args.zipIdx.extract i j).mapM fun ((_,types,struct),l) =>
      if struct && l ≥ k then return #[← `(SolidityABI.AbiType.tuple [$types,*])] else pure types
    let parts := parts.flatten
    `([$parts,*])
  let valuesFrom (k i j : Nat) : CommandElabM Term := do
    let none_ ← `(([] : List $value))
    let mut out := none_
    for ((x,_,struct),l) in (args.zipIdx.extract i j).reverse do
      out ← if struct && l < k then if out == none_ then pure (x : Term) else `($x ++ $out)
        else if struct then `(SolidityABI.AbiValue.seq $x :: $out) else `($x :: $out)
    return out
  let n' := args.size
  let mut steps : Array Term := #[]
  for ((x,types,struct),l) in args.zipIdx do
    unless struct do continue
    let sized := args[:l].toArray.filterMap fun (x,_,struct) => if struct then some (size x) else none
    let step ← `(SolidityABI.encodeCall_flat (sel := $(quote sel)) (ps := $(← typesFrom l 0 l)) (ts := [$types,*])
      (rest := $(← typesFrom l (l+1) n')) (us := $(← valuesFrom l 0 l)) (vs := $x) (ws := $(← valuesFrom l (l+1) n'))
      (by simp) (by decide) (by simp [$[$sized:ident],*]) $(size x))
    steps := steps.push step
  let plain (step : Term) : CommandElabM Term :=
    `(by have step := $step; simp only [List.nil_append,List.cons_append,List.append_nil,List.append_assoc] at step; exact step)
  let mut proof ← plain steps[0]!
  for step in steps[1:] do proof ← `(Eq.trans $proof $(← plain step))
  let name := mkIdent (.mkSimple s!"encodeCall_{n.getString!}")
  let entry ← `((($table)[$(quote at_)]'(by decide)))
  elabCommand (← `(theorem $name $binders* $sizes* :
      SolidityABI.encodeCall $(quote sel) $(← typesFrom 0 0 n') $(← valuesFrom 0 0 n') =
        SolidityABI.encodeCall ($entry).selector (($entry).params.map (·.toAbiType)) $(← valuesFrom n' 0 n') := $proof))

/-- What the runtime does with a call that Solidity encodes: `encodedCall` for
    every method of the table, and `encodeCall_f` for each `f` that takes a
    struct. -/
elab "tx_encoded_call " source:ident runtime:ident : command => Read.withRoom (serial := true) do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let table := mkIdent (`_root_ ++ name ++ `methods)
  let distinct := mkIdent (`_root_ ++ name ++ `distinct)
  elabCommand (← `(theorem $(mkIdent `layoutsOK) : ABI.layoutsOK $table = true := by decide +kernel))
  if let some (_,methods) := (tables.getState (← getEnv)).find? (·.1 == name) then
    for m in methods, i in [0:methods.size] do flattened table m i
  let proof := mkIdent `bytecode
  let routed := (← getConstInfo name).value?.any fun v => v.isAppOf ``route
  let rule := mkIdent (if routed then ``runs_route else ``runs_encodeCall)
  -- What follows the code: an image, then immutable words.
  let image ← liftTermElabM <| DAG.runImage (name ++ `stdCore)
  let runtime ← match image with
    | some c => `($runtime ++ $(mkIdent (`_root_ ++ c)))
    | none => `($runtime)
  if let some n ← liftTermElabM <| DAG.runWords (name ++ `stdCore) then
    elabCommand (← `(theorem $(mkIdent `encodedCall) {m : Method} {vs : List SolidityABI.AbiValue}
        (mem : m ∈ $table) (ok : ABI.Canonical m vs) (cd : TxCall) (pre : Own)
        (pay : m.payable = true ∨ cd.value = 0) {data : List Nat} (size : data.length = 32*$(quote n))
        (own : cd.chain.codeAt (cd.self % 2^160) = $runtime ++ data) :
        Runs (input m vs cd) pre ($runtime ++ data) (invoked m vs cd (input m vs cd) pre) :=
      $rule $distinct mem ok cd pre pay ($proof data size _ _ own)))
    return
  elabCommand (← `(theorem $(mkIdent `encodedCall) {m : Method} {vs : List SolidityABI.AbiValue}
      (mem : m ∈ $table) (ok : ABI.Canonical m vs) (cd : TxCall) (pre : Own)
      (pay : m.payable = true ∨ cd.value = 0) :
      Runs (input m vs cd) pre $runtime (invoked m vs cd (input m vs cd) pre) :=
    $rule $distinct mem ok cd pre pay ($proof _ _)))

end Tarn.Tx.External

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

/-- The words that an argument of ABI type `ty` has in the head, and what makes
    a struct of them. A static tuple lies in the head as its members do, so
    the table has a scalar for each (`encodeCall_flat`). -/
private def tuple? (id : Ident) (ty : String) (type : Expr) : CommandElabM (Array String × Option Ident) := do
  unless ty.startsWith "(" && ty.endsWith ")" do return (#[ty],none)
  let some (name,members) := (structs.getState (← getEnv)).find? (type.isConstOf ·.1)
    | throwErrorAt id "the argument of ABI type {ty} is a struct of `abi_struct!`, not {type}"
  let types := members.map Prod.snd
  let own := "(" ++ String.intercalate "," types.toList ++ ")"
  unless ty == own do throwErrorAt id "the signature has {ty} where {.ofConstName name} is {own}"
  return (types,some (mkIdent (`_root_ ++ name ++ `mk)))

/-- The parameter of the table for a word, a flag, an array or bytes. -/
private def scalar (id : Syntax) (ty : String) : CommandElabM Term := match ty with
  | "uint256" => `(Scalar.word)
  | "address" => `(Scalar.addr)
  | "bool" => `(Scalar.flag)
  | "bytes32" => `(Scalar.digest)
  | "uint8" => `(Scalar.byte)
  | "uint256[]" => `(Scalar.words)
  | "address[]" => `(Scalar.addrs)
  | "bytes" => `(Scalar.bytes)
  | _ => match ABI.signedBits? ty with
    | some bits => `(Scalar.int $(quote bits))
    | none => match unsignedBits? ty with
      | some bits => `(Scalar.uint $(quote bits))
      | none => throwErrorAt id "unsupported Tx argument {ty}"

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

private def buildMethod (id : Ident) : CommandElabM (Name × Term) := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some (_,sig) := (ABI.routes.getState (← getEnv)).find? (·.1 == n)
    | throwErrorAt id "expected @[external]"
  let .ok (sel,_,_) := ABI.route sig | throwErrorAt id "invalid signature"
  let .ok (ins,outs) := ABI.types sig | throwErrorAt id "invalid types"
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
  for ty in ins do
    let (members,make?) ← tuple? id ty next.bindingDomain!
    next := next.bindingBody!
    let mut taken := #[]
    for ty in members do
      let mut x ← `(($rest).1)
      params := params.push (← scalar id ty)
      if ty.endsWith "[]" || ty == "bytes" then x ← `(list $x)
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

/-- How many methods a leaf of a hybrid table has at most. -/
private def leafSize := 3

/-- Halves `ms` by selector down to leaves. A leaf keeps the order of the
    table. The pivot is past the last selector of the low half, where a number
    of no method stands, so that an error is not put at one. -/
private partial def halve (ms : Array (Nat × Name)) : Search :=
  if ms.size ≤ leafSize then .leaf (ms.map (·.2)) else
    let sorted := ms.qsort (·.1 < ·.1)
    let pivot := sorted[ms.size/2-1]!.1+1
    .fork pivot (halve (ms.filter (·.1 < pivot))) (halve (ms.filter (pivot ≤ ·.1)))

/-- The methods that are asked for first and each leaf as tables of their own,
    and `<table>.split`: the table runs as the search does. -/
private def addSearch (table : Ident) (first : Nat) (entries : Array (Name × Term)) (search : Search) :
    CommandElabM (Array Name) := do
  let mut made := #[]
  let define (n : Name) (ms : Array Term) : CommandElabM Name := do
    let id := mkIdent (table.getId ++ n)
    elabCommand (← `(def $id : List Method := [$ms,*]))
    liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let hot ← define `first ((entries.extract 0 first).map (·.2))
  let others ← define `others ((entries.extract first entries.size).map (·.2))
  made := made.push hot
  let key := mkIdent `key
  let miss := mkIdent `miss
  let rec walk (made : Array Name) : Search → CommandElabM (Array Name × Term × Term)
    | .leaf ms => do
      let leaf ← define (.mkSimple s!"leaf{made.size-1}") ((entries.filter (ms.contains ·.1)).map (·.2))
      let t ← `(tree $(mkIdent (`_root_ ++ leaf)) $key $miss)
      return (made.push leaf,t,← `((rfl : _ = $t)))
    | .fork p low high => do
      let (made,a,ha) ← walk made low
      let (made,b,hb) ← walk made high
      return (made,← `((if $key < $(quote p) then $a else $b : Tx (List Nat))),
        ← `((tree_split $key $(quote p) rfl rfl).trans (ite_congr rfl (fun _ => $ha) (fun _ => $hb))))
  let (all,rest,proof) ← walk made search
  let split := mkIdent (table.getId ++ `split)
  elabCommand (← `(theorem $split ($key : Nat) ($miss : Entry) :
      tree $table $key $miss = tree $(mkIdent (`_root_ ++ hot)) $key $rest :=
    (tree_append $key $miss $(mkIdent (`_root_ ++ hot)) $(mkIdent (`_root_ ++ others))).trans
      (congrArg (tree $(mkIdent (`_root_ ++ hot)) $key) $proof)))
  return all

syntax hybridOrder := &" hybrid " num
syntax receiveDoor := &" receive " ident
syntax fallbackDoor := &" fallback " ident

/-- `tx_dispatch entry [f, g, ..]` asks for the methods in the order given.
    With `hybrid k` after the list it asks for the first `k` in that order and
    finds the others by halves. `receive r` and `fallback h` come last. -/
elab "tx_dispatch " id:ident " [" fs:ident,* "]" hybrid:(hybridOrder)? recv:(receiveDoor)? fall:(fallbackDoor)? : command => Read.withRoom do
  let methods ← fs.getElems.mapM buildMethod
  let doors : List Ident := (recv.map (⟨·.raw[1]⟩)).toList ++ (fall.map (⟨·.raw[1]⟩)).toList
  if methods.isEmpty && doors.isEmpty then throwErrorAt id "an entry has a method, receive or fallback"
  let selectors ← liftTermElabM <| methods.mapM fun (_,m) => do
    let sel ← unsafe Term.evalTerm Nat (mkConst ``Nat) (← `((ABI.MethodOf.selector ($m : Method)).toNat))
    return sel
  let search : Option (Nat × Search) ← hybrid.mapM fun x => do
    let some k := x.raw[1].isNatLit? | throwErrorAt x "expected a number of methods"
    -- Each leaf would end in the whole of it.
    if let some h := fall then throwErrorAt h "a hybrid table cannot have a fallback"
    if methods.size ≤ k+leafSize then
      throwErrorAt x "hybrid {k} leaves {methods.size-k} methods to find by halves, and {leafSize} or fewer are asked for one by one. Leave it out"
    for s in selectors, i in [0:selectors.size] do
      if let some j := (selectors.extract 0 i).idxOf? s then
        throwErrorAt fs.getElems[i]! "{fs.getElems[i]!} has the selector of {fs.getElems[j]!}"
    return (k,halve ((selectors.zip (methods.map Prod.fst)).extract k methods.size))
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
  -- A hybrid table stays closed until its search takes its place.
  let (lists,order) ← match search with
    | none => pure (#[name ++ `methods],#[``cons,``nil])
    | some (k,s) => do
      modifyEnv fun env => searches.addEntry env (name,k,s)
      let lists ← addSearch table k methods s
      pure (lists,#[``dispatch_tree,name ++ `methods ++ `split])
  Read.specializeTx name (lists ++ #[``list,``small,``narrow,``cut,``misplaced,``misplacedBytes,``unpaid,``quiet,``routeKey])
    (#[``route_none,``route_some,``tree_nil,``tree_cons] ++ order ++ #[``paid,``word,``addr,``flag,``digest,``byte,``words,``addrs,``bytes,``External.int,``External.uint,``empty])
    (methods.zipWith (fun m f => (m.1,f.raw)) fs.getElems ++ handlers) (first := #[``int256])
  let sub (n : Name) := mkIdent (`_root_ ++ name ++ n)
  let distinct := sub `distinct
  elabCommand (← `(theorem $distinct : ABI.Distinct $table :=
    List.pairwise_map.mp (show (($table).map ABI.MethodOf.selector).Nodup by decide +kernel)))
  let link := name ++ `link
  let last (n : Name) := link ++ Name.mkSimple n.getString!
  let mut parts := #[]
  for s in selectors, m in methods, f in fs.getElems do parts := parts.push ⟨s,last m.1,f⟩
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
  unless ins.any (·.startsWith "(") do return
  let typeOf (ty : String) : CommandElabM Term := do
    match ty with
    | "uint256" => `(SolidityABI.AbiType.uint256)
    | "address" => `(SolidityABI.AbiType.address)
    | "bool" => `(SolidityABI.AbiType.bool)
    | "bytes32" => `(SolidityABI.AbiType.bytes32)
    | "bytes" => `(SolidityABI.AbiType.bytes)
    | _ => `(ABI.AbiParam.toAbiType (param $(← scalar table ty)))
  let value := mkCIdent ``SolidityABI.AbiValue
  -- For each argument its name, its types and whether they are a struct's.
  let mut args : Array (Ident × Array Term × Bool) := #[]
  let mut next := (← getConstInfo n).type
  for ty in ins do
    let base := next.bindingName!.eraseMacroScopes.toString
    let name := if args.any (·.1.getId.toString == base) then s!"{base}{args.size}" else base
    let struct := ty.startsWith "("
    let types := if struct then (((ty.drop 1).dropEnd 1).toString.splitOn ",").toArray else #[ty]
    args := args.push (mkIdent (.mkSimple name),← types.mapM typeOf,struct)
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

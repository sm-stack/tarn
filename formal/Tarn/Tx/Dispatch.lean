/- Opt-in external table generation. Specialization uses a closed set of
   equalities and the ordinary Tx reader, with no trusted reification. -/
import Tarn.Tx.ExternalProof
import Tarn.Tx.Reader
import Tarn.Tx.Segments

namespace Tarn.Tx.External
open Lean Meta Elab Command

-- Keep the source order for inspecting the actual generated method literals.
initialize tables : SimplePersistentEnvExtension (Name × Array Name) (Array (Name × Array Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

private def isAction (r : Expr) : Bool := r.isAppOf ``Tx || r.isAppOf ``View || r.isAppOf ``Query

initialize payable : TagAttribute ← registerTagAttribute `payable "accept value on a Tx method" fun n => do
  let r := (← getConstInfo n).type.getForallBody
  unless isAction r do throwError "@[payable] requires a Tx, View or Query method"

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
  for ty in ins do
    let mut x ← `(($rest).1)
    let p ← match ty with
      | "uint256" => `(Scalar.word)
      | "address" => `(Scalar.addr)
      | "bool" => `(Scalar.flag)
      | "bytes32" => `(Scalar.digest)
      | "uint8" => `(Scalar.byte)
      | "uint256[]" => `(Scalar.words)
      | "address[]" => `(Scalar.addrs)
      | _ => throwErrorAt id "unsupported Tx argument {ty}"
    params := params.push p
    if ty.endsWith "[]" then x ← `(list $x)
    if ty == "uint8" then x ← `(small $x)
    app ← `($app $x)
    rest ← `(($rest).2)
  if result.isAppOf ``View then app ← `(View.toTx $app)
  if result.isAppOf ``Query then app ← `(Query.toTx $app)
  if ← liftTermElabM <| isDefEq result.appArg! (mkConst ``U256) then
    unless outs == #["uint256"] do throwErrorAt id "expected uint256 result"
    app ← `($app >>= fun x : U256 => pure [x.val])
  else unless ← liftTermElabM <| isDefEq result.appArg! (toTypeExpr (List Nat)) do
    throwErrorAt id "expected U256 or ABI words"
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

elab "tx_dispatch " id:ident " [" fs:ident,* "]" recv:(receiveDoor)? fall:(fallbackDoor)? : command => do
  let methods ← fs.getElems.mapM buildMethod
  let doors : List Ident := (recv.map (⟨·.raw[1]⟩)).toList ++ (fall.map (⟨·.raw[1]⟩)).toList
  if methods.isEmpty && doors.isEmpty then throwErrorAt id "an entry has a method, receive or fallback"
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
  let handlers ← doors.toArray.mapM fun x => liftCoreM <| realizeGlobalConstNoOverloadWithInfo x
  Read.specializeTx name #[name ++ `methods,``list,``small,``misplaced,``unpaid,``quiet,``routeKey]
    #[``route_none,``route_some,``tree_nil,``tree_cons,``cons,``nil,``paid,``word,``addr,``flag,``digest,``byte,``words,``addrs,``empty]
    (methods.map Prod.fst ++ handlers)
  let sub (n : Name) := mkIdent (`_root_ ++ name ++ n)
  let distinct := sub `distinct
  elabCommand (← `(theorem $distinct : ABI.Distinct $table :=
    List.pairwise_map.mp (show (($table).map ABI.MethodOf.selector).Nodup by decide +kernel)))
  let selectors ← liftTermElabM <| methods.mapM fun (_,m) => do
    let sel ← unsafe Term.evalTerm Nat (mkConst ``Nat) (← `((ABI.MethodOf.selector ($m : Method)).toNat))
    return sel
  let link := name ++ `link
  let last (n : Name) := link ++ Name.mkSimple n.getString!
  Read.readEntry (sub `specialized) link
    (selectors.zipWith (fun s m => (s,last m.1)) methods ++ if recv.isSome then #[(0,link ++ `receive)] else #[])
  unless (← get).messages.hasErrors do
    elabCommand (← `(abbrev $(sub `ap) := $(sub `specialized.ap)))
    elabCommand (← `(abbrev $(sub `read) := $(sub `specialized.read)))
    let run ← liftTermElabM <| DAG.runOf (name ++ `specialized.stdCore) (sub `read)
    elabCommand (← `(theorem $(sub `stdCore) : $id = $run :=
      Eq.trans $(sub `specialized.same) $(sub `specialized.stdCore)))
    elabCommand (← `(theorem $(sub `run_eq) (cd : TxCall) (pre : Own) :
      $run cd pre = $id cd pre :=
        congrFun (congrFun (Eq.symm $(sub `stdCore)) cd) pre))

elab "tx_encoded_call " source:ident runtime:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let table := mkIdent (`_root_ ++ name ++ `methods)
  let distinct := mkIdent (`_root_ ++ name ++ `distinct)
  elabCommand (← `(theorem $(mkIdent `layoutsOK) : ABI.layoutsOK $table = true := by decide +kernel))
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

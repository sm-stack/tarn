/- A page certificate follows the ordered proof's data, check and join
   protocol. Only the data module decodes the proposed boundaries. -/
import Tarn.Tx.PageDiscovery
import Tarn.Tx.Segments
import Tarn.Tx.OrderedText

namespace Tarn.Tx.PackedCall
open Lean Elab Command

/-- Extract the read-only source of a frame. The root proof checks
    definitionally that invoking this view is the claimed transaction. -/
elab "tx_view% " entry:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo entry
  let some (.defnInfo d) := (← getEnv).find? name
    | throwErrorAt entry "expected a view entry"
  let e := d.value.consumeMData
  unless e.isAppOf ``View.toTx do throwErrorAt entry "only views support packed calls"
  return e.appArg!

def Pins (cd : TxCall) (tables : List (Nat × List Nat)) : Prop :=
  ∀ addr data, tables.lookup addr = some data → cd.chain.codeAt addr = data

theorem Pins.nil (cd : TxCall) : Pins cd [] := by
  intro a d h
  contradiction

theorem Pins.cons {cd : TxCall} {tables : List (Nat × List Nat)} {a data}
    (h : cd.chain.codeAt a = data) (tail : Pins cd tables) : Pins cd ((a,data)::tables) := by
  intro b v hv
  by_cases eq : b = a
  · subst b
    simp [List.lookup] at hv
    exact hv ▸ h
  · exact tail b v (by simpa [List.lookup,show (b == a) = false from beq_eq_false_iff_ne.mpr eq] using hv)

theorem fits {cd : TxCall} {largest n : Nat}
    (room : cd.size + largest < W) (smaller : n ≤ largest) : n + cd.size < W := by
  rw [Nat.add_comm]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left smaller _) room

deriving instance ToExpr for Point
deriving instance ToExpr for Literal
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Plan

/-- Bound a declaration by decoded instructions. A single long literal
    or remote read deserves a declaration even in a short block. -/
private def weight (line : Line) : Nat :=
  match line.rule with
  | .plain ops => ops.length
  | .send | .rom .. => 256
  | .write .. | .copy .. => 16
  | .jump .. | .load => 12
  | _ => 4

private def ranges (p : Plan) : Except String (Array (Nat × Nat × Nat)) := do
  let mut cuts := #[]
  let mut begin_ := 0
  let mut used := 0
  for i in [:p.count] do
    let some line := p.lines.get i | throw s!"missing instruction group {i}"
    let n := weight line
    if used != 0 && used+n > 256 then
      cuts := cuts.push (begin_,i-begin_,used)
      begin_ := i
      used := 0
    used := used+n
  if used == 0 then throw "empty account"
  return cuts.push (begin_,p.count-begin_,used)

private abbrev Cuts := Array (Nat × Nat × Nat)

-- The join needs the names and lengths of checked intervals, not the
-- decoder. A bad entry can only cause a missing or ill-typed proof.
initialize intervals : SimplePersistentEnvExtension (Name × Cuts) (Array (Name × Cuts)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

private partial def joinRanges (cuts : Cuts) (name : Name) (lo hi : Nat) : CommandElabM Term := do
  let start := cuts[lo]!.1
  if hi == lo+1 then return mkIdent (name.appendAfter s!"At{start}")
  let mid := (lo+hi)/2
  let m := cuts[mid]!.1-start
  let (last,k,_) := cuts[hi-1]!
  let n := last+k-cuts[mid]!.1
  let left ← joinRanges cuts name lo mid
  let right ← joinRanges cuts name mid hi
  `(Plan.range_add (i := $(quote start)) (m := $(quote m)) (n := $(quote n)) $left $right)

/-- Only the data module decodes the proposed boundaries. The siblings
    check each range, and the join covers precisely the plan's count. -/
elab "tx_page " page:ident flat:ident code:ident header:num base:num bounds:str tables:ident target:ident : command =>
    Read.withRoom (serial := true) <| DAG.Resume.upTo do
  if ← DAG.Resume.checkShard then return
  let name := page.getId.appendAfter "Plan"
  let full := (← getCurrNamespace) ++ name
  let id := mkIdent name
  let proof := mkIdent (name.appendAfter "Checked")
  let cuts ← if ← DAG.Resume.missing name then do
      let bytes (id : Ident) : CommandElabM (List Nat) := do
        let resolved ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
        if let some (_,hex) := (DAG.images.getState (← getEnv)).find? (·.1 == resolved) then
          return Kernel.OrderedText.fromHex hex
        liftTermElabM do unsafe Term.evalTerm (List Nat) (toTypeExpr (List Nat)) id
      let plan ← match discoverPlan (← bytes flat) (← bytes code) header.getNat bounds.getString with
        | .ok p => pure p
        | .error why => throwErrorAt page "cannot decode the proposed page: {why}"
      let .ok cuts := ranges plan | throwErrorAt page "empty or incomplete page plan"
      let value := ShareCommon.shareCommon (toExpr plan)
      let decl := Declaration.defnDecl {name := full,levelParams := [],type := mkConst ``Plan,value,hints := .regular 0,safety := .safe}
      liftTermElabM <| addDecl decl
      modifyEnv (addNoncomputable · full)
      modifyEnv fun env => intervals.addEntry env (full,cuts)
      DAG.Resume.run (← `(noncomputable def $page : Page := Page.mk $flat $code $header $base $id $tables $target))
      pure cuts
    else do
      let some (_,cuts) := (intervals.getState (← getEnv)).find? (·.1 == full)
        | throwErrorAt page "missing checked intervals for {full}"
      pure cuts
  for (start,count,cost) in cuts do
    let piece := mkIdent (name.appendAfter s!"At{start}")
    let task ← `(theorem $piece :
      Plan.range $id (Page.check $page) $(quote start) $(quote count) = true := by decide +kernel)
    DAG.Resume.weighted ((cost+7)/8) task
  if ← DAG.Resume.partly then DAG.Resume.stop
  let all ← joinRanges cuts name 0 cuts.size
  DAG.Resume.glue (← `(theorem $proof : Plan.range $id (Page.check $page) 0 (Plan.count $id) = true := $all))

end Tarn.Tx.PackedCall

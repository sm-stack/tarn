/- That a large entry does what the one before it does, a declaration at a time.
   `Parts` says where to cut `follow` and that the parts make the whole. This
   writes them down for `Segments`, and the kernel checks each. -/
import Tarn.Tx.Regional
import Tarn.Tx.BufferMatch

namespace Tarn.Tx.DAG
open Lean Elab Command

/-- A buffer already follows the nodes used by its contents. Try leaving
    out the second pass over those nodes at exit. Keep the original plan
    when later steps need facts that only the second pass establishes. -/
def Plan.singlePass : Flow → Plan → Plan
  | .built _ _ _ _ _ p, .step a b s n _ => .step a b s (singlePass p n) .done
  | .choose _ p q, .step a b s n o | .loop _ p q, .step a b s n o =>
      .step a b s (singlePass p n) (singlePass q o)
  | .branch _ p q r, .step a b s n (.step c d u o t) =>
      .step a b s (singlePass p n) (.step c d u (singlePass q o) (singlePass r t))
  | .read _ _ p, .step a b s n o | .write _ _ _ p, .step a b s n o
  | .log _ _ p, .step a b s n o | .require _ _ p, .step a b s n o
  | .method p, .step a b s n o | .arg _ _ p, .step a b s n o
  | .closed _ _ _ p, .step a b s n o | .ask _ _ _ p, .step a b s n o
  | .look _ _ p, .step a b s n o | .code _ _ _ p, .step a b s n o
  | .create _ _ _ _ p, .step a b s n o | .reply _ _ p, .step a b s n o
  | .alias _ _ p, .step a b s n o => .step a b s (singlePass p n) o
  | _, pl => pl

private def seenExpr (st : Seen) : Expr :=
  mkAppN (mkConst ``Seen.mk) #[toExpr st.seen,toExpr st.done,toExpr st.top,toExpr st.tip,toExpr st.yes,toExpr st.no,
    toExpr st.caps,toExpr st.same]

open Obligation

/-- How many steps a part has of an entry with so many steps and nodes: `limit`,
    or fewer where a step has many nodes. What fills a buffer is one step,
    however many nodes its turns have. -/
def stepsWithin (limit steps nodes : Nat) : Nat := min limit (max 1 (visited * steps / max 1 nodes))

/-- That `b` does what `a` does by `follow`, where `m` and `t` are its match and
    plan: a theorem `tidyCheck<i>` for each part of more than `limit` steps, and
    `tidyAt<i>` for what is known at a cut. -/
partial def followed (match_ tidy first second : Ident) (m : Match) (t : Tidy) (a b : Entry) (limit : Nat) : CommandElabM Term := do
  let limit := stepsWithin limit a.body.steps a.nodes.length
  let count ← IO.mkRef (0,0)
  let check (type : Term) : CommandElabM Term := do
    let i ← count.modifyGet fun (i,j) => (i,(i+1,j))
    Sharing.prove (`program.entry ++ .mkSimple s!"tidyCheck{i}") type
  let known (st : Seen) : CommandElabM Term := do
    let j ← count.modifyGet fun (i,j) => (j,(i,j+1))
    let name := Name.mkSimple s!"tidyAt{j}"
    Sharing.literal name (mkConst ``Seen) (seenExpr st)
    return mkIdent name
  -- Each turn and the continuation after it use the very same checked
  -- header. A nested close returns to the saved pair of parent tails.
  let stepEquation (lhs rhs : Term) : CommandElabM Term := do
    let i ← count.modifyGet fun (i,j) => (i,(i+1,j))
    let id := mkIdent (`program.entry ++ .mkSimple s!"tidyCheck{i}")
    Resume.obligation .buffer 1 (← `(kernel_rfl $id : $lhs = $rhs))
    return id
  let rec go (js p pl st q : Term) : Split → CommandElabM Term
    | .buffer x y plan state => followBuffer match_ m check known stepEquation js p pl st q x y plan state
    | .whole => do `(follows_of $(← check (← `(follow $match_ $js $p $pl $st $q))))
    | .cut n on rest => do
      let on ← known on
      let (x,y) := (quote n.1,quote n.2)
      let first ← check (← `(($match_).cuts ($x,$y) $p $pl $st $q $on))
      `(follows_cut ($x,$y) $first $(← go js (← `(($p).drop $x)) (← `(Plan.drop $p $x $pl)) on (← `(($q).drop $y)) rest))
    | .fork yes no => do
      let first ← check (← `(($match_).forks $st $pl $p $q))
      let side (yes : Term) (part : Split) := do
        go js (← `(($p).onto $yes)) (← `(($pl).side $yes)) (← `(($match_).side $yes $p $pl $st)) (← `(($q).onto $yes)) part
      `(follows_fork $first $(← side (← `(true)) yes) $(← side (← `(false)) no))
    | .meet yes no rest => do
      let first ← check (← `(($match_).parts $pl $st $p $q))
      let met ← `(($match_).met $pl $st)
      let arm (yes on : Term) (part : Split) := do
        go (← `(.join $met)) (← `(($p).arm $yes)) on (← `(($match_).side $yes $p $pl $st)) (← `(($q).arm $yes)) part
      `(follows_meet $first $(← arm (← `(true)) (← `(($pl).next)) yes) $(← arm (← `(false)) (← `(($pl).other.next)) no)
        $(← go js (← `(($p).onto true)) (← `(($pl).other.other)) met (← `(($q).onto true)) rest))
    | .turns t turn rest => do
      let t ← known t
      let first ← check (← `(($match_).rounds $pl $st $t $p $q))
      `(follows_turns $first
        $(← go (← `(($p).ends $q)) (← `(($p).inside)) (← `(($pl).next)) (← `(($match_).within true $t $p)) (← `(($q).inside)) turn)
        $(← go js (← `(($p).onto true)) (← `(($pl).other)) (← `(($match_).within false $t $p)) (← `(($q).onto true)) rest))
  let short := Plan.singlePass a.body t.plan
  let (plan,term) ← if visited < m.a.nodes && a.body.buffered && follow m (.turn [] []) a.body short {} b.body then do
      pure (short, ← `(Plan.singlePass ($first).body ($tidy).plan))
    else pure (t.plan, ← `(($tidy).plan))
  go (← `(.turn [] [])) (← `(($first).body)) term (← `({})) (← `(($second).body)) (m.split limit a.body plan {} b.body)

end Tarn.Tx.DAG

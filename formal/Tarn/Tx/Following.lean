/- That a large entry does what the one before it does, a declaration at a time.
   `Parts` says where to cut `follow` and that the parts make the whole. This
   writes them down for `Segments`, and the kernel checks each. -/
import Tarn.Tx.Regional

namespace Tarn.Tx.DAG
open Lean Elab Command

private def seenExpr (st : Seen) : Expr :=
  mkAppN (mkConst ``Seen.mk) #[toExpr st.seen,toExpr st.done,toExpr st.top,toExpr st.tip,toExpr st.yes,toExpr st.no,
    toExpr st.caps,toExpr st.same]

/-- About how many nodes a part has. -/
private def visited := 1024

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
    Sharing.prove (.mkSimple s!"tidyCheck{i}") type
  let known (st : Seen) : CommandElabM Term := do
    let j ← count.modifyGet fun (i,j) => (j,(i,j+1))
    let name := Name.mkSimple s!"tidyAt{j}"
    Sharing.literal name (mkConst ``Seen) (seenExpr st)
    return mkIdent name
  let rec go (js p pl st q : Term) : Split → CommandElabM Term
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
  go (← `(.turn [] [])) (← `(($first).body)) (← `(($tidy).plan)) (← `({})) (← `(($second).body)) (m.split limit a.body t.plan {} b.body)

end Tarn.Tx.DAG

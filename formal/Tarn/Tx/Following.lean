/- That a large entry does what the one before it does, a declaration at a time.
   `Parts` says where to cut `follow` and that the parts make the whole. This
   writes them down for `Segments`, and the kernel checks each. -/
import Tarn.Tx.Regional
import Tarn.Tx.BufferMatch

namespace Tarn.Tx.DAG
open Lean Elab Command

/-- A prefix ending at the first loop or fork. Replacing its arms with
    variables lets the kernel check the prefix without running either arm. -/
def Grow.plug (x y : Grow) : Grow → Grow
  | .loop h a b _ _ => .loop h a b x y
  | .fork i _ _ => .fork i x y
  | .poke d i n a j p => .poke d i n a j (plug x y p)
  | .peek d i n a j p => .peek d i n a j (plug x y p)
  | .require i d p => .require i d (plug x y p)
  | .read q j p => .read q j (plug x y p)
  | .put i j p => .put i j (plug x y p)
  | .part n i j a p => .part n i j a (plug x y p)
  | p => p

def Grow.child (first : Bool) : Grow → Grow
  | .loop _ _ _ a b | .fork _ a b => cond first a b
  | .poke _ _ _ _ _ p | .peek _ _ _ _ _ p | .require _ _ p | .read _ _ p
  | .put _ _ p | .part _ _ _ _ p => child first p
  | p => p

abbrev CopyTurn := Option (Nat × List Nat × List Nat)

/-- Both pieces start with the exact facts established by the prefix.
    The two reconstruction checks tie the pieces back to the input trees. -/
theorem copy_pair {c : Pairing Seen} {fin : Seen → Bool} {p q : Grow}
    {turn left : CopyTurn} {st on : Seen}
    (a : Grow.plug (p.child true) (p.child false) p = p)
    (b : Grow.plug (q.child true) (q.child false) q = q)
    (step : ∀ u v x y, Grow.copies c fin (Grow.plug u v p) (Grow.plug x y q) turn st =
      (Grow.copies c fin u x left on && Grow.copies c fin v y turn on))
    (yes : Grow.copies c fin (p.child true) (q.child true) left on = true)
    (no : Grow.copies c fin (p.child false) (q.child false) turn on = true) :
    Grow.copies c fin p q turn st = true := by
  have h := step (p.child true) (p.child false) (q.child true) (q.child false)
  rwa [a,b,yes,no] at h

/-- The continuation of the two buffers, including the output operation. -/
def Match.closing (m : Match) (js : Goal) (p : Flow) (pl : Plan) (q : Flow) : Seen → Bool :=
  match p,q with
  | .built _ _ _ l o r, .built _ _ _ l' o' r' =>
      m.pairing.hands (fun st => follow m js r pl.next (m.visits pl.other.size pl.other.lo st) r') l l' o o'
  | _,_ => fun _ => false

theorem follows_buffer {a b : Entry} {m : Match} {js : Goal} {p q : Flow} {pl : Plan} {st on : Seen}
    (built : (match p,q with | .built ..,.built .. => true | _,_ => false) = true)
    (same : m.visits pl.size pl.lo st = on)
    (h : Grow.copies m.pairing (m.closing js p pl q) p.fills q.fills none on = true) :
    m.Follows a b js p st q := by
  apply follows_of (pl := pl)
  subst on
  cases p <;> try cases built
  cases q <;> try cases built
  exact h

/-- Compute the next pair of proof obligations. Each proposed state is
    checked again by the kernel at the open prefix. -/
private def cutCopies (c : Pairing Seen) (turn : CopyTurn) :
    Grow → Grow → Seen → Option (Seen × CopyTurn)
  | .loop h _ _ _ _, .loop k _ _ _ _, st => do
    let st := c.wants (h.count::h.xs) (k.count::k.xs) st
    let free := c.freed h.xs k.xs st
    let on ← c.turns free h.js k.js (← c.both st h.i k.i)
    return (on,some (free,h.js,k.js))
  | .fork i _ _, .fork j _ _, st => some (c.wants [i] [j] st,turn)
  | .poke _ i n _ x p, .poke _ j m _ y q, st => cutCopies c turn p q (c.wants [i,x,n] [j,y,m] st)
  | .peek _ i n _ x p, .peek _ j m _ y q, st => (c.both (c.wants [i,n] [j,m] st) x y).bind (cutCopies c turn p q)
  | .read r i p, .read s j q, st => (c.both (c.wants r.args s.args st) i j).bind (cutCopies c turn p q)
  | .require i _ p, .require j _ q, st | .put i _ p, .put j _ q, st
  | .part _ i _ _ p, .part _ j _ _ q, st => cutCopies c turn p q (c.wants [i] [j] st)
  | _,_,_ => none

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

/-- About how many nodes a part has. -/
private def visited := 1024

/-- How many steps a part has of an entry with so many steps and nodes: `limit`,
    or fewer where a step has many nodes. What fills a buffer is one step,
    however many nodes its turns have. -/
def stepsWithin (limit steps nodes : Nat) : Nat := min limit (max 1 (visited * steps / max 1 nodes))

/-- A suspended parent and the loop it is carrying. -/
private structure Saved where
  left : Term
  right : Term
  k : Term
  turn : Term
  a : Grow
  b : Grow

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
  let equation (type : Term) (weight := 1) : CommandElabM Term := do
    let i ← count.modifyGet fun (i,j) => (i,(i+1,j))
    let id := mkIdent (.mkSimple s!"tidyCheck{i}")
    Resume.weighted weight (← `(kernel_rfl $id : $type))
    return id
  let rec copies (fin : Term) (a b : Grow) (turn : CopyTurn) (state : Seen)
      (p q t st : Term) : CommandElabM Term := do
    let c ← `(($match_).pairing)
    let some (on,left) := cutCopies m.pairing turn a b state
      | return ← equation (← `(Grow.copies $c $fin $p $q $t $st = true)) 32
    let onTerm ← known on
    let leftTerm ← match left with
      | none => `(none)
      | some (n,xs,ys) => `(some ($(quote n), $(quote xs), $(quote ys)))
    let rebuild (x : Term) := do
      equation (← `(Grow.plug (Grow.child true $x) (Grow.child false $x) $x = $x))
    let ha ← rebuild p
    let hb ← rebuild q
    let step ← equation (← `(∀ u v x y : Grow,
      Grow.copies $c $fin (Grow.plug u v $p) (Grow.plug x y $q) $t $st =
       (Grow.copies $c $fin u x $leftTerm $onTerm && Grow.copies $c $fin v y $t $onTerm))) 32
    let side (d : Bool) (turn : CopyTurn) (tr : Term) := do
      copies fin (a.child d) (b.child d) turn on (← `(Grow.child $(quote d) $p)) (← `(Grow.child $(quote d) $q)) tr onTerm
    let yes ← side true left leftTerm
    let no ← side false turn t
    `(copy_pair (c := $c) (fin := $fin) (turn := $t) (left := $leftTerm) (st := $st) (on := $onTerm)
        $ha $hb $step $yes $no)
  -- Each turn and the continuation after it use the very same checked
  -- header. A nested close returns to the saved pair of parent tails.
  let stepEquation (lhs rhs : Term) : CommandElabM Term := do
    let i ← count.modifyGet fun (i,j) => (i,(i+1,j))
    let id := mkIdent (.mkSimple s!"tidyCheck{i}")
    Resume.weighted 12 (← `(kernel_rfl $id : $lhs = $rhs))
    return id
  let visits (on : Term) (state : Seen) (lo size : Nat) : CommandElabM (Term × Term) := do
    let mut proof : Option Term := none
    let mut pos := 0
    let mut s := state
    let mut current := on
    repeat
      let n := min 384 (size - pos)
      s := m.visits n (lo+pos) s
      let next ← known s
      let h ← stepEquation (← `(($match_).visits $(quote n) $(quote (lo+pos)) $current)) next
      proof ← match proof with
        | none => pure (some h)
        | some prev => do pure (some (← `(BufferMatch.visits_join (a := $(quote pos)) (b := $(quote n)) $prev $h)))
      current := next
      pos := pos+n
      if pos ≥ size then break
    return (current,proof.get!)
  let buffered (js p pl st q : Term) (x y : Flow) (plan : Plan) (s : Seen) : CommandElabM Term := do
    let first ← check (← `(BufferMatch.closing $p && BufferMatch.closing $q))
    let header ← `(BufferMatch.outer $js $pl $p $q)
    let rec pair (fuel : Nat) (left right k turn on : Term) (a b : Grow) (v : Seen)
        (parents : List Saved) : CommandElabM Term := do
      let leaf := do check (← `(BufferMatch.agree $match_ $k $turn $left $right $on))
      match fuel with
      | 0 => leaf
      | n+1 =>
        if let some (free,next) := BufferMatch.enter m.pairing v a b then
          let z ← known next
          let h ← stepEquation (← `(BufferMatch.enter ($match_).pairing $on $left $right)) (← `(some ($(quote free),$z)))
          let body ← pair n (← `(($left).inside)) (← `(($right).inside)) k
            (← `(BufferMatch.turn $left $right $(quote free))) z a.inside b.inside next parents
          let rest ← pair n (← `(($left).onto true)) (← `(($right).onto true)) k turn z (a.onto true) (b.onto true) next parents
          return ← `(BufferMatch.loop $h $body $rest)
        if let some next := BufferMatch.fork m.pairing v a b then
          let z ← known next
          let h ← stepEquation (← `(BufferMatch.fork ($match_).pairing $on $left $right)) (← `(some $z))
          let yes ← pair n (← `(($left).onto true)) (← `(($right).onto true)) k turn z (a.onto true) (b.onto true) next parents
          let no ← pair n (← `(($left).onto false)) (← `(($right).onto false)) k turn z (a.onto false) (b.onto false) next parents
          return ← `(BufferMatch.fork_ok $h $yes $no)
        if BufferMatch.childOk a b then
          let h ← check (← `(BufferMatch.childOk $left $right))
          let child ← `(BufferMatch.Pending.more $left $right $turn $k)
          let body ← pair n (← `(($left).child)) (← `(($right).child)) child (← `(none)) on
            a.child b.child v (⟨left,right,k,turn,a,b⟩::parents)
          return ← `(BufferMatch.child $h $body)
        -- Stop at a jump or handoff. A single equality accounts for up
        -- to sixteen local reads and writes with their exact Seen state.
        let mut cursor := v
        let mut count := 0
        for i in [:16] do
          let some w := BufferMatch.step m.pairing cursor (BufferMatch.past i a) (BufferMatch.past i b) | break
          cursor := w
          count := i+1
        if count != 0 then
          let z ← known cursor
          let h ← stepEquation (← `(BufferMatch.advance ($match_).pairing $(quote count) $on $left $right)) (← `(some $z))
          let rest ← pair n (← `(BufferMatch.past $(quote count) $left)) (← `(BufferMatch.past $(quote count) $right))
            k turn z (BufferMatch.past count a) (BufferMatch.past count b) cursor parents
          return ← `(BufferMatch.advance_ok $h $rest)
        if BufferMatch.ends a b then
          let h ← check (← `(BufferMatch.ends $left $right))
          let tail ← match parents with
            | f::ps => do
              let some next := BufferMatch.resume m.pairing v f.a f.b | check (← `(BufferMatch.Pending.resume $match_ $k $on))
              let z ← known next
              let h ← stepEquation (← `(BufferMatch.resume ($match_).pairing $on $(f.left) $(f.right))) (← `(some $z))
              let rest ← pair n (← `(($(f.left)).afterChild)) (← `(($(f.right)).afterChild)) f.k f.turn z
                f.a.afterChild f.b.afterChild next ps
              `(BufferMatch.resume_ok $h $rest)
            | [] => do
              let (z,hv) ← visits on v plan.other.lo plan.other.size
              let hf ← check (← `(follow $match_ $js (($p).onto true) ($pl).next $z (($q).onto true)))
              `(BufferMatch.finish (pl := $pl) $hv $hf)
          return ← `(BufferMatch.done (m := $match_) (k := $k) (st := $on) $h $tail)
        leaf
    let on ← `(($match_).visits ($pl).size ($pl).lo $st)
    let proof ← pair (m.a.nodes+1) (← `(($p).fills)) (← `(($q).fills)) header (← `(none)) on x.fills y.fills
      (m.visits plan.size plan.lo s) []
    `(follows_of (BufferMatch.start (m := $match_) (st := $st) (pl := $pl) (js := $js) $first $proof))
  let rec go (js p pl st q : Term) : Split → CommandElabM Term
    | .buffer a b on => do
      let onTerm ← known on
      let same ← equation (← `(($match_).visits ($pl).size ($pl).lo $st = $onTerm))
      let fin ← `(($match_).closing $js $p $pl $q)
      let proof ← copies fin a b none on (← `(($p).fills)) (← `(($q).fills)) (← `(none)) onTerm
      `(follows_buffer (pl := $pl) (on := $onTerm) (by decide +kernel) $same $proof)
    | .fixed x y plan state => buffered js p pl st q x y plan state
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

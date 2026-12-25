/- Untrusted certificate discovery. Only the resulting graph and proposed
   span lengths and IDs cross into the kernel. -/
import Tarn.Tx.Tidying
import Tarn.Tx.Parts
import Tarn.Tx.Follows
import Tarn.Gen.Gen

namespace Tarn.Tx.DAG
open Kernel

private def parse (src : Nodes) (gone : List Nat) (ir : String) : Except String Nodes := do
  let mut ids := src.filterMap fun | .wvar j => if gone.contains j then none else some j | _ => none
  let mut low := #[]
  for line in ir.splitOn "\n" do
    match Gen.words line with
    | [] | "O" :: _ | ["DYNAMIC_RETURN"] => continue
    | "effect" :: _ =>
      low := low.push (Kernel.Node.wvar (ids.headD (src.length + low.size)))
      ids := ids.drop 1
    | _ =>
      let some n := Gen.parseNode line | throw s!"invalid ordered IR {line}"
      low := low.push n
  return low.toList

-- The fact and the lowered node of word `r`. A constant or an operation
-- that simplification removed can still have a source ID: append it.
private def word (mid : Nodes) (c : Ctx) (low : Array Kernel.Node) (entries : Array Kernel.Entry) :
    Nat → Nat → Except String (Nat × Nat × Array Kernel.Node × Array Kernel.Entry)
  | 0, r => throw s!"missing word fact for node {r}"
  | fuel+1, r => do
    let found : Option (Nat × Nat) := (List.range entries.size).findSome? fun (k : Nat) =>
      match (entries[k]? : Option Kernel.Entry) with
      | some (Kernel.Entry.node f) => if exactIs P c f.tag r then some (k,f.w) else none
      | _ => none
    if let some (k,id) := found then return (k,id,low,entries)
    match mid[r]? with
    | some (.num n) =>
      return (entries.size,low.size,low.push (.num n),entries.push (.node ⟨low.size,.lit n,[]⟩))
    | some (.op o args) =>
      let mut low := low
      let mut entries := entries
      let mut pre := #[]
      let mut ids := #[]
      for a in args do
        let (k,id,low',entries') ← word mid c low entries fuel a
        low := low'
        entries := entries'
        pre := pre.push k
        ids := ids.push id
      return (entries.size,low.size,low.push (.op o ids.toList),entries.push (.node ⟨low.size,.is r,pre.toList⟩))
    | _ => throw s!"missing word fact for node {r}"

-- Equal nodes stand for one value, but a tag names one of them. Have every
-- reader and every fact name the first, and leave a constant for the others.
private def merge (low : Array Kernel.Node) (entries : Array Kernel.Entry) (ids : Array Nat) :
    Array Kernel.Node × Array Kernel.Entry × Array Nat := Id.run do
  let mut to := #[]
  let mut out : Array Kernel.Node := #[]
  for n in low, i in [:low.size] do
    let f x := to.getD x x
    let n := match n with
      | .op o xs => .op o (xs.map f)
      | .read x => .read (f x)
      | .keccak xs => .keccak (xs.map f)
      | .hash xs cuts => .hash (xs.map f) cuts
      | .ite c x y => .ite (f c) (f x) (f y)
      | n => n
    let first := (out.idxOf? n).getD i
    to := to.push first
    out := out.push (if first < i then .num 0 else n)
  let entries := entries.map fun | .node f => .node {f with w := to.getD f.w f.w} | e => e
  return (out,entries,ids.map fun i => to.getD i i)

/-- What `upper` checks, with each index built once. The kernel keeps what
    it computes, and the interpreter does not. -/
private def certified (src : Nodes) (w : Witness) : Bool :=
  let mid := bare w.mid
  let facts := index w.facts
  let (ids,rewrite,links) := (index w.ids,index w.rewrite,index w.links)
  Kernel.graphOk src (index src) src.length && Kernel.graphOk w.mid mid.graph w.mid.length &&
  Kernel.graphOk w.low (index w.low) w.low.length && Simplify.checks (w.cert src) [] none 0 src.length &&
  factsOk P w.frame mid (bare w.low) facts 0 w.facts.length &&
  (List.range src.length).all fun n => outsOk P mid facts w.facts.length [mw rewrite n] [mw ids n] [mw links n]

-- Read the same rewrite and fact files as the stock proof generator.
-- An effect's incoming edges belong to Flow, so the upper graph sees
-- a parameter at its original source ID and no arithmetic premises.
-- `gone` are the effects that `fuse` left out. Their words have a node of
-- their own, since the text has none.
def propose (src : Nodes) (graph ir factsText : String) (gone : List Nat := []) : Except String Witness := do
  let (rewrite,midText) ← match graph.splitOn "\n" with
    | line::lines => match Gen.words line with
      | "MAP" :: "0" :: ns => do
        let some ids := ns.mapM String.toNat? | throw "invalid rewrite map"
        pure (ids.take src.length, String.intercalate "\n" lines)
      | _ => pure (List.range src.length,graph)
    | _ => throw "empty graph"
  let first ← parse src gone midText
  let mid := first ++ gone.map Kernel.Node.wvar
  let rewrite := rewrite.mapIdx fun i r => ((gone.idxOf? i).map (first.length + ·)).getD r
  let mut low := (← parse src gone ir).toArray
  let mut entries : Array Kernel.Entry := #[]
  for row in (← Gen.parseFacts factsText).entries do
    match row with
    | .node f =>
      if let some (.wvar _) := low[f.w]? then
        let .is r := f.tag | throw "missing effect ID"
        let some (.wvar j) := mid[r]? | throw s!"effect does not match node {r}"
        low := low.set! f.w (.wvar j)
        entries := entries.push (Kernel.Entry.node {f with pre := []})
      else entries := entries.push row
    | _ => entries := entries.push row
  for j in gone, k in [0:gone.length] do
    entries := entries.push (.node ⟨low.size,.is (first.length+k),[]⟩)
    low := low.push (.wvar j)
  let mut ids := #[]
  let mut links := #[]
  let c := bare mid
  for r in rewrite do
    let (fact,id,low',entries') ← word mid c low entries (r+1) r
    low := low'
    entries := entries'
    ids := ids.push id
    links := links.push fact
  (low,entries,ids) := merge low entries ids
  let facts ← Gen.fillSums P c (bare low.toList) entries.toList
  let w := Witness.mk low.toList ids.toList mid rewrite facts links.toList
  unless certified src w do throw "invalid Tx rewrite or lowering facts"
  return w

-- Try a witness only on an operation that consumes one. crun independently
-- replays the entire span with the resulting list.
private def span (w : Witness) (code : List Nat) (start : CState) (endPc : Option Nat) (focus : Option Nat := none)
    (counts : Bool := false) :
    Except String (Span × CState) := do
  let bs := drop start.pc code
  -- An end that lies behind the start is reached by a JUMP. An end at 0 is
  -- wherever the source ends: `generateLoop` looks for it.
  let len := min (width bs.length bs) ((endPc.filter fun pc => pc == 0 || start.pc ≤ pc).getD code.length - start.pc)
  let c := context w.graph bs len
  -- Repeated calldata checks and mapping accesses can have identical
  -- operands. Try the nodes nearest this source boundary first.
  let all := List.range w.low.length
  let order := match focus with
    | none => all
    | some i => (all.take (i+1)).reverse ++ all.drop (i+1)
  let mut s := {start with pc := 0}
  let mut ids := #[]
  let mut count := 0
  for _ in [:len] do
    if s.pc == len then break
    if counts && (drop s.pc bs).take 2 == [0x5f,0x51] then break
    -- Most instructions leave a witness where it is, whichever it is.
    let idle := cstep P c s [0] matches .next _ [_]
    let guessed := if idle then none else order.findSome? fun j =>
      -- A hash of parts of words takes a second witness, unused here.
      let js := match w.low[j]? with | some (.hash ..) => [j,j] | _ => ([j] : List Nat)
      match cstep P c s js with
      | .next t [] => some (js.toArray,t)
      | _ => none
    if let some (js,t) := guessed then
      ids := ids ++ js
      s := t
    else
      let .next t _ := cstep P c s [] | throw s!"no witness at PC {start.pc+s.pc}, {Gen.state s}, focus {focus}"
      s := t
    count := count+1
  let b := Span.mk count ids.toList
  let some t := advance w.graph code start b | throw s!"span replay failed at PC {start.pc}"
  return (b,t)

/-- The first offset from `pc` on at which `p` holds, an instruction at a
    time. -/
private def seek (code : List Nat) (p : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, pc => if p pc then some pc else (opcode code pc).bind fun (_,q) => seek code p n q

/-- Gives slot `s` one of the words `can s`, where `taken` says which slot has
    a word. A slot that has one may take another for it. -/
private partial def settle (can : Nat → List Nat) (s : Nat) (seen : List Nat) (taken : List (Nat × Nat)) :
    List Nat × Option (List (Nat × Nat)) :=
  (can s).foldl (init := (seen,none)) fun (seen,found) i =>
    if found.isSome || seen.contains i then (seen,found) else
      let put (xs : List (Nat × Nat)) := (i,s) :: xs.filter (·.1 != i)
      match taken.lookup i with
      | none => (i::seen,some (put taken))
      | some other => let (seen,moved) := settle can other (i::seen) taken; (seen,moved.map put)

/-- How many slots can have a word of their own, of those that each may have. -/
private def matched (slots : List (List Nat)) : Nat :=
  ((List.range slots.length).foldl (init := []) fun taken s =>
    (settle (slots[·]?.getD []) s [] taken).2.getD taken).length

/-- A head state in the making. `tags` are the slots that are settled, from the
    last one down, and `rest` those above them, from the bottom up, each with
    the words of the loop whose first value it holds. -/
structure Heads where
  tags : List Tag := []
  rest : List (Tag × List (Nat × Tag))
  /-- The words without a slot, and how many of them have to get one yet. -/
  free : List Nat
  left : Nat

private def Heads.fits (h : Heads) : Bool :=
  h.left == 0 || h.left ≤ matched (h.rest.map fun (_,names) => (names.map (·.1)).filter h.free.contains)

/-- The next head state and what is left to try. Only what fits is kept, so no
    step is lost on states that cannot be. -/
partial def Heads.next : List Heads → Option (List Tag × List Heads)
  | [] => none
  | h::more => match h.rest with
    | [] => some (h.tags,more)
    | (a,names)::rest =>
      let named := if h.left == 0 then [] else (names.filter (h.free.contains ·.1)).map fun (i,t) =>
        {tags := t::h.tags, rest, free := h.free.erase i, left := h.left-1}
      next (({h with tags := a::h.tags, rest} :: named.reverse).filter Heads.fits ++ more)

/-- All of them. Those that name the most words come first: the code reads a
    word of the loop from its slot. Of as many, the upper slots have the words
    and the last ones come first, since that is how the layout by the present
    scheduler has them. The order decides how long the search takes and nothing
    else. They are many, so each is made when it is asked for. -/
def Heads.from (rest : List (Tag × List (Nat × Tag))) (free : List Nat) : List Heads :=
  (List.range (matched (rest.map (·.2.map (·.1))) + 1)).reverse.map fun left => {rest, free, left}

/-- How many of them are tried. The loops of tests/ take 24 at most, and a loop
    that has none would else be searched for hours. One that has a head state
    can reach the limit too, if many of its words start with the same value. -/
def Heads.limit : Nat := 1024

/-- The head states a loop can have: each of `ids` names one slot that holds
    its first value, or none. -/
private def heads (g : Nodes) (w : Witness) (tags : List Tag) (ids : List (Nat × Nat)) : List Heads :=
  Heads.from (tags.reverse.map fun a =>
    (a,(ids.filter fun p => operands g w [a] [p.2]).map fun p => (p.1,.is (w.atN p.1)))) (ids.map (·.1))

structure Discovery where
  spans : Spans := []
  joins : Joins := []
  exit : Option CState := none
  /-- The same, where another copy of a word is the join's. -/
  others : List CState := []
  methods : List CState := []
  /-- What the head of the loop says of memory and some turn does not leave. -/
  lost : List Seg := []

/-- The words a head may say that memory holds: no turn may bind what they
    are of. Whether every turn leaves them is found out after. -/
private def steadyWords (n : Nat) (mem : List Seg) : List Seg :=
  mem.foldl (init := []) fun known s =>
    match s.place with
    | .lit off => if lasting n s.tag && memSub [s] mem && !known.any (·.place == .lit off) then known ++ [s] else known
    | _ => known

private def focusId : Flow → Option Nat
  | .require i .. | .choose i .. | .read _ i _ | .arg _ i _ | .alias i .. => some i
  | .write _ x y _ => some (max x y)
  | .log xs .. => xs.head?
  | .ask _ (.words xs) .. => xs.head?
  | .ask _ (.typed _ xs) .. | .revert (.typed _ xs) => xs.head?
  | .create _ _ (.plain (.words xs)) .. | .create _ _ (.image xs) .. => xs.head?
  | .reply i .. | .code i .. | .destroys i | .create i .. => some i
  | .look q .. => q.args.head?
  | .loop h .. => h.xs.head?
  | _ => none

/-- The words that an arm leaves at a join, where only that is left of it. -/
private def landing : Flow → Option (List (Nat × Nat))
  | .alias y j .pass => some [(y,j)]
  | .alias y j p => (landing p).map ((y,j) :: ·)
  | _ => none

/-- The last instruction that starts from `pc` on and before `stop`. -/
private def lastBefore (code : List Nat) (stop : Nat) : Nat → Nat → Nat
  | 0, pc => pc
  | n+1, pc => match opcode code pc with
    | some (_,q) => if q < stop then lastBefore code stop n q else pc
    | none => pc

/-- The spans from `s` on through the JUMPs into shared code and out of it. -/
private partial def reach (w : Witness) (code : List Nat) (l : Layout) (s : CState) (focus : Option Nat := none) :
    Except String (Spans × CState) := do
  let (b,t) ← span w code s none focus
  if l.sites.get t.pc != some 0 then return ([(l.key s,b)],t)
  let some u := hop code t | return ([(l.key s,b)],t)
  let (xs,t) ← reach w code l u focus
  return ((l.key s,b)::xs,t)

/-- The span up to a JUMP into shared code or out of it and the state after
    it, where the code from `s` on comes to one before anything else, and
    before `goal`. A JUMP to a join in a body is an end of an arm. -/
private def cross (w : Witness) (code : List Nat) (l : Layout) (s : CState) (goal : Option CState) : Option (Spans × CState) := do
  let bs := drop s.pc code
  let last := s.pc + width bs.length bs
  if l.sites.get last != some 0 then none
  if (opcode code last).map (·.1) != some (EVM.ofStock .jump) then none
  if goal.any fun j => s.pc < j.pc && j.pc ≤ last then none
  let (b,t) ← (span w code s none).toOption
  return ([(l.key s,b)],← hop code t)

/-- The end of an arm at a join, with the words named as late as can be:
    at the JUMP, or one instruction before the code falls into the join. -/
private def land (g : Nodes) (w : Witness) (code : List Nat) (l : Layout) (s : CState) (goal : Option CState)
    (names : List (Nat × Nat)) : Except String Discovery := do
  let named (t : CState) := names.foldl (fun ts (y,j) => ts.flatMap (rename g w · y j)) [t]
  let focus := names.head?.map fun p => w.atN p.1
  let (b,t) ← span w code s (goal.map (·.pc)) focus
  if let some j := goal then
    if t.pc == j.pc then
      let q := lastBefore code j.pc code.length s.pc
      let (b,t) ← span w code s (some q) focus
      for u in named t do
        if let .ok (f,r) := span w code u (some j.pc) then
          if cut r.pc r.tags == j then
            return {spans := if q == s.pc then [(l.key u,f)] else [(l.key s,b),(l.key u,f)], exit := goal}
      throw s!"no words at the join at PC {j.pc}"
  let ends ← (named t).filterMapM fun u => do
    let some j := jump u | throw s!"jump at PC {u.pc}"
    return if goal.all (· == j) then some j else none
  let j::others := ends | throw s!"no words for the join at PC {t.pc}, {Gen.state t}"
  return {spans := [(l.key s,b),(l.key t,⟨0,[]⟩)], exit := some j, others}

partial def discover (a : Entry) (w : Witness) (code : List Nat) (l : Layout) :
    Flow → CState → Option CState → (turn : Option CState := none) → (fs : List Nat := []) → (entered : Bool := false) →
      Except String Discovery
  | p,s,goal,turn,fs,entered => do
    let onward (xs : Spans) (u : CState) := do
      let next ← discover a w code l p u goal turn fs true
      return {next with spans := xs ++ next.spans}
    let shared := cross w code l s goal
    if let some (xs,u) := shared then
      unless p matches .method .. do
        match p,onward xs u with
        -- A word can have its name before the JUMP as well.
        | .alias ..,.error _ => pure ()
        | _,r => return ← r
    if let some names := landing p then
      return ← land a.nodes w code l s goal names
    let c := bare a.nodes
    let stop (what : String) (p : Nat → Bool) : Except String (Option Nat) := do
      let some pc := seek code p code.length s.pc | throw s!"no {what} after PC {s.pc}"
      return some pc
    let (b,t) ← match p with
      | .method .. | .loop .. | .alias .. => pure (⟨0,[]⟩,s)
      | .recover .. =>
        let start pc := (recoverCode (pc+23)).all fun (k,i,n) => opcode code (pc+k) == some (EVM.ofStock i,pc+n)
        span w code s (← stop "call of ecrecover" start)
      | .ask q x .. =>
        let start pc := match x with
          | .tail .. => opcode code pc == some (EVM.ofStock .mstore,pc+1) &&
            opcode code (pc+1) == some (EVM.ofStock .cdcopy,pc+2) && opcode code (pc+2) == some (q.op,pc+3)
          | _ => (x.copied code pc).any fun pc => opcode code pc == some (q.op,pc+1)
        -- The last of its operands: two calls may take turned sums.
        span w code s (← stop "call" start) ((q.args ++ x.args).map w.atN).max?
      | .create _ salt x .. =>
        let start pc := (x.start code pc).any fun pc => opcode code pc == some (createOp salt,pc+1)
        span w code s (← stop "creation" start) ((focusId p).map w.atN)

      | _ => span w code s (if p matches .pass then goal.map (·.pc) else none) ((focusId p).map w.atN)
              (goal.isNone && p matches .buffer ..)
    let rest ← match p with
      | .method p => do
        let inner ← discover a w code l p s goal turn
        return {inner with methods := s :: inner.methods}
      | .require i data p => do
        let some (u,v) := fork a.nodes w code t i | throw s!"guard {i} at PC {t.pc}, {Gen.state t}"
        let (f,r) ← reach w code l v
        unless reverts w code r data do throw s!"revert payload at PC {r.pc}"
        let next ← discover a w code l p u goal turn (learn c 16 true i fs)
        pure {next with spans := f ++ next.spans}
      | .revert x => do
        unless raises a.nodes w code t x do throw s!"revert at PC {t.pc}, {Gen.state t}"
        pure {}
      | .choose i y n => do
        let some (u,v) := fork a.nodes w code t i | throw s!"condition {i} at PC {t.pc}, {Gen.state t}"
        let yes ← discover a w code l y u goal turn (learn c 16 true i fs)
        let no ← discover a w code l n v (goal <|> yes.exit) turn (learn c 16 false i fs)
        pure {spans := yes.spans ++ no.spans, joins := yes.joins ++ no.joins, lost := yes.lost ++ no.lost,
              exit := yes.exit <|> no.exit,
              methods := yes.methods ++ no.methods}
      | .read q j p => do
        let some u := load a.nodes w code t q j | throw s!"read {repr q} at PC {t.pc}"
        discover a w code l p u goal turn (cond q.narrow (address c j (kept a.nodes [j] fs)) (kept a.nodes [j] fs))
      | .write temp x y p => do
        let some u := store a.nodes w code t temp x y | throw s!"write at PC {t.pc}"
        discover a w code l p u goal turn fs
      | .log d ts p => do
        let some u := record a.nodes w code t d ts | throw s!"log at PC {t.pc}"
        discover a w code l p u goal turn fs
      | .branch i y n p => do
        let some (u,v) := fork a.nodes w code t i | throw s!"fork at PC {t.pc}"
        -- The arm after the JUMPI jumps to the join, and the other one can
        -- fall into it.
        let arm (yes : Bool) (goal : Option CState) :=
          if yes then discover a w code l y u goal turn (learn c 16 true i fs)
          else discover a w code l n v goal turn (learn c 16 false i fs)
        let first := u.pc == t.pc+1
        let left ← arm first none
        let some j := left.exit | throw "missing join"
        let mut failed := ""
        for j in j::left.others do
          let found : Except String Discovery := do
            let right ← arm (!first) (some j)
            let tail ← discover a w code l p j goal turn (kept a.nodes (y.binds ++ n.binds) fs)
            pure {tail with spans := left.spans ++ right.spans ++ tail.spans,
                            joins := (l.key t,j)::(left.joins ++ right.joins ++ tail.joins),
                            lost := left.lost ++ right.lost ++ tail.lost}
          match found with
          | .ok d => return {d with spans := (l.key s,b)::d.spans}
          | .error e => failed := if failed.isEmpty then e else failed
        throw failed
      | .pass => do
        let at_ := goal.map (·.pc)
        let j ← if at_ == some t.pc || at_ == some 0 then pure (cut t.pc t.tags) else
          let some j := jump t | throw s!"jump at PC {t.pc}"
          pure j
        unless goal.all fun g => g.tags.isEmpty || g == j do throw s!"another stack at the join at PC {t.pc}, {Gen.state j}"
        pure {exit := some j}
      | .recover xs j p => do
        let some u := recover a.nodes w code t xs j | throw s!"ecrecover at PC {t.pc}, {Gen.state t}"
        discover a w code l p u goal turn (kept a.nodes [j] fs)
      | .ask q x j p => do
        let some u := ask a.nodes w code t q x j (elem · fs) | throw s!"call {repr q} at PC {t.pc}, {Gen.state t}"
        discover a w code l p u goal turn (kept a.nodes [j] fs)
      | .create v salt x j p => do
        let some u := make a.nodes w code l.image t v salt x j | throw s!"creation at PC {t.pc}, {Gen.state t}"
        discover a w code l p u goal turn (address c j (kept a.nodes [j] fs))
      | .look q j p => do
        let some u := look a.nodes w code t q j | throw s!"question {repr q} at PC {t.pc}, {Gen.state t}"
        discover a w code l p u goal turn (kept a.nodes [j] fs)
      | .code i off js p => do
        let some u := codeCopy a.nodes w code t i off js | throw s!"copy of code at PC {t.pc}, {Gen.state t}"
        discover a w code l p u goal turn (kept a.nodes js fs)
      | .destroys i => do
        unless destroys a.nodes w code t i do throw s!"SELFDESTRUCT at PC {t.pc}, {Gen.state t}"
        pure {}
      | .reply i j p => do
        let some u := copy a.nodes w code t i j | throw s!"copy of a reply at PC {t.pc}, {Gen.state t}"
        discover a w code l p u goal turn (kept a.nodes [j] fs)
      | .relay ok => do
        unless relays code t ok do throw s!"relay at PC {t.pc}"
        pure {}
      | .loop h body rest => do
        -- A guard right before the loop ends at a JUMPDEST of its own.
        let dest pc := opcode code pc == some (.jumpdest,pc+1)
        let first ← stop "loop head" dest
        let later := if first == some s.pc then seek code dest code.length (s.pc+1) else none
        let mut failed := ""
        for head in first.toList ++ later.toList do
          let (b,t) ← span w code s (some head) (h.xs.head?.map w.atN)
          failed := s!"no head state at PC {t.pc}, {Gen.state t}"
          let known := steadyWords (w.low.takeWhile (avoids (h.ids ++ body.binds))).length t.mem
          let mut states := heads a.nodes w t.tags (h.ids.zip (h.start::h.xs))
          for _ in [:Heads.limit] do
            let some (tags,more) := Heads.next states | break
            states := more
            let mut mem := known
            -- Each turn that leaves less in memory has the head tried again.
            for _ in [:known.length+1] do
              let j : CState := ⟨t.pc,tags,mem⟩
              unless headOk a.nodes w h body.binds t j do break
              let found : Except String (Discovery × CState) := do
                let (f,u) ← reach w code l j (some (w.atN h.test))
                let some (x,y) := fork a.nodes w code u h.test | throw s!"loop test at PC {u.pc}, {Gen.state u}"
                let inner ← discover a w code l body x none (some (turned w h j))
                pure ({inner with spans := f ++ inner.spans, joins := (l.key t,j)::inner.joins},y)
              match found with
              | .error e =>
                failed := e
                break
              | .ok (inner,y) =>
                unless inner.lost.isEmpty do
                  mem := mem.filter (!inner.lost.contains ·)
                  continue
                let next ← discover a w code l rest y goal turn (kept a.nodes h.ids fs)
                return {next with spans := (l.key s,b)::inner.spans ++ next.spans, joins := inner.joins ++ next.joins}
          if (Heads.next states).isSome then
            failed := s!"no head state for the loop at PC {t.pc} among the first {Heads.limit}, the last one: {failed}"
        throw failed

      | .alias y j p => do
        -- No instruction says where. Take the first place that leads on, and
        -- as the checker does, the first slot there.
        let bs := drop s.pc code
        let stopAt := s.pc + width bs.length bs
        let mut failed := s!"node {y} has no slot after PC {s.pc}, {Gen.state s}"
        let mut pc := s.pc
        for _ in [:code.length] do
          if pc > stopAt then break
          if pc == s.pc && entered then
            pc := pc+1
            continue
          let here := if pc == s.pc then .ok (⟨0,[]⟩,s) else span w code s (some pc) (some (w.atN y))
          if let .ok (b,t) := here then
            for u in rename a.nodes w t y j do
              match discover a w code l p u goal turn (kept a.nodes [j] fs) with
              | .ok next => return if pc == s.pc then next else {next with spans := (l.key s,b)::next.spans}
              | .error e => failed := e
          let some (_,q) := opcode code pc | break
          pc := q
        throw failed
      | .next js ys => do
        let some j := turn | throw "a turn ends outside a loop"
        let (held,lost) := j.mem.partition fun s => memSub [s] t.mem
        unless ends a.nodes w code t {j with mem := held} js ys do
          throw s!"end of a turn at PC {t.pc}, {Gen.state t}, head {Gen.state j}"
        pure {lost}
      | .buffer dyn xs => do
        unless counted a.nodes w code t dyn xs do throw s!"buffer at PC {t.pc}"
        pure {}
      | .arg i j p => do
        let some u := arg w code t l.image i j | throw s!"argument {i} at PC {t.pc}, {Gen.state t}"
        discover a w code l p u goal turn (kept a.nodes [j] fs)
      | .deploy xs => do
        unless installs a.nodes w code t l.image xs do throw s!"deploy at PC {t.pc}, {Gen.state t}"
        pure {}
      | .finish xs => do
        if finish a.nodes w code t xs then pure {}
        else
          let some j := jump t | throw s!"return at PC {t.pc}, {Gen.state t}"
          unless pass code t j do throw s!"return jump at PC {t.pc}"
          let (f,r) ← reach w code l j
          unless finish a.nodes w code r xs do throw s!"joined return at PC {r.pc}"
          pure {spans := f}
    return {rest with spans := (l.key s,b)::rest.spans}

/-- Where the body of a block goes on to its exit. A state between blocks says
    nothing of memory. -/
private partial def ended (a : Entry) (w : Witness) (code : List Nat) (l : Layout) (p : Flow) (fs : List Nat) (s : CState) :
    Option CState :=
  match p with
  | .pass => (l.next w code s).map fun t => cut t.pc t.tags
  | _ => (strides none a.nodes w l code none true p fs s).firstM fun x => ended a w code l (p.onto true) x.1 x.2

/-- The blocks of `p` from `s` on, with `n` blocks after them: one that ends at
    the first `choose` between methods, and those of its two ways. Where that
    does not hold, as when a way needs what memory had before, `p` is one block.
    `deaf` is that a block before these makes a call. -/
private partial def carve (a : Entry) (w : Witness) (code : List Nat) (l : Layout) (p : Flow) (s : CState) (n : Nat)
    (deaf : Bool) : Option (List (Exit × Info)) :=
  let holds (b : Flow) (out : Option CState) : Bool :=
    (!deaf || b.deaf) && checkFrom none a.nodes w l code b [] s out
  let cuts := do
    let (b,i,x,y) ← p.door
    let t ← ended a w code l b [] s
    _root_.guard (holds b (some t))
    let (u,v) ← fork a.nodes w code t i
    let deaf' := deaf || !b.still
    let no ← carve a w code l y v n deaf'
    let yes ← carve a w code l x u (n+no.length) deaf'
    let at_ := n + no.length
    return (.branch i (at_+yes.length-1) (at_-1),{entry := s, out := some t, deaf}) :: yes ++ no
  cuts <|> do
    _root_.guard (holds (p.splice .pass) none)
    return [(.stop,{entry := s, deaf})]

/-- The blocks of an entry with methods. Were those that `carve` finds not the
    entry, the kernel would say so only in Statements. The entry is one block
    then. -/
private def blocksOf (a : Entry) (w : Witness) (code : List Nat) (l : Layout) : Option (List (Exit × Info)) :=
  a.firstBlocks (carve a w code l a.body (cut 0 []) 0 false).toList <|> do
    _root_.guard (checkFrom none a.nodes w l code (a.body.splice .pass) [] (cut 0 []) none)
    a.firstBlocks [[(.stop,{entry := cut 0 []})]]

/-- What a trie has, each with its position. -/
private def entries {α : Type} (at_ : Nat → Nat := id) : Trie α → List (Nat × α)
  | .nil => []
  | .node v l r => (v.map (at_ 0,·)).toList ++ entries (at_ <| 2*· + 1) l ++ entries (at_ <| 2*· + 2) r

/-- An exit and its `Info` as a witness has them. A field with its default is
    left out. All fields are named here, so that a new one is not forgotten. -/
def renderBlock : Exit × Info → String
  | (x,⟨entry,out,goal,link,params,binds,still,low,deaf,joins⟩) =>
    let exit := match x with
      | .branch c a b => s!".branch {c} {a} {b}"
      | .goto t => s!".goto {t}"
      | .call f r ps xs => s!".call {f} {r} {ps} {xs}"
      | .stop => ".stop"
      | .back => ".back"
    let given (name : String) (there : Bool) (value : String) := if there then s!", {name} := {value}" else ""
    let some_ {α : Type} (name : String) (v : Option α) (f : α → String) := given name v.isSome s!"some {(v.map f).getD ""}"
    s!"({exit},\{entry := {Gen.state entry}" ++ some_ "out" out Gen.state ++
      some_ "goal" goal (fun (ts,m) => s!"({Gen.list (ts.map Gen.tag)},{Gen.list (m.map Gen.segText)})") ++
      given "link" (link != 0) s!"{link}" ++ given "params" (!params.isEmpty) s!"{params}" ++
      given "binds" (!binds.isEmpty) s!"{binds}" ++ given "still" still "true" ++ given "low" (!low.isEmpty) s!"{low}" ++
      given "deaf" deaf "true" ++
      some_ "joins" joins (fun t => s!"(layout [] {Gen.list ((entries id t).map fun (k,s) => s!"({k},{Gen.state s})")}).joins") ++ "})"

/-- What Lean may use for a witness file. A list of nodes is one term, and its
    depth grows with it: 4,589 nodes, for 20 KB of code, take under 70,000 and
    300,000 heartbeats, and 8,000 pass within these. The largest code that
    EIP-170 lets a contract have needs about 5,600. -/
private def limits := "set_option maxRecDepth 131072\nset_option maxHeartbeats 1000000"

def render (name : String) (code : List Nat) (hex : String) (w : Witness)
    (d : Discovery) (back := 0) (image := 0) (sites : List (Nat × Nat) := []) (blocks : List (Exit × Info) := []) : String :=
  let joins := Gen.list (d.joins.map fun (pc,j) =>
    if j.mem.isEmpty then s!"({pc},cut {j.pc} {Gen.list (j.tags.map Gen.tag)})" else s!"({pc},{Gen.state j})")
  -- Tests that fail alike lead to one stub, whose span is one.
  let spans := Gen.list (d.spans.map fun (pc,b) => s!"({pc},⟨{b.steps},{b.witness}⟩)").eraseDups
  let runtime := if hex.isEmpty then "" else s!"@[irreducible] def code : List Nat := Tarn.bytesOf {code.length} 0x{hex}\n"
  s!"namespace {name}\n{limits}\n{runtime}def states : List Tarn.Kernel.CState := {Gen.list (d.methods.map Gen.state)}\n" ++
    s!"def witness : Witness := ⟨{Gen.list (w.low.map Gen.node)},{w.ids},\n  {Gen.list (w.mid.map Gen.node)},{w.rewrite},\n  {Gen.list (w.facts.map Gen.entry)},{w.links}⟩\n" ++
    s!"def back : Nat := {back}\ndef cuts : Layout := layout {spans} {joins}{if image == 0 && sites.isEmpty then "" else s!" {image}"}{if sites.isEmpty then "" else s!" {sites}"}\n" ++
    (if blocks.isEmpty then "" else s!"def blocks : List (Exit × Info) := {Gen.list (blocks.map renderBlock)}\n") ++ s!"end {name}\n"

/-- The lines `<pc> <words above the return address>` that the optimizer wrote
    for the code it shares, if it did. -/
private def sitesOf (file : String) : IO (Except String (List (Nat × Nat))) := do
  unless ← System.FilePath.pathExists file do return .ok []
  return ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty) |>.mapM fun line =>
    match (Gen.words line).mapM String.toNat? with
    | some [pc,n] => .ok (pc,n)
    | _ => .error s!"invalid site {line}"

-- Generate only data. Statements imports the compiler's actual runtime
-- independently and certifies every block against that same constant. The
-- certificate is of the entry that `tidied` gives, as the graph is. One with
-- methods has its blocks as well, and another is a block.
def emitEntry (graphName file : String) (a : Entry) (image := 0) (ns := "Verified") : IO Unit := do
  let path := "../out/" ++ file
  let rew := path ++ ".rewrite"
  let graph ← IO.FS.readFile (if ← System.FilePath.pathExists rew then rew else "../out/" ++ graphName ++ ".graph")
  let ir ← IO.FS.readFile (path ++ ".ir")
  let facts ← IO.FS.readFile (path ++ ".facts")
  let source := (← IO.FS.readFile ("../out/" ++ graphName ++ ".graph")).splitOn "\n"
  let (a,skipped) := a.tidied
  if let some why := skipped then IO.println s!"  {why}"
  -- What `fuse` alone left out still has a node.
  let gone := (a.nodes.zip source).zipIdx.filterMap fun ((n,line),i) =>
    if n matches .wvar _ && !line.startsWith "effect " then some i else none
  let code := Gen.fromHex (← IO.FS.readFile (path ++ ".hex")).trimAscii.toString
  let w ← IO.ofExcept (propose a.nodes graph ir facts gone)
  let sites ← IO.ofExcept (← sitesOf (path ++ ".sites"))
  let d ← IO.ofExcept (discover a w code (layout [] [] image sites) a.body (cut 0 []) none)
  let named := (d.spans.map (·.1) ++ d.joins.map (·.1)).map (· % 65536)
  let sites := sites.filter fun (pc,_) => named.contains pc || (opcode code pc).any (·.1 == EVM.ofStock .jump)
  let l := layout d.spans d.joins image sites
  let invalid := IO.userError s!"invalid certificate for {file}"
  let blocks ← if a.body.methods.isEmpty then
      if check a.nodes w l code a.body (cut 0 []) none then pure [] else throw invalid
    -- This checks all of the entry, a block at a time.
    else IO.ofExcept ((blocksOf a w code l).elim (.error invalid) .ok)
  let runtime := (← IO.FS.readFile (path ++ ".lean")).replace "Verified" ns
  let runtime := if blocks.isEmpty then runtime else runtime.replace "import Tarn.Tx.Flow\n" "import Tarn.Tx.Cfg\n"
  IO.FS.writeFile (path ++ ".lean") (runtime ++ "open Tarn.Tx.DAG\n" ++ render ns code "" w d (image := image) (sites := sites) (blocks := blocks))

end Tarn.Tx.DAG

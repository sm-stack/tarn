/-
The generator for a kernel that keeps arrays: from the kernel, written by
hand in `Kernel.lean`'s language, and what the optimizer wrote of its
code (the bytes, the plan, the lines of the facts that say what each
position of the optimizer's own graph is in the kernel), the artifact
file. The file's checks are those of `Region.lean` and `ArrLoop.lean`,
against the kernel itself: there is no kernel of words between, and the
upper check is that the nodes the checks ran against are the kernel's.

What it does not do: a kernel read from an ordinary function, a
requirement inside a body, a jump by a table, a function that writes at
an address it is given. Nothing here is trusted: whatever it writes, the
kernel checks.
-/
import Adder.Gen
import Adder.ArrLoop

namespace Adder.Kernel.GenArr

open Adder.Kernel.Gen

/-! ### What a position of the optimizer's graph is -/

/-- What the facts say of a position: the kernel's node it computes, or
    the part it has in reaching an entry of an array. Each is the words
    of the witness the checker takes at the instruction. -/
inductive Wit where
  | is (s : Nat)
  | inside (x a : Nat)
  | off (x : Nat)
  | size (a : Nat)
  | plain
  | mask (y : Nat)
  | read (r : Nat)
  | store (r : Nat)
  | hash (r : Nat)
  | skip

def Wit.words : Wit → List Nat
  | .is s => [s]
  | .inside x a => [x, a]
  | .off x => [x]
  | .size a => [a]
  | .plain => []
  | .mask y => [y]
  | .read r => [r]
  | .store r => [r]
  | .hash r => [r]
  | .skip => []

/-- The kernel's word node the position is, if it is one. -/
def Wit.node : Wit → Option Nat
  | .is s => some s
  | .read r => some r
  | .hash r => some r
  | _ => none

/-- The lines `A <unit> <position> <kind> ...` of the facts: unit 0 is
    the kernel, unit `b + 1` body `b`. -/
def parseWits (text : String) : List (Nat × Nat × Wit) :=
  (text.splitOn "\n").filterMap fun line =>
    match words line with
    | "A" :: u :: p :: kind :: rest =>
      let n := rest.filterMap String.toNat?
      let w : Option Wit := match kind, n with
        | "is", [s] => some (.is s)
        | "inside", [x, a] => some (.inside x a)
        | "off", [x] => some (.off x)
        | "size", [a] => some (.size a)
        | "plain", [] => some .plain
        | "mask", [y] => some (.mask y)
        | "read", [r] => some (.read r)
        | "store", [r] => some (.store r)
        | "hash", [r] => some (.hash r)
        | "none", [] => some .skip
        | _, _ => none
      match u.toNat?, p.toNat?, w with
      | some u, some p, some w => some (u, p, w)
      | _, _, _ => none
    | _ => none

/-! ### Printing -/

def nums (ns : List Nat) : String := list (ns.map toString)

def outText : Out → String
  | .res j => s!"(.res {j})"
  | .word j => s!"(.word {j})"
  | .arr j => s!"(.arr {j})"

def partText : Part → String
  | .word x start len => s!".word {x} {start} {len}"
  | .data off len => s!".data {off} {len}"
  | .arr a start count width => s!".arr {a} {start} {count} {width}"

/-- A node of `Kernel.lean` as Lean text. -/
def anode : Node → String
  | .loop b count init ainit out => s!".loop {b} {count} {nums init} {nums ainit} {outText out}"
  | .call f args aargs out => s!".call {f} {nums args} {nums aargs} {outText out}"
  | .anew n v => s!".anew {n} {v}"
  | .alit table => s!".alit {list (table.map hex)}"
  | .amk xs => s!".amk {nums xs}"
  | .aset a i v => s!".aset {a} {i} {v}"
  | .apush a v => s!".apush {a} {v}"
  | .aite c x y => s!".aite {c} {x} {y}"
  | .avar j => s!".avar {j}"
  | .aget a i => s!".aget {a} {i}"
  | .alen a => s!".alen {a}"
  | .hashOf parts => s!".hashOf {list (parts.map partText)}"
  | n => node n

def nodesText (ns : List Node) : String := "[\n  " ++ ",\n  ".intercalate (ns.map anode) ++ "]"

def boolText (b : Bool) : String := if b then "true" else "false"

/-! ### Following the plan -/

/-- What a check is run against and how the file names it: the kernel,
    or a body. -/
structure View where
  c : Ctx
  name : String
  /-- The unit of the facts: 0, or the body's number and one. -/
  id : Nat
  nodes : List Node
  body : Option Nat

def View.ok (v : View) : String := s!"{v.name}_ok"

structure Job where
  μ : Nat
  k : Kernel.Compiled
  code : List Nat
  table : Trie (Instr × Nat)
  stop : Nat
  wits : List (Nat × Nat × Wit)
  fns : List FnPlan
  /-- Where region 0 starts. -/
  lo : Nat

def Job.top (j : Job) : View :=
  ⟨⟨ofList j.k.nodes, j.k.nodes.length, j.table, j.stop, j.code, j.k.outs⟩, "ctx", 0, j.k.nodes, none⟩

def Job.inside (j : Job) (b : Nat) : Except String (View × Body) :=
  match bodyAt j.k.bodies b with
  | some B => .ok (⟨⟨ofList B.nodes, B.nodes.length, j.table, j.stop, j.code, []⟩, s!"inside{b}", b + 1, B.nodes, some b⟩, B)
  | none => .error s!"the kernel has no body {b}"

def Job.wit (j : Job) (v : View) (p : Nat) : Except String Wit :=
  match j.wits.find? fun (u, q, _) => u == v.id && q == p with
  | some (_, _, w) => .ok w
  | none => .error s!"the facts do not say what position {p} of unit {v.id} is"

/-- The witness of a piece, in the kernel's nodes. -/
def Job.witness (j : Job) (v : View) (wit : List Nat) : Except String (List Nat) :=
  wit.foldrM (fun p acc => do return (← j.wit v p).words ++ acc) []

/-- What each word of a position's witness says, for a mutant's name. -/
def Wit.labels : Wit → List String
  | .is _ => ["the node an instruction computes"]
  | .inside _ _ => ["the index a test of an index is of", "the array a test of an index is of"]
  | .off _ => ["the index an offset is 32 times"]
  | .size _ => ["the array a size in bytes is of"]
  | .mask _ => ["the word a store under a test writes"]
  | .read _ => ["the node a read of an entry is"]
  | .store _ => ["the array a store leaves"]
  | .hash _ => ["the node a hash of a region is"]
  | _ => []

/-- The same for a piece's witness, word for word. -/
def Job.labels (j : Job) (v : View) (wit : List Nat) : Except String (List String) :=
  wit.foldrM (fun p acc => do return (← j.wit v p).labels ++ acc) []

def Job.node (j : Job) (v : View) (p : Nat) : Except String Nat := do
  match (← j.wit v p).node with
  | some s => pure s
  | none => throw s!"position {p} of unit {v.id} is no word node of the kernel"

def lift {α : Type} : Except String α → GenM α
  | .ok a => pure a
  | .error why => throw why

/-- A statement the kernel evaluates. -/
def addClaim (name claim : String) : GenM Unit :=
  modify fun w => { w with checks := w.checks ++ s!"theorem {name} : {claim} := by decide +kernel\n\n" }

def indexed {α : Type} (l : List α) : List (α × Nat) := l.zip (List.range l.length)

/-- `n` steps of the checker with the rules for regions. -/
def run (μ : Nat) (c : Ctx) : Nat → CState → List Nat → Except String (CState × List Nat)
  | 0, s, w => .ok (s, w)
  | n + 1, s, w =>
    match astep μ c s w with
    | .next s' w' => run μ c n s' w'
    | .done => .error s!"the code returns at offset {s.pc}, {n + 1} steps before the end of a piece"
    | .fail =>
      .error s!"the checker refuses the instruction at code offset {s.pc}: the stack is {list (s.tags.map tag)}, the witness left {nums (w.take 4)}, memory {(state s)}"

/-! ### Mutants

Beside each check the file states, the same rule is run on something
wrong: a state with one slot or one region read as another, a list with
a node changed, a witness with a word changed, a fact turned round.
What the checker refuses is kept, once for each thing changed in each
rule, and the tamper file states each `= false`. The code is the
artifact's in all of them, so its table is the artifact's. -/

/-- Keeps `claim`, a check of something wrong, where the checker refuses
    it and none is kept yet of this rule with this change. -/
def addMutant (rule what : String) (claim : Unit → String) (accepted : Unit → Bool) : GenM Unit := do
  let key := s!"{rule}: {what}"
  unless (← get).mutants.any (·.1 == key) do
    unless accepted () do
      modify fun w => { w with mutants := w.mutants ++ [(key, claim ())] }

/-- A state with one thing wrong, and what. -/
def wrongStates (s : CState) : List (String × CState) :=
  let slot (what : String) (f : Tag → Option Tag) : List (String × CState) :=
    match (indexed s.tags).findSome? fun (t, q) => (f t).map fun t' => (q, t') with
    | some (q, t') => [(what, { s with tags := s.tags.set q t' })]
    | none => []
  let held (what : String) (f : Seg → Option Seg) : List (String × CState) :=
    match (indexed s.mem).findSome? fun (g, q) => (f g).map fun g' => (q, g') with
    | some (q, g') => [(what, { s with mem := s.mem.set q g' })]
    | none => []
  [("another offset in the code", { s with pc := s.pc + 1 })] ++
    slot "a slot read as the node after the one it is" (fun | .is x => some (.is (x + 1)) | _ => none) ++
    slot "a length read as the length of another array" (fun | .len a => some (.len (a + 1)) | _ => none) ++
    slot "the start of a region read as the start of the next" (fun | .addr r => some (.addr (r + 1)) | _ => none) ++
    slot "a slot kept from below read as the one under it" (fun | .kept q => some (.kept (q + 1)) | _ => none) ++
    slot "a slot nothing is known of read as a node" (fun | .any => some (.is 0) | _ => none) ++
    held "a region said to hold another array" (fun g =>
      match g.tag with
      | .arr x => some { g with tag := .arr (x + 1) }
      | _ => none) ++
    held "a region nothing is known of said to hold an array" (fun g =>
      match g.place, g.tag with
      | .region _ _, .lit _ => some { g with tag := .arr 0 }
      | _, _ => none)

def stateText (s : CState) : String := s!"(({state s}) : CState)"

/-- The mutants of a rule in one of its states: `ok` runs the rule with
    the state given, `text` writes that check. -/
def mutate (rule : String) (s : CState) (ok : CState → Bool) (text : String → String) : GenM Unit := do
  for (what, s') in wrongStates s do
    addMutant rule what (fun _ => text (stateText s')) (fun _ => ok s')

/-- A list of nodes with its first changed. -/
def wrongNats : List Nat → List (List Nat)
  | x :: rest => [(x + 1) :: rest]
  | [] => []

/-- The mutants of a rule in one of its lists of nodes. -/
def mutateNats (rule what : String) (l : List Nat) (ok : List Nat → Bool) (text : String → String) : GenM Unit := do
  for l' in wrongNats l do
    addMutant rule what (fun _ => text (nums l')) (fun _ => ok l')

/-- The mutants of a rule in its witness, each word changed in turn. -/
def mutateWitness (rule : String) (w : List Nat) (labels : List String) (ok : List Nat → Bool)
    (text : String → String) : GenM Unit := do
  for ((x, what), q) in indexed (w.zip labels) do
    addMutant rule s!"{what}, changed" (fun _ => text (numbers (w.set q (x + 1)))) (fun _ => ok (w.set q (x + 1)))

/-- The rule for regions the instruction at a state is taken by, where
    the rules for words refuse it. -/
def ruleAt (μ : Nat) (c : Ctx) (s : CState) (w : List Nat) : Option String :=
  match cstep μ c s w, c.instr s.pc with
  | .fail, some (i, _) =>
    (match i, s.tags with
      | .lt, _ => some "an index tested against a length"
      | .and, _ => some "ctest: a test of an index and a choice's test, joined"
      | .shl, _ :: .len _ :: _ => some "size: 32 times a length"
      | .shl, _ => some "32 times an index"
      | .add, .size _ :: _ => some "the end of a region, where the next starts"
      | .add, _ :: .size _ :: _ => some "the end of a region, where the next starts"
      | .add, _ => some "the address of an entry"
      | .mul, .inside _ _ (some _) :: .entry _ _ :: _ => some "an address under a choice's test"
      | .mul, .entry _ _ :: .inside _ _ (some _) :: _ => some "an address under a choice's test"
      | .mul, .inside _ _ none :: .entry _ _ :: _ => some "an address under its index's test"
      | .mul, .entry _ _ :: .inside _ _ none :: _ => some "an address under its index's test"
      | .mul, .inside _ _ (some _) :: _ => some "a word to store under a choice's test"
      | .mul, _ :: .inside _ _ (some _) :: _ => some "a word to store under a choice's test"
      | .mul, _ => some "a word to store under its index's test"
      | .mload, _ => some "a read of an entry"
      | .mstore, .guarded _ _ _ (some _) :: _ => some "a store under a choice"
      | .mstore, _ => some "a store of an entry"
      | .keccak, _ => some "the hash of a region"
      | _, _ => none)
  | _, _ => none

/-- The rules for regions `n` steps take. -/
def rulesIn (μ : Nat) (c : Ctx) : Nat → CState → List Nat → List String
  | 0, _, _ => []
  | n + 1, s, w =>
    match astep μ c s w with
    | .next s' w' => (ruleAt μ c s w).toList ++ rulesIn μ c n s' w'
    | _ => (ruleAt μ c s w).toList

def addTook (rules : List String) : GenM Unit :=
  modify fun w => { w with took := (w.took ++ rules).eraseDups }

def qT : String := "(back_reaches cd ctx.code (goal cd))"

/-- `n` steps from a state, in pieces of at most 400: the state reached,
    its name, the term that it holds, the witness left, and the rules so
    far. -/
def walk (j : Job) (v : View) : Nat → Nat → List Nat → List String → CState → String → String → String →
    GenM (CState × String × String × List Nat × String)
  | 0, _, w, _, s, name, h, pre => pure (s, name, h, w, pre)
  | fuel + 1, n, w, l, s, name, h, pre =>
    if n = 0 then pure (s, name, h, w, pre)
    else do
      let m := min n 400
      let (s', w') ← lift (run j.μ v.c m s w)
      let i ← fresh
      let name' ← addState s'
      let used := w.take (w.length - w'.length)
      addTook (rulesIn j.μ v.c m s w)
      addCheck s!"seg{i}" s!"asegOk μ {v.name} {m} {name} {name'} {← addWitness used}"
      mutateWitness "asegOk" used l (fun u => asegOk j.μ v.c m s s' u) fun u => s!"asegOk μ {v.name} {m} {name} {name'} {u}"
      mutate "asegOk" s' (fun t => asegOk j.μ v.c m s t used) fun t => s!"asegOk μ {v.name} {m} {name} {t} {numbers used}"
      walk j v fuel (n - m) w' (l.drop used.length) s' name' s!"h{i}" (pre ++ s!"aseg_to {v.ok} {qT} seg{i} {h} fun _ h{i} =>\n  ")

def Job.walk (j : Job) (v : View) (n : Nat) (wit : List Nat) (s : CState) (name h : String) :
    GenM (CState × String × String × List Nat × String) := do
  GenArr.walk j v (n + 1) n (← lift (j.witness v wit)) (← lift (j.labels v wit)) s name h ""

/-- The mutants of a branch on a node. -/
def forkMutants (j : Job) (v : View) (atJ : CState) (nameJ : String) (cond : Nat) (sT sE : CState)
    (nameT nameE : String) : GenM Unit := do
  mutate "aforkValOk" sT (fun t => aforkValOk j.μ v.c 0 atJ cond t sE []) fun t =>
    s!"aforkValOk μ {v.name} 0 {nameJ} {cond} {t} {nameE} []"
  addMutant "aforkValOk" "a branch said to be on another node"
    (fun _ => s!"aforkValOk μ {v.name} 0 {nameJ} {cond + 1} {nameT} {nameE} []")
    (fun _ => aforkValOk j.μ v.c 0 atJ (cond + 1) sT sE [])
  addMutant "aforkValOk" "the two sides of a branch exchanged"
    (fun _ => s!"aforkValOk μ {v.name} 0 {nameJ} {cond} {nameE} {nameT} []")
    (fun _ => aforkValOk j.μ v.c 0 atJ cond sE sT [])

/-- The regions a state remembers: each with where region 0 starts and
    what it holds. -/
def regions (mem : List Seg) : List (Nat × Nat × Tag) :=
  let js := mem.foldl (fun (acc : List Nat) w =>
    match w.place with
    | .region r _ => if acc.contains r then acc else acc ++ [r]
    | _ => acc) []
  js.filterMap fun r => (regionAt r mem 0).map fun (lo, t) => (r, lo, t)

/-- Memory in another view: each region, holding the array `arr` names
    for the one it held, or nothing that is said; the bytes below the
    regions, of which nothing is said; and word 0, the literal 0. -/
def viewMem (lo : Nat) (mem : List Seg) (arr : Nat → Option Nat) : List Seg :=
  (regions mem).map (fun (r, l, t) =>
    let held : Tag := match t with
      | .arr b => (match arr b with
        | some a => .arr a
        | none => .lit 0)
      | _ => .lit 0
    (⟨.region r l, 0, held, 0⟩ : Seg)) ++
  (if lo > 32 then [(⟨.gone 32, lo - 32, .lit 0, 0⟩ : Seg)] else []) ++
  [if lookupWord mem 0 == some (.lit 0) then Seg.word 0 (.lit 0) else ⟨.gone 0, 32, .lit 0, 0⟩]

/-- A slot under a loop's or a function's own, at place `q`. -/
def underTag (q : Nat) : Tag → Tag
  | .lit c => .lit c
  | .word o => .word o
  | .addr r => .addr r
  | _ => .kept q

/-- The slot of a body's parameter `f`, counted as the optimizer does:
    the words, where each array starts, how long each is. -/
def paramTag (B : Body) (words arrays : Nat) (mem : List Seg) (q f : Nat) (t : Tag) : Except String Tag :=
  if f < words then
    pure (match B.nodes.findIdx? (· == .wvar f) with
      | some i => .is i
      | none => .kept q)
  else if f < words + arrays then
    match baseOf mem t with
    | some r => pure (.addr r)
    | none => throw s!"slot {q} is to hold where an array starts, and holds {tag t}"
  else
    pure (match B.nodes.findIdx? (· == .avar (f - words - arrays)) with
      | some i => .len i
      | none => .kept q)

/-- The array node of a body that starts as array node `b` around it. -/
def arrIn (B : Body) (ainit : List Nat) (b : Nat) : Option Nat :=
  (ainit.findIdx? (· == b)).bind fun i => B.nodes.findIdx? (· == .avar i)

/-- What a path knows: a node, how it came out, and the name it holds by. -/
abbrev Facts := List (Nat × Bool × String)

def Facts.pairs (fs : Facts) : List (Nat × Bool) := fs.map fun (x, b, _) => (x, b)

def Facts.text (fs : Facts) : String := list (fs.map fun (x, b, _) => s!"({x}, {boolText b})")

/-- The facts with the last turned round, for a mutant. -/
def turned (fs : Facts) : List (Nat × Bool) :=
  match fs.pairs.reverse with
  | (x, b) :: rest => rest.reverse ++ [(x, !b)]
  | [] => []

def turnedText (fs : Facts) : String := list ((turned fs).map fun (x, b) => s!"({x}, {boolText b})")

def Facts.proof (fs : Facts) : String := fs.foldr (fun (_, _, n) acc => s!"(known_cons {n} {acc})") "known_nil"

/-- Where the pieces of a plan that end a turn, a function or a side of
    a branch go on: each from the facts, the state, its name and the term
    that it holds. -/
structure Ends where
  back : Option (Facts → CState → String → String → GenM String) := none
  out : Option (Facts → CState → String → String → GenM String) := none
  ret : Option (Facts → CState → String → String → GenM String) := none
  join : Option (Facts → CState → String → String → GenM String) := none

/-- The regions that can be made new in a state, in order: region `r` is
    the `r`-th `anew` of the kernel, and its length is a literal below
    2^32 or a node the path knows to be below a literal that is at most
    2^32. Returns the state, its name, the term that it holds, and the
    rules. -/
def news (j : Job) (facts : Facts) : Nat → CState → String → String → String → GenM (CState × String × String × String)
  | 0, s, name, h, pre => pure (s, name, h, pre)
  | fuel + 1, s, name, h, pre => do
    let made := (regions s.mem).length
    let anews := (indexed j.k.nodes).filterMap fun
      | (.anew n _, r) => some (r, n)
      | _ => none
    let some (r, n) := anews[made]? | return (s, name, h, pre)
    let i ← fresh
    let bound : Option (GenM String) := match nodeAt j.k.nodes n with
      | some (.num c) =>
        if c < 2 ^ 32 then some do
          addClaim s!"new{i}n" s!"nodeAt lowNodes {n} = some (.num {hex c})"
          pure s!"(by rw [den_num μ cd (sem cd) (env cd) lowNodes new{i}n]; decide)"
        else none
      | _ =>
        facts.findSome? fun (x, nz, fact) =>
          match nodeAt j.k.nodes x with
          | some (.op .lt [n', c]) =>
            (match nodeAt j.k.nodes c with
              | some (.num cap) =>
                if nz && n' == n && cap ≤ 2 ^ 32 && n < x && c < x then some do
                  addClaim s!"new{i}x" s!"nodeAt lowNodes {x} = some (.op .lt [{n}, {c}])"
                  addClaim s!"new{i}c" s!"nodeAt lowNodes {c} = some (.num {hex cap})"
                  pure s!"(lt_bound new{i}x (by decide) new{i}c (by decide) {fact})"
                else none
              | _ => none)
          | _ => none
    let some bound := bound | return (s, name, h, pre)
    let hn ← bound
    let s' : CState := ⟨s.pc, s.tags, ⟨.region made j.lo, 0, .arr r, 0⟩ :: s.mem⟩
    unless newOk (j.top).c made j.lo r n s s' do
      throw s!"region {made} is not new in the state at code offset {s.pc}: {state s}"
    let name' ← addState s'
    addCheck s!"new{i}" s!"newOk ctx {made} {j.lo} {r} {n} {name} {name'}"
    mutate "newOk" s' (fun t => newOk (j.top).c made j.lo r n s t) fun t => s!"newOk ctx {made} {j.lo} {r} {n} {name} {t}"
    addMutant "newOk" "a region said to be as long as another node says"
      (fun _ => s!"newOk ctx {made} {j.lo} {r} {n + 1} {name} {name'}") (fun _ => newOk (j.top).c made j.lo r (n + 1) s s')
    addMutant "newOk" "a region said to be of another node"
      (fun _ => s!"newOk ctx {made} {j.lo} {r + 1} {n} {name} {name'}") (fun _ => newOk (j.top).c made j.lo (r + 1) n s s')
    news j facts fuel s' name' s!"n{i}"
      (pre ++ s!"have n{i} := new_ok ctx_ok new{i} rfl (fun _ => rfl) (cap{made} cd) {hn} {h};\n  ")

/-- The requirements passed, for the last piece. -/
def asked (j : Job) (facts : Facts) : Except String String :=
  j.k.requires.foldrM (fun req rest =>
    match req with
    | .nonzero r _ _ =>
      match facts.find? fun (x, nz, _) => x == r && nz with
      | some (_, _, fact) => .ok s!"(Asked.cons {fact} {rest})"
      | none => .error s!"the code returns on a path that has not tested the requirement on node {r}"
    | _ => .error "the kernel asks of a loop or a call that it did not fail") "Asked.nil"

/-- The requirement on node `cond` fails with `data`, those before it passed. -/
def refused (j : Job) (facts : Facts) (cond : Nat) (data : List Nat) (fails : String) : Except String String :=
  let rec go : List Req → Except String String
    | [] => .error s!"the kernel does not require node {cond}"
    | .nonzero r d args :: rest =>
      if r == cond then
        if d == data && args.isEmpty then .ok s!"(Refused.here {fails})"
        else .error s!"the requirement on node {cond} reverts with other bytes than the code's"
      else
        match facts.find? fun (x, nz, _) => x == r && nz with
        | some (_, _, fact) => do return s!"(Refused.skip {fact} {← go rest})"
        | none => .error s!"the requirement on node {cond} is tested before the one on node {r}"
    | _ :: _ => .error "the kernel asks of a loop or a call that it did not fail"
  go j.k.requires

/-- The proof that the code from state `s`, named `name` and holding by
    the term `h`, does what the kernel says, written a rule at a time. -/
partial def follow (j : Job) (v : View) (facts : Facts) (e : Ends) : Plan → CState → String → String → GenM String
  | .seg steps wit rest, s, name, h => do
    let (s', name', h', _, pre) ← j.walk v steps wit s name h
    return pre ++ (← follow j v facts e rest s' name' h')
  | .loop b count size steps wit head order turn turnWit rest, s, name, h =>
    follow j v facts e (.turns b count size steps wit head order (.back turn turnWit) rest) s name h
  | .leaves turn, s, name, h => follow j v facts e turn s name h
  | .back steps wit, s, name, h => do
    let some back := e.back | throw "BODY outside a turn of a loop"
    let (s', name', h', _, pre) ← j.walk v steps wit s name h
    return pre ++ (← back facts s' name' h')
  | .out steps wit, s, name, h => do
    let some out := e.out | throw "OUT outside a turn of a loop"
    let (s', name', h', _, pre) ← j.walk v steps wit s name h
    return pre ++ (← out facts s' name' h')
  | .ret steps wit, s, name, h => do
    let some ret := e.ret | throw "RET outside a function"
    -- The JUMP to the return address is a step like any other: the
    -- address is a literal.
    let (s', name', h', _, pre) ← j.walk v (steps + 1) wit s name h
    return pre ++ (← ret facts s' name' h')
  | .join, s, name, h => do
    let some join := e.join | throw "the end of a side outside a branch"
    join facts s name h
  | .last steps wit, s, name, h => do
    if v.body.isSome then throw "END inside a body"
    let w ← lift (j.witness v wit)
    let labels ← lift (j.labels v wit)
    let ahead := if steps > 400 then steps - 200 else 0
    let (s', name', h', w', pre) ← walk j v (ahead + 1) ahead w labels s name h ""
    let left := steps - ahead
    let some n := [left, left + 1, left - 1].find? fun n => alastOk j.μ v.c n s' w'
      | throw s!"the checker does not reach the RETURN in {left} steps from code offset {s'.pc}: {
          match run j.μ v.c (left + 1) s' w' with
          | .error why => why
          | .ok (t, _) => s!"it is at offset {t.pc}"}"
    let i ← fresh
    addCheck s!"last{i}" s!"alastOk μ {v.name} {n} {name'} {← addWitness w'}"
    addTook (rulesIn j.μ v.c n s' w')
    mutateWitness "alastOk" w' (labels.drop (w.length - w'.length)) (fun u => alastOk j.μ v.c n s' u) fun u =>
      s!"alastOk μ {v.name} {n} {name'} {u}"
    mutate "alastOk" s' (fun t => alastOk j.μ v.c n t w') fun t => s!"alastOk μ {v.name} {n} {t} {numbers w'}"
    addMutant "alastOk" "a RETURN said to be a step sooner"
      (fun _ => s!"alastOk μ {v.name} {n - 1} {name'} {numbers w'}") (fun _ => alastOk j.μ v.c (n - 1) s' w')
    return pre ++ s!"alast_asked {v.ok} last{i} {h'} {← lift (asked j facts)}"
  | .require condP steps wit revert rest, s, name, h => do
    if v.body.isSome then throw "a requirement inside a body"
    let (atJ, nameJ, hJ, _, pre) ← j.walk v steps wit s name h
    let cond ← lift (j.node v condP)
    let some (sT, sE) := cforkVal j.μ v.c cond atJ
      | throw s!"no branch on node {cond} at code offset {atJ.pc}: {state atJ}"
    let i ← fresh
    let nameT ← addState sT
    let nameE ← addState sE
    addCheck s!"fork{i}" s!"aforkValOk μ {v.name} 0 {nameJ} {cond} {nameT} {nameE} []"
    forkMutants j v atJ nameJ cond sT sE nameT nameE
    let (atR, _) ← lift (run j.μ v.c revert sE [])
    let some data := crevert v.c atR | throw s!"no REVERT the checker can read at code offset {atR.pc}"
    addCheck s!"revert{i}" s!"arevertOk μ {v.name} {revert} {nameE} [] {bytes data}"
    addMutant "arevertOk" "a REVERT said to carry other bytes"
      (fun _ => s!"arevertOk μ {v.name} {revert} {nameE} [] {bytes (0 :: data)}")
      (fun _ => arevertOk j.μ v.c revert sE [] (0 :: data))
    addMutant "arevertOk" "a REVERT on the path where its requirement holds"
      (fun _ => s!"arevertOk μ {v.name} {revert} {nameT} [] {bytes data}") (fun _ => arevertOk j.μ v.c revert sT [] data)
    let fails ← lift (refused j facts cond data s!"f{i}")
    let facts' := facts ++ [(cond, true, s!"c{i}")]
    let (s', name', h', made) ← news j facts' 64 sT nameT s!"h{i}" ""
    let restTerm ← follow j v facts' e rest s' name' h'
    return pre ++ s!"aforkVal_to {v.ok} {qT} fork{i} {hJ}\n  (fun c{i} _ h{i} =>\n  {made}{restTerm})\n" ++
      s!"  (fun f{i} _ h{i} => revert_in (outcomeOf_refused {fails}) (arevert_sound {v.ok} revert{i} h{i}))"
  | .fork condP steps wit other taken ites _ rest _, s, name, h => do
    let (atJ, nameJ, hJ, _, pre) ← j.walk v steps wit s name h
    let cond ← lift (j.node v condP)
    let some (sT, sE) := cforkVal j.μ v.c cond atJ
      | throw s!"no branch on node {cond} at code offset {atJ.pc}: {state atJ}"
    let i ← fresh
    let nameT ← addState sT
    let nameE ← addState sE
    addCheck s!"fork{i}" s!"aforkValOk μ {v.name} 0 {nameJ} {cond} {nameT} {nameE} []"
    forkMutants j v atJ nameJ cond sT sE nameT nameE
    -- Each side to its end; the rest is written once and put after both.
    let mark (side : String) : Facts → CState → String → String → GenM String := fun _ s n h => do
      modify fun w => { w with ends := w.ends ++ [(s!"{side}{i}\n{n}\n{h}", s)] }
      pure s!"@@{side}{i}@@"
    let termT ← follow j v (facts ++ [(cond, true, s!"c{i}")]) { e with join := some (mark "T") } taken sT nameT s!"h{i}"
    let termE ← follow j v (facts ++ [(cond, false, s!"c{i}")]) { e with join := some (mark "E") } other sE nameE s!"h{i}"
    let ended (side : String) : GenM (CState × String × String) := do
      let w ← get
      match w.ends.find? fun (key, _) => key.startsWith s!"{side}{i}\n" with
      | some (key, s) =>
        match key.splitOn "\n" with
        | [_, n, h] => pure (s, n, h)
        | _ => throw "a side of a branch ends twice"
      | none => throw "a side of a branch does not reach its JOIN"
    let (endT, nT, hT) ← ended "T"
    let (endE, nE, hE) ← ended "E"
    let ites ← lift (ites.mapM (j.node v))
    let tags := (endT.tags.zip endE.tags).map fun (a, b) =>
      if a == b then a
      else match ites.find? fun o => slotChoose j.μ v.c cond true (.is o) a && slotChoose j.μ v.c cond false (.is o) b with
        | some o => .is o
        | none => a
    let joined : CState := ⟨endT.pc, tags, endT.mem⟩
    unless achooseOk j.μ v.c cond true endT joined && achooseOk j.μ v.c cond false endE joined do
      throw s!"the sides of the branch on node {cond} do not join: {state endT} and {state endE}"
    let nameJ' ← addState joined
    addCheck s!"chT{i}" s!"achooseOk μ {v.name} {cond} true {nT} {nameJ'}"
    addCheck s!"chE{i}" s!"achooseOk μ {v.name} {cond} false {nE} {nameJ'}"
    mutate "achooseOk" joined (fun t => achooseOk j.μ v.c cond true endT t) fun t =>
      s!"achooseOk μ {v.name} {cond} true {nT} {t}"
    addMutant "achooseOk" "a side joined as the other side of its test"
      (fun _ => s!"achooseOk μ {v.name} {cond} false {nT} {nameJ'}") (fun _ => achooseOk j.μ v.c cond false endT joined)
    let restTerm ← follow j v facts e rest joined nameJ' s!"j{i}"
    let after (hEnd chk : String) : String :=
      s!"(have j{i} := achoose_to {v.ok} c{i} {chk}{i} {hEnd};\n  {restTerm})"
    let termT := termT.replace s!"@@T{i}@@" (after hT "chT")
    let termE := termE.replace s!"@@E{i}@@" (after hE "chE")
    return pre ++ s!"aforkVal_to {v.ok} {qT} fork{i} {hJ}\n  (fun c{i} _ h{i} =>\n  {termT})\n  (fun c{i} _ h{i} =>\n  {termE})"
  | .leave condP steps wit taken out rest, s, name, h => do
    let (atJ, nameJ, hJ, _, pre) ← j.walk v steps wit s name h
    let cond0 ← lift (j.node v condP)
    let fuel := v.nodes.length + 1
    let cond := if (cforkVal j.μ v.c cond0 atJ).isSome then cond0 else under v.c facts.pairs fuel cond0
    let some (sT, sE) := cforkVal j.μ v.c cond atJ
      | throw s!"no branch on node {cond} at code offset {atJ.pc}: {state atJ}"
    let i ← fresh
    let nameT ← addState sT
    let nameE ← addState sE
    addCheck s!"fork{i}" s!"aforkValOk μ {v.name} 0 {nameJ} {cond} {nameT} {nameE} []"
    forkMutants j v atJ nameJ cond sT sE nameT nameE
    let fT := facts ++ [(cond, true, s!"c{i}")]
    let fE := facts ++ [(cond, false, s!"c{i}")]
    let termT ← follow j v fT e (if taken then out else rest) sT nameT s!"h{i}"
    let termE ← follow j v fE e (if taken then rest else out) sE nameE s!"h{i}"
    return pre ++ s!"aforkVal_to {v.ok} {qT} fork{i} {hJ}\n  (fun c{i} _ h{i} =>\n  {termT})\n  (fun c{i} _ h{i} =>\n  {termE})"
  | .turns b countP size steps wit head order turn rest, s, name, h => do
    let (arrive, nameA, hA, _, pre) ← j.walk v steps wit s name h
    let count ← lift (j.node v countP)
    let (inner, B) ← lift (j.inside b)
    let words := B.next.length
    let arrays := B.anext.length
    let fsize := words + 2 * arrays
    if size != fsize then throw s!"the plan's loop on body {b} has a state of {size} words, the kernel's of {fsize}"
    let order := if order.isEmpty then fsize :: List.range fsize else order
    let cands := v.nodes.filterMap fun
      | .loop b' c' init ainit _ => if b' == b && c' == count then some (init, ainit) else none
      | _ => none
    let headOf (ainit : List Nat) : Except String CState := do
      let top ← (indexed order).mapM fun (f, q) =>
        if f == fsize then pure (Tag.exact words)
        else paramTag B words arrays arrive.mem q f (arrive.tags.getD q .any)
      let under := (indexed (arrive.tags.drop (fsize + 1))).map fun (t, q) => underTag (q + fsize + 1) t
      pure ⟨arrive.pc, top ++ under, viewMem j.lo arrive.mem (arrIn B ainit)⟩
    let some (init, ainit, hd) := cands.findSome? fun (init, ainit) =>
        match headOf ainit with
        | .ok hd => if aentryOk j.μ v.c inner.c init ainit words count arrive hd then some (init, ainit, hd) else none
        | .error _ => none
      | throw s!"no loop of the kernel on body {b} with count node {count} starts as the state at code offset {arrive.pc}: {
          state arrive}, read as {match cands.head? with
            | some (_, ainit) => (match headOf ainit with
              | .ok hd => state hd
              | .error why => why)
            | none => "(there is no such node)"}"
    let i ← fresh
    let nameH ← addState hd
    addCheck s!"entry{i}" s!"aentryOk μ {v.name} {inner.name} {nums init} {nums ainit} {words} {count} {nameA} {nameH}"
    mutate "aentryOk" hd (fun t => aentryOk j.μ v.c inner.c init ainit words count arrive t) fun t =>
      s!"aentryOk μ {v.name} {inner.name} {nums init} {nums ainit} {words} {count} {nameA} {t}"
    mutateNats "aentryOk" "a loop said to start from another word" init
      (fun l => aentryOk j.μ v.c inner.c l ainit words count arrive hd) fun l =>
      s!"aentryOk μ {v.name} {inner.name} {l} {nums ainit} {words} {count} {nameA} {nameH}"
    mutateNats "aentryOk" "a loop said to take another array" ainit
      (fun l => aentryOk j.μ v.c inner.c init l words count arrive hd) fun l =>
      s!"aentryOk μ {v.name} {inner.name} {nums init} {l} {words} {count} {nameA} {nameH}"
    addMutant "aentryOk" "a loop said to count another node"
      (fun _ => s!"aentryOk μ {v.name} {inner.name} {nums init} {nums ainit} {words} {count + 1} {nameA} {nameH}")
      (fun _ => aentryOk j.μ v.c inner.c init ainit words (count + 1) arrive hd)
    let (atJ, _) ← lift (run j.μ inner.c head hd [])
    let some (taken, exit) := cfork inner.c words atJ
      | throw s!"no branch on the turns left at code offset {atJ.pc}: {state atJ}"
    let nameT ← addState taken
    let nameX ← addState exit
    addCheck s!"fork{i}" s!"aforkOk μ {inner.name} {head} {nameH} {words} {nameT} {nameX} []"
    mutate "aforkOk" exit (fun t => aforkOk j.μ inner.c head hd words taken t []) fun t =>
      s!"aforkOk μ {inner.name} {head} {nameH} {words} {nameT} {t} []"
    addMutant "aforkOk" "the two sides of a loop's head exchanged"
      (fun _ => s!"aforkOk μ {inner.name} {head} {nameH} {words} {nameX} {nameT} []")
      (fun _ => aforkOk j.μ inner.c head hd words exit taken [])
    let fuel := B.nodes.length + 1
    let stopText := match B.stop with
      | some st => s!"(some {st})"
      | none => "none"
    let back : Facts → CState → String → String → GenM String := fun fs sB nameB hB => do
      let n ← fresh
      -- The end of the turn read as what the body's `next` names, on the
      -- path that came here.
      let tags := (indexed sB.tags).map fun (t, q) =>
        match hd.tags.getD q .any with
        | .is vj =>
          (match inner.c.node vj with
            | some (.wvar w) =>
              (match nth? B.next w with
                | some o => if t != .is o && slotUnder j.μ inner.c fs.pairs fuel (.is o) t then .is o else t
                | none => t)
            | _ => t)
        | _ => t
      let sR : CState := { sB with tags := tags }
      let (nameR, hR) ← if sR == sB then pure (nameB, hB) else do
        let nameR ← addState sR
        addCheck s!"read{n}" s!"readOk μ {inner.name} {fs.text} {fuel} {nameB} {nameR}"
        addMutant "readOk" "the end of a turn read as what the turn leaves without how the test came out"
          (fun _ => s!"readOk μ {inner.name} [] {fuel} {nameB} {nameR}") (fun _ => readOk j.μ inner.c [] fuel sB sR)
        pure (nameR, s!"(aread_under {inner.ok} read{n} {fs.proof} {hB})")
      unless astepOk j.μ inner.c B.next B.anext words hd sR do
        throw s!"a turn of body {b} does not end as its head one turn later: {state sR} against {state hd}"
      addCheck s!"step{i}" s!"astepOk μ {inner.name} {nums B.next} {nums B.anext} {words} {nameH} {nameR}"
      mutate "astepOk" sR (fun t => astepOk j.μ inner.c B.next B.anext words hd t) fun t =>
        s!"astepOk μ {inner.name} {nums B.next} {nums B.anext} {words} {nameH} {t}"
      mutateNats "astepOk" "a turn said to leave another word" B.next
        (fun l => astepOk j.μ inner.c l B.anext words hd sR) fun l =>
        s!"astepOk μ {inner.name} {l} {nums B.anext} {words} {nameH} {nameR}"
      mutateNats "astepOk" "a turn said to leave another array" B.anext
        (fun l => astepOk j.μ inner.c B.next l words hd sR) fun l =>
        s!"astepOk μ {inner.name} {nums B.next} {l} {words} {nameH} {nameR}"
      let goes ← match B.stop with
        | none => pure "rfl"
        | some st => do
          unless signOf inner.c fs.pairs fuel st == some false do
            throw s!"a turn of body {b} comes back on a path that does not know its stop, node {st}, to be zero"
          addClaim s!"goes{n}" s!"signOf {inner.name} {fs.text} {fuel} {st} = some false"
          addMutant "signOf" "a turn that comes back on the path where it stops"
            (fun _ => s!"(signOf {inner.name} {turnedText fs} {fuel} {st} == some false)")
            (fun _ => signOf inner.c (turned fs) fuel st == some false)
          pure s!"(signOf_sound {inner.ok} {fs.proof} {fuel} {st} goes{n})"
      pure s!"go{i} _ Held.nil {goes} {hR}"
    let out : Facts → CState → String → String → GenM String := fun fs sL nameL hL => do
      let n ← fresh
      unless aleaveOk j.μ inner.c B.next B.anext words B.stop fs.pairs fuel exit sL do
        throw s!"a way out of a turn of body {b} does not reach the loop's exit as the turn leaves it: {state sL} against {state exit}"
      addCheck s!"leave{n}"
        s!"aleaveOk μ {inner.name} {nums B.next} {nums B.anext} {words} {stopText} {fs.text} {fuel} {nameX} {nameL}"
      mutate "aleaveOk" exit (fun t => aleaveOk j.μ inner.c B.next B.anext words B.stop fs.pairs fuel t sL) fun t =>
        s!"aleaveOk μ {inner.name} {nums B.next} {nums B.anext} {words} {stopText} {fs.text} {fuel} {t} {nameL}"
      addMutant "aleaveOk" "a way out of a turn on the path where the turn goes on"
        (fun _ => s!"aleaveOk μ {inner.name} {nums B.next} {nums B.anext} {words} {stopText} {turnedText fs} {fuel} {nameX} {nameL}")
        (fun _ => aleaveOk j.μ inner.c B.next B.anext words B.stop (turned fs) fuel exit sL)
      mutateNats "aleaveOk" "a way out said to leave another word" B.next
        (fun l => aleaveOk j.μ inner.c l B.anext words B.stop fs.pairs fuel exit sL) fun l =>
        s!"aleaveOk μ {inner.name} {l} {nums B.anext} {words} {stopText} {fs.text} {fuel} {nameX} {nameL}"
      pure s!"(have l{n} := aleave_transfer (B := lowB{b}) (r := r{i}) (σ := σ{i}) {inner.ok} leave{n} {fs.proof} {hL};\n  stop{i} _ Held.nil l{n}.1 l{n}.2)"
    unless B.requires.isEmpty do throw s!"body {b} asks: a requirement inside a body"
    let turnTerm ← follow j inner [] { back := some back, out := some out } turn taken nameT s!"t{i}"
    -- After the loop: what its state ended as is the kernel's `loop`
    -- nodes, and what lay under it is as it was.
    let outNode (o : Out) : Option Nat := v.nodes.findIdx? (· == .loop b count init ainit o)
    let afterTags := exit.tags.map fun
      | .kept q => arrive.tags.getD q .any
      | .lit c => .lit c
      | .word o => .word o
      | .addr r => .addr r
      | .is vj =>
        (match inner.c.node vj with
          | some (.wvar w) => (match outNode (.word w) with
            | some o => .is o
            | none => .any)
          | _ => .any)
      | .len y =>
        (match inner.c.node y with
          | some (.avar a) => (match outNode (.arr a) with
            | some x => .len x
            | none => .any)
          | _ => .any)
      | _ => .any
    let after : CState := ⟨exit.pc, afterTags, viewMem j.lo exit.mem fun x =>
      match inner.c.node x with
      | some (.avar a) => outNode (.arr a)
      | _ => none⟩
    unless aexitOk v.c inner.c b count init ainit words arrive exit after do
      throw s!"the loop on body {b} does not leave the state read as the kernel's nodes: {state exit} as {state after}"
    let nameF ← addState after
    addCheck s!"exit{i}"
      s!"aexitOk {v.name} {inner.name} {b} {count} {nums init} {nums ainit} {words} {nameA} {nameX} {nameF}"
    mutate "aexitOk" after (fun t => aexitOk v.c inner.c b count init ainit words arrive exit t) fun t =>
      s!"aexitOk {v.name} {inner.name} {b} {count} {nums init} {nums ainit} {words} {nameA} {nameX} {t}"
    mutateNats "aexitOk" "a loop left as one that took another array" ainit
      (fun l => aexitOk v.c inner.c b count init l words arrive exit after) fun l =>
      s!"aexitOk {v.name} {inner.name} {b} {count} {nums init} {l} {words} {nameA} {nameX} {nameF}"
    mutateNats "aexitOk" "a loop left as one that started from another word" init
      (fun l => aexitOk v.c inner.c b count l ainit words arrive exit after) fun l =>
      s!"aexitOk {v.name} {inner.name} {b} {count} {l} {nums ainit} {words} {nameA} {nameX} {nameF}"
    let turned := match v.body with
      | none => s!"(turnedOf_at μ cd bodyAt{b} _ _)"
      | some n => s!"(turnedBelow_at μ cd bodyAt{b} {n} (by decide) _ _)"
    let restTerm ← follow j v facts e rest after nameF s!"a{i}"
    return pre ++
      s!"aloop_leaves (Lb := loopsBelow μ cd lowBodies {b}) (B := lowB{b}) (X := fun _ => True) {inner.ok} {qT}\n" ++
      s!"  (reqs := []) rfl rfl fork{i}\n  (fun r{i} σ{i} _ t{i} go{i} stop{i} _ =>\n  {turnTerm})\n" ++
      s!"  step{i} _ _ _ (aentry_transfer {v.ok} {inner.ok} entry{i} {hA})\n  (fun _ _ _ d{i} x{i} =>\n" ++
      s!"  have a{i} := aexit_at {v.ok} {inner.ok} ({turned}.trans d{i}) exit{i} {hA} x{i};\n  {restTerm})\n" ++
      "  (fun _ _ => trivial)"
  | .call f steps wit _ rest, s, name, h => do
    -- The JUMP to the function is a step like any other.
    let (before, nameB, hB, _, pre) ← j.walk v (steps + 1) wit s name h
    let some fn := j.fns.find? (·.number == f) | throw s!"the plan has no function {f}"
    if before.pc != fn.entry then throw s!"the call of function {f} is at code offset {before.pc}, not at its entry"
    let (inner, B) ← lift (j.inside f)
    unless B.requires.isEmpty do throw s!"body {f} asks: a requirement inside a body"
    let cands := (v.nodes.filterMap fun
      | .call f' args aargs _ => if f' == f then some (args, aargs) else none
      | _ => none).eraseDups
    let firstOf (args aargs : List Nat) : Except String CState := do
      let wn := args.length
      let an := aargs.length
      if fn.args != wn + 2 * an then throw s!"function {f} takes {fn.args} words in the plan"
      let params ← (indexed ((before.tags.drop 1).take fn.args)).mapM fun (t, q) =>
        paramTag B wn an before.mem (q + 1) q t
      let under := (indexed (before.tags.drop (fn.args + 1))).map fun (t, q) => underTag (q + fn.args + 1) t
      pure ⟨before.pc, before.tags.take 1 ++ params ++ under, viewMem j.lo before.mem (arrIn B aargs)⟩
    let some (args, aargs, first) := cands.findSome? fun (args, aargs) =>
        match firstOf args aargs with
        | .ok first => if aenterOk j.μ v.c inner.c args aargs before first then some (args, aargs, first) else none
        | .error _ => none
      | throw s!"no call of function {f} in the kernel takes the state at code offset {before.pc}: {state before}, read as {
          match cands.head? with
          | some (args, aargs) => (match firstOf args aargs with
            | .ok first => state first
            | .error why => why)
          | none => "(there is no such node)"}"
    let i ← fresh
    let nameF ← addState first
    addCheck s!"enter{i}" s!"aenterOk μ {v.name} {inner.name} {nums args} {nums aargs} {nameB} {nameF}"
    mutate "aenterOk" first (fun t => aenterOk j.μ v.c inner.c args aargs before t) fun t =>
      s!"aenterOk μ {v.name} {inner.name} {nums args} {nums aargs} {nameB} {t}"
    mutateNats "aenterOk" "a function said to be given another word" args
      (fun l => aenterOk j.μ v.c inner.c l aargs before first) fun l =>
      s!"aenterOk μ {v.name} {inner.name} {l} {nums aargs} {nameB} {nameF}"
    mutateNats "aenterOk" "a function said to be given another array" aargs
      (fun l => aenterOk j.μ v.c inner.c args l before first) fun l =>
      s!"aenterOk μ {v.name} {inner.name} {nums args} {l} {nameB} {nameF}"
    let outNode (o : Out) : Option Nat := v.nodes.findIdx? (· == .call f args aargs o)
    let ret : Facts → CState → String → String → GenM String := fun _ sL nameL hL => do
      let afterTags := sL.tags.map fun
        | .kept q => before.tags.getD q .any
        | .lit c => .lit c
        | .word o => .word o
        | .addr r => .addr r
        | .len y =>
          (match (indexed B.anext).findSome? fun (o, a) => if sameLen inner.c o y then outNode (.arr a) else none with
            | some x => .len x
            | none => .any)
        | t =>
          (match (indexed B.next).findSome? fun (o, w) => if exactIs j.μ inner.c t o then outNode (.word w) else none with
            | some o => .is o
            | none => .any)
      let after : CState := ⟨sL.pc, afterTags, viewMem j.lo sL.mem fun x =>
        (B.anext.findIdx? (· == x)).bind fun a => outNode (.arr a)⟩
      unless abackOk j.μ v.c inner.c f args aargs B.next B.anext before sL after do
        throw s!"function {f} does not return the state read as the kernel's nodes: {state sL} as {state after}"
      let nameR ← addState after
      addCheck s!"back{i}"
        s!"abackOk μ {v.name} {inner.name} {f} {nums args} {nums aargs} {nums B.next} {nums B.anext} {nameB} {nameL} {nameR}"
      mutate "abackOk" after (fun t => abackOk j.μ v.c inner.c f args aargs B.next B.anext before sL t) fun t =>
        s!"abackOk μ {v.name} {inner.name} {f} {nums args} {nums aargs} {nums B.next} {nums B.anext} {nameB} {nameL} {t}"
      mutateNats "abackOk" "a function said to return another word" B.next
        (fun l => abackOk j.μ v.c inner.c f args aargs l B.anext before sL after) fun l =>
        s!"abackOk μ {v.name} {inner.name} {f} {nums args} {nums aargs} {l} {nums B.anext} {nameB} {nameL} {nameR}"
      mutateNats "abackOk" "a function said to return another array" B.anext
        (fun l => abackOk j.μ v.c inner.c f args aargs B.next l before sL after) fun l =>
        s!"abackOk μ {v.name} {inner.name} {f} {nums args} {nums aargs} {nums B.next} {l} {nameB} {nameL} {nameR}"
      let called := match v.body with
        | none => s!"(fun st => (acalledOf_at μ cd bodyAt{f} st).trans (applied_free μ cd _ _ rfl st))"
        | some n => s!"(fun st => (acalledBelow_at μ cd bodyAt{f} {n} (by decide) st).trans (applied_free μ cd _ _ rfl st))"
      let restTerm ← follow j v facts e rest after nameR s!"a{i}"
      pure s!"have a{i} := aback_transfer (B := lowB{f}) {v.ok} {inner.ok} {called} back{i} {hB} {hL};\n  {restTerm}"
    let fnTerm ← follow j inner [] { ret := some ret } fn.plan first nameF s!"e{i}"
    return pre ++
      s!"have e{i} := aenter_transfer (Lb := loopsBelow μ cd lowBodies {f}) {v.ok} {inner.ok} enter{i} {hB};\n  {fnTerm}"
  | .ways .., _, _, _ => throw "a jump by a table in a kernel that keeps arrays"

/-! ### The file -/

def reqText : Req → Except String String
  | .nonzero r data args => .ok s!".nonzero {r} {bytes data} {nums args}"
  | _ => .error "the kernel asks of a loop or a call that it did not fail"

/-- The definitions of the check: the bytes, the kernel's nodes and
    bodies written out, the tries and the contexts. -/
def defs (j : Job) (codeHex : String) : Except String String := do
  let k := j.k
  let codeText := String.ofList (codeHex.toList.filter Char.isAlphanum)
  let mut out := s!"/-- Bytecode length in bytes. -/\ndef codeLen : Nat := {j.code.length}\n\n" ++
    s!"/-- The bytecode as one big-endian number. -/\ndef codeNat : Nat :=\n  0x{codeText}\n\n" ++
    "/-- The deployed bytes. Irreducible so that only the kernel ever expands them. -/\n" ++
    "@[irreducible] def code : List Nat := bytesOf codeLen codeNat\n\n" ++
    "/-! The kernel's nodes and bodies, written out: the checks run against these. -/\n\n" ++
    s!"def lowNodes : List Node := {nodesText k.nodes}\n\n"
  for (B, b) in indexed k.bodies do
    unless B.requires.isEmpty do throw s!"body {b} asks: a requirement inside a body"
    let stop := match B.stop with
      | some st => s!"(some {st})"
      | none => "none"
    out := out ++ s!"def lowBody{b} : List Node := {nodesText B.nodes}\n\n" ++
      s!"def lowB{b} : Body := ⟨lowBody{b}, {nums B.next}, {nums B.anext}, [], {stop}⟩\n\n"
  out := out ++ s!"def lowBodies : List Body := {list ((List.range k.bodies.length).map fun b => s!"lowB{b}")}\n\n"
  out := out ++ s!"def graphT : Trie Node :=\n  {trie anode (ofList k.nodes)}\n\n"
  for (B, b) in indexed k.bodies do
    out := out ++ s!"def bodyT{b} : Trie Node :=\n  {trie anode (ofList B.nodes)}\n\n"
  out := out ++ s!"def tableT : Trie (Instr × Nat) :=\n  {trie (fun (i, len) => s!"{instr i}, {len}") j.table}\n\n" ++
    s!"abbrev ctx : Ctx := ⟨graphT, {k.nodes.length}, tableT, {j.stop}, code, {nums k.outs}⟩\n\n"
  for (B, b) in indexed k.bodies do
    out := out ++ s!"abbrev inside{b} : Ctx := ⟨bodyT{b}, {B.nodes.length}, ctx.table, ctx.stop, ctx.code, []⟩\n\n"
  out := out ++ "theorem graph_ok : graphOk lowNodes ctx.graph ctx.nodes = true := by decide +kernel\n\n" ++
    tableProof j.code j.stop "tableT" "tableOk ctx.table ctx.stop ctx.code 0 0" ++
    "theorem code_ok : ctx.code = code := rfl\n\n" ++
    "theorem ctx_ok : CtxOk lowNodes ctx := ⟨graph_ok, table_ok⟩\n\n"
  for (_, b) in indexed k.bodies do
    out := out ++ s!"theorem inside{b}_ok : CtxOk lowBody{b} inside{b} := ⟨by decide +kernel, table_ok⟩\n\n" ++
      s!"theorem bodyAt{b} : bodyAt lowBodies {b} = some lowB{b} := rfl\n\n"
  let lens := (k.nodes.filterMap fun
    | .anew n _ => some n
    | _ => none)
  out := out ++ "/-- What the bodies compute. -/\nabbrev sem (cd : Call) : Loops := loopsOf μ cd lowBodies\n\n"
  -- Each length is a definition of its own that nothing unfolds, so that
  -- the elaborator never evaluates a node to tell which region is which.
  for (n, r) in indexed lens do
    out := out ++ s!"@[irreducible] def capOf{r} (cd : Call) : Nat := den μ cd (sem cd) noEnv lowNodes {n}\n\n"
  out := out ++
    "/-- How many words each region is: what its array is made with. -/\n" ++
    s!"def caps (cd : Call) : Nat → Nat := fun r =>\n  nth {list ((indexed lens).map fun (_, r) => s!"capOf{r} cd")} r\n\n" ++
    s!"/-- The regions, one after another from offset {j.lo} on. -/\n" ++
    s!"abbrev env (cd : Call) : Env := laid {j.lo} (caps cd)\n\n"
  for (n, r) in indexed lens do
    out := out ++ s!"theorem cap{r} (cd : Call) : (env cd).cap {r} = den μ cd (sem cd) (env cd) lowNodes {n} := by\n" ++
      s!"  rw [den_laid]\n  show capOf{r} cd = _\n  unfold capOf{r}\n  rfl\n\n"
  let reqs ← k.requires.mapM reqText
  out := out ++ s!"/-- What the kernel asks. -/\nabbrev reqs : List Req := {list reqs}\n\n" ++
    "/-- What the kernel does, with its regions laid. -/\n" ++
    "abbrev goal (cd : Call) : Outcome := outcomeOf μ cd (sem cd) (env cd) lowNodes ctx.outs reqs\n\n"
  return out

def jobOf (k : Kernel.Compiled) (codeHex factsText planText : String) : Except String (Job × Plan) := do
  let code := fromHex codeHex
  let (table, stop) := tableOf code
  let (lo, lines) ← match planText.splitOn "\n" with
    | l :: rest =>
      if l.startsWith "REGIONS" then pure ((nats l).getD 0 32, rest)
      else throw "the plan of a kernel that keeps arrays starts with REGIONS"
    | [] => throw "an empty plan"
  let (plan, after) ← parsePlan k.modulus lines
  let fns ← parseFns k.modulus after
  return (⟨k.modulus, k, code, table, stop, parseWits factsText, fns, lo⟩, plan)

/-- The start: word 0 of memory is 0, and the regions whose lengths are
    literals are new. -/
def start (j : Job) : GenM (CState × String × String × String) := do
  let s1 : CState := ⟨0, [], [Seg.word 0 (.lit 0)]⟩
  let name1 ← addState s1
  addCheck "zero" s!"zeroOk s {name1}"
  addMutant "zeroOk" "word 0 of memory said to hold another word"
    (fun _ => "zeroOk s (⟨0, [], [Seg.word 0 (.lit 1)]⟩ : CState)")
    (fun _ => zeroOk ⟨0, [], []⟩ ⟨0, [], [Seg.word 0 (.lit 1)]⟩)
  news j [] 64 s1 name1 "h0" ""

/-- The artifact file of a kernel that keeps arrays. -/
def structured (k : Kernel.Compiled) (t : Target) (codeHex factsText planText : String) : Except String String := do
  let (j, plan) ← jobOf k codeHex factsText planText
  let job : GenM String := do
    let (s, name, h, made) ← start j
    return made ++ (← follow j j.top [] {} plan s name h)
  let (term, written) ← job.run {}
  let mut out := header t ["Adder.ArrLoop"] ++ modulusDefs j.μ t.kernel ++ (← defs j codeHex)
  out := out ++ "def s : CState := ⟨0, [], []⟩\n\n" ++ written.defs ++ written.checks
  out := out ++ "/-- The code does what the kernel says, its regions laid. -/\n"
  out := out ++ "theorem run (cd : Call) : Runs cd ctx.code (goal cd) := by\n"
  out := out ++ "  show Reaches cd ctx.code ⟨0, [], fun _ => 0⟩ (goal cd)\n"
  out := out ++ "  have h0 := zero_ok zero (astart_ok μ cd (sem cd) (env cd) lowNodes)\n"
  out := out ++ s!"  exact (\n  {term})\n\n"
  out := out ++ "/-! The upper check: the nodes the checks ran against are the kernel's. -/\n\n"
  out := out ++ s!"theorem nodes_same : {t.kernel}.nodes = lowNodes := by decide +kernel\n\n"
  out := out ++ s!"theorem bodies_same : {t.kernel}.bodies = lowBodies := by decide +kernel\n\n"
  out := out ++ s!"theorem outs_same : {t.kernel}.outs = ctx.outs := by decide +kernel\n\n"
  out := out ++ s!"theorem reqs_same : {t.kernel}.requires = reqs := by decide +kernel\n\n"
  out := out ++ "/-- On every call the code does what the kernel says: it reverts where a\n"
  out := out ++ "    requirement fails, and returns the outputs where none does. -/\n"
  out := out ++ "theorem runs (cd : Call) :\n"
  out := out ++ s!"    Runs cd code (Adder.Kernel.Compiled.outcome {t.kernel} cd) := by\n"
  out := out ++ "  unfold Adder.Kernel.Compiled.outcome\n"
  out := out ++ "  rw [modulus_ok, nodes_same, bodies_same, outs_same, reqs_same]\n"
  out := out ++ "  have h := run cd\n"
  out := out ++ "  rw [show goal cd = outcomeOf μ cd (sem cd) noEnv lowNodes ctx.outs reqs from\n"
  out := out ++ s!"    outcomeOf_laid μ cd (sem cd) {j.lo} (caps cd) lowNodes ctx.outs reqs] at h\n"
  out := out ++ "  exact h\n\n"
  return out ++ s!"end\n\nend {t.namespace_}\n"

/-- The tamper file of a kernel that keeps arrays: every mutant kept as
    the plan was followed, each stated refused. `rules` are those a
    mutant must have been kept of. -/
def tamper (k : Kernel.Compiled) (t : Target) (artifact : String) (codeHex factsText planText : String)
    (rules : List String) : Except String String := do
  let (j, plan) ← jobOf k codeHex factsText planText
  let job : GenM String := do
    let (s, name, h, made) ← start j
    return made ++ (← follow j j.top [] {} plan s name h)
  let (_, written) ← job.run {}
  for rule in rules do
    unless written.mutants.any (·.1.startsWith s!"{rule}: ") || written.took.any (·.startsWith rule) do
      throw s!"`{rule}`: the code takes no such rule, or no mutant of it is refused for this kernel"
  let mut out := header t ["Adder.ArrLoop", artifact] ++ s!"open {artifact}\n\n" ++
    "/-! The rules for regions the code's instructions take:\n" ++
    "".intercalate (written.took.map (s!"- {·}\n")) ++ "-/\n\n"
  for (key, claim) in written.mutants do
    out := out ++ s!"/-! Refused: {key}. -/\n\nexample : {claim} = false := by\n  decide +kernel\n\n"
  return out ++ s!"end\n\nend {t.namespace_}\n"

/-- From a file that names the kernel, `lake env lean --run <file>` and
    `structured <namespace> <code.hex> <code.facts> <code.plan> <out.lean>`,
    or `tamper <namespace> <artifact module> <code.hex> <code.facts>
    <code.plan> <out.lean> [<rule> ...]`. -/
def main (k : Kernel.Compiled) (kernel : String) (imports : List String) (args : List String) : IO UInt32 := do
  if let .error why := modulusOk k.modulus kernel then
    IO.eprintln why
    return 1
  let finish (outFile : String) (result : Except String String) : IO UInt32 :=
    match result with
    | .ok text => do
      IO.FS.writeFile outFile text
      return 0
    | .error why => do
      IO.eprintln why
      return 1
  match args with
  | ["structured", namespace_, hexFile, factsFile, planFile, outFile] =>
    finish outFile (structured k ⟨kernel, imports, namespace_⟩ (← IO.FS.readFile hexFile) (← IO.FS.readFile factsFile)
      (← IO.FS.readFile planFile))
  | "tamper" :: namespace_ :: module :: hexFile :: factsFile :: planFile :: outFile :: rules =>
    finish outFile (tamper k ⟨kernel, imports, namespace_⟩ module (← IO.FS.readFile hexFile) (← IO.FS.readFile factsFile)
      (← IO.FS.readFile planFile) rules)
  | _ =>
    IO.eprintln "usage: structured <namespace> <code.hex> <code.facts> <code.plan> <out.lean> | tamper <namespace> <artifact module> <code.hex> <code.facts> <code.plan> <out.lean> [<rule> ...]"
    return 1

end Adder.Kernel.GenArr

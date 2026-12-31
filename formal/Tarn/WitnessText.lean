/- Text shared by the witness readers. Parsing and printing are untrusted.
   The kernel checks the resulting facts against the graph and code. -/
import Tarn.Proof.Refine

namespace Tarn.Kernel.Gen

/-! The checker takes a loop and a call over words alone. `Gen` reads and
    writes them under their names in `Lang.lean`. -/

@[match_pattern] abbrev rloop (b count : Nat) (init : List Nat) (j : Nat) : Node := .loop b count init [] (.res j)
@[match_pattern] abbrev wloop (b count : Nat) (init : List Nat) (j : Nat) : Node := .loop b count init [] (.word j)
@[match_pattern] abbrev rcall (f : Nat) (args : List Nat) (j : Nat) : Node := .call f args [] (.res j)
@[match_pattern] abbrev wcall (f : Nat) (args : List Nat) (j : Nat) : Node := .call f args [] (.word j)

/-- Store `a` at position `i`, following `Trie.get`. `fuel` bounds the depth. -/
def set {α : Type} : Nat → Trie α → Nat → α → Trie α
  | 0, t, _, _ => t
  | fuel + 1, t, i, a =>
    let (v, l, r) := match t with
      | .nil => (none, .nil, .nil)
      | .node v l r => (v, l, r)
    if i = 0 then .node (some a) l r
    else if i % 2 = 1 then .node v (set fuel l (i / 2) a) r
    else .node v l (set fuel r (i / 2 - 1) a)

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def op : Op → String
  | .add => ".add" | .mul => ".mul" | .sub => ".sub" | .div => ".div" | .sdiv => ".sdiv"
  | .mod => ".mod" | .smod => ".smod" | .addmod => ".addmod" | .mulmod => ".mulmod" | .exp => ".exp"
  | .lt => ".lt" | .slt => ".slt" | .eq => ".eq" | .iszero => ".iszero" | .and => ".and" | .or => ".or"
  | .xor => ".xor" | .not => ".not" | .clz => ".clz" | .shl => ".shl" | .shr => ".shr" | .sar => ".sar" | .byte => ".byte"

def node : Node → String
  | .input off => s!".input {off}"
  | .const c => s!".const {hex c}"
  | .add x y => s!".add {x} {y}"
  | .mul x y => s!".mul {x} {y}"
  | .ite c x y => s!".ite {c} {x} {y}"
  | .var j => s!".var {j}"
  | .neg x => s!".neg {x}"
  | .word off => s!".word {off}"
  | .read x => s!".read {x}"
  | .size => ".size"
  | .value => ".value"
  | .keccak args => s!".keccak [{", ".intercalate (args.map toString)}]"
  | .hash args cuts =>
    s!".hash [{", ".intercalate (args.map toString)}] [{", ".intercalate (cuts.map fun (start, len) => s!"({start}, {len})")}]"
  | .num c => s!".num {hex c}"
  | .ofWord x => s!".ofWord {x}"
  | .op o args => s!".op {op o} [{", ".intercalate (args.map toString)}]"
  | .pick table mask j => s!".pick [{", ".intercalate (table.map hex)}] {mask} {j}"
  | rloop b count init j => s!".loop {b} {count} [{", ".intercalate (init.map toString)}] [] (.res {j})"
  | .wvar j => s!".wvar {j}"
  | wloop b count init j => s!".loop {b} {count} [{", ".intercalate (init.map toString)}] [] (.word {j})"
  | rcall f args j => s!".call {f} [{", ".intercalate (args.map toString)}] [] (.res {j})"
  | wcall f args j => s!".call {f} [{", ".intercalate (args.map toString)}] [] (.word {j})"
  | _ => "(a node the checker does not take)"

/-- The test of an access, if it has one. -/
def test : Option Nat → String
  | none => "none"
  | some t => s!"(some {t})"

def tag : Tag → String
  | .lit c => s!".lit {hex c}"
  | .val id bound => s!".val {id} {hex bound}"
  | .is id => s!".is {id}"
  | .word off => s!".word {off}"
  | .exact k => s!".exact {k}"
  | .pos k => s!".pos {k}"
  | .pred k => s!".pred {k}"
  | .slot k mask scale base => s!".slot {k} {mask} {scale} {base}"
  | .base k off lo hi => s!".base {k} {off} {lo} {hi}"
  | .way sel vals => s!".way {sel} [{", ".intercalate (vals.map toString)}]"
  | .addr j => s!".addr {j}"
  | .len a => s!".len {a}"
  | .off x => s!".off {x}"
  | .size a => s!".size {a}"
  | .entry j x => s!".entry {j} {x}"
  | .inside x a t => s!".inside {x} {a} {test t}"
  | .guarded j x a t => s!".guarded {j} {x} {a} {test t}"
  | .masked x a t y => s!".masked {x} {a} {test t} {y}"
  | .arr a => s!".arr {a}"
  | .any => ".any"
  | .kept i => s!".kept {i}"

def list (items : List String) : String := "[" ++ ", ".intercalate items ++ "]"

def place : Place → String
  | .lit off => s!".lit {off}"
  | .past k off lo => s!".past {k} {off} {lo}"
  | .when b v off => s!".when {b} {v} {off}"
  | .gone off => s!".gone {off}"
  | .region j lo => s!".region {j} {lo}"

def state (s : CState) : String :=
  let mem := s.mem.map fun w => s!"⟨{place w.place}, {w.len}, {tag w.tag}, {w.start}⟩"
  s!"⟨{s.pc}, {list (s.tags.map tag)}, {list mem}⟩"

def fromHex (text : String) : List Nat :=
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0
  let rec pairs : List Char → List Nat
    | a :: b :: rest => (digit a * 16 + digit b) :: pairs rest
    | _ => []
  pairs (text.toList.filter Char.isAlphanum)

def hexNat (text : String) : Nat :=
  text.toList.foldl (fun acc c =>
    acc * 16 + (if c.isDigit then c.toNat - '0'.toNat else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0)) 0

def words (line : String) : List String := (line.splitOn " ").filter (· ≠ "")

/-- An `Op` by its name in the graph text. -/
def opNamed : String → Option Op
  | "wadd" => some .add | "wmul" => some .mul | "wsub" => some .sub | "wdiv" => some .div
  | "sdiv" => some .sdiv | "wmod" => some .mod | "smod" => some .smod | "waddmod" => some .addmod
  | "wmulmod" => some .mulmod | "wexp" => some .exp | "S" => some .lt | "slt" => some .slt
  | "E" => some .eq | "Z" => some .iszero | "D" => some .and | "or" => some .or | "xor" => some .xor
  | "not" => some .not | "clz" => some .clz | "shlby" => some .shl | "shrby" => some .shr | "sar" => some .sar
  | "byte" => some .byte
  | _ => none

/-- A node of a kernel of words from its line of graph text. -/
def parseNode (line : String) : Option Node :=
  match words line with
  | ["W", o] => o.toNat?.map .word
  | ["U", h] => some (.num (hexNat h))
  | ["T", c, x, y] => do return .ite (← c.toNat?) (← x.toNat?) (← y.toNat?)
  | ["read", x] => x.toNat?.map .read
  | ["size"] => some .size
  | ["value"] => some .value
  | "keccak" :: args => (args.mapM String.toNat?).map .keccak
  | "hash" :: parts => do
    let cut ← parts.mapM fun part => match part.splitOn ":" with
      | [x, start, len] => do return ((← x.toNat?), (← start.toNat?), (← len.toNat?))
      | _ => none
    return .hash (cut.map (·.1)) (cut.map (·.2))
  | ["WV", j] => j.toNat?.map .wvar
  | "WL" :: b :: count :: j :: init => do
    return wloop (← b.toNat?) (← count.toNat?) (← init.mapM String.toNat?) (← j.toNat?)
  | "K" :: mask :: j :: table => do return .pick (table.map hexNat) (← mask.toNat?) (← j.toNat?)
  | "wcall" :: f :: j :: args => do
    return wcall (← f.toNat?) (← args.mapM String.toNat?) (← j.toNat?)
  | name :: args => (opNamed name).bind fun o => (args.mapM String.toNat?).map (.op o)
  | [] => none

def parseEntry (line : String) : Option Entry :=
  match line.splitOn "|" with
  | [claim, pre] =>
    let pre := (words pre).filterMap String.toNat?
    match words claim with
    | [w, "lit", h] => w.toNat?.map fun w => .node ⟨w, .lit (hexNat h), pre⟩
    | [w, "word", o] => do return .node ⟨← w.toNat?, .word (← o.toNat?), pre⟩
    | [w, "val", r, h] => do return .node ⟨← w.toNat?, .val (← r.toNat?) (hexNat h), pre⟩
    | [w, "is", r] => do return .node ⟨← w.toNat?, .is (← r.toNat?), pre⟩
    | _ => none
  | [claim, pre, eqs] =>
    match words claim with
    | [w, "lin", same] => do
      let pre ← (words pre).mapM fun pair =>
        match pair.splitOn ":" with
        | [i, s] => do return (← i.toNat?, ← s.toNat?)
        | _ => none
      let eqs ← (words eqs).mapM fun eq =>
        match eq.splitOn ":" with
        | [m, "d", r] => r.toNat?.map (hexNat m, Eqn.defn ·)
        | [m, "c", r] => r.toNat?.map (hexNat m, Eqn.const ·)
        | [m, "m", r] => r.toNat?.map (hexNat m, Eqn.mulc ·)
        | _ => none
      -- The sum and the bound are filled in by `fillSums`.
      return .lin ⟨← w.toNat?, ⟨0, []⟩, 0, same == "1", pre, eqs⟩
    | _ => none
  | _ => none

/-- The certificate of a loop body: the number of the source's body it stands
    for, the bound of each component of the state, the facts about the
    body's nodes, and the facts about its next state. -/
structure BodyFacts where
  src : Nat
  inv : List Nat
  /-- For a function, the bound of each result; its `inv` bounds the arguments. -/
  out : Option (List Nat) := none
  facts : List Entry
  next : List Nat
  /-- For a body that asks or stops: the facts about its requirements, and
      the one about the node that stops it, if any. -/
  reqs : List Nat := []
  stop : List Nat := []

/-- What a facts file holds: the certificate of each loop body, the kernel's
    entries, and the entries about its outputs and its requirements. -/
structure Facts where
  bodies : List BodyFacts
  entries : List Entry
  outs : List Nat
  reqs : List Nat
  /-- The words of the line about what the kernel asks, as written: an
      entry, `ran` or `ranif:<entry>`. -/
  asks : List String := []

/-- The facts of each loop body, as `B <source body>`, `I <hex bounds>`, its
    entries and `N <entries of the next state>`, then the kernel's. A
    function's body has an `R <hex bounds>` line too, for its results; a
    body that asks or stops, after `N`, `Q <entries>` about its
    requirements and `S <entry>` about the node that stops it. -/
def parseFacts (text : String) : Except String Facts := do
  let mut facts : List Entry := []
  let mut inv : List Nat := []
  let mut out : Option (List Nat) := none
  let mut src := 0
  let mut bodies : List BodyFacts := []
  let mut outs : List Nat := []
  let mut reqs : List Nat := []
  let mut asks : List String := []
  -- After a body's `N` line and before anything else: its `Q` and `S`.
  let mut ended := false
  let last (bodies : List BodyFacts) (f : BodyFacts → BodyFacts) : List BodyFacts :=
    match bodies.reverse with
    | b :: before => (f b :: before).reverse
    | [] => []
  for line in (text.splitOn "\n").filter (· ≠ "") do
    if line.startsWith "B" then
      if !facts.isEmpty then throw "a loop body after the kernel's facts"
      ended := false
      match (words line).drop 1 with
      | [n] => src := n.toNat?.getD 0
      | _ => throw "a loop body that names no body of the source"
    else if line.startsWith "I" then
      inv := ((words line).drop 1).map hexNat
    else if line.startsWith "R" then
      out := some (((words line).drop 1).map hexNat)
    else if line.startsWith "N" then
      bodies := bodies ++ [{ src, inv, out, facts, next := (words line).filterMap String.toNat? }]
      facts := []
      inv := []
      out := none
      ended := true
    else if line.startsWith "O" then
      outs := (words line).filterMap String.toNat?
      ended := false
    else if line.startsWith "Q" then
      if ended then bodies := last bodies fun b => { b with reqs := (words line).filterMap String.toNat? }
      else
        reqs := (words line).filterMap String.toNat?
        asks := (words line).drop 1
    else if line.startsWith "S" then
      if ended then bodies := last bodies fun b => { b with stop := (words line).filterMap String.toNat? }
      else throw "a fact about a node that stops, outside a loop body"
    else
      match parseEntry line with
      | some f =>
        facts := facts ++ [f]
        ended := false
      | none => throw s!"not a fact: {line}"
  return ⟨bodies, facts, outs, reqs, asks⟩

/-- Each sum given what the checker computes from its premises and equations. -/
def fillSums (μ : Nat) (src ir : Ctx) (entries : List Entry) : Except String (List Entry) := do
  let mut T : Trie Entry := .nil
  let mut filled : Array Entry := #[]
  for e in entries do
    let k := filled.size
    let e' ← match e with
      | .lin l =>
        match (ir.node l.w).bind (linForm μ src T k l) with
        | some (F, b) => pure (Entry.lin { l with form := F, bound := b })
        | none => throw s!"entry {k}: the sum of node {l.w} does not follow from its premises and equations"
      | e => pure e
    T := set 64 T k e'
    filled := filled.push e'
  return filled.toList

def fact (f : Fact) : String := s!"⟨{f.w}, {tag f.tag}, {list (f.pre.map toString)}⟩"

def lin (l : Lin) : String :=
  let pair (p : Nat × Nat) : String := s!"({p.1}, {hex p.2})"
  let eq : Nat × Eqn → String
    | (m, .defn r) => s!"({hex m}, .defn {r})"
    | (m, .const r) => s!"({hex m}, .const {r})"
    | (m, .mulc r) => s!"({hex m}, .mulc {r})"
  s!"⟨{l.w}, ⟨{hex l.form.c0}, {list (l.form.terms.map pair)}⟩, {hex l.bound}, {l.same}, " ++
    s!"{list (l.pre.map fun p => s!"({p.1}, {p.2})")}, {list (l.eqs.map eq)}⟩"

def entry : Entry → String
  | .node f => s!".node {fact f}"
  | .lin l => s!".lin {lin l}"

def segText (w : Seg) : String := s!"⟨{place w.place}, {w.len}, {tag w.tag}, {w.start}⟩"

end Tarn.Kernel.Gen

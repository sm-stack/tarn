/- Text format of ordered word nodes, stack states and arithmetic facts.
   Control, including loops and calls, belongs to the ordered graph. -/
import Tarn.Tx.Graph

namespace Tarn.Kernel.OrderedText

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

  | .wvar j => s!".wvar {j}"
  | _ => "(unsupported ordered word node)"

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

def segText (w : Seg) : String := s!"⟨{place w.place}, {w.len}, {tag w.tag}, {w.start}⟩"

def state (s : CState) : String :=
  let mem := s.mem.map segText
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
  | "K" :: mask :: j :: table => do return .pick (table.map hexNat) (← mask.toNat?) (← j.toNat?)
  | name :: args => (opNamed name).bind fun o => (args.mapM String.toNat?).map (.op o)
  | [] => none

def parseEntry (line : String) : Option Entry :=
  match line.splitOn "|" with
  | [claim, pre] => do
    let pre ← (words pre).mapM String.toNat?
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

/-- One ordered graph has a single fact stream. Effect edges and
    branch conditions are checked by the block checker. -/
def parseFacts (text : String) : Except String (List Entry) := do
  let mut entries := #[]
  for line in text.splitOn "\n" do
    match words line with
    | [] | "O" :: _ | "Q" :: _ => continue
    | _ =>
      let some row := parseEntry line | throw s!"invalid ordered fact {line}"
      entries := entries.push row
  return entries.toList

private def set {α : Type} : Nat → Trie α → Nat → α → Trie α
  | 0, t, _, _ => t
  | fuel + 1, t, i, a =>
    let (v, l, r) := match t with
      | .nil => (none, .nil, .nil)
      | .node v l r => (v, l, r)
    if i = 0 then .node (some a) l r
    else if i % 2 = 1 then .node v (set fuel l (i / 2) a) r
    else .node v l (set fuel r (i / 2 - 1) a)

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

end Tarn.Kernel.OrderedText

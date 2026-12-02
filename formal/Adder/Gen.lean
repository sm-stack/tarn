/-
Writes the Lean file that states and proves a check: the tries the checker
reads, the checker states between segments, and one `decide` per segment.

Nothing here is trusted. The file it writes is checked by Lean's kernel, so a
mistake here can only make that file fail to build. It runs the checker itself
to find the states, so they cannot drift from what the checker computes.
-/
import Adder.Build
import Adder.Check

namespace Adder.Gen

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

def ofList {α : Type} (l : List α) : Trie α :=
  (l.foldl (fun (acc : Trie α × Nat) a => (set 64 acc.1 acc.2 a, acc.2 + 1)) (.nil, 0)).1

/-- Every instruction from offset 0 up to `limit` or the first bytes that are
    not one, and the offset reached. -/
def tableOf (code : List Nat) (limit : Nat := code.length) : Trie (Instr × Nat) × Nat :=
  go code.length 0 code .nil
where
  go : Nat → Nat → List Nat → Trie (Instr × Nat) → Trie (Instr × Nat) × Nat
    | 0, pc, _, t => (t, pc)
    | fuel + 1, pc, rest, t =>
      if limit ≤ pc then (t, pc)
      else
        match decode rest with
        | some (i, len) => go fuel (pc + len) (drop len rest) (set 64 t pc (i, len))
        | none => (t, pc)

/-- The context a check of `code` against kernel `k` runs in. -/
def context (k : K (List V)) (code : List Nat) : Ctx :=
  let c := compile k
  let (table, stop) := tableOf code
  ⟨ofList c.nodes, c.nodes.length, table, stop, code, c.outs⟩

/-- A run of the checker, cut every `size` steps. -/
structure Segment where
  steps : Nat
  start : CState
  /-- The state reached, or nothing for the segment that ends in RETURN. -/
  stop : Option CState
  witness : List Nat

inductive Cut where
  | at (steps : Nat) (s : CState) (w : List Nat)
  | done (steps : Nat)
  | fail (steps : Nat) (s : CState)

/-- Up to `n` steps from `s`. -/
def advance (c : Ctx) : Nat → Nat → CState → List Nat → Cut
  | 0, taken, s, w => .at taken s w
  | n + 1, taken, s, w =>
    match cstep c s w with
    | .next s' w' => advance c n (taken + 1) s' w'
    | .done => .done (taken + 1)
    | .fail => .fail taken s

def segments (c : Ctx) (size : Nat) (witness : List Nat) : Except String (List Segment) :=
  go 100000 0 ⟨0, [], []⟩ witness []
where
  go : Nat → Nat → CState → List Nat → List Segment → Except String (List Segment)
    | 0, _, _, _, _ => .error "the check did not finish in 100000 segments"
    | fuel + 1, total, s, w, acc =>
      match advance c size 0 s w with
      | .at n s' w' => go fuel (total + n) s' w' (⟨n, s, some s', w.take (w.length - w'.length)⟩ :: acc)
      | .done n => .ok (⟨n, s, none, w⟩ :: acc).reverse
      | .fail n bad => .error s!"the checker refuses step {total + n}, at code offset {bad.pc}"

/-! ### Printing Lean -/

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def node : Node → String
  | .input off => s!".input {off}"
  | .const c => s!".const {hex c}"
  | .add x y => s!".add {x} {y}"
  | .mul x y => s!".mul {x} {y}"
  | .var j => s!".var {j}"
  | .ite c x y => s!".ite {c} {x} {y}"
  | .loop b count init j => s!".loop {b} {count} [{", ".intercalate (init.map toString)}] {j}"

def instr : Instr → String
  | .add => ".add" | .addmod => ".addmod" | .mulmod => ".mulmod" | .lt => ".lt"
  | .cdload => ".cdload" | .pop => ".pop" | .mload => ".mload" | .mstore => ".mstore"
  | .codecopy => ".codecopy" | .jump => ".jump" | .jumpi => ".jumpi" | .jumpdest => ".jumpdest"
  | .ret => ".ret"
  | .push v => s!".push {hex v}"
  | .dup j => s!".dup {j}"
  | .swap j => s!".swap {j}"

def trie {α : Type} (item : α → String) : Trie α → String
  | .nil => ".nil"
  | .node v l r =>
    let value := match v with
      | some a => s!"(some ({item a}))"
      | none => "none"
    s!"(.node {value} {trie item l} {trie item r})"

def tag : Tag → String
  | .lit c => s!".lit {hex c}"
  | .val id bound => s!".val {id} {hex bound}"
  | .word off => s!".word {off}"
  | .exact k => s!".exact {k}"
  | .pos k => s!".pos {k}"
  | .pred k => s!".pred {k}"

def list (items : List String) : String := "[" ++ ", ".intercalate items ++ "]"

def state (s : CState) : String :=
  let mem := s.mem.map fun (off, t) => s!"({off}, {tag t})"
  s!"⟨{s.pc}, {list (s.tags.map tag)}, {list mem}⟩"

/-- Numbers, a few per line. -/
def numbers (ns : List Nat) : String :=
  let rec rows : Nat → List Nat → List String
    | 0, _ => []
    | _, [] => []
    | fuel + 1, l => ("  " ++ ", ".intercalate ((l.take 20).map toString)) :: rows fuel (l.drop 20)
  "[\n" ++ ",\n".intercalate (rows ns.length ns) ++ "]"

def fromHex (text : String) : List Nat :=
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0
  let rec pairs : List Char → List Nat
    | a :: b :: rest => (digit a * 16 + digit b) :: pairs rest
    | _ => []
  pairs (text.toList.filter Char.isAlphanum)

/-- What a generated file needs to name the kernel it is about. -/
structure Target where
  /-- Lean term for the kernel, such as `Poseidon2.permute`. -/
  kernel : String
  /-- Modules the file imports to see that term. -/
  imports : List String
  /-- Namespace the file's declarations go in. -/
  namespace_ : String

def header (t : Target) (extra : List String) : String :=
  "/- Generated by `Adder.Gen`. Do not edit. -/\n" ++
    "".intercalate ((["Adder.Sound"] ++ t.imports ++ extra).map (s!"import {·}\n")) ++
    s!"\nopen Adder\n\nnamespace {t.namespace_}\n\n"

/-- The definitions every check of this code shares: bytes, tries, context. -/
def contextDefs (t : Target) (c : Ctx) (code : String) : String :=
  let codeHex := String.ofList (code.toList.filter Char.isAlphanum)
  s!"/-- Bytecode length in bytes. -/\ndef codeLen : Nat := {c.code.length}\n\n" ++
  s!"/-- The bytecode as one big-endian number. -/\ndef codeNat : Nat :=\n  0x{codeHex}\n\n" ++
  "/-- The deployed bytes. Irreducible so that only the kernel ever expands them. -/\n" ++
  "@[irreducible] def code : List Nat := bytesOf codeLen codeNat\n\n" ++
  s!"/-- The kernel's nodes by position. -/\ndef graphT : Trie Node :=\n  {trie node c.graph}\n\n" ++
  "/-- The instruction at each code offset, with its length. -/\n" ++
  s!"def tableT : Trie (Instr × Nat) :=\n  {trie (fun (i, len) => s!"{instr i}, {len}") c.table}\n\n" ++
  s!"abbrev ctx : Ctx := ⟨graphT, {c.nodes}, tableT, {c.stop}, code, {list (c.outs.map toString)}⟩\n\n" ++
  s!"theorem graph_ok : graphOk (compile {t.kernel}).nodes ctx.graph ctx.nodes = true := by decide +kernel\n\n" ++
  s!"theorem table_ok : tableOk ctx.table ctx.stop ctx.code 0 0 = true := by decide +kernel\n\n" ++
  s!"theorem outs_ok : ctx.outs = (compile {t.kernel}).outs := by decide +kernel\n\n" ++
  "theorem code_ok : ctx.code = code := rfl\n\n" ++
  s!"theorem ctx_ok : CtxOk (compile {t.kernel}).nodes ctx := ⟨graph_ok, table_ok⟩\n\n"

/-- The whole artifact file: context, one theorem per segment, and `returns`. -/
def artifact (k : K (List V)) (t : Target) (size : Nat) (codeHex : String) (witness : List Nat) :
    Except String String := do
  let c := context k (fromHex codeHex)
  let segs ← segments c size witness
  let mut out := header t [] ++ contextDefs t c codeHex
  let mut defs := ""
  let mut proofs := ""
  let mut chain := ""
  let mut close := ""
  let mut i := 0
  for seg in segs do
    defs := defs ++ s!"def s{i} : CState := {state seg.start}\n\n"
    defs := defs ++ s!"def w{i} : List Nat := {numbers seg.witness}\n\n"
    match seg.stop with
    | some _ =>
      proofs := proofs ++ s!"theorem seg{i} : segOk ctx {seg.steps} s{i} s{i + 1} w{i} = true := by decide +kernel\n\n"
      chain := chain ++ s!"  seg_sound ctx_ok hcd seg{i} h{i} fun _ h{i + 1} =>\n"
    | none =>
      proofs := proofs ++ s!"theorem seg{i} : lastOk ctx {seg.steps} s{i} w{i} = true := by decide +kernel\n\n"
      close := s!"  last_sound ctx_ok hcd seg{i} h{i}\n"
    i := i + 1
  out := out ++ defs ++ proofs
  let total := segs.foldl (· + ·.steps) 0
  let graph := s!"(compile {t.kernel}).nodes"
  let loops := s!"(loopsOf cd (compile {t.kernel}).bodies)"
  out := out ++ s!"/-- The chain of segments: {segs.length} of them, {total} steps. -/\n"
  out := out ++ "theorem run (cd : Calldata) (hcd : ∀ o, cd o < W) :\n"
  out := out ++ s!"    Returns cd ctx.code (ctx.outs.map (den cd {loops} noEnv {graph})) :=\n"
  out := out ++ s!"  have h0 := start_ok cd {loops} noEnv {graph}\n"
  out := out ++ chain ++ close ++ "\n"
  out := out ++ "/-- On every calldata the code returns the kernel's outputs. -/\n"
  out := out ++ "theorem returns (cd : Calldata) (hcd : ∀ o, cd o < W) :\n"
  out := out ++ s!"    Returns cd code ((compile {t.kernel}).outs.map (den cd {loops} noEnv {graph})) := by\n"
  out := out ++ "  have h := run cd hcd\n  rw [outs_ok, code_ok] at h\n  exact h\n\n"
  return out ++ s!"end {t.namespace_}\n"

/-! ### Tampering -/

def toHex (bytes : List Nat) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList (bytes.flatMap fun b => [digit (b / 16), digit (b % 16)])

/-- A corrupted copy of an artifact. -/
structure Mutant where
  what : String
  code : List Nat
  witness : List Nat

/-- Offset of the first instruction `p` picks, with the instruction and its length. -/
def findInstr (code : List Nat) (p : Instr → Bool) (skip : Nat := 0) : Option (Nat × Instr × Nat) :=
  go code.length 0 code skip
where
  go : Nat → Nat → List Nat → Nat → Option (Nat × Instr × Nat)
    | 0, _, _, _ => none
    | fuel + 1, pc, rest, skip =>
      match decode rest with
      | some (i, len) =>
        if p i then
          match skip with
          | 0 => some (pc, i, len)
          | s + 1 => go fuel (pc + len) (drop len rest) s
        else go fuel (pc + len) (drop len rest) skip
      | none => none

/-- One-step corruptions, each of a different kind. -/
def mutants (code witness : List Nat) : List Mutant :=
  let flip (at_ : Nat) (f : Nat → Nat) : List Nat := code.set at_ (f (code.getD at_ 0))
  let wide (i : Instr) : Bool := match i with
    | .push v => 2 ^ 248 ≤ v
    | _ => false
  let isDup (i : Instr) : Bool := match i with
    | .dup _ => true
    | _ => false
  let swap := (List.range witness.length).find? fun i => witness.getD i 0 != witness.getD 0 0
  -- The first wide PUSH is the modulus; the second is a constant of the kernel.
  (match findInstr code wide 1 with
    | some (pc, _, len) => [⟨"one bit of a constant", flip (pc + len - 1) (· ^^^ 1), witness⟩]
    | none => []) ++
  (match findInstr code isDup with
    | some (pc, _, _) => [⟨"a DUP reaching one slot further", flip pc (fun op => if op < 0x8f then op + 1 else op - 1), witness⟩]
    | none => []) ++
  (match findInstr code (· == .addmod) with
    | some (pc, _, _) => [⟨"an ADDMOD turned into MULMOD", flip pc (fun _ => 0x09), witness⟩]
    | none => []) ++
  (match findInstr code (· == .jumpi) with
    | some (pc, _, _) => [⟨"a loop that jumps one byte past its JUMPDEST", flip (pc - 1) (· + 1), witness⟩]
    | none => []) ++
  (match swap with
    | some i => [⟨"two witness entries exchanged", code, (witness.set 0 (witness.getD i 0)).set i (witness.getD 0 0)⟩]
    | none => [])

/-- Where the checker refuses: the step count that reaches the refusal, and
    the highest code offset visited. Nothing if it accepts. -/
def refusal (c : Ctx) (witness : List Nat) : Option (Nat × Nat) :=
  go 1000000 0 0 ⟨0, [], []⟩ witness
where
  go : Nat → Nat → Nat → CState → List Nat → Option (Nat × Nat)
    | 0, _, _, _, _ => none
    | fuel + 1, steps, top, s, w =>
      match cstep c s w with
      | .next s' w' => go fuel (steps + 1) (max top s.pc) s' w'
      | .done => none
      | .fail => some (steps + 1, max top s.pc)

/-- A file stating that the checker refuses each mutant. Each gets an honest
    instruction table, checked as far as the run goes, so that the refusal is
    the checker's and not a bad table's. `artifact` is the namespace of the
    artifact file, whose graph is reused. -/
def tamper (k : K (List V)) (t : Target) (artifact : String) (codeHex : String) (witness : List Nat) :
    Except String String := do
  let code := fromHex codeHex
  let mut out := header t []
  let mut j := 0
  for m in mutants code witness do
    let full := context k m.code
    let some (steps, top) := refusal full m.witness
      | throw s!"the checker accepts a corrupted artifact: {m.what}"
    let (table, stop) := tableOf m.code (top + 34)
    let wit := list ((m.witness.take steps).map toString)
    out := out ++ s!"/-! Refused: {m.what}. -/\n\n"
    out := out ++ s!"@[irreducible] def code{j} : List Nat := bytesOf {m.code.length} 0x{toHex m.code}\n\n"
    out := out ++ s!"def table{j} : Trie (Instr × Nat) :=\n  {trie (fun (i, len) => s!"{instr i}, {len}") table}\n\n"
    out := out ++ s!"abbrev ctx{j} : Ctx := ⟨{artifact}.ctx.graph, {artifact}.ctx.nodes, table{j}, {stop}, code{j}, {artifact}.ctx.outs⟩\n\n"
    out := out ++ s!"example : tableOk ctx{j}.table ctx{j}.stop ctx{j}.code 0 0 = true := by decide +kernel\n\n"
    out := out ++ s!"example : refused ctx{j} {steps} ⟨0, [], []⟩ {wit} = true := by decide +kernel\n\n"
    j := j + 1
  return out ++ s!"end {t.namespace_}\n"

/-- From a file that names the kernel:
    `lake env lean --run <file> artifact <namespace> <code.hex> <code.wit> <out.lean>`
    `lake env lean --run <file> tamper <namespace> <artifact module> <code.hex> <code.wit> <out.lean>` -/
def main (k : K (List V)) (kernel : String) (imports : List String) (args : List String) : IO UInt32 := do
  let numbers (file : String) : IO (List Nat) := do
    return ((← IO.FS.readFile file).splitOn " ").filterMap
      fun word => (String.ofList (word.toList.filter Char.isDigit)).toNat?
  let finish (outFile : String) (result : Except String String) : IO UInt32 :=
    match result with
    | .ok text => do
      IO.FS.writeFile outFile text
      return 0
    | .error why => do
      IO.eprintln why
      return 1
  match args with
  | ["artifact", namespace_, hexFile, witFile, outFile] =>
    finish outFile (artifact k ⟨kernel, imports, namespace_⟩ 400 (← IO.FS.readFile hexFile) (← numbers witFile))
  | ["tamper", namespace_, module, hexFile, witFile, outFile] =>
    finish outFile (tamper k ⟨kernel, imports ++ [module], namespace_⟩ module (← IO.FS.readFile hexFile) (← numbers witFile))
  | _ =>
    IO.eprintln "usage: artifact <namespace> <code.hex> <code.wit> <out.lean> | tamper <namespace> <artifact module> <code.hex> <code.wit> <out.lean>"
    return 1

end Adder.Gen

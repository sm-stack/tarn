/-
Writes the Lean file that states and proves a check: the tries the checker
reads, the checker states between segments, and one `decide` per segment.

Nothing here is trusted. The file it writes is checked by Lean's kernel, so a
mistake here can only make that file fail to build. It runs the checker itself
to find the states, so they cannot drift from what the checker computes.
-/
import Lean.Data.Json
import Tarn.Proof.Build
import Tarn.Check
import Tarn.Proof.Refine
import Tarn.Proof.Rewrite
import Tarn.Proof.Loop
import Tarn.Proof.Call
import Tarn.Proof.Aside
import Tarn.Surface.DynamicReturn
import Tarn.Surface.RawReturn

import Tarn.Proof.ArrLoop

namespace Tarn.Kernel.Simplify
variable {μ i j n p : Nat} {cd : Call} {L L' : Loops} {a : Body} {bs : List Body}
  {ir : List Node} {t c : Cert} {ws : List Nat}

/-- Substitution for one scalar leaf. No argument may be read from
    the caller environment by accident. -/
def independent : Node → Bool
  | .var .. | .wvar .. | .pick .. | .avar .. => false
  | _ => true

def cloned (c : Cert) (ws : List Nat) (i : Nat) : Bool :=
  match get c.src i with
  | none => false
  | some (.wvar j) => decide (j < ws.length ∧ c.atN i = nth ws j)
  | some x => independent x && decide (x.arefs = [] ∧ get c.dst (c.atN i) = some (x.sent c.atN c.atN))

def Cloned (c : Cert) (ws : List Nat) (lo hi : Nat) :=
  ∀ i, lo ≤ i → i < hi → cloned c ws i = true

theorem Cloned.join {l m r} (x : Cloned c ws l m) (y : Cloned c ws m r) : Cloned c ws l r :=
  fun i a b => if h : i < m then x i a h else y i (by omega) b

theorem clonedRange {lo len} (ok : (List.range' lo len).all (cloned c ws) = true) :
    Cloned c ws lo (lo+len) :=
  fun i a b => List.all_eq_true.mp ok i (List.mem_range'_1.mpr ⟨a,b⟩)

theorem cloneDen {g : List Node} {env : Env}
    (hg : CtxOk g c.src) (hd : CtxOk ir c.dst) (ok : Cloned c ws 0 n) (hi : i < n) :
    den μ cd L env ir (c.atN i) =
      den μ cd L (callEnv (stateAt μ cd L env ir ws [])) g i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have h := ok i (Nat.zero_le _) hi
    unfold cloned at h
    split at h
    · cases h
    · rename_i k hk
      obtain ⟨lt,eq⟩ := of_decide_eq_true h
      rw [eq, den_wvar _ _ _ _ _ (ctx_node hg (lookup hk).1)]
      exact (nth_map_at _ ws k lt).symm
    · rename_i x _ hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hr := (lookup hx).2
      simp only [Node.readsB, Bool.and_eq_true] at hr
      let inner := callEnv (stateAt μ cd L env ir ws [])
      have hw : ∀ k, k ∈ x.wrefs → den μ cd L env ir (c.atN k) = den μ cd L inner g k := by
        intro k hk
        have l := allBelowB_mem _ hr.1 k hk
        exact ih k l (by omega)
      have eq := evalNode_sent μ cd L env (fa := c.atN)
        (a := (eval μ cd L env ir).2) (a' := (eval μ cd L inner g).2)
        (v := (eval μ cd L env ir).1) (v' := (eval μ cd L inner g).1)
        (fw := c.atN) x hw (by simp [h.2.1])
      rw [den_eq _ _ _ _ _ _ _ (ctx_node hd (lookup h.2.2).1) (readsB_sound _ (lookup h.2.2).2),
          den_eq _ _ _ _ _ _ _ (ctx_node hg (lookup hx).1) (readsB_sound _ (lookup hx).2), eq]
      have e := h.1
      cases x <;> first | rfl | cases e

def scalarResult : Node → Bool
  | .input .. | .const .. | .add .. | .mul .. | .ite .. | .neg .. | .word .. | .read ..
  | .size | .value | .keccak .. | .hash .. | .num .. | .ofWord .. | .op .. | .wvar .. => true
  | _ => false

theorem Sync.inlineCall (h : Sync [] (loopsBelow μ cd bs n) L') (hd : CtxOk ir t.dst)
    (hx : renamed t i = some (.call j ws [] (.word p)))
    (ha : bodyAt bs j = some a) (lt : j < n) (e : a.nodes.all (earlier j) = true)
    (req : a.requires = []) (hg : CtxOk a.nodes c.src) (dst : c.dst = t.dst)
    (ok : Cloned c ws 0 c.src.nodes) (hp : p < a.next.length)
    (hb : nth a.next p < c.src.nodes) (out : t.atN i = c.atN (nth a.next p))
    (tail : ((get t.dst (t.atN i)).map scalarResult) = some true) :
    Span μ cd (loopsBelow μ cd bs n) L' ir t i (i+1) := by
  apply site hx
  intro env
  obtain ⟨x,hx',hs⟩ := Option.map_eq_some_iff.mp tail
  have rest : (atNode μ cd L' env ir (t.atN i)).1.2 = [] ∧
      (atNode μ cd L' env ir (t.atN i)).2 = none := by
    rw [expose hd hx']
    cases x <;> first | exact ⟨rfl,rfl⟩ | cases hs
  simp only [result, evalNode, failureAt, acalledBelow_at μ cd ha n lt, applied,
    req, firstFailure, outOf, Ended.words, Ended.failure, nth_map_at _ _ _ hp]
  refine Prod.ext (Prod.ext ?_ rest.1) rest.2
  change den μ cd L' env ir (t.atN i) = _
  rw [out, cloneDen (c := c) hg (dst.symm ▸ hd) ok hb]
  unfold den
  rw [liftEval h (Nat.le_of_lt lt) e]
  rfl

-- Rebuilding and dropping [0,lo) for every gap is quadratic in the
-- number of sites. Check exactly the untouched interval instead.
theorem Sync.copyRange {skip} (h : Sync skip L L') (hd : CtxOk ir t.dst) (lo hi : Nat)
    (ok : (List.range' lo (hi-lo)).all (copied skip t) = true) :
    Span μ cd L L' ir t lo hi := by
  intro env i a b
  have e := List.all_eq_true.mp ok i (List.mem_range'_1.mpr ⟨a, by omega⟩)
  unfold copied at e
  split at e
  · cases e
  · rename_i x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact ⟨x,hx,(expose hd e.2).trans (h.one _ _ _ e.1)⟩

end Tarn.Kernel.Simplify

namespace Tarn.Kernel.Gen

/-- `why` with the place it speaks of, for `src/site.rs`: unit 0 is the entry
    and unit b+1 is body b, both as the copy numbers them. The place written
    first is the innermost and stays, and takes a unit where it has none. -/
def atSite (why : String) (unit node pc : Option Nat := none) : String :=
  let tag := "TARN_SITE unit="
  let number (x : Option Nat) := (x.map toString).getD "?"
  if why.contains tag then why.replace s!"{tag}? " s!"{tag}{number unit} " else
  let site := s!"{tag}{number unit} node={number node} pc={number pc}: "
  if why.startsWith "TARN_TRIAL_DIAG:" then why.replace "\"detail\":\"" s!"\"detail\":\"{site}" else site ++ why

/-- Trial failures cross a process boundary. Keep the most specific diagnostic
    when a driver adds context. A segment is identified by its start PC. -/
def trialError (stage rule detail : String) (node segment : Option Nat := none)
    (expected := false) : String :=
  if detail.startsWith "TARN_TRIAL_DIAG:" then detail else
  let detail := if node.isSome || segment.isSome then atSite detail none node segment else detail
  "TARN_TRIAL_DIAG:" ++ (Lean.Json.mkObj [
    ("kind", .str (if expected then "expected" else "internal")),
    ("stage", .str stage), ("rule", .str rule), ("node", Lean.toJson node),
    ("segment", Lean.toJson segment), ("detail", .str detail)]).compress

/-- A field that `trialError` put in an error, if it wrote it. -/
def trialField (why name : String) : Option String :=
  ((Lean.Json.parse (why.replace "TARN_TRIAL_DIAG:" "")).bind (·.getObjValAs? String name)).toOption

/-! The checker takes a loop and a call over words alone. `Gen` reads and
    writes them under their names in `Lang.lean`. -/

@[match_pattern] abbrev rloop (b count : Nat) (init : List Nat) (j : Nat) : Node := .loop b count init [] (.res j)
@[match_pattern] abbrev wloop (b count : Nat) (init : List Nat) (j : Nat) : Node := .loop b count init [] (.word j)
@[match_pattern] abbrev rcall (f : Nat) (args : List Nat) (j : Nat) : Node := .call f args [] (.res j)
@[match_pattern] abbrev wcall (f : Nat) (args : List Nat) (j : Nat) : Node := .call f args [] (.word j)

/-- A kernel as `Gen` holds one: nodes of `Kernel.lean`, the requirements
    as `Lang.lean` has them, a node and the bytes to revert with. -/
structure Compiled where
  nodes : List Node
  outs : List Nat
  bodies : List Body
  requires : List (Nat × List Nat)
  modulus : Nat := P

/-- A kernel of `Lang.lean`, its nodes and bodies sent to `Kernel.lean`. -/
def sourceOf (c : Tarn.Compiled) : Compiled := ⟨c.nodes.map upNode, c.outs, c.bodies.map upBody, c.requires, c.modulus⟩

/-- The source kernel a file is about: as `Gen` computes with it, as the
    checker's `asked` takes it, and whether it was read from a function.
    One written with `Build` is of `Lang.lean` and reaches `Kernel.lean`
    through `Bridge.lean`; one read from a function is of `Kernel.lean`
    already, and its file names nothing of `Bridge.lean`. -/
structure Src where
  c : Compiled
  full : Kernel.Compiled
  read : Bool

def Src.ofBuild (k : K (List V)) : Src := ⟨sourceOf (compile k), up (compile k), false⟩

def Src.ofRead (c : Kernel.Compiled) : Src := ⟨⟨c.nodes, c.outs, c.bodies, downReqs c.requires, c.modulus⟩, c, true⟩

/-- What `Gen.main` takes for a kernel: either kind. -/
class Source (α : Type) where
  src : α → Src

instance : Source (K (List V)) := ⟨Src.ofBuild⟩

instance : Source Kernel.Compiled := ⟨Src.ofRead⟩

instance : Coe (K (List V)) Src := ⟨Src.ofBuild⟩

instance : Coe Kernel.Compiled Src := ⟨Src.ofRead⟩

/-- How a file names the source kernel and its parts in `Kernel.lean`'s
    terms: `reqs` is its requirements as pairs, as `reqsOk` takes them. -/
structure Names where
  term : String
  bodies : String
  nodes : String
  reqs : String
  read : Bool

def Src.names (s : Src) (kernel : String) : Names :=
  if s.read then ⟨kernel, s!"{kernel}.bodies", s!"{kernel}.nodes", s!"(downReqs {kernel}.requires)", true⟩
  else
    let term := s!"(compile {kernel})"
    ⟨term, s!"({term}.bodies.map upBody)", s!"({term}.nodes.map upNode)", s!"{term}.requires", false⟩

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
def advance (μ : Nat) (c : Ctx) : Nat → Nat → CState → List Nat → Cut
  | 0, taken, s, w => .at taken s w
  | n + 1, taken, s, w =>
    match cstep μ c s w with
    | .next s' w' => advance μ c n (taken + 1) s' w'
    | .done => .done (taken + 1)
    | .fail => .fail taken s

def segments (μ : Nat) (c : Ctx) (size : Nat) (witness : List Nat) : Except String (List Segment) :=
  go 100000 0 ⟨0, [], []⟩ witness []
where
  go : Nat → Nat → CState → List Nat → List Segment → Except String (List Segment)
    | 0, _, _, _, _ => .error "the check did not finish in 100000 segments"
    | fuel + 1, total, s, w, acc =>
      match advance μ c size 0 s w with
      | .at n s' w' => go fuel (total + n) s' w' (⟨n, s, some s', w.take (w.length - w'.length)⟩ :: acc)
      | .done n => .ok (⟨n, s, none, w⟩ :: acc).reverse
      | .fail n bad => .error (atSite s!"the checker refuses step {total + n}" (pc := bad.pc))

/-! ### Printing Lean -/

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

def instr : Instr → String
  | .add => ".add" | .sub => ".sub" | .mod => ".mod" | .addmod => ".addmod" | .mulmod => ".mulmod"
  | .mul => ".mul" | .div => ".div" | .or => ".or" | .xor => ".xor" | .not => ".not" | .clz => ".clz"
  | .sdiv => ".sdiv" | .smod => ".smod" | .slt => ".slt" | .sar => ".sar" | .exp => ".exp"
  | .lt => ".lt" | .eq => ".eq" | .iszero => ".iszero" | .and => ".and" | .shl => ".shl" | .shr => ".shr"
  | .cdload => ".cdload"
  | .cdsize => ".cdsize"
  | .callvalue => ".callvalue"
  | .keccak => ".keccak" | .pop => ".pop" | .mload => ".mload" | .mstore => ".mstore"
  | .byte => ".byte" | .mstore8 => ".mstore8" | .cdcopy => ".cdcopy"
  | .staticcall => ".staticcall"
  | .gt => ".gt" | .sgt => ".sgt" | .mcopy => ".mcopy" | .extcodecopy => ".extcodecopy"
  | .codecopy => ".codecopy" | .jump => ".jump" | .jumpi => ".jumpi" | .jumpdest => ".jumpdest"
  | .ret => ".ret" | .revert => ".revert"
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

-- A subtree is named only when keeping both children inline would
-- exceed the budget. References cost no constructor applications.
def trieDef {α : Type} (split : Bool) (name ty : String) (item : α → String)
    (t : Trie α) : String :=
  let root := s!"noncomputable def {name} : Trie {ty} :=\n  "
  if !split then root ++ trie item t ++ "\n\n" else
  let (defs, _, body) := render t 1
  -- Small trees keep private children in the same declaration group.
  -- Sharded trees need public names across module boundaries.
  let defs := if defs.utf8ByteSize + body.utf8ByteSize < 56000 then
      (defs.replace "noncomputable def " "private noncomputable def ").replace "\n\n" "\n"
    else defs
  defs ++ root ++ body ++ "\n\n"
where
  render : Trie α → Nat → String × Nat × String
    | .nil, _ => ("", 0, ".nil")
    | .node v l r, i =>
      let (ld, ln, left) := render l (2*i)
      let (rd, rn, right) := render r (2*i+1)
      let value := (v.map fun a => s!"(some ({item a}))").getD "none"
      if ln + rn < 512 && left.utf8ByteSize + right.utf8ByteSize + value.utf8ByteSize < 56000 then
        (ld ++ rd, ln + rn + 1, s!"(.node {value} {left} {right})")
      else
        let child (j : Nat) (n : Nat) (body : String) :=
          if n == 0 then ("", body) else
          let ref := s!"{name}_sub{j}"
          (s!"noncomputable def {ref} : Trie {ty} :=\n  {body}\n\n", ref)
        let (a,x) := child (2*i) ln left
        let (b,y) := child (2*i+1) rn right
        (ld ++ rd ++ a ++ b, 1, s!"(.node {value} {x} {y})")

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
  "/- Generated by `Tarn.Gen`. Do not edit. -/\n" ++
    "".intercalate ((["Tarn.Proof.Loop"] ++ t.imports ++ extra).map (s!"import {·}\n")) ++
    -- Nothing here is run: Lean's kernel evaluates it. Compiling the tries
    -- of a large kernel overflows the compiler.
    s!"\nopen Tarn hiding Body Compiled Env Loops Node ReadsBelow Step applied bodyAt bodyAt_lt callEnv calledBelow_at calledOf_at den den_add den_call den_const den_eq den_hash den_input den_ite den_keccak den_loop den_mul den_neg den_num den_ofWord den_op den_pick den_read den_size den_value den_var den_wcall den_wloop den_word den_wvar eval evalFrom evalFrom_at evalFrom_prefix evalNode evalNode_congr graphOk graph_node holds_get loopEnv loopsBelow loopsBelow_at loopsOf loopsOf_at noEnv noLoops nodeAt nodeAt_lt outcomeOf turn turns\nopen Tarn.Kernel\n\nnamespace {t.namespace_}\n\nnoncomputable section\n\n"

/-- The modulus a file's checks compute with, as a number of its own: the
    kernel evaluates the checks with a literal, never with the source. -/
def modulusDef (μ : Nat) : String :=
  s!"/-- The modulus the checks below compute with. -/\nabbrev μ : Nat := {μ}\n\n"

/-- What a kernel's modulus must be for a theorem about it: above 0, which
    `modulo` after a node does not leave it, and a word. -/
def modulusOk (μ : Nat) (kernel : String) : Except String Unit :=
  if μ == 0 then
    throw s!"the modulus of {kernel} is 0: `modulo` comes before any node, and names a number above 0"
  else if μ ≥ W then throw s!"the modulus of {kernel} is not below 2^256"
  else pure ()

/-- The same, that the proofs may use it as a modulus, and that it is the
    modulus of the source kernel: the final theorem is stated with the
    kernel's own and rewritten with `modulus_ok`. -/
def modulusDefs (μ : Nat) (source : String) : String :=
  modulusDef μ ++ "instance : Modulus μ := ⟨by decide, by decide⟩\n\n" ++
    s!"theorem modulus_ok : {source}.modulus = μ := by decide +kernel\n\n"

/-- A list of bytes as Lean text. -/
def bytes (data : List Nat) : String := list (data.map hex)

/-- The requirements as Lean text. -/
def requirements (reqs : List (Nat × List Nat)) : String :=
  list (reqs.map fun (r, data) => s!"({r}, {bytes data})")

/-! ### Through a kernel of words

The optimizer writes the kernel of words its code was laid out from, in
the graph text; the entries that say what its nodes stand for, one a line
and numbered from 0, as `<node> lit <hex> |`, `<node> word <offset> |`,
`<node> val <source node> <hex bound> | <entries>`,
`<node> is <source node> | <entries>` or, for a sum of source nodes,
`<node> lin <same> | <entry>:<source node> ... | <hex times>:<d, c or m>:<source node> ...`,
whose sum and bound the generator computes with the checker; then `O` and
`Q` lines with the entries about the outputs and the requirements; and the
node each arithmetic instruction computes. The file then holds two checks: the code against the
kernel of words (the lower check), and that kernel against the source (the
upper check, `Refine.lean`). -/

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

/-- A requirement from the graph text: `node` or `node:hex`. -/
def parseRequire (word : String) : Option (Nat × List Nat) :=
  match word.splitOn ":" with
  | [r] => r.toNat?.map (·, [])
  | [r, data] => r.toNat?.map (·, fromHex data)
  | _ => none

/-- What a kernel asks, from the graph text: a requirement, `ran:<loop
    node>` or `ranif:<node>:<loop node>`. -/
def parseAsk (word : String) : Option Req :=
  match word.splitOn ":" with
  | ["ran", x] => x.toNat?.map .ran
  | ["ranif", c, x] => do return .ranIf (← c.toNat?) (← x.toNat?)
  | r :: data :: args => do return .nonzero (← r.toNat?) (fromHex data) (← args.mapM String.toNat?)
  | _ => (parseRequire word).map fun (r, data) => .nonzero r data []

/-- Whether a list asks only that nodes are not zero. -/
def plainAsks (asks : List Req) : Bool := upReqs (downReqs asks) == asks

/-- Whether a body asks nothing and names no node that stops it. -/
def _root_.Tarn.Kernel.Body.isPlain (b : Body) : Bool := b.requires.isEmpty && b.stop.isNone

/-- A kernel of words from its graph text: its nodes, its outputs, what it
    asks and, before them, its loop bodies: `B`, a body's nodes, `N` and
    the nodes of its next state; before `N`, for a body that asks or
    stops, `Q` with its requirements and `stop` with the node that says a
    turn is the last. -/
def parseWords (text : String) :
    Except String (List Node × List Nat × List Req × List Body) := do
  let mut nodes : List Node := []
  let mut outs : List Nat := []
  let mut asks : List Req := []
  let mut bodies : List Body := []
  let mut inBody := false
  let mut reqs : List (Nat × List Nat) := []
  let mut stop : Option Nat := none
  for line in (text.splitOn "\n").filter (· ≠ "") do
    if line = "B" then
      if !nodes.isEmpty then throw "a loop body after the kernel's nodes"
      inBody := true
    else if line.startsWith "N" then
      let next := (words line).filterMap String.toNat?
      bodies := bodies ++ [if reqs.isEmpty && stop.isNone then .plain nodes next else .ends nodes next reqs stop]
      nodes := []
      reqs := []
      stop := none
      inBody := false
    else if line.startsWith "O" then
      outs := (words line).filterMap String.toNat?
    else if line.startsWith "Q" then
      if inBody then reqs := ((words line).drop 1).filterMap parseRequire
      else asks := ((words line).drop 1).filterMap parseAsk
    else if line.startsWith "stop" then
      stop := ((words line).drop 1).head?.bind String.toNat?
    else
      match parseNode line with
      | some nd => nodes := nodes ++ [nd]
      | none => throw s!"not a node of a kernel of words: {line}"
  return (nodes, outs, asks, bodies)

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

/-- What the two checks share: the kernel of words and the source, each with
    its context, and the facts. -/
structure Lowered where
  nodes : List Node
  outs : List Nat
  reqs : List (Nat × List Nat)
  facts : List Entry
  /-- The entries about the outputs and about the requirements. -/
  outFacts : List Nat
  reqFacts : List Nat
  /-- What the kernel of words asks, where it asks of a loop that it did
      not fail: `reqs` is then the requirements among them. And the facts
      about each thing asked. -/
  asks : List Req := []
  askFacts : List (List Nat) := []
  /-- The context of the code against the kernel of words. -/
  low : Ctx
  /-- The context of the source kernel, for the facts' tags. -/
  src : Ctx
  /-- The loop bodies of the kernel of words, and the certificate of each. -/
  bodies : List Body
  bodyFacts : List BodyFacts
  /-- The bounds of each loop's state, for the facts about the kernel. -/
  frame : Frame

/-- What `lowered` says of a source kernel before it checks anything: one
    with a run that can fail and no requirement asking about it has no
    checked meaning. A kernel of `Lang.lean` sent here by `up` always
    passes; the refusal is met by a kernel written in this language
    (`tests/meaning`). -/
def asked (k : Kernel.Compiled) : Except String Unit :=
  if k.asksAll then pure ()
  else throw "the source kernel has a run that can fail and no requirement asking about it (asksAll)"

def lowered (μ : Nat) (k : Src) (code : List Nat) (irText factsText : String) : Except String Lowered := do
  let (nodes, outs, asks, bodies) ← parseWords irText
  let reqs := downReqs asks
  let certificate ← parseFacts factsText
  let (table, stop) := tableOf code
  let source := k.c
  asked k.full
  if bodies.length ≠ certificate.bodies.length ∨
      certificate.bodies.any (fun cert => source.bodies.length ≤ cert.src) then
    throw "the loop bodies of the kernel of words do not each stand for a body of the source"
  let alone (nodes : List Node) : Ctx := ⟨ofList nodes, nodes.length, .nil, 0, [], []⟩
  let (low, src) : Ctx × Ctx := (⟨ofList nodes, nodes.length, table, stop, code, outs⟩, alone source.nodes)
  let bodyFacts ← (bodies.zip certificate.bodies).mapM fun (body, cert) => do
    let some srcBody := bodyAt source.bodies cert.src | throw s!"the source has no loop body {cert.src}"
    return { cert with facts := ← fillSums μ (alone srcBody.nodes) (alone body.nodes) cert.facts }
  -- A function keeps no state as a loop: its bounds are those of `fns`.
  let fns := (bodyFacts.zip (List.range bodyFacts.length)).filterMap fun (cert, b) =>
    cert.out.map fun out => (b, cert.inv, out, cert.src)
  let entries ← fillSums μ src low certificate.entries
  -- Of a loop asked about, the facts are those of the fact about its
  -- first node: its count, then what it starts from.
  let ranFacts (x : Nat) : Except String (List Nat) :=
    match entries.findSome? fun
      | .node f => if f.w = x then some f.pre else none
      | _ => none with
    | some pre => pure pre
    | none => throw (atSite "no fact about this node, a loop the kernel asks about" (node := x))
  let askFacts ← if plainAsks asks then pure [] else
    if asks.length ≠ certificate.asks.length then throw "the facts about what the kernel asks are not one for each"
    else (asks.zip certificate.asks).mapM fun (ask, word) =>
      match ask, word.splitOn ":" with
      | .ran x, _ => ranFacts x
      | .ranIf _ x, [_, k] => do return (k.toNat?.getD 0) :: (← ranFacts x)
      | _, _ => pure [word.toNat?.getD 0]
  return ⟨nodes, outs, reqs, entries, certificate.outs, certificate.reqs,
    if plainAsks asks then [] else asks, askFacts, low, src,
    bodies, bodyFacts, ⟨[], bodyFacts.map (fun cert => (if cert.out.isSome then [] else cert.inv, cert.src)), fns⟩⟩

/-- Whether a body names another: a loop or a call. -/
def namesBodies (nodes : List Node) : Bool :=
  nodes.any fun
    | .loop .. | .call .. => true
    | _ => false

/-- The bounds the facts of body `b` start from: its own, and, where it
    names other bodies, those of the bodies before it that stand for a
    body of the source before its own. -/
def Lowered.bodyFrame (l : Lowered) (b : Nat) (body : Body) (cert : BodyFacts) : Frame :=
  if namesBodies body.nodes then
    ⟨cert.inv, invsSeen cert.src (l.frame.invs.take b), fnsSeen cert.src (fnsBelow b l.frame.fns)⟩
  else ⟨cert.inv, [], []⟩

/-- A body as a term, its nodes and next state by name: `.plain`, or
    `.ends` with what it asks and the node that stops it. -/
def bodyText (nodes next : String) (b : Body) : String :=
  if b.isPlain then s!".plain {nodes} {next}"
  else s!".ends {nodes} {next} {requirements (downReqs b.requires)} {match b.stop with | some s => s!"(some {s})" | none => "none"}"

/-- What a kernel asks, as a term. -/
def asksText (asks : List Req) : String :=
  list (asks.map fun
    | .nonzero r data args => s!".nonzero {r} {bytes data} {list (args.map toString)}"
    | .ran x => s!".ran {x}"
    | .ranIf c x => s!".ranIf {c} {x}")

/-- A context for nodes alone: of a source kernel, or of a loop body. -/
def bare (nodes : List Node) : Ctx := ⟨ofList nodes, nodes.length, .nil, 0, [], []⟩

/-! ### The source before sharing

A sidecar supplies only the proposed nodes and position map. Rebuild
every end from the original. Use the loop counter bound only where
the local check actually needs it, and check all entries to such bodies. -/

structure Rewritten where
  kernel : Kernel.Compiled
  defs : String
  mutants : String

def rewriteFile (hexFile : String) : IO String := do
  let path := (System.FilePath.mk hexFile).withExtension "rewrite"
  if ← path.pathExists then IO.FS.readFile path else return ""

def indexed {α : Type} (l : List α) : List (α × Nat) := l.zip (List.range l.length)

/-- Change a premise of an actual rewrite, retaining the proposed answer.
    Try one example of each kind, checked again in the tamper file. -/
def rewriteMutants (u : Nat) (a : Body) (t : Simplify.Cert) (ls : List Nat)
    (r : Option Nat) (counter : String) : String := Id.run do
  let mut out := ""
  let mut seen := []
  for (x,i) in indexed a.nodes do
    let n := x.sent t.atN t.atN
    let w := t.atN i
    if t.dst.node w == some n then continue
    let cert := s!"rwCert{u}"
    let emit (why bad : String) :=
      s!"/-! Refused: rewrite {why}. -/\nexample : Simplify.check {bad} rwBound {counter} {i} = false := by decide +kernel\n\n"
    if out.isEmpty then
      let j := t.dst.nodes
      out := emit "to a missing node" s!"⟨{cert}.src, {cert}.dst, Tarn.Kernel.Gen.set 64 {cert}.map {i} {j}⟩"
    let mut edits : List (String × Nat × Node) := []
    match n with
    | .loop .. | .call .. =>
      match t.dst.node w with
      | some (.loop _ _ _ args _) | some (.call _ _ args _) =>
        edits := args.map fun a => ("with an unrelated array argument", a, .num 0)
      | _ => pure ()
    | .aset .. =>
      if let some (.aset a _ _) := t.dst.node w then
        edits := [("with a different snapshot initializer", a, .num 0)]
    | .aget .. | .alen .. =>
      if let some (.ite test yes no) := t.dst.node w then
        edits := [("with reversed array alternatives",w,.ite test no yes)]
      if let some (.num k) := t.dst.node w then
        let why := if n matches .aget .. then "with a wrong folded entry" else "with a wrong folded length"
        edits := [(why,w,.num (k+1))]
    | .op .and [_,m] =>
      if let .op .and [p,_] := x then
        if let some k := Simplify.lit t.dst m then
          let why := "with a wrong mask"
          if !seen.contains why then
            for j in [:i] do
              if let some l := Simplify.lit t.dst (t.atN j) then
                if l == k then continue
                let wrong := Node.op .and [p,j]
                let src := { t.src with graph := set 64 t.src.graph i wrong }
                unless Simplify.check { t with src } ls r i do
                  let bad := s!"⟨⟨Tarn.Kernel.Gen.set 64 {cert}.src.graph {i} ({node wrong}), {src.nodes}, .nil, 0, [], []⟩, {cert}.dst, {cert}.map⟩"
                  out := out ++ emit why bad
                  seen := why :: seen
                  break
    | .op .shr [s,p] =>
      if let some (.op .or [lo,hi]) := t.dst.node p then
        if let some d := Simplify.lit t.dst s then
          if d < 256 then
            let other := if Simplify.clear t.dst lo d (Simplify.mask 256) then lo else hi
            edits := [("dropping an overlapping OR operand",other,.num (2^d))]
    | .op .addmod [p,q,m] | .op .mulmod [p,q,m] =>
      for y in [p,q] do
        if let some (.op .mod [v,k]) := t.dst.node y then
          if k == m && v != k then edits := [("across different moduli",y,.op .mod [v,v])]
    | _ => pure ()
    for (why,j,replacement) in edits do
      if seen.contains why then continue
      let dst := { t.dst with graph := set 64 t.dst.graph j replacement }
      unless Simplify.check { t with dst } ls r i do
        seen := why :: seen
        let bad := s!"⟨{cert}.src, ⟨Tarn.Kernel.Gen.set 64 {cert}.dst.graph {j} ({node replacement}), {dst.nodes}, .nil, 0, [], []⟩, {cert}.map⟩"
        out := out ++ emit why bad
  return out

private structure LoopEdit where
  index : Nat
  mode : Nat
  count : Nat
  states : List (List Nat × List Nat)

private def splitState (xs : List String) : Except String (List Nat × List Nat) := do
  let (w,a) := xs.span (· != "|")
  let some ws := w.mapM String.toNat? | throw "bad word state"
  let some ar := (a.drop 1).mapM String.toNat? | throw "bad array state"
  return (ws,ar)

private def loopNums (xs : List Nat) := list (xs.map toString)

private def openEquation (name args : String) (expr : Bool → String) : String :=
  let pars := s!"(m : Nat) (cd : Call) {args}"
  let rules := ["step","next","st","block","output"].filterMap fun op =>
    if (expr true).contains s!"Simplify.Fast.{op} f " then some s!"Simplify.Fast.{op}Real" else none
  s!"kernel_rfl {name}Open : ∀ (f : Simplify.Fast.Ops) {pars}, {expr true}\n" ++
  s!"theorem {name} : ∀ {pars}, {expr false} := by\n" ++
  s!"  have eq := {name}Open Simplify.Fast.real\n" ++
  s!"  simp only [{String.intercalate ", " rules}] at eq\n  exact eq\n\n"

/-- Only the one-turn identities use kernel conversion. The induction over
    turns and the transport through surrounding loops use shared lemmas. -/
private def siteText (pre : String) (u : Nat) (t : Simplify.Cert) (e : LoopEdit) : Except String (String × String) := do
  let i := e.index
  if e.mode == 5 then
    let some (.call j ws [] (.word p)) := Simplify.renamed t i | throw "expected scalar call"
    let key := s!"{pre}clone{u}_{e.count}"
    let cert := s!"{pre}exCert{u}"
    let mut defs := ""
    if e.count == i then
      let [(ids,[])] := e.states | throw "missing substitution"
      defs := trieDef true (key ++ "Map") "Nat" toString (ofList ids)
      defs := defs ++ s!"noncomputable def {key} : Simplify.Cert := ⟨{pre}leaf{j}, {cert}.dst, {key}Map⟩\n\n"
      let mut proof := ""
      for lo in [0:ids.length:100] do
        let len := min 100 (ids.length-lo)
        let name := s!"{key}Part{lo}"
        defs := defs ++ s!"theorem {name} : (List.range' {lo} {len}).all (Simplify.cloned {key} {loopNums ws}) = true := by decide +kernel\n\n"
        let part := s!"(Simplify.clonedRange {name})"
        proof := if lo == 0 then part else s!"(Simplify.Cloned.join {proof} {part})"
      defs := defs ++ s!"theorem {key}Ok : Simplify.Cloned {key} {loopNums ws} 0 {ids.length} := {proof}\n\n"
    let args := s!"(t := {cert}) (i := {i}) (j := {j}) (ws := {loopNums ws}) (p := {p}) (c := {key}) (a := {pre}exOld{j+1})"
    return (defs, s!"(h.inlineCall {args} hd (by decide +kernel) a{i} (by decide) (by decide +kernel) (by decide +kernel) {pre}leaf{j}Ok rfl {key}Ok (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))")
  if e.mode == 6 then
    let some (.hash xs cuts) := Simplify.renamed t i | throw "expected source hash"
    let some (.hash ys _) := Simplify.get t.dst (t.atN i) | throw "expected target hash"
    let cs := list (cuts.map fun (off,len) => s!"({off},{len})")
    let args := s!"(t := {pre}exCert{u}) (i := {i}) (xs := {loopNums xs}) (ys := {loopNums ys}) (cs := {cs})"
    return ("", s!"(Simplify.prefixSite {args} hd (by decide +kernel) (by decide +kernel) (by decide +kernel))")
  let some (.loop j c ws ar o) := Simplify.renamed t i | throw "expected loop site"
  let key := s!"{pre}ex{u}_{i}"
  let ir := s!"{pre}exNew{u}.nodes"
  let arrays := if e.mode == 7 then "" else s!" (ar := {loopNums ar})"
  let args := s!"(t := {pre}exCert{u}) (i := {i}) (j := {j}) (c := {c}) (ws := {loopNums ws}){arrays} (a := {pre}exOld{j+1})"
  let byK := "(by decide +kernel)"
  let binders := "(L : Loops) (env : Env)"
  let state (v : List Nat × List Nat) (sym : Bool) :=
    let fn := if sym then "Simplify.Fast.st f" else "Simplify.stateAt"
    s!"({fn} m cd L env {ir} {loopNums v.1} {loopNums v.2})"
  let step (sym : Bool) := if sym then "Simplify.Fast.step f" else "turn"
  let mut defs := ""
  let out := match o with
    | .word p => s!"(.word {p})"
    | .arr p => s!"(.arr {p})"
    | .res p => s!"(.res {p})"
  if e.mode == 1 then
    let mut last := state (ws,ar)
    let mut proof := ""
    for (v,d) in indexed e.states do
      let next := state v
      defs := defs ++ openEquation s!"{key}s{d}" binders fun sym =>
        s!"{step sym} m cd L {pre}exOld{j+1} {e.count-d} {last sym} = .go {next sym}"
      proof := proof ++ s!"Simplify.unrollLoop ({key}s{d} _ _ _ env) <| "
      last := next
    defs := defs ++ openEquation s!"{key}out" binders fun sym =>
      let fn := if sym then "Simplify.Fast.output f" else "Simplify.atNode"
      s!"{fn} m cd L env {ir} {t.atN i} = (outOf m (.done {last sym}) {out}, none)"
    defs := defs ++ s!"theorem {key}steps (m : Nat) (cd : Call) (L : Loops) (env : Env) : turns m cd L {pre}exOld{j+1} {e.count} {state (ws,ar) false} = .done {last false} :=\n  {proof}rfl\n\n"
    return (defs, s!"(h.full {args} (o := {out}) (r := {e.count}) hd {byK} {byK} a{i} {byK} {byK} {byK} (fun env => {(last false).replace " cd L " " cd _L "}) ({key}steps m cd _L) ({key}out m cd _L))")
  let some (.loop _ d vs ..) := Simplify.get t.dst (t.atN i) | throw "missing target loop"
  let args := args ++ s!" (b := {pre}exNew{j+1})"
  if e.mode == 7 then
    unless ar.isEmpty && ws.length ≥ 3 do throw "expected scalar stride state"
    let seed := s!"{key}State"
    let mid := (List.range (ws.length - 3)).map fun d => s!"nth xs {d+2}"
    defs := defs ++ s!"noncomputable def {seed} (xs : List Nat) (h p z : Nat) : St := ⟨{list (["h","p"] ++ mid ++ ["z"])},[]⟩\n\n"
    for (tag,v) in [("base",ws),("start",vs)] do
      defs := defs ++ openEquation (key ++ tag) binders fun sym =>
        let xs := s!"{state (ws,[]) sym}.words"
        let z := s!"nth {state ([c],[]) sym}.words 0"
        let p := s!"nth {xs} 1"
        let add := if sym then "f.op" else "Op.eval"
        let ptr := if tag == "base" then p else s!"{add} .add [{p},0]"
        s!"{state (v,[]) sym} = {seed} {xs} (nth {xs} 0) ({ptr}) ({z})"
    for tag in ["old","new"] do
      defs := defs ++ openEquation (key ++ tag) "(A B : Loops) (xs : List Nat) (h p z r : Nat)" fun sym =>
        let op := if sym then "f.op" else "Op.eval"
        let ptr := s!"{op} .add [p,{op} .mul [{e.count},{op} .sub [z,r]]]"
        let old := s!"({seed} xs h p z)"
        let f := if sym then "Simplify.Fast.next f" else "Simplify.advance"
        let y := s!"nth ({f} m cd A {pre}exOld{j+1} r {old}).words 0"
        let (frame,input,next) := if tag == "old" then (s!"A {pre}exOld{j+1}",old,"p")
          else (s!"B {pre}exNew{j+1}",s!"({seed} xs h ({ptr}) z)",s!"({op} .add [{ptr},{e.count}])")
        s!"{step sym} m cd {frame} r {input} = .go ({seed} xs ({y}) {next} z)"
    -- GenArr locally marks den irreducible. Expose its singleton state projection.
    return (defs,s!"(Simplify.stride {args} (vs := {loopNums vs}) (k := {e.count}) hd {byK} {byK} a{i} {byK} {byK} {seed} (fun _ _ _ _ => rfl) (fun l e => by unfold den; exact ⟨{key}base m cd l e, {key}start m cd l e⟩) (fun a b xs h p z r => ⟨{key}old m cd a b xs h p z r, {key}new m cd a b xs h p z r⟩))")
  if e.mode == 3 then
    let .arr p := o | throw "expected array result"
    for (tag,l,b,words) in [("a","A","Old",ws),("b","B","New",vs)] do
      let pars := if tag == "a" then "(L A : Loops)" else "(L A B : Loops)"
      defs := defs ++ openEquation (key ++ tag) (pars ++ " (env : Env) (x : Nat) (xs : List (List Nat))") fun sym =>
        let f := if sym then "Simplify.Fast.next f" else "Simplify.advance"
        let v := state (words,[]) sym
        let ys := s!"({f} m cd A {pre}exOld{j+1} x ⟨{state (ws,[]) sym}.words,xs⟩).arrs"
        s!"{step sym} m cd {l} {pre}ex{b}{j+1} x ⟨{v}.words,xs⟩ = .go ⟨{v}.words,{ys}⟩"
    return (defs,s!"(Simplify.hoist {args} (vs := {loopNums vs}) (p := {p}) hd {byK} {byK} a{i} {byK} {byK} (fun l a b e x xs => ⟨{key}a m cd l a e x xs, {key}b m cd l a b e x xs⟩))")
  let k := e.mode
  unless k == 2 || k == 4 do throw "bad grouping"
  defs := defs ++ openEquation (key ++ "step") "(A B : Loops) (x : Nat) (s : St)" fun sym =>
    let rhs := if sym then s!"Simplify.Fast.block f m cd A {pre}exOld{j+1} x {k} s {k}"
      else s!"Simplify.group m cd A {pre}exOld{j+1} (x*{k}) s {k}"
    s!"{step sym} m cd B {pre}exNew{j+1} x s = .go ({rhs})"
  return (defs,s!"(Simplify.chunk {args} (o := {out}) (k := {k}) (r := {e.count/k}) (d := {d}) hd {byK} {byK} {byK} {byK} a{i} {byK} {byK} {byK} {byK} {byK} ({key}step m cd _ _))")

private def expandText (pre : String) (k : Kernel.Compiled) (term : String) (parse : String → Option Node)
    (print : Node → String) (text : String) : Except String (Kernel.Compiled × String × String) := do
  let src := (Simplify.top k :: k.bodies).toArray
  let mut dst := src
  let mut edits : List (Nat × Simplify.Cert × List LoopEdit) := []
  let mut skip := []
  let mut lines := (text.splitOn "\n").filter (· != "")
  for _ in [:src.size] do
    if lines.isEmpty then break
    let tag :: id :: args := words (lines.headD "") | throw "bad expansion"
    if tag == "MAP" then break
    let some u := id.toNat? | throw "bad expansion id"
    let some a := src[u]? | throw "unknown body"
    lines := lines.drop 1
    let (body,rest) := lines.span (fun l => words l != ["O"])
    lines := rest.drop 1
    let nodes ← (body.filter fun l => !l.startsWith "P ").mapM fun line =>
      match parse line with
      | some x => pure x
      | none => throw s!"bad expansion node: {line}"
    if tag == "BODY" then
      let (w,ar) ← splitState args
      dst := dst.set! u ⟨nodes,w,ar,[],none⟩
      skip := (u-1) :: skip
      continue
    unless tag == "EDIT" do throw "unknown expansion"
    let some ids := args.mapM String.toNat? | throw "bad expansion map"
    let t : Simplify.Cert := ⟨bare a.nodes,bare nodes,ofList ids⟩
    let f := t.atN
    let asks := a.requires.map fun
      | .nonzero x d xs => Req.nonzero (f x) d (xs.map f)
      | .ran x => .ran (f x)
      | .ranIf c x => .ranIf (f c) (f x)
    dst := dst.set! u ⟨nodes,a.next.map f,a.anext.map f,asks,a.stop.map f⟩
    let mut sites := #[]
    for _ in [:a.nodes.length] do
      let ["SITE",i,m,n] := words (lines.headD "") | break
      let (some i,some m,some n) := (i.toNat?,m.toNat?,n.toNat?) | throw "bad loop edit"
      lines := lines.drop 1
      let (ss,rest) := lines.span (·.startsWith "STATE ")
      lines := rest
      let states ← ss.mapM fun l => splitState ((words l).drop 1)
      sites := sites.push (LoopEdit.mk i m n states)
    edits := (u,t,sites.toList) :: edits
  let some root := dst[0]? | throw "missing expanded top"
  let bodies := dst.toList.drop 1
  let expanded : Kernel.Compiled := ⟨root.nodes,root.next,bodies,root.requires,k.modulus⟩
  let mut defs := "set_option Elab.async false\nset_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n\n"
  let mut names := []
  for (a,u) in indexed src.toList do
    let some b := dst[u]? | throw "missing unit"
    for (x,tag) in [(a,"Old"),(b,"New")] do
      if tag == "New" && a == b then
        defs := defs ++ s!"noncomputable def {pre}exNew{u} := {pre}exOld{u}\n\n"
      else
        let stop := match x.stop with | none => "none" | some s => s!"some {s}"
        defs := defs ++ s!"noncomputable def {pre}ex{tag}{u} : Body := ⟨{list (x.nodes.map print)}, {loopNums x.next}, {loopNums x.anext}, {asksText x.requires}, {stop}⟩\n\n"
    if u > 0 then names := names ++ [s!"{pre}exNew{u}"]
  defs := defs ++ s!"noncomputable def {pre}expanded : Tarn.Kernel.Compiled := ⟨{pre}exNew0.nodes, {pre}exNew0.next, {list names}, {pre}exNew0.requires, {k.modulus}⟩\nnoncomputable def {pre}skipped : List Nat := {loopNums skip}\n\n"
  let mut leaves := #[]
  for (_,t,sites) in edits do
    for e in sites do
      if e.mode == 5 then
        let some (.call j ..) := Simplify.renamed t e.index | throw "bad call"
        if leaves.contains j then continue
        leaves := leaves.push j
        let some b := src[j+1]? | throw "missing callee"
        let key := s!"{pre}leaf{j}"
        defs := defs ++ trieDef true (key ++ "Nodes") "Node" print (ofList b.nodes)
        defs := defs ++ s!"noncomputable def {key} : Ctx := ⟨{key}Nodes, {b.nodes.length}, .nil, 0, [], []⟩\n\n"
        defs := defs ++ s!"theorem {key}Ok : CtxOk {pre}exOld{j+1}.nodes {key} := ⟨by decide +kernel, by decide⟩\n\n"
  let mut steps := s!"  have h0 := Simplify.syncZero {pre}skipped {term}.modulus cd {term}.bodies {pre}expanded.bodies\n"
  for u in (List.range bodies.length |>.map (·+1)) ++ [0] do
    let level := if u == 0 then bodies.length else u-1
    let mut pr := s!"h{level}.same (a := {pre}exOld{u}) (by decide +kernel)"
    if u != 0 && skip.contains (u-1) then
      pr := "by contradiction"
    else if let some (_,t,sites) := edits.find? (·.1 == u) then
      let ctx (name : String) (c : Ctx) := s!"⟨{pre}{name}{u}, {c.nodes}, .nil, 0, [], []⟩"
      defs := defs ++ trieDef true s!"{pre}exSrc{u}" "Node" print t.src.graph
        ++ trieDef true s!"{pre}exDst{u}" "Node" print t.dst.graph
        ++ trieDef true s!"{pre}exMap{u}" "Nat" toString t.map
      defs := defs ++ s!"noncomputable def {pre}exCert{u} : Simplify.Cert := ⟨{ctx "exSrc" t.src},{ctx "exDst" t.dst},{pre}exMap{u}⟩\n\n"
      let mut proof := ""
      let mut part := ""
      let mut start := 0
      let mut lo : Nat := 0
      let mut params := ""
      let mut passed := ""
      let add (s x : String) := if s == "" then x else s!"(Simplify.Span.join {s} {x})"
      let backend := sites.all (fun e => e.mode == 5 || e.mode == 6)
      let copy := if backend then "copyRange" else "copies"
      let old := s!"(loopsBelow m cd bs {level})"
      let new := s!"(loopsBelow m cd {pre}expanded.bodies {level})"
      for site in sites.map some ++ [none] do
        let hi : Nat := (site.map (·.index)).getD t.src.nodes
        if lo < hi then part := add part s!"(h.{copy} hd {lo} {hi} (by decide +kernel))"
        lo := hi
        if let some e := site then
          let (more,p) ← siteText pre u t e
          defs := defs ++ more
          part := add part p
          if e.mode == 5 then
            let some (.call j ..) := Simplify.renamed t e.index | throw "bad call"
            params := params ++ s!"(a{hi} : bodyAt bs {j} = some {pre}exOld{j+1}) "
            passed := passed ++ s!" a{hi}"
          lo := hi+1
        if backend && part.utf8ByteSize ≥ 8192 then
          let name := s!"{pre}span{u}_{start}"
          defs := defs ++ s!"theorem {name} (m : Nat) (cd : Call) (bs : List Body) {params}(h : Simplify.Sync {pre}skipped {old} {new}) (hd : CtxOk {pre}exNew{u}.nodes {pre}exCert{u}.dst) : Simplify.Span m cd {old} {new} {pre}exNew{u}.nodes {pre}exCert{u} {start} {lo} :=\n  {part}\n\n"
          proof := add proof s!"({name} m cd bs{passed} h hd)"
          start := lo
          part := ""
          params := ""
          passed := ""
      unless part.isEmpty do proof := add proof part
      defs := defs ++ s!"theorem {pre}edit{u} (m : Nat) (cd : Call) (bs : List Body) "
      let mut args := ""
      for e in sites do
        if e.mode == 6 then continue
        let j ← match Simplify.renamed t e.index with
          | some (.loop j ..) | some (.call j ..) => pure j
          | _ => throw "bad site"
        defs := defs ++ s!"(a{e.index} : bodyAt bs {j} = some {pre}exOld{j+1}) "
        args := args ++ " (by decide +kernel)"
      defs := defs ++ s!"(h : Simplify.Sync {pre}skipped (loopsBelow m cd bs {level}) (loopsBelow m cd {pre}expanded.bodies {level})) : ∀ env, Simplify.runBody m cd (loopsBelow m cd {pre}expanded.bodies {level}) env {pre}exNew{u} = Simplify.runBody m cd (loopsBelow m cd bs {level}) env {pre}exOld{u} := by\n  let _L := loopsBelow m cd {pre}expanded.bodies {level}\n  have hd : CtxOk {pre}exNew{u}.nodes {pre}exCert{u}.dst := ⟨by decide +kernel, by decide⟩\n  exact Simplify.Span.run {proof} ⟨by decide +kernel, by decide⟩ (by decide +kernel)\n\n"
      pr := s!"{pre}edit{u} _ cd {term}.bodies{args} h{level}"
    if u > 0 then
      steps := steps ++ s!"  have h{u} := h{level}.add (a := {pre}exOld{u}) (b := {pre}exNew{u}) (by decide +kernel) (by decide +kernel) (fun _ => {pr})\n"
    else
      steps := steps ++ s!"  have eo : Simplify.top {term} = {pre}exOld0 := by decide +kernel\n  apply Simplify.soundOf cd (by decide +kernel)\n  rw [eo]\n  exact {pr} noEnv\n"
  defs := defs ++ s!"theorem {pre}expansion (cd : Call) : {pre}expanded.outcome cd = {term}.outcome cd ∧ {pre}expanded.denote cd = {term}.denote cd := by\n{steps}\n"
  return (expanded,defs,String.intercalate "\n" lines)

private def readMap (k : Kernel.Compiled) (term : String) (parse : String → Option Node)
    (print : Node → String) (text : String) : Except String (Option Rewritten) := do
  if text.isEmpty then return none
  let mut units := #[]
  let mut bounded := []
  let mut lines := (text.splitOn "\n").filter (· != "")
  for (a,u) in indexed (Simplify.top k :: k.bodies) do
    let "MAP" :: id :: ids := words (lines.headD "") | throw s!"expected MAP {u}"
    unless id.toNat? == some u && ids.length == a.nodes.length do throw s!"bad MAP {u} size"
    let some ns := ids.mapM String.toNat? | throw "bad node number in MAP"
    lines := lines.drop 1
    let mut edits := []
    if let "JOIN" :: ids := words (lines.headD "") then
      let some js := ids.mapM String.toNat? | throw "bad guard number in JOIN"
      edits := js
      lines := lines.drop 1
    let body := lines.takeWhile fun l => words l != ["O"]
    if body.length == lines.length then throw s!"unterminated rewrite unit {u}"
    lines := lines.drop (body.length + 1)
    let nodes ← (body.filter fun l => !l.startsWith "P ").mapM fun line =>
      match parse line with
      | some n => pure n
      | none => throw s!"unknown rewrite node: {line}"
    let t : Simplify.Cert := ⟨bare a.nodes, bare nodes, ofList ns⟩
    let f := t.atN
    let asks := a.requires.map fun
      | .nonzero x d xs => Req.nonzero (f x) d (xs.map f)
      | .ran x => .ran (f x)
      | .ranIf c x => .ranIf (f c) (f x)
    let b : Body := ⟨nodes, a.next.map f, a.anext.map f, Simplify.coalesce t.dst edits asks, a.stop.map f⟩
    if u > 0 && !Simplify.checks t [] none 0 ns.length then bounded := (u-1) :: bounded
    units := units.push (a,b,t,asks,edits)
  unless lines.isEmpty do throw "extra rewrite units"
  let mut defs := "set_option Elab.async false\nset_option maxRecDepth 8192\n\n"
  let mut mutants := ""
  let mut steps := s!"  have h0 := Simplify.initial rwBound {term}.modulus cd {term}.bodies intermediate.bodies\n"
  let mut bodies := []
  let mut names := []
  defs := defs ++ s!"noncomputable def rwBound : List Nat := {list (bounded.map toString)}\n\n"
  for ((a,b,t,asks,edits),u) in indexed units.toList do
    let r := if u == 0 then none else Simplify.boundAt bounded (u-1) a
    let counter := match r with | none => "none" | some j => s!"(some {j})"
    for (body,side) in [(a,"rwOld"),(b,"rwNew")] do
      let stop := match body.stop with | none => "none" | some j => s!"some {j}"
      defs := defs ++ s!"noncomputable def {side}{u} : Body :=\n  ⟨{list (body.nodes.map print)},\n   {list (body.next.map toString)}, {list (body.anext.map toString)}, {asksText body.requires}, {stop}⟩\n\n"
    let ctx (name : String) (c : Ctx) := s!"⟨{name}{u}, {c.nodes}, .nil, 0, [], []⟩"
    defs := defs ++ trieDef true s!"rwSrc{u}" "Node" print t.src.graph
      ++ trieDef true s!"rwDst{u}" "Node" print t.dst.graph
      ++ trieDef true s!"rwMap{u}" "Nat" toString t.map
    let src := ctx "rwSrc" t.src
    let dst := ctx "rwDst" t.dst
    defs := defs ++ s!"noncomputable def rwCert{u} : Simplify.Cert :=\n  ⟨{src}, {dst}, rwMap{u}⟩\n\n"
    let mut proof := ""
    let n := a.nodes.length
    for lo in [0:n+1:100] do
      if lo > 0 && lo == n then break
      let size := min 100 (n-lo)
      unless Simplify.checks t bounded r lo size do
        for i in [lo:lo+size] do
          unless Simplify.check t bounded r i do
            let op := (a.nodes[i]?.map fun x => print (x.sent t.atN t.atN)).getD "?"
            throw s!"rewrite {u}/{i}: {op} does not match {t.atN i}: {(t.dst.node (t.atN i) |>.map print).getD "?"}"
      let name := s!"rwPart{u}_{lo}"
      defs := defs ++ s!"theorem {name} : Simplify.checks rwCert{u} rwBound {counter} {lo} {size} = true := by decide +kernel\n\n"
      proof := if lo == 0 then s!"(Simplify.passed {name})" else s!"(Simplify.Passed.join {proof} (Simplify.passed {name}))"
    let plan := if edits.isEmpty then "" else s!" {asksText asks} {list (edits.map toString)}"
    defs := defs ++ s!"theorem converted{u} : Simplify.Converts rwBound {counter} rwOld{u} rwNew{u}{plan} :=\n  ⟨rwCert{u}, {n}, ⟨by decide +kernel, by decide⟩, ⟨by decide +kernel, by decide⟩, {proof}, by decide +kernel⟩\n\n"
    mutants := mutants ++ rewriteMutants u a t bounded r counter
    if u > 0 then
      bodies := bodies ++ [b]
      names := names ++ [s!"rwNew{u}"]
      steps := steps ++ s!"  have h{u} := h{u-1}.extend (a := rwOld{u}) (b := rwNew{u}) (by decide +kernel) (by decide +kernel) converted{u}\n"
  let some (_,top,_,_,_) := units[0]? | throw "missing top"
  let mid : Kernel.Compiled := ⟨top.nodes, top.next, bodies, top.requires, k.modulus⟩
  defs := defs ++ s!"noncomputable def intermediate : Tarn.Kernel.Compiled :=\n  ⟨rwNew0.nodes, rwNew0.next, {list names}, rwNew0.requires, {k.modulus}⟩\n\n"
  defs := defs ++ s!"theorem rewritten (cd : Call) : intermediate.outcome cd = {term}.outcome cd ∧ intermediate.denote cd = {term}.denote cd := by\n"
  defs := defs ++ steps ++ s!"  have e : Simplify.top {term} = rwOld0 := by decide +kernel\n  apply Simplify.sound (ls := rwBound) cd (by decide +kernel) h{bodies.length}\n  rw [e]\n  exact converted0\n\n"
  return some ⟨mid,defs,mutants⟩

def readRewrite (k : Kernel.Compiled) (term : String) (parse : String → Option Node)
    (print : Node → String) (text : String) : Except String (Option Rewritten) := do
  -- Compact repeated source expressions before comparing the open turns.
  if let [before,after] := text.splitOn "\nSTRIDE\n" then
    let some rw ← readMap k term parse print before | throw "missing scalar map"
    let (expanded,defs,rest) ← expandText "" rw.kernel "mappedKernel" parse print after
    unless rest.isEmpty do throw "extra stride records"
    let rename (s : String) := (s.replace "intermediate" "mappedKernel").replace "theorem rewritten " "theorem mapped "
    let link := s!"noncomputable def intermediate := expanded\n\ntheorem rewritten (cd : Call) : intermediate.outcome cd = {term}.outcome cd ∧ intermediate.denote cd = {term}.denote cd :=\n  ⟨(expansion cd).1.trans (mapped cd).1, (expansion cd).2.trans (mapped cd).2⟩\n\n"
    return some ⟨expanded,rename rw.defs ++ defs ++ link,rename rw.mutants⟩
  if !text.startsWith "EDIT " then return ← readMap k term parse print text
  -- Each pass is checked against its immediate input. Distinct declaration
  -- names let the module splitter place boundaries within either proof.
  let (src,name,first,text) ← match text.splitOn "\nTHEN\n" with
    | [one] => pure (k,term,"",one)
    | [one,two] => do
      let (mid,defs,rest) ← expandText "first_" k term parse print one
      unless rest.isEmpty do throw "extra first-pass records"
      pure (mid,"first_expanded",defs,two)
    | _ => throw "too many expansion passes"
  let (expanded,defs,rest) ← expandText "" src name parse print text
  let rw := (← readMap expanded "expanded" parse print rest).getD
    ⟨expanded, "noncomputable def intermediate := expanded\n\ntheorem rewritten (cd : Call) : intermediate.outcome cd = expanded.outcome cd ∧ intermediate.denote cd = expanded.denote cd := ⟨rfl,rfl⟩\n\n", ""⟩
  let proof (i : Nat) :=
    let e := s!"(mapped cd).{i}.trans (expansion cd).{i}"
    if first.isEmpty then e else s!"({e}).trans (first_expansion cd).{i}"
  let link := s!"theorem rewritten (cd : Call) : intermediate.outcome cd = {term}.outcome cd ∧ intermediate.denote cd = {term}.denote cd :=\n  ⟨{proof 1}, {proof 2}⟩\n\n"
  return some { rw with defs := first ++ defs ++ (rw.defs.replace "theorem rewritten " "theorem mapped ") ++ link }

/-- `Covered` for facts `0` to `n`, proved in pieces of 400 under `name`. -/
def coveredText (name frame src low T : String) (n : Nat) : String := Id.run do
  let pieces := (n + 399) / 400
  let mut out := ""
  for j in List.range pieces do
    let (lo, len) := (400 * j, min 400 (n - 400 * j))
    out := out ++ s!"theorem {name}{j} : Covered μ {frame} {src} {low} {T} {lo} {lo + len} :=\n"
    out := out ++ s!"  covered_of (lo := {lo}) (n := {len}) (by decide +kernel)\n\n"
  let all := (List.range pieces).foldr
    (fun j rest => if rest.isEmpty then s!"{name}{j}" else s!"({name}{j}.append {rest})") ""
  let all := if all.isEmpty then "fun _ _ h => absurd h (Nat.not_lt_zero _)" else all
  return out ++ s!"theorem {name}_ok : Covered μ {frame} {src} {low} {T} 0 {n} :=\n  {all}\n\n"

-- Bound the reduction needed for a single graph decision. In particular
-- the source graph can be much larger than the lowered graph.
private def graphProof (tree : Bool) (n : Nat) : String :=
  if tree && n > 8192 then
    s!"graphSplit _ _ _ {(n+1)/2} (by decide +kernel) (by decide +kernel) (by decide +kernel)"
  else "by decide +kernel"

/-- The text of the upper check: the source's context, the facts in pieces,
    and the pairing of outputs and of requirements; before them, each loop
    body with its own facts and the check of its next state. The generator
    first checks what the file will ask Lean to check. -/
def upper (μ : Nat) (k : Src) (l : Lowered) (source : Names) (tree := false) : Except String String := do
  let c := l.low
  let n := l.facts.length
  let factT := ofList l.facts
  let sourceBodies := k.c.bodies
  let mut out := "/-! The upper check: the kernel of words computes the source kernel. -/\n\n"
  let mut b := 0
  let numbers := List.range l.bodies.length
  let sources := l.bodyFacts.map (·.src)
  -- Where a body names another, its facts start from the kernel's bounds,
  -- which then come first.
  let nested := l.bodies.any (namesBodies ·.nodes)
  let invDef (b : Nat) (cert : BodyFacts) : String :=
    "/-- The bound of each component of the state at the head of every turn. -/\n" ++
    s!"noncomputable def inv{b} : List Nat := {list (cert.inv.map hex)}\n\n" ++
    (match cert.out with
      | some bounds => s!"/-- The bound of each result. -/\nnoncomputable def out{b} : List Nat := {list (bounds.map hex)}\n\n"
      | none => "")
  let invs := numbers.map fun b =>
    if ((l.bodyFacts[b]?).bind (·.out)).isSome then s!"([], {sources.getD b 0})" else s!"(inv{b}, {sources.getD b 0})"
  let fns := numbers.filterMap fun b =>
    ((l.bodyFacts[b]?).bind (·.out)).map fun _ => s!"({b}, inv{b}, out{b}, {sources.getD b 0})"
  let frameDef := "/-- The bounds of each loop body's state, and the source's body it stands for. -/\n" ++
    s!"noncomputable abbrev frame : Frame := ⟨[], {list invs}, {list fns}⟩\n\n"
  if nested then
    out := out ++ "".intercalate ((l.bodyFacts.zip numbers).map fun (cert, b) => invDef b cert) ++ frameDef
  for (low, cert) in l.bodies.zip l.bodyFacts do
    let some srcBody := bodyAt sourceBodies cert.src | throw s!"the source has no loop body {cert.src}"
    let (sc, lc, T, m) := (bare srcBody.nodes, bare low.nodes, ofList cert.facts, cert.facts.length)
    if !factsOk μ (l.bodyFrame b low cert) sc lc T 0 m then throw (atSite "the upper check refuses a fact of the loop" (unit := some (b + 1)))
    match cert.out with
    | none =>
      if !bodyOk μ sc T m cert.inv srcBody.next low.next cert.next then
        throw (atSite "the next state of the loop does not stand for the source's within its bounds" (unit := some (b + 1)))
    | some bounds =>
      if !fnOk μ sc T m bounds srcBody.next low.next cert.next then
        throw (atSite "the results of the function do not stand for the source's within their bounds" (unit := some (b + 1)))
    -- A body that asks or stops: its requirements and the node that stops
    -- it are the source's.
    let ends := !(low.isPlain && srcBody.isPlain)
    if ends then
      if !plainAsks srcBody.requires then throw s!"body {cert.src} of the source asks something that is no node required with fixed bytes"
      if cert.out.isSome then throw (atSite "the function asks or stops" (unit := some (b + 1)))
      if !endsOk μ sc T m (downReqs srcBody.requires) (downReqs low.requires) cert.reqs srcBody.stop low.stop cert.stop then
        throw (atSite "what the loop asks, or the node that stops it, is not exactly the source's" (unit := some (b + 1)))
    out := out ++ s!"/-! {if cert.out.isSome then "Function" else "Loop"} body {b} of the kernel of words, and body {cert.src} of the source. -/\n\n"
    out := out ++ s!"noncomputable def srcBody{b} : List Node := {list (srcBody.nodes.map node)}\n\n"
    out := out ++ s!"noncomputable def srcNext{b} : List Nat := {list (srcBody.next.map toString)}\n\n"
    let eq := s!"srcAt{b} : bodyAt {source.bodies} {cert.src} = some ({bodyText s!"srcBody{b}" s!"srcNext{b}" srcBody})"
    -- Compare long source lists by conversion, without constructing
    -- a structural equality decision for every node.
    out := out ++ if tree && srcBody.nodes.length > 512 then s!"kernel_rfl {eq}\n\n"
      else s!"theorem {eq} := by decide +kernel\n\n"
    out := out ++ trieDef tree s!"srcBodyT{b}" "Node" node sc.graph
    out := out ++ s!"abbrev srcB{b} : Ctx := ⟨srcBodyT{b}, {sc.nodes}, .nil, 0, [], []⟩\n\n"
    out := out ++ s!"theorem srcB{b}_ok : CtxOk srcBody{b} srcB{b} := ⟨{graphProof tree sc.nodes}, by decide⟩\n\n"
    out := out ++ trieDef tree s!"lowBodyT{b}" "Node" node lc.graph
    out := out ++ s!"abbrev lowB{b} : Ctx := ⟨lowBodyT{b}, {lc.nodes}, .nil, 0, [], []⟩\n\n"
    out := out ++ s!"theorem lowB{b}_ok : CtxOk lowBody{b} lowB{b} := ⟨{graphProof tree lc.nodes}, by decide⟩\n\n"
    if !nested then out := out ++ invDef b cert
    if namesBodies low.nodes then
      out := out ++ "/-- Its own bounds, and those of the bodies it may name. -/\n"
      out := out ++ s!"noncomputable abbrev frame{b} : Frame :=\n  ⟨inv{b}, invsSeen {cert.src} (frame.invs.take {b}), fnsSeen {cert.src} (fnsBelow {b} frame.fns)⟩\n\n"
    else
      out := out ++ s!"noncomputable abbrev frame{b} : Frame := ⟨inv{b}, [], []⟩\n\n"
    out := out ++ trieDef tree s!"bfactT{b}" "Entry" entry T
    out := out ++ coveredText s!"bfacts{b}_" s!"frame{b}" s!"srcB{b}" s!"lowB{b}" s!"bfactT{b}" m
    if cert.out.isSome then
      out := out ++ "/-- The results stand for the source's, within their bounds. -/\n"
      out := out ++ s!"theorem bnext{b} : fnOk μ srcB{b} bfactT{b} {m} out{b} srcNext{b} lowNext{b} "
    else
      out := out ++ "/-- The next state stands for the source's, within the same bounds. -/\n"
      out := out ++ s!"theorem bnext{b} : bodyOk μ srcB{b} bfactT{b} {m} inv{b} srcNext{b} lowNext{b} "
    out := out ++ s!"{list (cert.next.map toString)} = true := by\n  decide +kernel\n\n"
    if ends then
      let stop (s : Option Nat) : String := match s with
        | some s => s!"(some {s})"
        | none => "none"
      out := out ++ "/-- What it asks and the node that stops it are the source's. -/\n"
      out := out ++ s!"theorem bends{b} : endsOk μ srcB{b} bfactT{b} {m} {requirements (downReqs srcBody.requires)} {requirements (downReqs low.requires)} "
      out := out ++ s!"{list (cert.reqs.map toString)} {stop srcBody.stop} {stop low.stop} {list (cert.stop.map toString)} = true := by\n  decide +kernel\n\n"
    b := b + 1
  if !factsOk μ l.frame l.src c factT 0 n then throw "the upper check refuses a fact"
  if !outsOk μ l.src factT n k.c.outs l.outs l.outFacts then throw "an output is not exactly its source node"
  if l.asks.isEmpty then
    if !reqsOk μ l.src factT n k.c.requires l.reqs l.reqFacts then
      throw "a requirement is not exactly its source node, or reverts with other data"
  else if !asksOk μ l.frame l.src c factT n k.full.requires l.asks l.askFacts then
    throw "what the kernel of words asks is not what the source asks: a requirement that is not exactly its source node or reverts with other data, or a loop that does not stand for the source's"
  if !nested then out := out ++ frameDef
  if !l.bodies.isEmpty then
    let rels (n : Nat) := s!"Rels μ cd {source.bodies} lowBodies frame.invs frame.fns {n}"
    out := out ++ s!"theorem rels0 (cd : Call) : {rels 0} := Rels.zero _ _ _ _ _ _\n\n"
    for i in numbers do
      let src := sources.getD i 0
      -- What the body's own loops and calls mean in the two kernels.
      let inner := if ((l.bodies[i]?).map (namesBodies ·.nodes)).getD false then s!"(seen_rel {src} (rels{i} cd))"
        else "(LoopsRel.nil _ _)"
      let lowBody := (l.bodies[i]?).getD (.plain [] [])
      let srcBody := (bodyAt sourceBodies src).getD (.plain [] [])
      let ends := !(lowBody.isPlain && srcBody.isPlain)
      out := out ++ s!"theorem lowAt{i} : bodyAt lowBodies {i} = some ({bodyText s!"lowBody{i}" s!"lowNext{i}" lowBody}) := rfl\n\n"
      if ((l.bodyFacts[i]?).bind (·.out)).isSome then
        out := out ++ s!"/-- FUNCTION {i} of the kernel of words against body {src} of the source: on\n"
        out := out ++ "    arguments that are related within the bounds, as many as it takes,\n"
        out := out ++ "    related results. -/\n"
        out := out ++ s!"theorem fnRel{i} (cd : Call) :\n"
        out := out ++ s!"    FnRel μ cd (loopsBelow μ cd lowBodies {i}) (loopsBelow μ cd {source.bodies} {src}) inv{i} out{i}\n"
        out := out ++ s!"      (.plain lowBody{i} lowNext{i}) (.plain srcBody{i} srcNext{i}) :=\n"
        out := out ++ s!"  fn_rel (F := frame{i}) srcB{i}_ok lowB{i}_ok {inner} bfacts{i}__ok bnext{i}\n\n"
        out := out ++ s!"theorem rels{i + 1} (cd : Call) : {rels (i + 1)} :=\n"
        out := out ++ s!"  Rels.succ (rels{i} cd) (EntryRel.fn rfl rfl lowAt{i} srcAt{i} (fnRel{i} cd))\n\n"
      else
        out := out ++ s!"/-- Body {i} of the kernel of words against the source's, for any number of turns. -/\n"
        out := out ++ s!"theorem rels{i + 1} (cd : Call) : {rels (i + 1)} :=\n"
        out := out ++ s!"  Rels.succ (rels{i} cd) (EntryRel.loop rfl rfl lowAt{i} srcAt{i}\n"
        if ends then
          out := out ++ s!"    (body_ends (F := frame{i}) srcB{i}_ok lowB{i}_ok {inner} bfacts{i}__ok bnext{i} bends{i}))\n\n"
        else
          out := out ++ s!"    (body_rel (F := frame{i}) srcB{i}_ok lowB{i}_ok {inner} bfacts{i}__ok bnext{i}))\n\n"
    out := out ++ "/-- Each loop of the kernel of words against the source's. -/\n"
    out := out ++ "theorem loops (cd : Call) :\n"
    out := out ++ s!"    LoopsRel μ frame.invs frame.fns (loopsOf μ cd lowBodies) (loopsOf μ cd {source.bodies}) :=\n"
    out := out ++ s!"  loops_rel (rels{numbers.length} cd) rfl rfl (by decide +kernel)\n\n"
  out := out ++ trieDef tree "srcT" "Node" node l.src.graph
  out := out ++ s!"abbrev src : Ctx := ⟨srcT, {l.src.nodes}, .nil, 0, [], []⟩\n\n"
  out := out ++ s!"theorem src_ok : CtxOk {source.nodes} src := ⟨{graphProof tree l.src.nodes}, by decide⟩\n\n"
  out := out ++ "/-- What each node of the kernel of words stands for in the source. -/\n"
  out := out ++ trieDef tree "factT" "Entry" entry factT
  out := out ++ coveredText "facts" "frame" "src" "ctx" "factT" n
  out := out ++ s!"theorem outs_ok : outsOk μ src factT {n} {source.term}.outs ctx.outs {list (l.outFacts.map toString)} = true := by\n"
  out := out ++ "  decide +kernel\n\n"
  return out

/-- How the kernel of words is read, and the proof that its loops are the
    source's: nothing to say where it has none. -/
def Lowered.sem (l : Lowered) : String :=
  if l.bodies.isEmpty then "noLoops noEnv lowNodes" else "(loopsOf μ cd lowBodies) noEnv lowNodes"

def Lowered.loops (l : Lowered) : String :=
  if l.bodies.isEmpty then "(LoopsRel.nil _ _)" else "(loops cd)"

/-- The kernel of words as definitions: its nodes, its loop bodies and the
    trie of its nodes. -/
def wordDefs (l : Lowered) (tree := false) : String :=
  "/-- The kernel of words the code was laid out from. -/\n" ++
  s!"noncomputable def lowNodes : List Node := [\n  {",\n  ".intercalate (l.nodes.map node)}]\n\n" ++
  "".intercalate ((l.bodies.zip (List.range l.bodies.length)).map fun (body, b) =>
    s!"noncomputable def lowBody{b} : List Node := {list (body.nodes.map node)}\n\n" ++
    s!"noncomputable def lowNext{b} : List Nat := {list (body.next.map toString)}\n\n") ++
  (if l.bodies.isEmpty then "" else
    "/-- Its loop bodies. -/\n" ++
    s!"noncomputable def lowBodies : List Body := {list ((l.bodies.zip (List.range l.bodies.length)).map fun (body, b) => bodyText s!"lowBody{b}" s!"lowNext{b}" body)}\n\n") ++
  trieDef tree "graphT" "Node" node l.low.graph

/-- How many bytes of code one evaluation of the instruction table's check
    covers, at least. Lean's kernel keeps what it computes within one
    evaluation, so its memory grows with the stretch: over the 16.3 KB of
    Poseidon T4 one evaluation made the file's peak, 6.5 GB. Cut anywhere
    from 256 to 4,096 bytes the table is no longer what sets it (3.4 GB,
    by another evaluation), and the file takes 49, 50 and 55 s at 256,
    1,024 and 4,096 bytes for 58 s uncut: below 1,024 a second is gained
    for four times the theorems. A code shorter than two pieces is checked
    in one evaluation, as before. -/
def tablePiece : Nat := 1024

/-- Offsets between two instructions of the code, before `stop`, each at
    least `size` bytes after the last: where the table's check is cut. -/
def cutsOf (code : List Nat) (stop size : Nat) : List Nat :=
  go code 0 0 0 []
where
  go : List Nat → Nat → Nat → Nat → List Nat → List Nat
    | [], _, _, _, acc => acc.reverse
    | _ :: rest, pc, skip + 1, last, acc => go rest (pc + 1) skip last acc
    | op :: rest, pc, 0, last, acc =>
      if stop ≤ pc then acc.reverse
      else
        let skip := if 0x5f ≤ op ∧ op ≤ 0x7f then op - 0x5f else 0
        if 0 < pc ∧ last + size ≤ pc then go rest (pc + 1) skip pc (pc :: acc) else go rest (pc + 1) skip last acc

/-- The proof that the instruction table `table` is that of the code, the
    bytes of `codeNat`: one evaluation for a short code, and for a long one
    an evaluation for each stretch between two cuts, joined. `claim` is the
    statement as the file has it; `num` and `whole` name the code's number
    and the code, and the theorems are `name` with a number, then
    `name_ok`. -/
def tableProof (code : List Nat) (stop : Nat) (table claim : String) (num : String := "codeNat")
    (whole : String := "code") (name : String := "table") : String :=
  let cuts := cutsOf code stop tablePiece
  -- Literal data beyond the last instruction can dwarf the code. End
  -- the last piece at stop and discharge the suffix for any byte list.
  let cuts := if 0 < stop && stop + 4096 < code.length then cuts ++ [stop] else cuts
  -- A code of one stretch that is not short has many checks all the same:
  -- they too are made one after another. The one-time leaf of 965 bytes,
  -- under the length that is cut, took 3.6 GB in the background and 2.4 GB
  -- so.
  let sync := if code.length ≥ 512 then "set_option Elab.async false\n\n" else ""
  if cuts.isEmpty then s!"{sync}theorem {name}_ok : {claim} = true := by decide +kernel\n\n"
  else Id.run do
    let n := code.length
    let bounds := 0 :: cuts
    -- Checked in the background, as Lean checks theorems by default, what
    -- each evaluation computed is not given back before the file ends, and
    -- many small evaluations peak as high as one large: from here on they
    -- are checked one after another. On T4 that is 50 s and 3.4 GB for
    -- 46 s and 5.8 GB.
    let mut out := "/-! The instruction table, checked a stretch of the code at a time. -/\n\n"
    out := out ++ "set_option Elab.async false\n\n"
    let mut join := s!"{name}{cuts.length}"
    for (lo, i) in bounds.zip (List.range bounds.length) do
      match cuts[i]? with
      | some hi =>
        out := out ++ s!"theorem {name}{i} : pieceOk {table} (bytesOf {hi - lo} ({num} >>> (8 * {n - hi}))) {lo} 0 = true := by\n"
        out := out ++ "  decide +kernel\n\n"
      | none =>
        out := out ++ s!"theorem {name}{i} : tableOk {table} {stop} (bytesOf {n - lo} {num}) {lo} 0 = true := by\n"
        out := out ++ (if lo == stop then s!"  generalize bytesOf {n-lo} {num} = tail\n  cases tail <;> simp [tableOk]\n\n"
          else "  decide +kernel\n\n")
    for (lo, i) in (bounds.zip (List.range bounds.length)).reverse do
      if let some hi := cuts[i]? then
        join := s!"tableOk_split {hi - lo} {n - hi} {name}{i} ({join})"
    out := out ++ s!"theorem {name}_ok : {claim} = true := by\n"
    out := out ++ s!"  show tableOk {table} {stop} {whole} 0 0 = true\n  unfold {whole}\n  exact {join}\n\n"
    return out

/-- The definitions of the lower check through a kernel of words: the bytes,
    that kernel, the tries and the context. -/
def lowerDefs (l : Lowered) (codeHex : String) (tree := false) : String :=
  let c := l.low
  let codeText := String.ofList (codeHex.toList.filter Char.isAlphanum)
  s!"/-- Bytecode length in bytes. -/\nnoncomputable def codeLen : Nat := {c.code.length}\n\n" ++
  s!"/-- The bytecode as one big-endian number. -/\nnoncomputable def codeNat : Nat :=\n  0x{codeText}\n\n" ++
  "/-- The deployed bytes. Irreducible so that only the kernel ever expands them. -/\n" ++
  "@[irreducible] noncomputable def code : List Nat := bytesOf codeLen codeNat\n\n" ++
  "/-! The lower check: the code computes the kernel of words. -/\n\n" ++
  wordDefs l tree ++
  trieDef tree "tableT" "(Instr × Nat)" (fun (i, len) => s!"{instr i}, {len}") c.table ++
  s!"abbrev ctx : Ctx := ⟨graphT, {c.nodes}, tableT, {c.stop}, code, {list (c.outs.map toString)}⟩\n\n" ++
  s!"theorem graph_ok : graphOk lowNodes ctx.graph ctx.nodes = true := {graphProof tree c.nodes}\n\n" ++
  tableProof c.code c.stop "tableT" "tableOk ctx.table ctx.stop ctx.code 0 0" ++
  "theorem code_ok : ctx.code = code := rfl\n\n" ++
  "theorem ctx_ok : CtxOk lowNodes ctx := ⟨graph_ok, table_ok⟩\n\n"

-- Each proof transports a continuation at its exit to one at its
-- entry. Splitting the array in half bounds the depth of composition.
private structure Summary where
  name : String
  start : String
  stop : String
  deriving Inhabited

private partial def joinTree (params args : String) (parts : Array Summary) :
    String × Summary :=
  if parts.size ≤ 1 then ("", parts[0]!) else
  let mid := parts.size / 2
  let (a,x) := joinTree params args (parts.extract 0 mid)
  let (b,y) := joinTree params args (parts.extract mid parts.size)
  let name := s!"combine_{parts[0]!.name}_{parts.size}"
  let proof := s!"theorem {name} {params} (k : {y.stop}) : {x.start} :=\n" ++
    s!"  {x.name} {args} ({y.name} {args} k)\n\n"
  (a ++ b ++ proof, ⟨name, x.start, y.stop⟩)

/-- The artifact file of a kernel in a straight line, through its kernel of
    words: the code returns that kernel's outputs, and those are the source's. -/
def artifact (μ : Nat) (k : Src) (t : Target) (codeHex irText factsText : String) (witness : List Nat)
    (tree := false) :
    Except String String := do
  let code := fromHex codeHex
  let l ← lowered μ k code irText factsText
  let c := l.low
  let segs ← segments μ c 400 witness
  let source := k.names t.kernel
  let above ← upper μ k l source tree
  let mut out := header t ["Tarn.Proof.Refine"] ++ modulusDefs μ source.term ++ lowerDefs l codeHex tree
  let mut defs := ""
  let mut proofs := ""
  let mut chain := ""
  let mut close := ""
  let mut parts := #[]
  let point (i : Nat) := s!"∀ (m : Machine), StateOk μ cd noLoops noEnv lowNodes s{i} m → Reaches cd ctx.code m out"
  let mut i := 0
  for seg in segs do
    defs := defs ++ s!"noncomputable def s{i} : CState := {state seg.start}\n\n"
    defs := defs ++ s!"noncomputable def w{i} : List Nat := {numbers seg.witness}\n\n"
    match seg.stop with
    | some _ =>
      proofs := proofs ++ s!"theorem seg{i} : segOk μ ctx {seg.steps} s{i} s{i + 1} w{i} = true := by decide +kernel\n\n"
      if tree then
        let part : Summary := ⟨s!"transport{i}", point i, point (i+1)⟩
        proofs := proofs ++ s!"theorem {part.name} (cd : Call) (out : Outcome) (k : {part.stop}) : {part.start} :=\n" ++
          s!"  fun _ h => seg_sound ctx_ok seg{i} h k\n\n"
        parts := parts.push part
      else chain := chain ++ s!"  seg_sound ctx_ok seg{i} h{i} fun _ h{i + 1} =>\n"
    | none =>
      proofs := proofs ++ s!"theorem seg{i} : lastOk μ ctx {seg.steps} s{i} w{i} = true := by decide +kernel\n\n"
      close := s!"  last_sound ctx_ok seg{i} h{i}\n"
    i := i + 1
  out := out ++ defs ++ proofs
  if !parts.isEmpty then
    let (joins, root) := joinTree "(cd : Call) (out : Outcome)" "cd out" parts
    out := out ++ joins
    chain := s!"  {root.name} cd _ (fun _ h{i-1} =>\n  "
    close := close.trimAsciiEnd.toString ++ ") _ h0\n"
  out := out ++ "/-- The code returns the outputs of the kernel of words. -/\n"
  out := out ++ "theorem run (cd : Call) :\n"
  out := out ++ "    Returns cd ctx.code (ctx.outs.map (den μ cd noLoops noEnv lowNodes)) :=\n"
  out := out ++ "  have h0 := start_ok μ cd noLoops noEnv lowNodes\n"
  out := out ++ chain ++ close ++ "\n"
  out := out ++ above
  let sem := s!"(Tarn.loopsOf {source.term}.modulus cd {source.term}.bodies) Tarn.noEnv {source.term}.nodes"
  out := out ++ "/-- On every calldata the code returns the source kernel's outputs. -/\n"
  out := out ++ "theorem returns (cd : Call) :\n"
  if source.read then
    out := out ++ s!"    Returns cd code (Tarn.Kernel.Compiled.denote {source.term} cd) := by\n"
    out := out ++ "  unfold Tarn.Kernel.Compiled.denote\n"
  else
    out := out ++ s!"    Returns cd code ({source.term}.outs.map (Tarn.den {source.term}.modulus cd {sem})) := by\n"
  out := out ++ "  rw [modulus_ok]\n  have h := run cd\n"
  out := out ++ s!"  rw [refine_outs (F := frame) (L := loopsOf μ cd {source.bodies}) (env := noEnv) src_ok ctx_ok\n"
  out := out ++ "    EnvRel.none (LoopsRel.nil _ _) facts_ok _ _ _ outs_ok,\n"
  out := out ++ "    code_ok] at h\n"
  if !source.read then out := out ++ s!"  rw [← den_src μ cd {source.term}]\n"
  out := out ++ "  exact h\n\n"
  return out ++ s!"end\n\nend {t.namespace_}\n"

/-- The corruptions of one list of facts the upper check must refuse, of each
    kind the list has, as text: each fact is put in the place of an honest
    one and checked against the honest table, named as in the artifact file. -/
def refusedFacts (μ : Nat) (F : Frame) (src low : Ctx) (nodes : List Node) (entries : List Entry)
    (names : String) : Except String (String × Nat) := do
  let T := ofList entries
  let all := entries.zip (List.range entries.length)
  let numbered : List (Fact × Nat) := all.filterMap fun
    | (.node f, at_) => some (f, at_)
    | _ => none
  let sums : List (Lin × Nat) := all.filterMap fun
    | (.lin l, at_) => some (l, at_)
    | _ => none
  let nodeOf (f : Fact) : Option Node := nodes[f.w]?
  let residue (f : Fact) : Bool := match f.tag with
    | .val _ _ => true
    | _ => false
  -- The first fact of a kind whose corruption the check refuses.
  let refusedOf (pick : Fact → Bool) (corrupt : Fact → Fact) : Option (Nat × Fact) :=
    (numbered.find? fun (f, at_) => pick f && !factAt μ F src low T at_ (corrupt f)).map fun (f, at_) => (at_, corrupt f)
  let isOp (o : Op) (f : Fact) : Bool := residue f && (match nodeOf f with
    | some (.op o' _) => o == o'
    | _ => false)
  let isExact (f : Fact) : Bool := !residue f && (match nodeOf f with | some (.op _ _) => true | _ => false)
  let isBranch (f : Fact) : Bool := match nodeOf f with | some (.ite _ _ _) => true | _ => false
  let isVar (f : Fact) : Bool := match nodeOf f with | some (.wvar _) => true | _ => false
  let isPick (f : Fact) : Bool := match nodeOf f with | some (.pick _ _ _) => true | _ => false
  let isLoop (f : Fact) : Bool := match nodeOf f with | some (wloop _ _ _ _) => true | _ => false
  let isRead (f : Fact) : Bool := match nodeOf f with | some (.read _) => true | _ => false
  let isCall (f : Fact) : Bool := match nodeOf f with | some .size | some .value => true | _ => false
  let isHash (f : Fact) : Bool := match nodeOf f with | some (.keccak _) | some (.hash ..) => true | _ => false
  let isSum (f : Fact) : Bool := match f.pre.head?.bind (entries[·]?) with
    | some (.lin _) => true
    | _ => false
  -- A number added or subtracted that the source adds in steps: the node
  -- it is added to is no operand of the source's, and only `foldOk` says
  -- what it is. The source's node a step before.
  let stepOf (f : Fact) : Option Nat := match f.tag, nodeOf f with
    | .is r, some (.op o _) => match src.node r with
      | some (.op so [a, b]) =>
        let root := (peel src r r).1
        if (o == .add || o == .sub) && (so == .add || so == .sub) && root != r && root != a && root != b then
          (match so, src.node b with
            | .add, some (.num _) => some a
            | .add, _ => some b
            | _, _ => some a)
        else none
      | _ => none
    | _, _ => none
  -- Such a fact is one `foldOk` accepts where the operands are not the
  -- source's own.
  let isFolded (f : Fact) : Bool := match stepOf f, nodeOf f, f.tag with
    | some _, some (.op o args), .is r => numbered.any fun (g, at_) =>
      g == f && foldOk μ src T at_ o args r f.pre && !(match src.node r with
        | some (.op _ sargs) => exactArgs μ src T at_ args sargs f.pre
        | _ => false)
    | _, _, _ => false
  -- A choice the kernel of words computes as a sum (`maskOk`).
  let isMask (f : Fact) : Bool := match nodeOf f, f.tag with
    | some (.op .add _), .is r => (match src.node r with
      | some (.ite ..) => true
      | _ => false)
    | _, _ => false
  let lower (f : Fact) : Fact := match f.tag with
    | .val r b => { f with tag := .val r (b - 1) }
    | _ => f
  let other (f : Fact) : Fact := match f.tag with
    | .val r b => { f with tag := .val (r + 1) b }
    | .is r => { f with tag := .is (r + 1) }
    | _ => f
  let kinds : List (String × (Fact → Bool) × (Fact → Fact)) := [
    ("a sum with a bound below what its operands allow", isOp .add, lower),
    ("a sum said to stand for another source node", isOp .add, other),
    ("a sum resting on the fact about another node", isOp .add, fun f => { f with pre := 0 :: f.pre.drop 1 }),
    ("a product whose modulus is not p", isOp .mulmod, fun f => { f with pre := f.pre.take 2 ++ f.pre.take 1 }),
    ("a product left unreduced with a bound below what its operands allow", isOp .mul, lower),
    ("a product left unreduced said to stand for another source node", isOp .mul, other),
    ("a product left unreduced resting on the fact about another node", isOp .mul,
      fun f => { f with pre := 0 :: f.pre.drop 1 }),
    ("a negation taken from something other than p", isOp .sub, fun f => { f with pre := f.pre.drop 1 ++ f.pre.drop 1 }),
    ("a negation with a bound below p", isOp .sub, lower),
    ("a reduction said to stand for another source node", isOp .mod, other),
    ("an instruction on words said to be another source node", isExact, other),
    ("a number added said to make the node the source makes a step before", isFolded,
      fun f => { f with tag := .is ((stepOf f).getD 0) }),
    ("a branch with its arms exchanged", isBranch, fun f => { f with pre := match f.pre with
      | [c, x, y] => [c, y, x]
      | pre => pre }),
    ("a choice computed with no branch with its arms exchanged", isMask, fun f => { f with pre := match f.pre with
      | [c, x, y] => [c, y, x]
      | pre => pre }),
    ("a component of a loop's state within a bound below the certificate's", fun f => residue f && isVar f, lower),
    ("a component of a loop's state said to be another parameter", isVar, other),
    ("an entry of a table said to be another source node", isPick, other),
    ("the state a loop ends in within a bound below the certificate's", fun f => residue f && isLoop f, lower),
    ("a loop said to end in another component of its state", isLoop, other),
    ("a loop resting on the fact about another node than it starts from", isLoop,
      fun f => { f with pre := f.pre.take 1 ++ 0 :: f.pre.drop 2 }),
    ("a loop whose count rests on the fact about another node", isLoop,
      fun f => { f with pre := 0 :: f.pre.drop 1 }),
    ("a calldata word read at an offset that rests on the fact about another node", isRead,
      fun f => { f with pre := [0] }),
    ("a calldata word read said to be another source node", isRead, other),
    ("the call's size or value said to be another source node", isCall, other),
    ("a hash said to be another source node", isHash, other),
    ("a hash of a word that rests on the fact about another node", isHash,
      fun f => { f with pre := 0 :: f.pre.drop 1 }),
    ("a word said to stand for a source node its sum is not", isSum, other),
    ("a word said to be within a bound below its sum's", isSum, lower)]
  let mut out := ""
  let mut count := 0
  for (what, pick, corrupt) in kinds do
    if numbered.any fun (f, _) => pick f then
      let some (number, f) := refusedOf pick corrupt
        | throw s!"the upper check accepts every corrupted fact of a kind: {what}"
      out := out ++ s!"/-! Refused: {what}. -/\n\n"
      out := out ++ s!"example : factAt μ {names} {number} {fact f} = false := by\n"
      out := out ++ "  decide +kernel\n\n"
      count := count + 1
  -- Sums: of each corruption, the first the check refuses.
  let sumKinds : List (String × (Lin → Bool) × (Lin → Lin)) := [
    ("a sum with one coefficient changed", fun _ => true, fun l => { l with form := match l.form.terms with
      | (r, c) :: rest => ⟨l.form.c0, (r, c + 1) :: rest⟩
      | [] => ⟨l.form.c0 + 1, []⟩ }),
    ("a sum within a bound below what its premises give", fun _ => true, fun l => { l with bound := l.bound - 1 }),
    ("a sum that leaves out an equation it needs", fun l => !l.eqs.isEmpty, fun l => { l with eqs := l.eqs.drop 1 }),
    ("a sum resting on an entry about another node", fun l => !l.pre.isEmpty,
      fun l => { l with pre := l.pre.map fun (i, s) => (i - 1, s) })]
  for (what, pick, corrupt) in sumKinds do
    if sums.any fun (l, _) => pick l then
      let some (l, number) := (sums.find? fun (l, at_) => pick l && !linAt μ src low T at_ (corrupt l)).map
          fun (l, at_) => (corrupt l, at_)
        | throw s!"the upper check accepts every corrupted sum of a kind: {what}"
      out := out ++ s!"/-! Refused: {what}. -/\n\n"
      out := out ++ s!"example : linAt μ {" ".intercalate ((names.splitOn " ").drop 1)} {number} {lin l} = false := by\n"
      out := out ++ "  decide +kernel\n\n"
      count := count + 1
  -- A number the kernel of words multiplies a sum by, one more: what a code
  -- built from another computation of the function would hold, a constant
  -- of it changed. The lower check ties the kernel of words to the code, so
  -- the number is changed there. The entry about it as it is, in a kernel
  -- of words that holds the new number, is refused; and where the entry is
  -- made to say the new number, the sum that rests on it is, on a table of
  -- the entries it rests on. To state that sum again is to change what the
  -- next must be, until a word has to be a source node, which is the kind
  -- above: a word said to stand for a source node its sum is not.
  let scaled : Option (Lin × Nat × Nat × Fact × Nat) := sums.findSome? fun (l, at_) =>
    match nodes[l.w]?, l.same, l.pre with
    | some (.op .mulmod _), false, (i, _) :: _ =>
      match entries[i]? with
      | some (.node f) =>
        match f.tag, nodes[f.w]? with
        | .lit c, some (.num c') => if c == c' then some (l, at_, i, f, c) else none
        | _, _ => none
      | _ => none
    | _, _, _ => none
  match scaled with
  | some (l, at_, i, f, c) =>
    let parts := names.splitOn " "
    let (frame, srcName, lowName, table) := (parts.getD 0 "", parts.getD 1 "", parts.getD 2 "", parts.getD 3 "")
    let graph : Trie Node := set 64 .nil f.w (.num (c + 1))
    if factAt μ F src ⟨graph, low.nodes, .nil, 0, [], []⟩ T i f then
      throw "the upper check accepts an entry about a number that the kernel of words does not hold"
    out := out ++ "/-! Refused: a number the kernel of words multiplies a sum by, one more, and the entry about it as it was. -/\n\n"
    out := out ++ s!"example : factAt μ {frame} {srcName} ⟨{trie node graph}, {low.nodes}, .nil, 0, [], []⟩ {table} {i} {fact f} = false := by\n"
    out := out ++ "  decide +kernel\n\n"
    let said : Entry := .node { f with tag := .lit (c + 1) }
    let rest : Trie Entry := l.pre.foldl (fun t (j, _) => match entries[j]? with
      | some e => set 64 t j (if j == i then said else e)
      | none => t) .nil
    if linAt μ src low rest at_ l then
      throw "the upper check accepts a sum that rests on an entry about another number"
    out := out ++ "/-! Refused: the sum that number multiplies, where the entry is made to say the new number. -/\n\n"
    out := out ++ s!"example : linAt μ {srcName} {lowName} {trie entry rest} {at_} {lin l} = false := by\n"
    out := out ++ "  decide +kernel\n\n"
    count := count + 2
  | none => pure ()
  -- A sum or a product of the source with a constant, where the entry about
  -- the number the kernel of words has for it is made to say one more. A
  -- literal stands for any constant of its residue, the source's being
  -- perhaps the number and the modulus more, and for no other: of these
  -- the first whose constant is not below the modulus, if there is one.
  let constants (r : Nat) : List Nat := match src.node r with
    | some (.add x y) | some (.mul x y) => [x, y].filterMap fun s => match src.node s with
      | some (.const k) => some k
      | _ => none
    | _ => []
  let onConstant (big : Bool) : Option (Fact × Nat × Nat × Fact × Nat) := numbered.findSome? fun (f, at_) =>
    match f.tag with
    | .val r _ => f.pre.findSome? fun (i : Nat) => match (entries[i]? : Option Entry) with
      | some (Entry.node about) => match about.tag with
        | .lit c =>
          if (constants r).any (fun k => k % μ == c % μ && (!big || μ ≤ k)) && factAt μ F src low T at_ f then
            some (f, at_, i, about, c)
          else none
        | _ => none
      | _ => none
    | _ => none
  match (onConstant true).orElse fun _ => onConstant false with
  | some (f, at_, i, about, c) =>
    let parts := names.splitOn " "
    let (frame, srcName, lowName) := (parts.getD 0 "", parts.getD 1 "", parts.getD 2 "")
    let said : Entry := .node { about with tag := .lit (c + 1) }
    let rest : Trie Entry := f.pre.foldl (fun t j => match entries[j]? with
      | some e => set 64 t j (if j == i then said else e)
      | none => t) .nil
    if factAt μ F src low rest at_ f then
      throw "the upper check accepts an operation on a number that is no residue of the source's constant"
    out := out ++ "/-! Refused: an operation on a constant of the source, where the entry about its number is made to say one more. -/\n\n"
    out := out ++ s!"example : factAt μ {frame} {srcName} {lowName} {trie entry rest} {at_} {fact f} = false := by\n"
    out := out ++ "  decide +kernel\n\n"
    count := count + 1
  | none => pure ()
  return (out, count)

/-- A file stating that the upper check refuses corrupted facts, of each kind
    the kernel and its loop bodies have: a sum with a bound below what its
    operands allow, said to stand for another source node, or resting on a
    fact about another node; a product whose modulus is not p, or left
    unreduced where its bound is not its operands'; an
    instruction on words said to be another source node; a number added in
    the place of several, said to make what the source makes a step before;
    a branch with its
    arms exchanged; a loop's state or result within a smaller bound, or
    starting from another node or counting by one; a word of its state
    where the certificate marks none; a turn that leaves the state above its
    bound; a calldata word read at another offset; a requirement that
    reverts with other data. `more` is cases
    from elsewhere, counted as `extra`. -/
def tamperFacts (μ : Nat) (k : Src) (t : Target) (artifact : String) (codeHex irText factsText : String)
    (more : String := "") (extra : Nat := 0) : Except String String := do
  let l ← lowered μ k (fromHex codeHex) irText factsText
  let mut out := header t ["Tarn.Proof.Refine"] ++ modulusDef μ
  let mut count := 0
  let mut b := 0
  for (low, cert) in l.bodies.zip l.bodyFacts do
    let some srcBody := bodyAt k.c.bodies cert.src | throw s!"the source has no loop body {cert.src}"
    let (sc, lc, T, m) := (bare srcBody.nodes, bare low.nodes, ofList cert.facts, cert.facts.length)
    let names := s!"{artifact}.frame{b} {artifact}.srcB{b} {artifact}.lowB{b} {artifact}.bfactT{b}"
    let (text, cases) ← refusedFacts μ (l.bodyFrame b low cert) sc lc low.nodes cert.facts names
    out := out ++ text
    count := count + cases
    -- A component kept as a word, said to be kept within a bound: nothing
    -- then says the word is the source's.
    if cert.inv.contains W then
      let weak := cert.inv.map fun bound => if bound = W then W - 1 else bound
      let word := (cert.facts.zip (List.range m)).findSome? fun
        | (.node f, at_) => match low.nodes[f.w]?, f.tag with
          | some (.wvar j), .is _ => if cert.inv[j]? = some W then some (f, at_) else none
          | _, _ => none
        | _ => none
      match word with
      | some (f, at_) =>
        if factAt μ ⟨weak, [], []⟩ sc lc T at_ f then
          throw "the upper check accepts a word of a loop's state that the certificate keeps only within a bound"
        out := out ++ "/-! Refused: a component kept as a word, where the certificate marks none. -/\n\n"
        out := out ++ s!"example : factAt μ ⟨{list (weak.map hex)}, [], []⟩ {artifact}.srcB{b} {artifact}.lowB{b} {artifact}.bfactT{b} {at_} {fact f} = false := by\n"
        out := out ++ "  decide +kernel\n\n"
        count := count + 1
      | none => pure ()
    -- The bounds one below what the facts give the next state.
    let reached := cert.next.map fun at_ => match cert.facts[at_]? with
      | some (.node f) => bnd f.tag
      | _ => 0
    let tight := reached.map (· - 1)
    if bodyOk μ sc T m tight srcBody.next low.next cert.next then
      throw "the upper check accepts a turn that leaves the state above its bounds"
    out := out ++ "/-! Refused: a turn that leaves the state above the bounds it started within. -/\n\n"
    out := out ++ s!"example : bodyOk μ {artifact}.srcB{b} {artifact}.bfactT{b} {m} {list (tight.map hex)}\n"
    out := out ++ s!"    {artifact}.srcNext{b} {artifact}.lowNext{b} {list (cert.next.map toString)} = false := by\n"
    out := out ++ "  decide +kernel\n\n"
    count := count + 1
    b := b + 1
  let names := s!"{artifact}.frame {artifact}.src {artifact}.ctx {artifact}.factT"
  let (text, cases) ← refusedFacts μ l.frame l.src l.low l.nodes l.facts names
  out := out ++ text
  count := count + cases
  -- The fact about a loop's result, with its body said to stand for the
  -- source's next body.
  let numbered := (l.facts.zip (List.range l.facts.length)).filterMap fun
    | (.node f, at_) => some (f, at_)
    | _ => none
  match numbered.find? fun (f, _) => match l.nodes[f.w]? with
      | some (wloop _ _ _ _) => true
      | _ => false with
  | some (f, at_) =>
    let other : Frame := ⟨[], l.frame.invs.map (fun (inv, sb) => (inv, sb + 1)), []⟩
    if factAt μ other l.src l.low (ofList l.facts) at_ f then
      throw "the upper check accepts a loop whose body stands for another body of the source"
    let pairs := (List.range l.bodies.length).map fun b => s!"({artifact}.inv{b}, {(l.bodyFacts.map (·.src)).getD b 0 + 1})"
    out := out ++ "/-! Refused: a loop whose body is said to stand for another body of the source. -/\n\n"
    out := out ++ s!"example : factAt μ ⟨[], {list pairs}, []⟩ {artifact}.src {artifact}.ctx {artifact}.factT {at_} {fact f} = false := by\n"
    out := out ++ "  decide +kernel\n\n"
    count := count + 1
  | none => pure ()
  -- Of a kernel that asks about a loop, the cases are its loop's.
  match (if l.asks.isEmpty then l.reqs else []) with
  | (r, data) :: rest =>
    let corrupted := (r, data ++ [1]) :: rest
    let n := l.facts.length
    let ks := l.reqFacts
    if reqsOk μ l.src (ofList l.facts) n k.c.requires corrupted ks then
      throw "the upper check accepts a requirement that reverts with other data"
    out := out ++ "/-! Refused: a requirement that reverts with other data. -/\n\n"
    out := out ++ s!"example : reqsOk μ {artifact}.src {artifact}.factT {n} {(k.names t.kernel).reqs}\n"
    out := out ++ s!"    {requirements corrupted} {list (ks.map toString)} = false := by\n  decide +kernel\n\n"
    count := count + 1
  | [] => pure ()
  if count + extra = 0 then throw "the kernel of words has nothing this file knows how to corrupt"
  return out ++ more ++ s!"end\n\nend {t.namespace_}\n"

/-! ### A kernel that branches or loops on an input

The optimizer writes a plan of the pieces its code falls into:

    SEG <steps> : <witness>              a straight piece
    FORK <cond> <steps> : <witness>      steps up to a JUMPI on node <cond>
    ELSE ... THEN ... JOIN <ite>         the side not taken, the side taken, and
                                         the `ite` node both sides hold at the join
    REQUIRE <cond> <steps> : <witness>   steps up to a JUMPI on node <cond>, taken
                                         when the requirement holds
    REVERT <steps>                       from the JUMPI not taken to the REVERT
    LOOP <body> <count> <size> <steps> : <witness>
                                         steps up to the head of a loop
    HEAD <steps> : <slots>               from the head to its JUMPI;
                                         what each stack slot there holds, from
                                         the top: a component of the state, or
                                         with the number <size> the counter
    GUARD <test>                         instead of a counter, branch on this LT
    BODY <steps> : <witness>             one turn, back to the head
    CALL <f> <steps> : <witness> ; <results>
                                         steps up to the JUMP of a call of function
                                         <f>, and the nodes of its results, the first
                                         on top; a turn that calls is its pieces up
                                         to its BODY line
    END <steps> : <witness>              the piece that returns
    FN <body> <entry> <arguments> <results>
                                         after the kernel's own plan, the plan of each
                                         function: its body's number and its entry
    RET <steps> : <witness>              the steps of a function up to the JUMP to the
                                         return address it was given

The generator follows it with the checker to find each state. -/

inductive Plan where
  | seg (steps : Nat) (wit : List Nat) (rest : Plan)
  /-- A branch on node `cond`: its two sides, the choices on it that the
      join gives a value (`ites`), and the requirements its sides test
      (`asked`). -/
  | fork (cond steps : Nat) (wit : List Nat) (other taken : Plan) (ites asked : List Nat) (rest : Plan)
      (named : List (Nat × Nat) := [])
  /-- A JUMP by node `sel` to one of several sides, which meet as the
      chain of tests `ite` starts: the side of each test in the chain's
      order, then the side of none. -/
  | ways (sel ite steps : Nat) (wit : List Nat) (sides : List Plan) (rest : Plan)
  | loop (body count size steps : Nat) (wit : List Nat) (head : Nat) (order : List Nat) (turn : Nat)
      (turnWit : List Nat) (rest : Plan)
  | both (x y steps : Nat) (wit : List Nat) (rest : Plan)
  | require (cond steps : Nat) (wit : List Nat) (revert : Nat) (rest : Plan)
  /-- A call of function `f`: the steps to its JUMP, and the nodes of its results. -/
  | call (f steps : Nat) (wit res : List Nat) (rest : Plan)
  /-- A loop whose turn is a plan of its own, ending in `back`: one that calls. -/
  | turns (body count size steps : Nat) (wit : List Nat) (head : Nat) (order : List Nat) (turn : Plan) (rest : Plan)
  /-- The end of a loop's turn, back at the test. -/
  | back (steps : Nat) (wit : List Nat)
  /-- A turn of a loop whose body asks or stops: it may leave the loop by
      itself, and may revert. -/
  | leaves (turn : Plan)
  | guard (test : Nat) (turn : Plan)
  /-- The surrounding fork settles the count. A taken turn can have
      different input and output slots. A skipped turn has no code. -/
  | direct (outputs : List Nat) (turn : Option Plan)
  /-- In such a turn, a JUMPI on node `cond` one side of which leaves the
      loop, the side taken if `taken`: that side's plan, ending in `out`,
      and the rest of the turn. -/
  | leave (cond steps : Nat) (wit : List Nat) (taken : Bool) (out rest : Plan)
  /-- The end of a way out: the steps to the loop's exit. -/
  | out (steps : Nat) (wit : List Nat)
  /-- The end of a function: the steps to the JUMP to its return address. -/
  | ret (steps : Nat) (wit : List Nat)
  /-- The end of a side of a branch. -/
  | join
  /-- The end of a taken side that goes on into the block of the branch
      around its own (`INTO`), and where that block starts in the taken
      side of that branch (`BLOCK`). `parsePlan` writes the block out in
      place of each, so no plan it returns has either. -/
  | into
  | block (rest : Plan)
  | last (steps : Nat) (wit : List Nat)
  deriving Inhabited

def nats (text : String) : List Nat :=
  (text.splitOn " ").filterMap fun word => (String.ofList (word.toList.filter Char.isDigit)).toNat?

/-- A list of numbers, two at a time. -/
def pairsOf : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: pairsOf rest
  | _ => []

/-- The loops a plan runs, each by its body and its count. -/
partial def Plan.loops : Plan → List (Nat × Nat)
  | .seg _ _ rest => rest.loops
  | .both _ _ _ _ rest | .require _ _ _ _ rest => rest.loops
  | .loop b count _ _ _ _ _ _ _ rest => (b, count) :: rest.loops
  | .turns b count _ _ _ _ _ _ rest => (b, count) :: rest.loops
  | .fork _ _ _ other taken _ _ rest _ => other.loops ++ taken.loops ++ rest.loops
  | .ways _ _ _ _ sides rest => sides.flatMap Plan.loops ++ rest.loops
  | .call _ _ _ _ rest => rest.loops
  | _ => []

/-- The block a taken side has, past the pieces that lead to it, and the
    side without the mark. -/
partial def Plan.blockOf : Plan → Option (Plan × Plan)
  | .block rest => some (rest, rest)
  | .seg steps wit rest => rest.blockOf.map fun (b, r) => (b, .seg steps wit r)
  | _ => none

/-- A side with the block written where it goes on into it: at the end of
    the taken side of the branch the side ends with, which is laid out
    just before the block. -/
partial def Plan.fill (b : Plan) : Plan → Plan
  | .into => b
  | .seg steps wit rest => .seg steps wit (Plan.fill b rest)
  | .fork cond steps wit other taken ites asked .join named => .fork cond steps wit other (Plan.fill b taken) ites asked .join named
  | p => p

/-- The plan a list of lines starts with, and the lines after it. Two
    tests that lead to one block (`INTO`, `BLOCK`) are two ways through
    the block's code: the block is followed once from each, with what
    that way knows, so the plan is a tree and no rule is of a place two
    ways come to. -/
partial def parsePlan (μ : Nat) : List String → Except String (Plan × List String)
  | [] => .error "the plan ends without END"
  | line :: lines =>
    let (head, wit) := match line.splitOn ":" with
      | [h, w] => (nats h, nats w)
      | _ => (nats line, [])
    if line.startsWith "SEG" then do
      let (rest, after) ← parsePlan μ lines
      return (.seg (head.getD 0 0) wit rest, after)
    else if line.startsWith "END" then
      return (.last (head.getD 0 0) wit, lines)
    else if line.startsWith "BOTH " then do
      let [x,y,steps] := head | throw "expected BOTH x y steps"
      let (rest, after) ← parsePlan μ lines
      return (.both x y steps wit rest, after)
    else if line.startsWith "REQUIRE" then do
      match lines with
      | l :: after =>
        if l.startsWith "REVERT" then do
          let (rest, after) ← parsePlan μ after
          return (.require (head.getD 0 0) (head.getD 1 0) wit ((nats l).getD 0 0) rest, after)
        else throw "REQUIRE without REVERT"
      | [] => throw "REQUIRE without REVERT"
    else if line.startsWith "ONCE " || line.startsWith "SKIP " then do
      let [b, count, size, steps] := head | throw "invalid guarded turn"
      let slots :: lines := lines | throw "missing guarded slots"
      let [input, output] := slots.splitOn ":" | throw "invalid guarded slots"
      unless input.startsWith "SLOTS" do throw "missing guarded slots"
      let (turn, lines) ← if line.startsWith "SKIP " then pure (none, lines) else do
        let (body, lines) ← parsePlan μ lines
        pure (some body, lines)
      let (rest, after) ← parsePlan μ lines
      return (.turns b count size steps wit 0 (nats input) (.direct (nats output) turn) rest, after)
    else if line.startsWith "LOOP" then do
      match lines with
      | l1 :: l2 :: after =>
        if l1.startsWith "HEAD" ∧ l2.startsWith "BODY" then do
          let (turn, turnWit) := match l2.splitOn ":" with
            | [h, w] => ((nats h).getD 0 0, nats w)
            | _ => ((nats l2).getD 0 0, [])
          let (rest, after) ← parsePlan μ after
          let (headSteps, order) := match l1.splitOn ":" with
            | [h, o] => ((nats h).getD 0 0, nats o)
            | _ => ((nats l1).getD 0 0, [])
          return (.loop (head.getD 0 0) (head.getD 1 0) (head.getD 2 0) (head.getD 3 0) wit headSteps order
            turn turnWit rest, after)
        else if l1.startsWith "HEAD" then do
          -- A turn of several pieces: its plan, up to its `BODY` line.
          let (turn, after) ← parsePlan μ (l2 :: after)
          let (rest, after) ← parsePlan μ after
          let (headSteps, order) := match l1.splitOn ":" with
            | [h, o] => ((nats h).getD 0 0, nats o)
            | _ => ((nats l1).getD 0 0, [])
          return (.turns (head.getD 0 0) (head.getD 1 0) (head.getD 2 0) (head.getD 3 0) wit headSteps order
            turn rest, after)
        else throw "LOOP without HEAD and BODY"
      | _ => throw "LOOP without HEAD and BODY"
    else if line.startsWith "FORK" then do
      let after ← match lines with
        | l :: after => if l.startsWith "ELSE" then pure after else throw "FORK without ELSE"
        | [] => throw "FORK without ELSE"
      let (other, after) ← parsePlan μ after
      let after ← match after with
        | l :: after => if l.startsWith "THEN" then pure after else throw "ELSE without THEN"
        | [] => throw "ELSE without THEN"
      let (taken, after) ← parsePlan μ after
      match after with
      | l :: after =>
        if l.startsWith "JOIN" then do
          let (rest, after) ← parsePlan μ after
          -- `JOIN <choices> ; <requirements>`, the second part where there is one.
          -- And `@ <choice> <slot> ...`: a choice whose two sides are one value,
          -- by the slot it lies in, from the top.
          let (l, named) := match l.splitOn "@" with
            | [l, at_] => (l, pairsOf (nats at_))
            | _ => (l, [])
          let (ites, asked) := match l.splitOn ";" with
            | [a, b] => (nats a, nats b)
            | _ => (nats l, [])
          let (other, taken) := match taken.blockOf with
            | some (b, taken) => (Plan.fill b other, taken)
            | none => (other, taken)
          return (.fork (head.getD 0 0) (head.getD 1 0) wit other taken ites asked rest named, after)
        else throw "THEN without JOIN"
      | [] => throw "THEN without JOIN"
    else if line.startsWith "WAYS" then do
      let mut sides : Array (Nat × Plan) := #[]
      let mut after := lines
      for _ in [0:64] do
        match after with
        | l :: more =>
          if l.startsWith "CASE" then
            let (side, left) ← parsePlan μ more
            sides := sides.push ((nats l).getD 0 0, side)
            after := left
          else break
        | [] => break
      match after with
      | l :: more =>
        if l.startsWith "JOIN" then do
          let (rest, left) ← parsePlan μ more
          let inOrder := (sides.qsort fun a b => a.1 < b.1).toList.map (·.2)
          return (.ways (head.getD 0 0) (head.getD 1 0) (head.getD 2 0) wit inOrder rest, left)
        else throw "WAYS without JOIN"
      | [] => throw "WAYS without JOIN"
    else if line.startsWith "CALL" then do
      let (wit, res) := match line.splitOn ":" with
        | [_, w] => match w.splitOn ";" with
          | [w, r] => (nats w, nats r)
          | _ => (nats w, [])
        | _ => ([], [])
      let (rest, after) ← parsePlan μ lines
      return (.call (head.getD 0 0) (head.getD 1 0) wit res rest, after)
    else if line.startsWith "BODY" || line.startsWith "DONE " then
      return (.back (head.getD 0 0) wit, lines)
    else if line.startsWith "GUARD" then do
      let [test] := head | throw "GUARD needs a test"
      let (turn, after) ← parsePlan μ lines
      return (.guard test turn, after)
    else if line.startsWith "LEAVES" then do
      let (turn, after) ← parsePlan μ lines
      return (.leaves turn, after)
    else if line.startsWith "LEAVE" then do
      let (out, after) ← parsePlan μ lines
      let (rest, after) ← parsePlan μ after
      return (.leave (head.getD 0 0) (head.getD 2 0) wit (head.getD 1 0 != 0) out rest, after)
    else if line.startsWith "OUT" then
      return (.out (head.getD 0 0) wit, lines)
    else if line.startsWith "RET" then
      return (.ret (head.getD 0 0) wit, lines)
    else if line.startsWith "THEN" || line.startsWith "JOIN" || line.startsWith "FN" || line.startsWith "CASE" then
      return (.join, line :: lines)
    else if line.startsWith "INTO" then
      return (.into, lines)
    else if line.startsWith "BLOCK" then do
      let (rest, after) ← parsePlan μ lines
      return (.block rest, after)
    else if line.isEmpty then parsePlan μ lines
    else throw s!"unknown plan line: {line}"

/-- A function of the kernel: the number of its body, its entry in the code,
    how many arguments it takes and results it leaves, and its plan. -/
structure FnPlan where
  number : Nat
  entry : Nat
  args : Nat
  /-- The results it leaves on the stack. -/
  results : Nat
  /-- For a function that writes its results where it is told: the bounds
      it asks of the address, and how many bytes from it on it may write. -/
  at_ : Option (Nat × Nat × Nat) := none
  plan : Plan
  order : Nat := 0

/-- Whether it takes the scratch address after its own words, bases and
    lengths, `columns` of them. -/
def FnPlan.hasCursor (f : FnPlan) (columns : Nat) : Bool := f.args == columns + 1

def FnPlan.permute (order n : Nat) : List Nat :=
  let xs := List.range n
  match order % 4 with
  | 1 => xs.reverse
  | 2 => xs.rotateLeft 1
  | 3 => xs.rotateRight 1
  | _ => xs

/-- The slots of a function at its entry, from the top: the return address,
    which is the parameter after the arguments, then the arguments, then
    the address to write at, if it takes one: the parameter after the
    return address. -/
def FnPlan.ins (f : FnPlan) : List Nat :=
  f.args :: permute f.order f.args ++ (if f.at_.isSome then [f.args + 1] else [])

/-- The slots of its results at its return, from the top. -/
def FnPlan.outs (f : FnPlan) : List Nat := permute (f.order / 4) f.results

/-- The bounds it asks of the address: any, where it takes none. -/
def FnPlan.bounds (f : FnPlan) : Nat × Nat :=
  match f.at_ with
  | some (lo, hi, _) => (lo, hi)
  | none => (0, 1)

/-- The stretch past the address that it may write. -/
def FnPlan.span (f : FnPlan) : Span :=
  match f.at_ with
  | some (_, _, len) => [(f.args + 1, 0, len)]
  | none => []

/-- The tags of its slots at its entry. -/
def FnPlan.tags (f : FnPlan) : List Tag := f.ins.map (entryTag f.args f.bounds.1 f.bounds.2)

/-- The plans of the functions: after the kernel's own, each after an
    `FN <body> <entry> <arguments> <results>` line. -/
partial def parseFns (μ : Nat) : List String → Except String (List FnPlan)
  | [] => .ok []
  | line :: lines =>
    if line.isEmpty then parseFns μ lines
    else if line.startsWith "FN" then do
      let fields := line.splitOn " ORDER "
      let head := nats (fields.headD "")
      let order := ((fields.getD 1 "0").toNat?).getD 0
      let (plan, after) ← parsePlan μ lines
      -- After the four numbers, for a function that writes at an address:
      -- the bounds it asks and the bytes it may write.
      let at_ := if head.length ≥ 7 then some (head.getD 4 0, head.getD 5 0, head.getD 6 0) else none
      return ⟨head.getD 0 0, head.getD 1 0, head.getD 2 0, head.getD 3 0, at_, plan, order⟩ :: (← parseFns μ after)
    else .error s!"not the start of a function's plan: {line}"

/-- What a path knows: the branch it took on a node, under a name. -/
structure Fact where
  name : String
  node : Nat
  nz : Bool
  /-- Of a loop the kernel asks about, by the node that names it: that it
      did not fail; or, with `under`, that node `node` is zero or it did
      not. `nz` is then false. -/
  ran : Option Nat := none
  under : Bool := false

structure Resume where
  plan : Plan
  state : CState
  name : String
  facts : List Fact

/-- What the generator has written so far. -/
structure Written where
  resume : Option Resume := none
  images : List Nat := []
  links : List String := []
  next : Nat := 0
  /-- Reuse the last explicit memory list across branch and join states.
      Point directly at its definition to avoid chains of projections. -/
  lastMem : Option (Nat × List Seg) := none
  /-- States and witnesses. -/
  defs : String := ""
  /-- One `decide` each. -/
  checks : String := ""
  /-- What holds from each join, each after those it uses: the order Lean
      must read them in. -/
  joins : List String := []
  /-- Where the sides of the branch being followed ended. -/
  ends : List (String × CState) := []
  /-- Successful invocation proofs in scope at each arm's end. -/
  armRuns : List (String × List (Nat × String)) := []
  /-- The unit, the array and the pc where the code reserves its region. -/
  reserves : List (Nat × Nat × Nat) := []
  /-- In a function: the writes its pieces added, which its region is to hold. -/
  wrote : List Seg := []
  /-- What a loop's exit forgets of memory is put aside over the loop
      (`aside_to`) wherever a value stored before it would be lost: set
      for a second pass where the plan is not followed without. -/
  asides : Bool := false
  /-- Each loop memory was put aside over: its region, the state that
      arrives at it, the state it leaves, and that state with what was
      remembered before. -/
  put : List (Region × CState × CState × CState) := []
  /-- The region each function followed so far may write, and what it
      remembers of memory at its last JUMP. -/
  regions : List (Nat × Region × List Seg) := []
  /-- In a function: the state at its last JUMP. -/
  exit : Option (String × List Seg) := none
  /-- The last piece of each function followed: where it starts, its steps
      and witness, and the state at the JUMP. -/
  lasts : List (Nat × CState × Nat × List Nat × CState) := []
  /-- Each branch followed, with the body it is in, if one: its condition,
      where its two sides end, the side taken first, and the state they
      are read as at the join. -/
  forks : List (Option Nat × Nat × CState × CState × CState) := []
  /-- Of a kernel that keeps arrays (`GenArr`): each check of something
      wrong that the checker refuses, under the rule and what was changed. -/
  mutants : List (String × String) := []
  /-- Of the same: the rules for regions the code's instructions took. -/
  took : List String := []

abbrev GenM := StateT Written (Except String)

/-- `job`, with an error that names no unit placed in `unit`, at `pc`. The
    state is not kept for a handler, or each string in it would be copied. -/
def located {α : Type} (unit pc : Nat) (job : GenM α) : GenM α :=
  fun w => (job.run w).mapError (atSite · unit none pc)

/-- A job run from nothing written; where it fails, once more with memory
    put aside over each loop (`Written.asides`), and the first failure
    where that fails too. A file that was written without is written the
    same. -/
def GenM.whole {α : Type} (job : GenM α) : Except String (α × Written) :=
  match job.run {} with
  | .ok done => .ok done
  | .error why =>
    match job.run { asides := true } with
    | .ok done => .ok done
    | .error again => .error (if again == why then why else s!"{why}; with memory put aside over its loops: {again}")

def fresh : GenM Nat := modifyGet fun w => (w.next, { w with next := w.next + 1 })

def addState (s : CState) : GenM String := do
  let i ← fresh
  let previous := (← get).lastMem
  let (text, mem) := match previous with
    | some (j, ws) =>
      if !ws.isEmpty && ws == s.mem then
        (s!"⟨{s.pc}, {list (s.tags.map tag)}, s{j}.mem⟩", previous)
      else (state s, some (i, s.mem))
    | none => (state s, some (i, s.mem))
  modify fun w => { w with lastMem := mem, defs := w.defs ++ s!"noncomputable def s{i} : CState := {text}\n\n" }
  return s!"s{i}"

def addWitness (w : List Nat) : GenM String := do
  let i ← fresh
  modify fun x => { x with defs := x.defs ++ s!"noncomputable def w{i} : List Nat := {numbers w}\n\n" }
  return s!"w{i}"

def addCheck (name claim : String) : GenM Unit :=
  modify fun w => { w with checks := w.checks ++ s!"theorem {name} : {claim} = true := by decide +kernel\n\n" }

/-- The slot both sides of a branch hold: the same tag, or the `ite` node. -/
def joinTag (ite : Nat) (a b : Tag) : Tag :=
  if a = b then a else .is ite

/-- A proof that node `c` is zero or the loop of node `x` did not fail,
    from the facts of a path. -/
def passed (facts : List Fact) (c x : Nat) : Option String :=
  match facts.find? fun f => f.ran == some x && (!f.under || f.node == c) with
  | some f => some (if f.under then f.name else s!"(Or.inr {f.name})")
  | none => (facts.find? fun f => f.node == c && !f.nz && f.ran.isNone).map fun f => s!"(Or.inl {f.name})"

/-- A turn of a loop whose body asks or stops: the loop's number among the
    names, its `next` and size, what a turn requires and the node that
    says it is the last, the states at its head and exit, and what the
    path knows: each node with whether it is not zero and the proof. -/
structure Leaving where
  i : Nat
  next : List Nat
  size : Nat
  reqs : List (Nat × List Nat)
  stop : Option Nat
  head : CState
  exit : CState
  nameE : String
  fuel : Nat
  known : List (Nat × Bool × String)

def Leaving.facts (l : Leaving) : List (Nat × Bool) := l.known.map fun (x, b, _) => (x, b)

def Leaving.text (l : Leaving) : String :=
  "[" ++ ", ".intercalate (l.known.map fun (x, b, _) => s!"({x}, {b})") ++ "]"

def Leaving.proof (l : Leaving) : String :=
  l.known.foldr (fun (_, _, p) acc => s!"(known_cons {p} {acc})") "known_nil"

def Leaving.stopText (l : Leaving) : String :=
  match l.stop with
  | some s => s!"(some {s})"
  | none => "none"

/-- A proof that each requirement of the turn holds on this path, each
    known by a check named after `label`. -/
def Leaving.held (lv : Leaving) (c : Ctx) (ctx label : String) : GenM String := do
  let mut proofs : List String := []
  for ((x, _), j) in lv.reqs.zipIdx do
    if !knowsOk c lv.facts lv.fuel x true then
      throw (atSite s!"a turn ends on a path that does not know its requirement on this node to hold, knowing {lv.text}" (node := x))
    addCheck s!"held{label}x{j}" s!"knowsOk {ctx} {lv.text} {lv.fuel} {x} true"
    proofs := proofs ++ [s!"(knows_sound {ctx}_ok held{label}x{j} {lv.proof})"]
  return proofs.foldr (fun p acc => s!"(Held.cons {p} {acc})") "Held.nil"

/-- A proof that the first requirement of the turn that fails on this
    path fails with `data`, the bytes the code reverts with there. -/
def Leaving.failsAt (lv : Leaving) (c : Ctx) (ctx label : String) (data : List Nat) : GenM String := do
  let mut before : List String := []
  for ((x, d), j) in lv.reqs.zipIdx do
    if knowsOk c lv.facts lv.fuel x true then
      addCheck s!"past{label}x{j}" s!"knowsOk {ctx} {lv.text} {lv.fuel} {x} true"
      before := before ++ [s!"(knows_sound {ctx}_ok past{label}x{j} {lv.proof})"]
    else if knowsOk c lv.facts lv.fuel x false then
      if d ≠ data then
        throw (atSite "a turn reverts with other bytes than its requirement on this node fails with" (node := x))
      addCheck s!"fails{label}" s!"knowsOk {ctx} {lv.text} {lv.fuel} {x} false"
      return before.foldr (fun p acc => s!"(FailsAt.skip {p} {acc})")
        s!"(FailsAt.here (knows_sound {ctx}_ok fails{label} {lv.proof}))"
    else throw (atSite s!"a turn reverts on a path that does not know whether its requirement on this node holds, knowing {lv.text}" (node := x))
  throw s!"a turn reverts on a path where each of its requirements holds, knowing {lv.text}"

inductive ReturnMode where
  | fixed | single | pair | raw (n : Nat)
  deriving BEq

def returnMode (plan : String) : ReturnMode :=
  if plan.contains "END_DYNAMIC_PAIR " then .pair
  else if plan.contains "END_DYNAMIC " then .single
  else match plan.splitOn "END_RAW " with
    | [_, rest] => ((rest.splitOn " ")[1]?.bind String.toNat?).elim .fixed .raw
    | _ => .fixed

def ReturnMode.dynamic (mode : ReturnMode) := mode != .fixed

def ReturnMode.prefixName : ReturnMode → String
  | .fixed => ""
  | .single => "DynamicReturn."
  | .pair => "DynamicReturn.Pair."
  | .raw _ => "RawReturn."

/-- The module of the exit's rules, and what its `check` and `result` take first. -/
def ReturnMode.module : ReturnMode → String
  | .raw _ => "Tarn.Surface.RawReturn"
  | _ => "Tarn.Surface.DynamicReturn"

def ReturnMode.checkText (mode : ReturnMode) : String :=
  mode.prefixName ++ match mode with
    | .raw n => s!"check {n}"
    | _ => "check"

def ReturnMode.resultText (mode : ReturnMode) : String :=
  mode.prefixName ++ match mode with
    | .raw n => s!"result {n}"
    | _ => "result cd"

def ReturnMode.check : ReturnMode → Nat → Ctx → CState → Bool
  | .fixed => fun _ _ _ => false
  | .single => DynamicReturn.check
  | .pair => DynamicReturn.Pair.check
  | .raw n => RawReturn.check n

/-- How the states are read and what is to be reached, as Lean text. -/
structure Reading where
  tree : Bool := false
  budget : Nat := 0
  -- Bound width too. Every branch emits fresh states and witnesses.
  cutoff : Nat := 0
  mode : ReturnMode := .fixed
  /-- The loops, parameters and nodes the states are about. -/
  sem : String
  goal : String
  /-- The kernel, and the Lean term for its loop bodies. In a body, the
      body's nodes with the kernel's bodies. -/
  kernel : Compiled
  bodies : String
  /-- The name of the context the states are checked in. -/
  ctx : String := "ctx"
  /-- Where what is proved is no outcome reached but any set of machines
      that goes back a step, in a function and in a turn that calls: the
      proof that it does. -/
  back : Option String := none
  /-- The bodies the nodes may name: all of them, or those before one. -/
  below : Option Nat := none
  fns : List FnPlan := []
  /-- In a function: the Lean term for its results' nodes, and how many
      arguments it takes. In a turn: what holds at its end. -/
  next : String := ""
  args : Nat := 0
  kont : String := ""
  /-- In a function: the name of the region it may write. What is proved
      there is of machines that go back a step that keeps memory outside
      it, and each piece is checked to write nowhere else. -/
  region : Option String := none
  /-- In a function that writes at an address: the name of the stretches
      past it that it may write. -/
  span : Option String := none
  /-- In a turn of a loop whose body asks or stops. -/
  leave : Option Leaving := none
  /-- What the kernel asks, where it asks of a loop that it did not fail:
      `kernel.requires` is then the requirements among them. -/
  asks : List Req := []

/-- The rule for a piece: of reaching an outcome, or of any set that goes back a step. -/
def Reading.rule (r : Reading) (sound to : String) : String :=
  match r.back, r.region, r.span with
  | none, _, _ => s!"{sound} {r.ctx}_ok"
  | some q, none, _ => s!"{to} {r.ctx}_ok {q}"
  -- `seg_to` and the like are `seg_in` and the like, for a region, and
  -- `seg_at` and the like where the region has stretches past an address.
  | some q, some _, none => s!"{(to.dropEnd 2)}in {r.ctx}_ok {q}"
  | some q, some _, some _ => s!"{(to.dropEnd 2)}at {r.ctx}_ok {q}"

/-- That what is to be proved goes back a step. -/
def Reading.q (r : Reading) : String := r.back.getD s!"(back_reaches cd ctx.code {r.goal})"

/-- The loops and functions the nodes name. -/
def Reading.loops (r : Reading) : String :=
  match r.below with
  | none => s!"(loopsOf μ cd {r.bodies})"
  | some n => s!"(loopsBelow μ cd {r.bodies} {n})"

/-- What body `at_` is among them, as a loop and as a function, from the
    proof `at_` that it is the kernel's body of that number. -/
def Reading.turnedAt (r : Reading) (at_ : String) : String :=
  match r.below with
  | none => s!"turnedOf_body μ cd {at_} rfl"
  | some n => s!"turnedBelow_body μ cd {at_} rfl {n} (by decide)"

def Reading.calledAt (r : Reading) (at_ : String) : String :=
  match r.below with
  | none => s!"calledOf_body μ cd {at_}"
  | some n => s!"calledBelow_body μ cd {at_} {n} (by decide)"

/-- A fact as a binder. -/
def Reading.binder (r : Reading) (f : Fact) : String :=
  match f.ran with
  | none => s!"({f.name} : Chosen (den μ cd {r.sem} {f.node}) {f.nz})"
  | some x =>
    if f.under then s!"({f.name} : den μ cd {r.sem} {f.node} = 0 ∨ Ran μ cd {r.sem} {x})"
    else s!"({f.name} : Ran μ cd {r.sem} {x})"

/-- A proof that the kernel's requirements hold, from the facts of a path:
    `Held`, or `Asked` where the kernel asks about a loop. -/
def Reading.held (r : Reading) (facts : List Fact) : Except String String :=
  if r.asks.isEmpty then
    r.kernel.requires.foldrM (init := "Held.nil") fun (req, _) rest =>
      match facts.find? fun f => f.node == req && f.nz with
      | some f => .ok s!"(Held.cons {f.name} {rest})"
      | none => .error (atSite "the code returns on a path that has not tested the requirement on this node" (node := req))
  else
    r.asks.foldrM (init := "Asked.nil") fun ask rest =>
      match ask with
      | .nonzero req _ _ =>
        match facts.find? fun f => f.node == req && f.nz with
        | some f => .ok s!"(Asked.cons {f.name} {rest})"
        | none => .error (atSite "the code returns on a path that has not tested the requirement on this node" (node := req))
      | .ran x =>
        match facts.find? fun f => f.ran == some x && !f.under with
        | some f => .ok s!"(Asked.ran {f.name} {rest})"
        | none => .error (atSite "the code returns on a path that has not run the loop of this node" (node := x))
      | .ranIf c x =>
        match passed facts c x with
        | some p => .ok s!"(Asked.passed {p} {rest})"
        | none => .error (atSite "the code returns on a path that has neither run the loop of this node nor found its condition zero" (node := x))

/-- A proof that the first thing the kernel asks that does not hold on a
    path fails with the bytes at hand: `hit` is the proof for the one
    that fails, and the facts of the path are for those before it. -/
def Reading.refused (r : Reading) (facts : List Fact) (hit : Req → Option String) (what : String) :
    Except String String :=
  go r.asks
where
  go : List Req → Except String String
    | [] => .error s!"the kernel does not ask about {what}"
    | ask :: rest =>
      let known : Option (String → String) := match ask with
        | .nonzero req _ _ => (facts.find? fun f => f.node == req && f.nz).map fun f later => s!"(Refused.skip {f.name} {later})"
        | .ran x => (facts.find? fun f => f.ran == some x && !f.under).map fun f later => s!"(Refused.ran {f.name} {later})"
        | .ranIf c x => (passed facts c x).map fun p later => s!"(Refused.passed {p} {later})"
      match known with
      | some skip => (go rest).map skip
      | none =>
        match hit ask with
        | some proof => .ok proof
        | none => .error s!"{what} comes before something the kernel asks first and the path does not know to hold"

/-- The rules for the last piece and for a REVERT, by what the kernel asks. -/
def Reading.lastRule (r : Reading) : String := if r.asks.isEmpty then "last_held" else "last_asked"

def Reading.revertRule (r : Reading) : String :=
  r.mode.prefixName ++ (if r.asks.isEmpty then "revert_at" else "revert_asked")

def refusalRule (mode : ReturnMode) := if mode.dynamic then mode.prefixName ++ "refused" else "outcomeOf_refused"

def returnGoal (mode : ReturnMode) (goal : String) :=
  if mode.dynamic then s!"({mode.resultText} {goal})" else goal

/-- A proof that the requirement on node `cond` is the first to fail, from the
    fact `fails` that it does and the facts of the path for those before it. -/
def Reading.failsAt (r : Reading) (facts : List Fact) (cond : Nat) (fails : String) : Except String String :=
  if r.asks.isEmpty then go r.kernel.requires
  else r.refused facts (fun
    | .nonzero req _ [] => if req = cond then some s!"(Refused.here {fails})" else none
    | _ => none) s!"the requirement on node {cond}"
where
  go : List (Nat × List Nat) → Except String String
    | [] => .error (atSite "the kernel has no requirement on this node" (node := cond))
    | (req, _) :: rest =>
      match facts.find? fun f => f.node == req && f.nz with
      | some f => (go rest).map fun later => s!"(FailsAt.skip {f.name} {later})"
      | none =>
        if req = cond then .ok s!"(FailsAt.here {fails})"
        else .error (atSite "the requirement on this node is tested before one that the kernel asks first" (node := cond))

def addDef (text : String) : GenM Unit :=
  modify fun w => { w with defs := w.defs ++ text ++ "\n\n" }

/-- The node list `nodes` holds `wloop b count init j`, for the first `init` there is. -/
def loopInit (nodes : List Node) (b count : Nat) : Option (List Nat) :=
  nodes.findSome? fun
    | wloop b' count' init _ => if b' = b ∧ count' = count then some init else none
    | _ => none

def loopNode (nodes : List Node) (b count : Nat) (init : List Nat) (j : Nat) : Option Nat :=
  let rec go : List Node → Nat → Option Nat
    | [], _ => none
    | n :: rest, i => if n = wloop b count init j then some i else go rest (i + 1)
  go nodes 0

/-- The loop-head state: turns left and the state as the body's parameters,
    each in the slot `order` gives it from the top (the counter on top and
    the state in its order where it gives none), and whatever sits under
    them. -/
def headState (arrive : CState) (size : Nat) (order : List Nat) : CState :=
  let order := if order.isEmpty then size :: List.range size else order
  let slot (s : Nat) : Tag := if s = size then .exact size else .is s
  -- Of memory the head keeps the literal words that are still read as
  -- written: a table. What else was written is forgotten.
  let lits := arrive.mem.filter fun
    | ⟨.lit off, 32, .lit c, 0⟩ => wordTag none arrive.mem off == some (.lit c)
    | _ => false
  ⟨arrive.pc, order.map slot ++ arrive.tags.drop (size + 1), lits⟩

/-- What a loop's head may keep of the writes before it besides literal
    words: a write at a literal offset of a word that is exactly what a
    component of the state starts from, where the body keeps that component
    as a word and no turn changes it. Each as the head has it, its tag the
    component's node, beside the write as the state before the loop has it. -/
def keptBefore (μ : Nat) (c : Ctx) (body : Body) (init : List Nat) (size : Nat) (mem : List Seg) : List (Seg × Seg) :=
  mem.filterMap fun w =>
    match w.place, w.tag with
    | .lit _, .lit _ => none
    | .lit off, t =>
      -- Not one a later write has run over: its bytes are no longer
      -- read as it wrote them.
      if !(List.range w.len).all (fun i => byteTag none mem (off + i) == some (t, w.start + i)) then none else
      (List.range size).findSome? fun j =>
        match nodeAt body.nodes j, nth? init j with
        | some (Node.wvar j'), some x =>
          if j' = j ∧ nth? body.next j = some j ∧ exactIs μ c t x then some ({ w with tag := .is j }, w) else none
        | _, _ => none
    | _, _ => none

/-- Of those writes, the bytes that a turn leaves as they are: `back` is
    what is remembered after one turn from a head that has them all. Each
    stretch of such bytes is a write of its own. -/
def keptAfter (head back : List Seg) (kept : List (Seg × Seg)) : List (Seg × Seg) :=
  kept.flatMap fun (h, m) =>
    match h.place with
    | .lit off =>
      let stays (d : Nat) : Bool :=
        byteTag none head (off + d) == some (h.tag, h.start + d) && byteTag none back (off + d) == some (h.tag, h.start + d)
      -- The stretches of bytes that stay, each a first byte and a length.
      let runs := (List.range h.len).foldl (fun (acc : List (Nat × Nat)) d =>
        if !stays d then acc
        else match acc with
          | (from_, n) :: rest => if from_ + n = d then (from_, n + 1) :: rest else (d, 1) :: acc
          | [] => [(d, 1)]) []
      runs.reverse.map fun (d, n) =>
        (⟨.lit (off + d), n, h.tag, h.start + d⟩, ⟨.lit (off + d), n, m.tag, m.start + d⟩)
    | _ => []

/-- One turn from the head: the states where the turn starts, where the loop
    is left, and where the turn ends. -/
def turnFrom (μ : Nat) (cb : Ctx) (size head turn : Nat) (turnWit : List Nat) (f : CState) :
    Except String (CState × CState × CState) :=
  match advance μ cb head 0 f [] with
  | .at _ atJumpi _ =>
    match cfork cb size atJumpi with
    | some (taken, exit) =>
      match advance μ cb turn 0 taken turnWit with
      | .at _ back _ => .ok (taken, exit, back)
      | .done _ => .error "a loop body returns"
      | .fail n bad => .error (atSite s!"the checker refuses step {n} of a loop body" (pc := bad.pc))
    | none => .error (atSite "no branch on the counter" (pc := atJumpi.pc))
  | .done _ => .error "a loop head returns"
  | .fail n bad => .error (atSite s!"the checker refuses step {n} from a loop head" (pc := bad.pc))

/-- From the head to the fork on the counter: the states where a turn starts
    and where the loop is left. -/
def headFork (μ : Nat) (cb : Ctx) (size head : Nat) (f : CState) : Except String (CState × CState) :=
  match advance μ cb head 0 f [] with
  | .at _ atJumpi _ =>
    match cfork cb size atJumpi with
    | some (taken, exit) => .ok (taken, exit)
    | none => .error (atSite "no branch on the counter" (pc := atJumpi.pc))
  | .done _ => .error "a loop head returns"
  | .fail n bad => .error (atSite s!"the checker refuses step {n} from a loop head" (pc := bad.pc))

/-- A loop's head from the state that arrives at it, with what it keeps of
    memory: the literal words, and, where a turn is one piece, the bytes
    that a turn leaves of the words stored before the loop that are
    components of the state. With all of those at the head, one turn shows
    which of their bytes it leaves. Returns the head, the writes it keeps
    as the state before has them, and the literal words alone. -/
def headKeeping (μ : Nat) (c cb : Ctx) (body : Body) (init : List Nat) (size head : Nat) (order : List Nat)
    (turn : Option (Nat × List Nat)) (arrive : CState) : CState × List Seg × List Seg :=
  let plain := headState arrive size order
  let kept : List (Seg × Seg) := match turn with
    | some (steps, turnWit) =>
      let all := keptBefore μ c body init size arrive.mem
      let trial : CState := { plain with mem := all.map (·.1) ++ plain.mem }
      match headFork μ cb size head trial with
      | .ok (taken, _) =>
        match advance μ cb steps 0 taken turnWit with
        | .at _ back _ =>
          -- writesIn covers the entire final memory after compaction.
          -- Unused copies at the head would enlarge the loop region,
          -- hiding caller values from the continuation of aside_to.
          let kept := keptAfter trial.mem back.mem all
          kept.foldl (fun current copy =>
            let smaller := current.erase copy
            let state := { plain with mem := smaller.map (·.1) ++ plain.mem }
            if (turnFrom μ cb size head steps turnWit state).isOk then smaller else current) kept
        | _ => []
      | .error _ => []
    | none => []
  ({ plain with mem := kept.map (·.1) ++ plain.mem }, kept.map (·.2) ++ plain.mem, plain.mem)

/-- The slots of a state the code of a loop sees: its state and counter, and
    the literals and calldata words right under them. -/
def seenBy (size : Nat) (tags : List Tag) : Nat :=
  let lits := (tags.drop (size + 1)).takeWhile fun
    | .lit _ | .word _ => true
    | _ => false
  size + 1 + lits.length

/-- In a function, the check that all memory state `b` remembers
    lies in the function's region, as an argument of the rule for the
    piece; and what was added is noted for the region. Nothing elsewhere. -/
def inRegionCheck (r : Reading) (i : Nat) (_a b : CState) (nameA nameB : String) (tag : String := "") : GenM String := do
  let some region := r.region | return ""
  modify fun w => { w with wrote := w.wrote ++ b.mem }
  addCheck s!"wr{tag}{i}" s!"writesIn {region} {r.span.getD "[]"} {nameA} {nameB}"
  return s!" wr{tag}{i}"

/-- The stretches of memory some writes may reach, merged where they touch. -/
def regionOf (writes : List Seg) (more : Region) : Except String Region := do
  let mut spans : List (Nat × Nat) := more
  for w in writes do
    match w.place with
    | .lit off | .when _ _ off | .gone off => spans := (off, w.len) :: spans
    -- Past the address the function is given: in its span, not here.
    | .past .. => pure ()
    | .region .. => throw "a function that writes an array is not checked this way"
  let sorted := (spans.toArray.qsort fun a b => a.1 < b.1).toList
  let mut out : List (Nat × Nat) := []
  for (off, len) in sorted do
    match out with
    | (o, n) :: rest => if off ≤ o + n then out := (o, max n (off + len - o)) :: rest else out := (off, len) :: out
    | [] => out := [(off, len)]
  return out.reverse

def regionText (R : Region) : String := list (R.map fun (off, len) => s!"({off}, {len})")

/-- What a call of a function leaves, from the state at the JUMP to it: the
    address it was given to write at, if it takes one; what it left there,
    as writes at literal offsets, each of the result node whose bytes the
    function's own writes hold there; and the state after the call.
    `exit` is what the function remembers of memory at its last JUMP,
    `next` the nodes of its results and `res` the caller's nodes for
    them. -/
def afterCall (fn : FnPlan) (region : Region) (exit : List Seg) (next res : List Nat) (atJump : CState) :
    Nat × List Seg × CState :=
  let slot := (fn.ins.zipIdx.find? fun (j, _) => j == fn.args + 1).map (·.2)
  let d := match slot.bind fun i => atJump.tags[i + 1]? with
    | some (.lit d) => d
    | _ => 0
  let len := (fn.span.map fun (_, _, len) => len).foldl max 0
  -- Byte by byte: runs of bytes of one result's word, in order.
  let found : List (Nat × Nat × Nat) := (List.range len).filterMap fun i =>
    match byteTag (some (.base (fn.args + 1) d)) exit (d + i) with
    | some (.is x, at_) => (next.zipIdx.find? fun (y, _) => y == x).bind fun (_, j) => res[j]?.map fun n => (d + i, n, at_)
    | _ => none
  let land : List Seg := found.foldl (fun acc (o, n, at_) =>
    match acc with
    | ⟨.lit o', len', .is n', start'⟩ :: rest =>
      if n' == n && o' + len' == o && start' + len' == at_ then ⟨.lit o', len' + 1, .is n', start'⟩ :: rest
      else ⟨.lit o, 1, .is n, at_⟩ :: acc
    | _ => ⟨.lit o, 1, .is n, at_⟩ :: acc) []
  let onStack := if fn.at_.isSome then [] else res
  (d, land, ⟨atJump.pc + 1, onStack.map Tag.is ++ atJump.tags.drop (1 + fn.ins.length),
    land ++ (gone (spanAt { word := fun _ => d, arr := fun _ => [] } fn.span ++ region) ++ atJump.mem)⟩)

def segText (w : Seg) : String := s!"⟨{place w.place}, {w.len}, {tag w.tag}, {w.start}⟩"

/-- What two memories find the same: the bytes of the writes of `a` at
    literal offsets that `b` finds as the same bytes of the same word,
    each run of them a write of its own. What the join of a branch
    remembers of memory, where its sides did not write the same. -/
def commonWrites (a b : List Seg) : List Seg :=
  let found : List (Nat × Tag × Nat) := a.flatMap fun w =>
    match w.place with
    | .lit off => (List.range w.len).filterMap fun j =>
      match byteTag none a (off + j), byteTag none b (off + j) with
      | some (t, i), some (t', i') =>
        if t = w.tag ∧ i = w.start + j ∧ t' = t ∧ i' = i then some (off + j, t, i) else none
      | _, _ => none
    | _ => []
  let sorted := (found.toArray.qsort fun x y => x.1 < y.1).toList
  let runs : List Seg := sorted.foldl (fun acc (k, t, i) =>
    match acc with
    | ⟨.lit off, len, t', start⟩ :: rest =>
      if off + len = k ∧ t' = t ∧ start + len = i then ⟨.lit off, len + 1, t, start⟩ :: rest
      else if k < off + len then acc
      else ⟨.lit k, 1, t, i⟩ :: acc
    | _ => ⟨.lit k, 1, t, i⟩ :: acc) []
  if memSub runs a && memSub runs b then runs else []

/-- The first 400 steps of a long piece, as a segment of their own; `next`
    goes on from the state they reach, with the witness they leave. -/
def firstSteps (μ : Nat) (c : Ctx) (r : Reading) (s : CState) (name h : String) (wit : List Nat)
    (next : CState → String → String → List Nat → GenM String) : GenM String := do
  match advance μ c 400 0 s wit with
  | .at n s' wit' =>
    let i ← fresh
    let name' ← addState s'
    addCheck s!"seg{i}" s!"segOk μ {r.ctx} {n} {name} {name'} {← addWitness (wit.take (wit.length - wit'.length))}"
    let wr ← inRegionCheck r i s s' name name'
    let rest ← next s' name' s!"h{i}" wit'
    return s!"({r.rule "seg_sound" "seg_to"} seg{i}{wr} {h} fun _ h{i} =>\n  {rest})"
  | .done n => throw s!"the code returns {n} steps into a piece that should go on"
  | .fail n bad => throw (atSite s!"the checker refuses step {n} of a piece" (pc := bad.pc))

/-- Node `o` read down the choices this path has taken to a number that is
    not zero: each choice with the fact that decides it and the tag of the
    side taken, the outermost first, and the number. -/
partial def settled (μ : Nat) (c : Ctx) (facts : List Fact) (o : Nat) : Option (List (Fact × Nat × Tag) × Nat) :=
  match c.node o with
  | some (.ite x t e) =>
    match facts.find? (fun f => f.node == x && f.ran.isNone) with
    | some f =>
      let arm := if f.nz then t else e
      let lit (k : Nat) : Option (List (Fact × Nat × Tag) × Nat) :=
        if k ≠ 0 ∧ slotChoose μ c x f.nz (.is o) (.lit k) then some ([(f, o, .lit k)], k) else none
      match c.node arm with
      | some (.num k) => lit k
      | some (.const k) => lit k
      | _ =>
        match settled μ c facts arm with
        | some (steps, k) => if slotChoose μ c x f.nz (.is o) (.is arm) then some ((f, o, .is arm) :: steps, k) else none
        | none => none
    | none => none
  | _ => none

/-- The requirements a path knows to hold with no test, once it has taken a
    side of a branch: a requirement that is a choice whose side here is a
    number other than zero (`settled`). Each as a fact, and the text that
    proves them: by `slotChoose_sound` the node's value is the number. -/
def Reading.given (μ : Nat) (c : Ctx) (r : Reading) (facts : List Fact) (label : String) : GenM (List Fact × String) := do
  let mut found : List Fact := []
  let mut text := ""
  for (req, _) in r.kernel.requires do
    if (facts ++ found).any fun f => f.node == req && f.nz then continue
    let some (steps, k) := settled μ c facts req | continue
    let j := found.length
    let mut term := "rfl"
    for ((f, o, side), d) in steps.reverse.zipIdx do
      let check := s!"given{label}x{j}x{d}"
      addCheck check s!"slotChoose μ {r.ctx} {f.node} {f.nz} (.is {o}) ({tag side})"
      term := s!"(slotChoose_sound {r.ctx}_ok {f.name} (.is {o}) ({tag side}) {k} {check} {term})"
    let name := s!"g{label}x{j}"
    text := text ++ s!"have {name} : Chosen (den μ cd {r.sem} {req}) true := fun h0 => absurd ({term}.1.trans h0) (by decide)\n  "
    found := found ++ [⟨name, req, true, none, false⟩]
  return (found, text)

/-- The slot `top`, read as node `target` by the choices this path has
    taken: each choice with the fact that decides it, the innermost first. -/
partial def readAs (μ : Nat) (c : Ctx) (facts : List Fact) (top : Tag) (target : Nat) : Option (List (Fact × Nat)) :=
  match c.node target with
  | some (.ite x t e) =>
    match facts.find? (fun f => f.node == x && f.ran.isNone) with
    | some f =>
      let arm := if f.nz then t else e
      if exactIs μ c top arm then some [(f, target)]
      else (readAs μ c facts top arm).map (· ++ [(f, target)])
    | none => none
  | _ => none

private def factArgs (fs : List Fact) := String.join (fs.map fun f => " " ++ f.name)

-- Abstract the facts as well as the machine. A prefix can discharge
-- guards, so the next continuation can require more than the first.
private def Reading.point (r : Reading) (fs : List Fact) (state : String) : String :=
  let binders := String.join (fs.map fun f => r.binder { f with name := "_" } ++ " ")
  let goal := if r.back.isSome then "Q m" else s!"Reaches cd ctx.code m {r.goal}"
  s!"∀ {binders}(m : Machine), StateOk μ cd {r.sem} {state} m → {goal}"

private def Reading.params (r : Reading) : String × String :=
  match r.region with
  | none => ("(cd : Call)", "cd")
  | some region =>
    let held := match r.span with
      | some p => s!"(spanAt (wcallEnv (args ++ [ρ, δ])) {p} ++ {region})"
      | none => region
    (s!"(cd : Call) (args : List Nat) (ρ δ : Nat) \{Q : Machine → Prop} (hQ : BackIn cd ctx.code {held} Q)",
     "cd args ρ δ hQ")

private abbrev Join := List Fact → CState → String → String → GenM String

mutual

-- Follow a spine in bounded slices. A branch arm starts its own spine.
-- Its final callback belongs to the enclosing branch, so it remains in
-- that scope, as do the return address and final return of a function.
private partial def followTree (μ : Nat) (c : Ctx) (r : Reading) (facts : List Fact)
    (atJoin : Join) (plan : Plan) (s : CState) (name h : String) : GenM String := do
  unless r.tree do return ← follow μ c r facts atJoin plan s name h
  let (params, args) := r.params
  let mut parts := #[]
  let mut current : Resume := ⟨plan, s, name, facts⟩
  let mut tail := ""
  repeat
    let here := current
    let first := parts.isEmpty
    let start := if first then h else "atStart"
    let save ← fresh
    let body ← follow μ c { r with budget := 16, cutoff := save + 72 } here.facts atJoin here.plan here.state here.name start
    let some next := (← get).resume | do
      if first then return body
      tail := s!"(fun{factArgs here.facts} _ atStart => {body})"
      break
    modify fun w => { w with resume := none }
    let part : Summary := ⟨s!"transport{save}", r.point here.facts here.name, r.point next.facts next.name⟩
    let text := s!"theorem {part.name} {params} (k : {part.stop}) : {part.start} :=\n" ++
      s!"  fun{factArgs here.facts} _ {start} => {body}\n\n"
    modify fun w => { w with checks := w.checks ++ text }
    parts := parts.push part
    current := next
  let (joins, root) := joinTree params args parts
  modify fun w => { w with checks := w.checks ++ joins }
  return s!"({root.name} {args} {tail}{factArgs facts} _ {h})"

/-- A term proving the goal from `h`, a proof that state `name` (which is `s`)
    describes the machine. `facts` are the branch outcomes known on this path,
    as binder names and types; `atJoin` finishes a side of a branch, given
    the facts of the side. -/
partial def follow (μ : Nat) (c : Ctx) (r : Reading) (facts : List Fact)
    (atJoin : Join) (plan : Plan) (state : CState) (start proof : String) : GenM String := do
  if r.tree && (r.budget == 0 || (← get).next ≥ r.cutoff) then
    modify fun w => { w with resume := some ⟨plan, state, start, facts⟩ }
    return s!"(k{factArgs facts} _ {proof})"
  let r := if r.tree then { r with budget := r.budget - 1 } else r
  located (r.below.elim 0 (· + 1)) state.pc <| match plan, state, start, proof with
  -- In a turn that may leave, what a side knows is what its path knows.
  | .join, s, name, h =>
    match r.leave with
    | some lv => atJoin (lv.known.map fun (x, b, p) => ⟨p, x, b, none, false⟩) s name h
    | none => atJoin facts s name h
  | .into, _, _, _ | .block _, _, _, _ => throw "INTO or BLOCK outside two tests that lead to one block"
  | .back steps wit, s, name, h => do
    if steps > 400 then
      return ← firstSteps μ c r s name h wit fun s' name' h' wit' =>
        follow μ c r facts atJoin (.back (steps - 400) wit') s' name' h'
    if steps = 0 ∧ r.leave.isNone then
      modify fun w => { w with ends := (name, s) :: w.ends }
      return s!"({r.kont} _ {h})"
    match advance μ c steps 0 s wit with
    | .at n back _ =>
      let i ← fresh
      let nameB ← addState back
      addCheck s!"seg{i}" s!"segOk μ {r.ctx} {n} {name} {nameB} {← addWitness wit}"
      let wr ← inRegionCheck r i s back name nameB
      match r.leave with
      | none =>
        modify fun w => { w with ends := (nameB, back) :: w.ends }
        return s!"({r.rule "seg_sound" "seg_to"} seg{i}{wr} {h} fun _ h{i} => {r.kont} _ h{i})"
      | some lv =>
        -- A turn that may leave comes back with what it requires known
        -- to hold, the node that stops the loop known to be zero, and
        -- each component what the kernel's turn leaves on the path
        -- taken.
        let read (hd t : Tag) : Tag := match hd with
          | .is vj =>
            match c.node vj with
            | some (.wvar j) => (nth? lv.next j).elim t Tag.is
            | _ => t
          | _ => t
        let chosen : CState := { back with tags := List.zipWith read lv.head.tags back.tags }
        if !readOk μ c lv.facts lv.fuel back chosen then
          throw s!"a turn that leaves by itself does not come back with what the kernel's turn leaves: it holds {back.tags.map tag}, to be read as {chosen.tags.map tag} knowing {lv.text}"
        if !goesOk c lv.stop lv.facts lv.fuel then
          throw s!"a turn comes back on a path that does not know the node that stops its loop to be zero, knowing {lv.text}"
        let nameC ← addState chosen
        addCheck s!"read{i}" s!"readOk μ {r.ctx} {lv.text} {lv.fuel} {nameB} {nameC}"
        addCheck s!"goes{i}" s!"goesOk {r.ctx} {lv.stopText} {lv.text} {lv.fuel}"
        let held ← lv.held c r.ctx s!"{i}"
        modify fun w => { w with ends := (nameC, chosen) :: w.ends }
        return s!"({r.rule "seg_sound" "seg_to"} seg{i}{wr} {h} fun _ h{i} =>\n" ++
          s!"      {r.kont} _ {held} (goes_on (r := r) (σ := σ) {r.ctx}_ok goes{i} {lv.proof})\n" ++
          s!"        (read_under {r.ctx}_ok read{i} {lv.proof} h{i}))"
    | .done n => throw s!"the code returns {n} steps into a turn of a loop"
    | .fail n bad => throw (atSite s!"the checker refuses step {n} of a turn" (pc := bad.pc))
  | .guard .., _, _, _ => throw "GUARD outside an array loop's head"
  | .direct .., _, _, _ => throw "direct turn needs the array checker"
  | .leaves .., _, _, _ => throw "LEAVES outside a loop's turn"
  | .leave cond steps wit taken out rest, s, name, h => do
    let some lv := r.leave | throw "LEAVE outside a turn that leaves its loop by itself"
    if steps > 400 then
      return ← firstSteps μ c r s name h wit fun s' name' h' wit' =>
        follow μ c r facts atJoin (.leave cond (steps - 400) wit' taken out rest) s' name' h'
    match advance μ c steps 0 s wit with
    | .at n atJumpi _ =>
      -- The node the code tests is what the plan's is on this path.
      let fork := fun x => cforkVal μ c x atJumpi <|> turnJump μ c x atJumpi
      let cond := if (fork cond).isSome then cond else under c lv.facts lv.fuel cond
      let rule := if (cforkVal μ c cond atJumpi).isSome then "forkVal" else "turnJump"
      let some (sT, sE) := fork cond
        | throw (atSite "no branch on this node" (node := cond) (pc := atJumpi.pc))
      let i ← fresh
      let nameT ← addState sT
      let nameF ← addState sE
      addCheck s!"fork{i}" s!"{rule}Ok μ {r.ctx} {n} {name} {cond} {nameT} {nameF} {← addWitness wit}"
      -- Each side knows how the test came out.
      let side (nz : Bool) : Reading := { r with leave := some { lv with known := lv.known ++ [(cond, nz, s!"c{i}")] } }
      let (sOut, nameOut, sOn, nameOn) := if taken then (sT, nameT, sE, nameF) else (sE, nameF, sT, nameT)
      let termOut ← follow μ c (side taken) facts atJoin out sOut nameOut s!"h{i}"
      let termOn ← follow μ c (side !taken) facts atJoin rest sOn nameOn s!"h{i}"
      let (termT, termF) := if taken then (termOut, termOn) else (termOn, termOut)
      let wr ← inRegionCheck r i s sT name nameT "t"
      let more ← if rule == "turnJump" then inRegionCheck r i s sE name nameF "e" else pure ""
      return s!"({rule}_{if r.region.isSome then "in" else "to"} {r.ctx}_ok {r.q} fork{i}{wr}{more} {h}\n  (fun c{i} _ h{i} => {termT})\n  (fun c{i} _ h{i} => {termF}))"
    | .done n => throw s!"the code returns {n} steps into a piece that should branch"
    | .fail n bad => throw (atSite s!"the checker refuses step {n} before a way out of a turn" (pc := bad.pc))
  | .out steps wit, s, name, h => do
    let some lv := r.leave | throw "OUT outside a turn that leaves its loop by itself"
    if steps > 400 then
      return ← firstSteps μ c r s name h wit fun s' name' h' wit' =>
        follow μ c r facts atJoin (.out (steps - 400) wit') s' name' h'
    match advance μ c steps 0 s wit with
    | .at n left _ =>
      let i ← fresh
      let nameL ← addState left
      addCheck s!"seg{i}" s!"segOk μ {r.ctx} {n} {name} {nameL} {← addWitness wit}"
      if !leaveOk μ c lv.next lv.size lv.stop lv.facts lv.fuel lv.exit left then
        throw (atSite s!"a way out of a turn does not come to the loop's exit with what the kernel's turn leaves: it holds {left.tags.map tag}, the exit {lv.exit.tags.map tag}, knowing {lv.text}" (pc := left.pc))
      addCheck s!"leave{i}" s!"leaveOk μ {r.ctx} next{lv.i} {lv.size} {lv.stopText} {lv.text} {lv.fuel} {lv.nameE} {nameL}"
      let held ← lv.held c r.ctx s!"{i}"
      let wr ← inRegionCheck r i s left name nameL
      return s!"({r.rule "seg_sound" "seg_to"} seg{i}{wr} {h} fun _ h{i} =>\n" ++
        s!"      have l{i} := leave_transfer (r := r) (σ := σ) {r.ctx}_ok leave{i} {lv.proof} h{i}\n" ++
        s!"      s{lv.i} _ {held} l{i}.1 l{i}.2)"
    | .done n => throw s!"the code returns {n} steps into a way out of a turn"
    | .fail n bad => throw (atSite s!"the checker refuses step {n} of a way out of a turn" (pc := bad.pc))
  | .ret steps wit, s, name, h => do
    if steps > 400 then
      return ← firstSteps μ c r s name h wit fun s' name' h' wit' =>
        follow μ c r facts atJoin (.ret (steps - 400) wit') s' name' h'
    -- A function that writes at an address leaves no result on the stack.
    let some fn := r.fns.find? (fun f => some f.number == r.below)
      | throw "missing return convention"
    let outs := fn.outs
    if !retOk μ c r.kernel.outs r.args outs steps s wit then
      throw (atSite s!"the checker refuses the end of a function: {steps} steps do not come to a JUMP to its return address over its results alone" (pc := s.pc))
    let i ← fresh
    -- To the JUMP, a piece like any other; then the JUMP back.
    match advance μ c steps 0 s wit with
    | .at n atJump _ =>
      let nameJ ← if n = 0 then pure name else addState atJump
      let reach ← if n = 0 then pure "" else do
        addCheck s!"seg{i}" s!"segOk μ {r.ctx} {n} {name} {nameJ} {← addWitness wit}"
        let wr ← inRegionCheck r i s atJump name nameJ
        pure s!"{r.rule "seg_sound" "seg_to"} seg{i}{wr} {h} fun _ j{i} =>\n  "
      addCheck s!"ret{i}" s!"retOk μ {r.ctx} {r.next} {r.args} {list (outs.map toString)} 0 {nameJ} []"
      modify fun w => { w with exit := some (nameJ, atJump.mem), lasts := (r.below.getD 0, s, steps, wit, atJump) :: w.lasts }
      return s!"({reach}ret_fn_in {r.ctx}_ok {r.q} ret{i} {if n = 0 then h else s!"j{i}"} hk hρ kont)"
    | _ => throw "the checker does not reach the end of a function"
  | .call f steps wit res rest, s, name, h => do
    if steps > 400 then
      return ← firstSteps μ c r s name h wit fun s' name' h' wit' =>
        follow μ c r facts atJoin (.call f (steps - 400) wit' res rest) s' name' h'
    let some fn := r.fns.find? (·.number == f) | throw (atSite "the plan does not have the function" (unit := some (f + 1)))
    let some first := res.head? | throw (atSite "a call of the function with no result" (unit := some (f + 1)))
    let some (wcall _ args _) := c.node first | throw (atSite "this node is no result of a call" (node := first))
    if r.span.isSome then throw "a call in a function that writes at an address is not followed yet"
    match advance μ c steps 0 s wit with
    | .at n atJump _ =>
      let ret := atJump.pc + 1
      -- What the function may write is no longer known, but what it left
      -- at the address it was given; the rest of what was remembered stays.
      let some (region, exit) := (← get).regions.lookup f | throw (atSite "the function is called before it is followed" (unit := some (f + 1)))
      let some body := bodyAt r.kernel.bodies f | throw (atSite "the kernel does not have the function" (unit := some (f + 1)))
      let (d, land, after) := afterCall fn region exit body.next res atJump
      let onStack := if fn.at_.isSome then [] else res
      let (lo, hi) := fn.bounds
      if !callOk μ c f args fn.ins fn.outs onStack fn.entry ret region fn.span d lo hi exit body.next land atJump after then
        throw (atSite "the checker refuses the call of the function" (unit := some (f + 1)) (pc := atJump.pc))
      let i ← fresh
      let nameJ ← addState atJump
      addCheck s!"seg{i}" s!"segOk μ {r.ctx} {n} {name} {nameJ} {← addWitness wit}"
      let wr ← inRegionCheck r i s atJump name nameJ
      let nameA ← addState after
      let nats (l : List Nat) := list (l.map toString)
      addCheck s!"call{i}" <|
        s!"callOk μ {r.ctx} {f} {nats args} {nats fn.ins} {nats fn.outs} {nats onStack} {fn.entry} {ret} region{f} span{f} " ++
        s!"{d} {lo} {hi} exit{f} lowNext{f} {list (land.map segText)} {nameJ} {nameA}"
      -- In a function: the region of the one called lies in its own.
      let all := spanAt { word := fun _ => d, arr := fun _ => [] } fn.span ++ region
      let sub ← match r.region with
        | some mine => do
          modify fun w => { w with wrote := w.wrote ++ gone all }
          addCheck s!"sub{i}" s!"regionSub (spanAt \{ word := fun _ => {d}, arr := fun _ => [] } span{f} ++ region{f}) {mine}"
          pure s!" sub{i}"
        | none => pure ""
      let restTerm ← follow μ c r facts atJoin rest after nameA s!"h{i}"
      return s!"({r.rule "seg_sound" "seg_to"} seg{i}{wr} {h} fun _ a{i} =>\n" ++
        s!"  {if r.region.isSome then "call_in" else "call_to"} {r.ctx}_ok {r.q} (args := {nats args}) (fncode{f} cd) ({r.calledAt s!"fnAt{f}"}) call{i}{sub} a{i} fun _ h{i} =>\n" ++
        s!"  {restTerm})"
    | .done n => throw s!"the code returns {n} steps into a piece that should call a function"
    | .fail n bad => throw (atSite s!"the checker refuses step {n} before a call" (pc := bad.pc))
  | .turns b count size steps wit head order turn rest, s, name, h => do
    if steps > 400 then
      return ← firstSteps μ c r s name h wit fun s' name' h' wit' =>
        follow μ c r facts atJoin (.turns b count size (steps - 400) wit' head order turn rest) s' name' h'
    let some body := bodyAt r.kernel.bodies b | throw (atSite "the kernel has no loop" (unit := some (b + 1)))
    let some init := loopInit r.kernel.nodes b count | throw (atSite "the kernel has no loop" (unit := some (b + 1)))
    match advance μ c steps 0 s wit with
    | .at n arrive _ =>
      let i ← fresh
      let cb : Ctx := ⟨ofList body.nodes, body.nodes.length, c.table, c.stop, c.code, []⟩
      -- What the loop's code does not see is put aside while it is followed.
      let seen := seenBy size arrive.tags
      let hidden := arrive.tags.drop seen
      let top : CState := ⟨arrive.pc, arrive.tags.take seen, arrive.mem⟩
      -- A body that asks or stops: its turn may leave the loop by itself,
      -- and may revert.
      let ends := !body.isPlain
      let breqs := downReqs body.requires
      let failing := !breqs.isEmpty
      let turn := match turn with
        | .leaves inner => inner
        | other => other
      -- Words stored before the loop that a turn finds in memory are kept at the head.
      let single := match turn with
        | .back steps turnWit => some (steps, turnWit)
        | _ => none
      let (atHead, mid, lits) := headKeeping μ c cb body init size head order single top
      let keeps := atHead.mem.length != lits.length
      let (taken, exit) ← headFork μ cb size head atHead
      let mut afterTags : List Tag := []
      for t in exit.tags do
        match t with
        | .is j =>
          let some at_ := loopNode r.kernel.nodes b count init j | throw s!"the kernel has no node for component {j} of a loop"
          afterTags := afterTags ++ [.is at_]
        | other => afterTags := afterTags ++ [other]
      -- After the loop, of memory the literal words: a word of the state is
      -- a node of the body, which the code after the loop does not have.
      let afterMem := if keeps then lits else exit.mem
      let afterTop : CState := ⟨exit.pc, afterTags, afterMem⟩
      let after : CState := ⟨exit.pc, afterTags ++ hidden, afterMem⟩
      let nameA ← addState arrive
      addCheck s!"seg{i}" s!"segOk μ {r.ctx} {n} {name} {nameA} {← addWitness wit}"
      let wr ← inRegionCheck r i s arrive name nameA
      -- What was remembered of memory and the loop's exit forgets, a value
      -- stored before the loop, is put aside while the loop is followed
      -- (`aside_in`): the loop is then followed as in a region of its own,
      -- what its pieces write, and what lies outside it is still there
      -- after. In a function that writes at an address, always: the
      -- loop's rule is of a region at literal offsets.
      let lost := arrive.mem.any fun w => !afterMem.contains w
      let plainLoop := !ends
      if r.span.isSome && !plainLoop then throw "a loop that stops in a function that writes at an address is not followed yet"
      if failing && (r.back.isSome || !hidden.isEmpty) then
        throw "a loop whose turn requires, in a function, in a turn of a loop or over words its code does not see, is not followed yet"
      -- The kernel asks whether such a loop failed, by its first node.
      let askNode ← if !failing then pure none else do
        let some x := loopNode r.kernel.nodes b count init 0 | throw (atSite "the kernel has no node for the loop" (unit := some (b + 1)))
        if !r.asks.any (fun
            | .ran x' => x' == x
            | .ranIf _ x' => x' == x
            | _ => false) then
          throw (atSite "the kernel does not ask whether the loop of this node failed, and its turn requires" (node := x))
        pure (some x)
      let aside := r.span.isSome || ((← get).asides && lost)
      let outer := r
      let r : Reading := if aside then { r with back := some s!"hA{i}", region := some s!"aside{i}", span := none } else r
      let wroteBefore := (← get).wrote.length
      addDef s!"noncomputable def nodes{i} : List Node := {list (body.nodes.map node)}"
      addDef s!"noncomputable def next{i} : List Nat := {list (body.next.map toString)}"
      addDef (trieDef r.tree s!"bodyT{i}" "Node" node cb.graph).trimAsciiEnd.toString
      addDef s!"abbrev inside{i} : Ctx := ⟨bodyT{i}, {cb.nodes}, ctx.table, ctx.stop, ctx.code, []⟩"
      let (nameP, nameH, nameT, nameE, nameN) :=
        (← addState top, ← addState atHead, ← addState taken, ← addState exit, ← addState afterTop)
      let nameU ← if hidden.isEmpty then pure nameN else addState after
      let initText := list (init.map toString)
      let below := s!"loopsBelow μ cd {r.bodies} {b}"
      let bodyTerm := bodyText s!"nodes{i}" s!"next{i}" body
      let stopText := match body.stop with
        | some s => s!"(some {s})"
        | none => "none"
      modify fun w => { w with checks := w.checks ++
        s!"theorem bodies{i} : bodyAt {r.bodies} {b} = some ({bodyTerm}) := by decide +kernel\n\n" ++
        s!"theorem inside{i}_ok : CtxOk nodes{i} inside{i} := ⟨{graphProof r.tree cb.nodes}, table_ok⟩\n\n" ++
        (if ends then
          s!"theorem loop{i} (cd : Call) (r : Nat) (σ : St) :\n" ++
          s!"    {r.loops}.turned {b} r σ = turns μ cd ({below}) ({bodyTerm}) r σ :=\n" ++
          s!"  {match r.below with
              | none => s!"turnedOf_at μ cd bodies{i}"
              | some n => s!"turnedBelow_at μ cd bodies{i} {n} (by decide)"} r σ\n\n" ++
          (match askNode with
            | some x => s!"theorem asked{i} : {r.ctx}.node {x} = some (.loop {b} {count} {initText} [] (.word 0)) := by decide +kernel\n\n"
            | none => "")
        else
          s!"theorem loop{i} (cd : Call) (r : Nat) (σ : List Nat) :\n" ++
          s!"    {r.loops}.wturned {b} r σ = wturns μ cd ({below}) nodes{i} next{i} {size} r σ :=\n" ++
          s!"  {r.turnedAt s!"bodies{i}"} r σ\n\n") }
      if !keeps then
        addCheck s!"entry{i}" s!"entryOk μ {r.ctx} inside{i} {initText} {size} {count} {nameP} {nameH}"
      else
        addDef s!"noncomputable def mid{i} : List Seg := {list (mid.map fun w => s!"⟨{place w.place}, {w.len}, {tag w.tag}, {w.start}⟩")}"
        addCheck s!"entry{i}" s!"entryKeeps μ {r.ctx} inside{i} {initText} {size} {count} {nameP} {nameH} mid{i}"
      let entered := if keeps then "entry_keeps" else "entry_transfer"
      addCheck s!"fork{i}" s!"forkOk μ inside{i} {head} {nameH} {size} {nameT} {nameE} []"
      let wrF ← inRegionCheck r i atHead taken nameH nameT "f"
      -- Inside what is put aside, what is proved is of any set that goes back a step.
      let q := if hidden.isEmpty then r.q else s!"hQ{i}"
      -- Where the turn's own steps start, and what they end in.
      let (start, nameS, hS, kB) := (taken, nameT, s!"t{i}", s!"k{i}")
      -- A turn of a body that asks or stops knows nothing where it starts.
      let leaving ← if !ends then pure none else do
        if r.region.isSome then throw "a loop that stops in a function that writes at an address is not followed yet"
        if body.next.length ≠ size then throw (atSite s!"the loop leaves {body.next.length} words of a state of {size}" (unit := some (b + 1)))
        pure (some (Leaving.mk i body.next size breqs body.stop atHead exit nameE (cb.nodes + 1) []))
      let (turnTerm, nameB, back) ← match turn with
        | .back steps turnWit =>
          if leaving.isSome then throw (atSite "a turn of the loop asks or stops and is one piece: it tests nothing" (unit := some (b + 1)))
          match advance μ cb steps 0 start turnWit with
          | .at _ back _ =>
            let nameB ← addState back
            addCheck s!"turn{i}" s!"segOk μ inside{i} {steps} {nameS} {nameB} {← addWitness turnWit}"
            let wrT ← inRegionCheck r i start back nameS nameB "t"
            pure (s!"{if r.region.isSome then "seg_in" else "seg_to"} inside{i}_ok {q} turn{i}{wrT} {hS} {kB}", nameB, back)
          | .done _ => throw "a loop body returns"
          | .fail n bad => throw (atSite s!"the checker refuses step {n} of a loop body" (unit := some (b + 1)) (pc := bad.pc))
        | plan =>
          let inner : Reading := { r with
            tree := false, sem := s!"({below}) (wloopEnv {size} σ (r + 1)) nodes{i}", kernel := ⟨body.nodes, body.next, r.kernel.bodies, [], μ⟩,
            ctx := s!"inside{i}", back := some q, below := some b, kont := kB, leave := leaving, asks := [] }
          let term ← follow μ cb inner [] (fun _ _ _ _ => throw "JOIN in a turn of a loop") plan start nameS hS
          match (← get).ends with
          | (nameB, back) :: older =>
            modify fun w => { w with ends := older }
            pure (term, nameB, back)
          | [] => throw "a turn of a loop does not come back to its test"
      addCheck s!"step{i}" s!"stepOk inside{i} next{i} {size} {nameH} {nameB}"
      if !stepOk cb body.next size atHead back then
        throw (atSite "a turn of the loop does not come back to the state at its test: a call in it forgets memory, so it may read no table" (unit := some (b + 1)))
      -- A function's number names what it leaves of memory (`exit{f}`).
      let exitCheck := if r.fns.any (·.number == i) then s!"exitOf{i}" else s!"exit{i}"
      addCheck exitCheck s!"exitOk {r.ctx} inside{i} {b} {count} {initText} {size} {nameE} {nameN}"
      -- A turn of one piece names neither the turns left nor the state.
      let turned := match turn with
        | .back .. => "_ _"
        | _ => "r σ"
      -- Of a loop whose turn may fail, `X` says of the bytes it fails with
      -- that the kernel's outcome is to revert with them: what the code
      -- does in the turn, and what the kernel asks of the loop.
      let rule := if ends then
          s!"{if r.region.isSome then "loop_leaves_in" else "loop_leaves"} (Lb := {below}) (X := {if failing then s!"fun data => {r.goal} = .reverts data" else "fun _ => True"}) " ++
          s!"inside{i}_ok {q}\n    (next := next{i}) (size := {size}) (reqs := {requirements breqs}) (stop := {stopText}) rfl fork{i}{wrF}"
        else s!"{if r.region.isSome then "loop_in" else "loop_to"} (Lb := {below}) inside{i}_ok {q} fork{i}{wrF}"
      let failed := s!"(failed_with {r.ctx}_ok asked{i} (loop{i} cd _ _) f{i})"
      let refused ← match askNode with
        | none => pure "fun _ _ => trivial"
        | some x =>
          match r.refused facts (fun
              | .ran x' => if x' = x then some s!"(Refused.failed {failed})" else none
              | .ranIf u x' =>
                if x' = x then (facts.find? fun f => f.node == u && f.nz).map fun f => s!"(Refused.failedIf {f.name} {failed})"
                else none
              | _ => none) s!"the loop of node {x}" with
          | .ok proof => pure s!"fun _ f{i} => {refusalRule r.mode} {proof}"
          | .error why => throw why
      -- After it, the path knows that it did not fail.
      let (ranHave, ranFact) : String × List Fact := match askNode with
        | some x => (s!"\n  have n{i} := ran_done {r.ctx}_ok asked{i} (loop{i} cd _ _) e{i}", [⟨s!"n{i}", 0, false, some x, false⟩])
        | none => ("", [])
      let facts := facts ++ ranFact
      let looped (a : String) := if ends then
          s!"{rule}\n" ++
          s!"    (fun r σ _ t{i} k{i} s{i} {if failing then s!"x{i}" else "_"} => {turnTerm}) step{i} (den μ cd {r.sem} {count}) _ _\n" ++
          s!"    ({entered} {r.ctx}_ok inside{i}_ok entry{i} {a})\n    (fun _ _ _ e{i} d{i} =>{ranHave}"
        else s!"{rule}\n" ++
          s!"    (fun {turned} _ t{i} k{i} => {turnTerm}) step{i} (den μ cd {r.sem} {count}) _ _\n" ++
          s!"    ({entered} {r.ctx}_ok inside{i}_ok entry{i} {a}) fun _ d{i} =>"
      let closing := if ends then s!")\n    ({refused})" else ""
      let out := if ends then s!"(exit_at {r.ctx}_ok inside{i}_ok (wturned_done (loop{i} cd _ _) e{i}) {exitCheck} d{i})"
        else s!"(exit_transfer {r.ctx}_ok inside{i}_ok (loop{i} cd) {exitCheck} d{i})"
      if aside then
        -- The loop's region: where its pieces wrote, a function's among them.
        let region ← match regionOf ((← get).wrote.drop wroteBefore) [] with
          | .ok region => pure region
          | .error why => throw why
        addDef s!"/-- The stretches of memory the loop on body {b} may write. -/\nnoncomputable def aside{i} : Region := {regionText region}"
        let kept : CState := ⟨after.pc, after.tags, gone region ++ arrive.mem⟩
        let nameK ← addState kept
        modify fun w => { w with put := w.put ++ [(region, arrive, after, kept)] }
        addCheck s!"kept{i}" s!"asideOk aside{i} {nameA} {nameU} {nameK}"
        -- In a function: the loop's region lies in the function's.
        let (asideRule, sub) ← match outer.region with
          | some mine => do
            addCheck s!"sub{i}" s!"regionSub aside{i} {mine}"
            pure ("aside_in", if outer.span.isSome then s!" (fun _ hin => inRegion_right (regionSub_in sub{i} hin))"
              else s!" (fun _ hin => regionSub_in sub{i} hin)")
          | none => pure (if failing then "aside_reaches" else "aside_to", "")
        let inner ← if hidden.isEmpty then pure s!"{looped s!"b{i}"}\n    kA{i} _ {out}{closing}" else do
          addCheck s!"under{i}" s!"underOk {seen} {nameA} {nameP} {nameN} {nameU}"
          pure <| s!"under_in hA{i} under{i} b{i}\n" ++
            s!"  (fun _ hQ{i} _ p{i} kont{i} => {looped s!"p{i}"}\n    kont{i} _ {out}{closing})\n  fun _ u{i} => kA{i} _ u{i}"
        let restTerm ← follow μ c outer facts atJoin rest kept nameK s!"s{i}"
        return s!"({outer.rule "seg_sound" "seg_to"} seg{i}{wr} {h} fun _ a{i} =>\n  {asideRule} {outer.q}{sub} kept{i} a{i}\n" ++
          s!"  (fun _ hA{i} {if failing then s!"abort{i} " else ""}_ b{i} kA{i} => {inner})\n  fun _ s{i} =>\n  {restTerm})"
      if hidden.isEmpty then
        let restTerm ← follow μ c r facts atJoin rest after nameU out
        return s!"({r.rule "seg_sound" "seg_to"} seg{i}{wr} {h} fun _ a{i} =>\n  {looped s!"a{i}"}\n  {restTerm}{closing})"
      else
        addCheck s!"under{i}" s!"underOk {seen} {nameA} {nameP} {nameN} {nameU}"
        let restTerm ← follow μ c r facts atJoin rest after nameU s!"u{i}"
        return s!"({r.rule "seg_sound" "seg_to"} seg{i}{wr} {h} fun _ a{i} =>\n  {if r.region.isSome then "under_in" else "under_to"} {r.q} under{i} a{i}\n" ++
          s!"  (fun _ hQ{i} _ p{i} kont{i} => {looped s!"p{i}"}\n    kont{i} _ {out}{closing})\n  fun _ u{i} =>\n  {restTerm})"
    | .done n => throw s!"the code returns {n} steps into a piece that should reach a loop"
    | .fail n bad => throw (atSite s!"the checker refuses step {n} before a loop" (pc := bad.pc))
  | .last steps wit, s, name, h => do
    if r.back.isSome then throw "the code returns inside a function or a turn of a loop"
    -- A long last piece is cut like any other.
    if steps > 400 then
      match advance μ c 400 0 s wit with
      | .at n s' wit' =>
        let i ← fresh
        let name' ← addState s'
        addCheck s!"seg{i}" s!"segOk μ ctx {n} {name} {name'} {← addWitness (wit.take (wit.length - wit'.length))}"
        let rest ← follow μ c r facts atJoin (.last (steps - 400) wit') s' name' s!"h{i}"
        return s!"(seg_sound ctx_ok seg{i} {h} fun _ h{i} =>\n  {rest})"
      | .done n => throw s!"the code returns after {n} steps, sooner than its plan says"
      | .fail n bad => throw (atSite s!"the checker refuses step {n} of the last piece" (pc := bad.pc))
    else
    if r.mode.dynamic then
      let .at n endState _ := advance μ c steps 0 s wit | throw "cannot reach dynamic return"
      unless r.mode.check μ c endState do throw "invalid dynamic return descriptor or instructions"
      let i ← fresh
      let finalName ← addState endState
      addCheck s!"seg{i}" s!"segOk μ ctx {n} {name} {finalName} {← addWitness wit}"
      addCheck s!"last{i}" s!"{r.mode.checkText} μ ctx {finalName}"
      return s!"(seg_sound ctx_ok seg{i} {h} fun _ end{i} => {r.mode.prefixName}{r.lastRule} ctx_ok last{i} end{i} {← r.held facts})"
    else
    match advance μ c steps 0 s wit with
    | .done n =>
      let i ← fresh
      addCheck s!"last{i}" s!"lastOk μ ctx {n} {name} {← addWitness wit}"
      return s!"({r.lastRule} ctx_ok last{i} {h} {← r.held facts})"
    | .at n bad _ => throw (atSite s!"the code does not return within {n} steps" (pc := bad.pc))
    | .fail n bad => throw (atSite s!"the checker refuses step {n} of the last piece" (pc := bad.pc))
  | .seg steps wit rest, s, name, h => do
    if steps = 0 then
      follow μ c r facts atJoin rest s name h
    else
      let size := min steps 400
      match advance μ c size 0 s wit with
      | .at n s' wit' =>
        let i ← fresh
        let name' ← addState s'
        addCheck s!"seg{i}" s!"segOk μ {r.ctx} {n} {name} {name'} {← addWitness (wit.take (wit.length - wit'.length))}"
        let wr ← inRegionCheck r i s s' name name'
        let rest ← follow μ c r facts atJoin (.seg (steps - size) wit' rest) s' name' s!"h{i}"
        return s!"({r.rule "seg_sound" "seg_to"} seg{i}{wr} {h} fun _ h{i} =>\n  {rest})"
      | .done n => throw s!"the code returns {n} steps into a piece that should go on"
      | .fail n bad => throw (atSite s!"the checker refuses step {n} of a piece" (pc := bad.pc))
  | .both x y steps wit rest, s, name, h => do
    if r.back.isSome then throw "combined requirements outside the main code"
    let .at n before _ := advance μ c steps 0 s wit | throw "cannot reach combined requirements"
    let some (t,f) := bothZero μ c x y before | throw "invalid combined requirements"
    let i ← fresh
    let a ← addState before
    let b ← addState t
    let z ← addState f
    addCheck s!"seg{i}" s!"segOk μ ctx {n} {name} {a} {← addWitness wit}"
    addCheck s!"pair{i}" s!"decide (bothZero μ ctx {x} {y} {a} = some ({b},{z}))"
    addCheck s!"revert{i}" s!"revertOk μ ctx 3 {z} [] []"
    let first ← r.failsAt facts x s!"cx{i}"
    let fs := facts ++ [⟨s!"cx{i}", x, true, none, false⟩]
    let second ← r.failsAt fs y s!"cy{i}"
    let term ← follow μ c r (fs ++ [⟨s!"cy{i}", y, true, none, false⟩]) atJoin rest t b s!"h{i}"
    let fail (why : String) := s!"{r.revertRule} {why} (revert_sound ctx_ok revert{i} h{i})"
    return s!"(seg_sound ctx_ok seg{i} {h} fun _ j{i} =>\n  bothZero_sound ctx_ok pair{i} j{i}\n" ++
      s!"  (fun cx{i} cy{i} _ h{i} => {term})\n  (fun cx{i} _ h{i} => {fail first})\n" ++
      s!"  (fun cx{i} cy{i} _ h{i} => {fail second}))"
  | .require cond steps wit revert rest, s, name, h => do
    if r.back.isSome && r.leave.isNone then throw "a requirement inside a function or a turn of a loop whose body asks nothing"
    if steps > 400 then
      return ← firstSteps μ c r s name h wit fun s' name' h' wit' =>
        follow μ c r facts atJoin (.require cond (steps - 400) wit' revert rest) s' name' h'
    -- In a turn: the test is of a node of the body, as the path reads it,
    -- and where it fails the code reverts with the bytes of the first of
    -- the turn's requirements that fails there.
    if let some lv := r.leave then
      match advance μ c steps 0 s wit with
      | .at n atJumpi _ =>
        let fork := fun x => cforkVal μ c x atJumpi <|> turnJump μ c x atJumpi
        let cond := if (fork cond).isSome then cond else under c lv.facts lv.fuel cond
        let rule := if (cforkVal μ c cond atJumpi).isSome then "forkVal" else "turnJump"
        let some (sT, sE) := fork cond
          | throw (atSite "no branch on this node" (node := cond) (pc := atJumpi.pc))
        let i ← fresh
        let nameT ← addState sT
        let nameE ← addState sE
        addCheck s!"fork{i}" s!"{rule}Ok μ {r.ctx} {n} {name} {cond} {nameT} {nameE} {← addWitness wit}"
        let data ← match advance μ c revert 0 sE [] with
          | .at _ atRevert _ =>
            match crevert c atRevert with
            | some data => pure data
            | none => throw (atSite "no REVERT the checker can read" (pc := atRevert.pc))
          | _ => throw (atSite "the checker does not reach the REVERT of the requirement on this node" (node := cond))
        addCheck s!"revert{i}" s!"revertOk μ {r.ctx} {revert} {nameE} [] {bytes data}"
        let side (nz : Bool) : Leaving := { lv with known := lv.known ++ [(cond, nz, s!"c{i}")] }
        let fails ← (side false).failsAt c r.ctx s!"{i}" data
        let restTerm ← follow μ c { r with leave := some (side true) } facts atJoin rest sT nameT s!"h{i}"
        let wr ← inRegionCheck r i s sT name nameT "t"
        let more ← if rule == "turnJump" then inRegionCheck r i s sE name nameE "e" else pure ""
        return s!"({rule}_{if r.region.isSome then "in" else "to"} {r.ctx}_ok {r.q} fork{i}{wr}{more} {h}\n  (fun c{i} _ h{i} => {restTerm})\n" ++
          s!"  (fun c{i} _ h{i} => {if r.region.isSome then s!"abort{lv.i} _ " else ""}(revert_in (x{lv.i} _ {fails}) (revert_sound {r.ctx}_ok revert{i} h{i}))))"
      | .done n => throw s!"the code returns {n} steps into a piece that should test a requirement"
      | .fail n bad => throw (atSite s!"the checker refuses step {n} before a requirement of a turn" (pc := bad.pc))
    else
    match advance μ c steps 0 s wit with
    | .at n atJumpi _ =>
      let i ← fresh
      -- Inside a side of a branch the word tested is the side's, and the
      -- requirement's node is the choice of it: the state at the JUMPI is
      -- read again with that slot as the node, a choice at a time, by the
      -- facts of the path (`choose_sound`).
      let reversed := reversedFork μ c cond atJumpi
      let rule := if reversed.isSome then "reversedFork" else "forkVal"
      let (sT, sE, nameT, nameE, h, before) ← match reversed <|> cforkVal μ c cond atJumpi with
        | some (sT, sE) => do
          let nameT ← addState sT
          let nameE ← addState sE
          addCheck s!"fork{i}" s!"{rule}Ok μ ctx {n} {name} {cond} {nameT} {nameE} {← addWitness wit}"
          pure (sT, sE, nameT, nameE, h, "")
        | none => do
          let (dest, top, below) ← match atJumpi.tags with
            | dest :: top :: below => pure (dest, top, below)
            | _ => throw (atSite "no branch on this node" (node := cond) (pc := atJumpi.pc))
          let some chain := readAs μ c facts top cond
            | throw (atSite "no branch on this node" (node := cond) (pc := atJumpi.pc))
          let (nameJ, before) ← if n = 0 then pure (name, "") else do
            let nameJ ← addState atJumpi
            addCheck s!"seg{i}" s!"segOk μ ctx {n} {name} {nameJ} {← addWitness wit}"
            pure (nameJ, s!"seg_sound ctx_ok seg{i} {h} fun _ s{i} =>\n  ")
          let mut read := if n = 0 then h else s!"s{i}"
          let mut nameR := nameJ
          let mut atR := atJumpi
          for ((f, o), j) in chain.zipIdx do
            let next : CState := ⟨atJumpi.pc, dest :: .is o :: below, atJumpi.mem⟩
            let nameN ← addState next
            addCheck s!"read{i}x{j}" s!"chooseOk μ ctx {f.node} {f.nz} {nameR} {nameN}"
            read := s!"(choose_sound ctx_ok {f.name} read{i}x{j} {read})"
            nameR := nameN
            atR := next
          let some (sT, sE) := cforkVal μ c cond atR
            | throw (atSite "no branch on this node" (node := cond) (pc := atJumpi.pc))
          let nameT ← addState sT
          let nameE ← addState sE
          addCheck s!"fork{i}" s!"{rule}Ok μ ctx 0 {nameR} {cond} {nameT} {nameE} []"
          pure (sT, sE, nameT, nameE, read, before)
      -- The data is what the checker reads at the REVERT; the kernel must say the same.
      let data ← match advance μ c revert 0 sE [] with
        | .at _ atRevert _ =>
          match crevert c atRevert with
          | some data => pure data
          | none => throw (atSite "no REVERT the checker can read" (pc := atRevert.pc))
        | _ => throw (atSite "the checker does not reach the REVERT of the requirement on this node" (node := cond))
      addCheck s!"revert{i}" s!"revertOk μ ctx {revert} {nameE} [] {bytes data}"
      -- A node this path has required already is not zero here: the
      -- second test of it cannot fail, whatever it would revert with,
      -- and tells the path nothing new.
      if let some known := facts.find? fun f => f.node == cond && f.nz then
        let restTerm ← follow μ c r facts atJoin rest sT nameT s!"h{i}"
        return s!"({before}{rule}_sound ctx_ok fork{i} {h}\n  (fun _ _ h{i} => {restTerm})\n" ++
          s!"  (fun c{i} _ _ => absurd c{i} {known.name}))"
      let failing ← r.failsAt facts cond s!"c{i}"
      let restTerm ← follow μ c r (facts ++ [⟨s!"c{i}", cond, true, none, false⟩]) atJoin rest sT nameT s!"h{i}"
      return s!"({before}{rule}_sound ctx_ok fork{i} {h}\n  (fun c{i} _ h{i} => {restTerm})\n" ++
        s!"  (fun c{i} _ h{i} => {r.revertRule} {failing} (revert_sound ctx_ok revert{i} h{i})))"
    | .done n => throw s!"the code returns {n} steps into a piece that should test a requirement"
    | .fail n bad => throw (atSite s!"the checker refuses step {n} before a requirement" (pc := bad.pc))
  | .loop b count size steps wit head order turn turnWit rest, s, name, h => do
    if steps > 400 then
      return ← firstSteps μ c r s name h wit fun s' name' h' wit' =>
        follow μ c r facts atJoin (.loop b count size (steps - 400) wit' head order turn turnWit rest) s' name' h'
    -- In a function, or with something on the stack its code does not
    -- see, the loop is followed as one whose turn is a plan.
    let aside := match advance μ c steps 0 s wit, bodyAt r.kernel.bodies b, loopInit r.kernel.nodes b count with
      | .at _ arrive _, some body, some init =>
        seenBy size arrive.tags < arrive.tags.length || !(keptBefore μ c body init size arrive.mem).isEmpty
      | _, _, _ => false
    -- And so on the second pass, where memory may be put aside over it.
    let ends := ((bodyAt r.kernel.bodies b).map (!·.isPlain)).getD false
    if r.back.isSome || aside || ends || (← get).asides then
      return ← follow μ c r facts atJoin (.turns b count size steps wit head order (.back turn turnWit) rest) s name h
    let some body := bodyAt r.kernel.bodies b | throw (atSite "the kernel has no loop" (unit := some (b + 1)))
    let some init := loopInit r.kernel.nodes b count | throw (atSite "the kernel has no loop" (unit := some (b + 1)))
    match advance μ c steps 0 s wit with
    | .at n arrive _ =>
      let i ← fresh
      let cb : Ctx := ⟨ofList body.nodes, body.nodes.length, c.table, c.stop, c.code, []⟩
      let atHead := headState arrive size order
      let (taken, exit, back) ← (turnFrom μ cb size head turn turnWit atHead).mapError (atSite · (unit := some (b + 1)))
      -- After the loop the state is the kernel's `wloop` nodes.
      let mut afterTags : List Tag := []
      for t in exit.tags do
        match t with
        | .is j =>
          let some at_ := loopNode r.kernel.nodes b count init j | throw s!"the kernel has no node for component {j} of a loop"
          afterTags := afterTags ++ [.is at_]
        | other => afterTags := afterTags ++ [other]
      let after : CState := ⟨exit.pc, afterTags, exit.mem⟩
      let nameA ← addState arrive
      addCheck s!"seg{i}" s!"segOk μ ctx {n} {name} {nameA} {← addWitness wit}"
      addDef s!"noncomputable def nodes{i} : List Node := {list (body.nodes.map node)}"
      addDef s!"noncomputable def next{i} : List Nat := {list (body.next.map toString)}"
      addDef (trieDef r.tree s!"bodyT{i}" "Node" node cb.graph).trimAsciiEnd.toString
      addDef s!"abbrev inside{i} : Ctx := ⟨bodyT{i}, {cb.nodes}, ctx.table, ctx.stop, ctx.code, []⟩"
      let (nameH, nameT, nameE, nameB, nameN) :=
        (← addState atHead, ← addState taken, ← addState exit, ← addState back, ← addState after)
      let initText := list (init.map toString)
      modify fun w => { w with checks := w.checks ++
        s!"theorem bodies{i} : bodyAt {r.bodies} {b} = some (.plain nodes{i} next{i}) := by decide +kernel\n\n" ++
        s!"theorem inside{i}_ok : CtxOk nodes{i} inside{i} := ⟨{graphProof r.tree cb.nodes}, table_ok⟩\n\n" ++
        s!"theorem loop{i} (cd : Call) (r : Nat) (σ : List Nat) :\n" ++
        s!"    loopsOf μ cd {r.bodies} {b} r σ = wturns μ cd (loopsBelow μ cd {r.bodies} {b}) nodes{i} next{i} {size} r σ :=\n" ++
        s!"  loopsOf_at μ cd bodies{i} r σ\n\n" }
      addCheck s!"entry{i}" s!"entryOk μ ctx inside{i} {initText} {size} {count} {nameA} {nameH}"
      addCheck s!"fork{i}" s!"forkOk μ inside{i} {head} {nameH} {size} {nameT} {nameE} []"
      addCheck s!"turn{i}" s!"segOk μ inside{i} {turn} {nameT} {nameB} {← addWitness turnWit}"
      addCheck s!"step{i}" s!"stepOk inside{i} next{i} {size} {nameH} {nameB}"
      addCheck s!"exit{i}" s!"exitOk ctx inside{i} {b} {count} {initText} {size} {nameE} {nameN}"
      let out := s!"(exit_transfer ctx_ok inside{i}_ok (loop{i} cd) exit{i} d{i})"
      let restTerm ← follow μ c r facts atJoin rest after nameN out
      return s!"(seg_sound ctx_ok seg{i} {h} fun _ a{i} =>\n" ++
        s!"  loop_sound (Lb := loopsBelow μ cd {r.bodies} {b}) inside{i}_ok fork{i} turn{i} step{i} (den μ cd {r.sem} {count}) _ _\n" ++
        s!"    (entry_transfer ctx_ok inside{i}_ok entry{i} a{i}) fun _ d{i} =>\n  {restTerm})"
    | .done n => throw s!"the code returns {n} steps into a piece that should reach a loop"
    | .fail n bad => throw (atSite s!"the checker refuses step {n} before a loop" (pc := bad.pc))
  | .fork cond steps wit other taken ites asked rest named, s, name, h => do
    if steps > 400 then
      return ← firstSteps μ c r s name h wit fun s' name' h' wit' =>
        follow μ c r facts atJoin (.fork cond (steps - 400) wit' other taken ites asked rest named) s' name' h'
    if r.back.isSome ∧ r.leave.isNone ∧ !asked.isEmpty then throw "a requirement inside a function or a turn of a loop whose body asks nothing"
    match advance μ c steps 0 s wit with
    | .at n atJumpi _ =>
      let reversed := if r.back.isNone then reversedFork μ c cond atJumpi else none
      let rule := if reversed.isSome then "reversedFork" else "forkVal"
      let some (sT, sE) := reversed <|> cforkVal μ c cond atJumpi
        | throw (atSite "no branch on this node" (node := cond) (pc := atJumpi.pc))
      let i ← fresh
      let nameT ← addState sT
      let nameE ← addState sE
      addCheck s!"fork{i}" s!"{rule}Ok μ {r.ctx} {n} {name} {cond} {nameT} {nameE} {← addWitness wit}"
      -- A requirement asked twice, or known before the branch, is one fact.
      let asked := asked.eraseDups.filter fun req => !facts.any fun f => f.node == req && f.nz
      let asked : List Nat := match r.leave with
        | some lv => asked.filter fun req => !lv.known.any fun (x, b, _) => x == req && b
        | none => asked
      -- A loop the kernel asks about that a side runs: what the kernel
      -- asks of it comes to the join as a fact, which each side proves.
      let ran : List (Nat × Option Nat) := r.asks.filterMap fun ask =>
        let run (x : Nat) : Bool := match c.node x with
          | some (wloop b count _ _) => (other.loops ++ taken.loops).contains (b, count)
          | _ => false
        match ask with
        | .ran x => if run x && !facts.any (fun f => f.ran == some x && !f.under) then some (x, none) else none
        | .ranIf u x => if run x && (passed facts u x).isNone then some (x, some u) else none
        | _ => none
      -- Each side ends by reading its state as the joined one and going on from the join.
      let known := " ".intercalate (facts.map (·.name))
      let side (nz : Bool) : List Fact → CState → String → String → GenM String := fun fs e nameEnd hEnd => do
        modify fun w => { w with ends := (nameEnd, e) :: w.ends }
        -- Each requirement the sides test comes to the join as a fact:
        -- the one this side tested, or was given where its side begins.
        let mut held := ""
        if let some lv := r.leave then
          -- In a turn that may leave: what the side's path knows of it.
          let here : Leaving := { lv with known := fs.map fun f => (f.node, f.nz, f.name) }
          for (req, k) in asked.zipIdx do
            if !knowsOk c here.facts here.fuel req true then
              throw (atSite "a side of the branch on this node neither tests a requirement that the kernel asks nor knows that it holds" (node := cond))
            let check := s!"held{i}{if nz then "t" else "f"}x{k}"
            addCheck check s!"knowsOk {r.ctx} {here.text} {here.fuel} {req} true"
            held := held ++ s!" (knows_sound {r.ctx}_ok {check} {here.proof})"
          return s!"(join{i}{held} _ (choose_sound {r.ctx}_ok c{i} choose{i}{if nz then "t" else "f"} {hEnd}))"
        for req in asked do
          match fs.find? fun f => f.node == req && f.nz with
          | some f => held := held ++ s!" {f.name}"
          | none => throw (atSite "a side of the branch on this node neither tests a requirement that the kernel asks nor knows that it holds" (node := cond))
        for (x, under) in ran do
          match under with
          | none =>
            match fs.find? fun f => f.ran == some x && !f.under with
            | some f => held := held ++ s!" {f.name}"
            | none => throw (atSite "a side of the branch on this node does not run a loop that the kernel asks about" (node := cond))
          | some u =>
            match passed fs u x with
            | some p => held := held ++ s!" {p}"
            | none => throw (atSite "a side of the branch on this node neither runs a loop that the kernel asks about nor finds its condition zero" (node := cond))
        -- In a function the join is a step of the same proof, with what the function was given in reach.
        let join := if r.back.isSome then s!"join{i}" else if r.tree then s!"join{i}{held}" else s!"join{i} cd {known}{held}"
        return s!"({join} _ (choose_sound {r.ctx}_ok c{i} choose{i}{if nz then "t" else "f"} {hEnd}))"
      let fact (nz : Bool) : Fact := ⟨s!"c{i}", cond, nz, none, false⟩
      -- In a turn that may leave, a side's path knows how the test came out.
      let inSide (nz : Bool) : Reading := match r.leave with
        | some lv => { r with leave := some { lv with known := lv.known ++ [(cond, nz, s!"c{i}")] } }
        | none => r
      let before := (← get).joins.length
      let (givenT, haveT) ← r.given μ c (facts ++ [fact true]) s!"{i}t"
      let termT ← followTree μ c (inSide true) (facts ++ [fact true] ++ givenT) (side true) taken sT nameT s!"h{i}"
      let (givenE, haveE) ← r.given μ c (facts ++ [fact false]) s!"{i}f"
      let termE ← followTree μ c (inSide false) (facts ++ [fact false] ++ givenE) (side false) other sE nameE s!"h{i}"
      let (nameEendE, endE, nameEndT, endT) ← match (← get).ends with
        | (ne, e) :: (nt, t) :: older => do
          modify fun w => { w with ends := older }
          pure (ne, e, nt, t)
        | _ => throw "a side of a branch does not reach its join"
      if endT.pc ≠ endE.pc ∨ endT.tags.length ≠ endE.tags.length then
        throw (atSite "the sides of the branch on this node do not meet" (node := cond))
      -- Where the sides wrote memory differently, the join remembers what
      -- both find the same.
      -- A slot the sides hold differently is the choice of the join whose
      -- sides those are.
      let slot (a b : Tag) : Except String Tag :=
        match ites with
        | [ite] => .ok (joinTag ite a b)
        | _ =>
          if a = b then .ok a else
          match ites.find? fun o => slotChoose μ c cond true (.is o) a && slotChoose μ c cond false (.is o) b with
          | some o => .ok (.is o)
          | none => .error (atSite "the sides of the branch on this node hold a slot that no choice of its join gives" (node := cond))
      let tags ← (List.zip endT.tags endE.tags).mapM fun (a, b) => slot a b
      -- A choice both of whose sides are one value has its name where the
      -- plan says: the sides hold that slot alike.
      let tags := named.foldl (fun tags (o, k) => tags.set k (.is o)) tags
      let joined : CState :=
        ⟨endT.pc, tags, if endT.mem = endE.mem then endT.mem else commonWrites endT.mem endE.mem⟩
      modify fun w => { w with forks := (r.below, cond, endT, endE, joined) :: w.forks }
      let nameJ ← addState joined
      addCheck s!"choose{i}t" s!"chooseOk μ {r.ctx} {cond} true {nameEndT} {nameJ}"
      addCheck s!"choose{i}f" s!"chooseOk μ {r.ctx} {cond} false {nameEendE} {nameJ}"
      let sides := (← get).joins.length - before
      -- What follows the join has the requirements its sides tested.
      let gained : List Fact := asked.zipIdx.map fun (req, k) => ⟨s!"a{i}x{k}", req, true, none, false⟩
      let gained := gained ++ ran.zipIdx.map fun ((x, under), k) => ⟨s!"a{i}r{k}", under.getD 0, false, some x, under.isSome⟩
      -- In a turn that may leave, as what its path knows from there.
      let outer := r
      let binders : String := if r.leave.isSome || r.tree then "".intercalate (gained.map fun (f : Fact) => outer.binder f ++ " ") else ""
      let r : Reading := match r.leave with
        | some lv => { outer with leave := some { lv with known := lv.known ++ gained.map fun (f : Fact) => (f.node, true, f.name) } }
        | none => outer
      let facts : List Fact := if r.leave.isSome then facts else facts ++ gained
      let restTerm ← follow μ c r facts atJoin rest joined nameJ "h"
      -- In a function, or a turn that calls: what holds from the join is
      -- proved first, of the set of machines the function is proved of,
      -- and both sides use it.
      if let some q := r.back then
        let wr ← inRegionCheck r i s sT name nameT
        return s!"(have join{i} := fun {binders}(m : Machine) (h : StateOk μ cd {r.sem} {nameJ} m) =>\n    {restTerm}\n" ++
          s!"  {if r.region.isNone then "forkVal_to" else if r.span.isSome then "forkVal_at" else "forkVal_in"} {r.ctx}_ok {q} fork{i}{wr} {h}\n  (fun c{i} _ h{i} => {haveT}{termT})\n  (fun c{i} _ h{i} => {haveE}{termE}))"
      if r.tree then
        return s!"(have join{i} := fun {binders}(m : Machine) (h : StateOk μ cd {r.sem} {nameJ} m) =>\n    {restTerm}\n" ++
          s!"  {rule}_sound ctx_ok fork{i} {h}\n  (fun c{i} _ h{i} => {haveT}{termT})\n  (fun c{i} _ h{i} => {haveE}{termE}))"
      let binders := "".intercalate (facts.map fun f => " " ++ r.binder f)
      -- After what follows the join, which it uses, and before the joins
      -- inside its sides, which use it.
      let text := s!"theorem join{i} (cd : Call){binders} (m : Machine)\n" ++
        s!"    (h : StateOk μ cd {r.sem} {nameJ} m) : Reaches cd ctx.code m {r.goal} :=\n  {restTerm}\n\n"
      modify fun (w : Written) =>
        let inside := (w.joins.drop before).take sides
        { w with joins := w.joins.take before ++ w.joins.drop (before + sides) ++ [text] ++ inside }
      return s!"({rule}_sound ctx_ok fork{i} {h}\n  (fun c{i} _ h{i} => {haveT}{termT})\n  (fun c{i} _ h{i} => {haveE}{termE}))"
    | .done n => throw s!"the code returns {n} steps into a piece that should branch"
    | .fail n bad => throw (atSite s!"the checker refuses step {n} before a branch" (pc := bad.pc))
  | .ways sel ite steps wit sides rest, s, name, h => do
    if steps > 400 then
      return ← firstSteps μ c r s name h wit fun s' name' h' wit' =>
        follow μ c r facts atJoin (.ways sel ite (steps - 400) wit' sides rest) s' name' h'
    match advance μ c steps 0 s wit with
    | .at n atJump _ =>
      let some (sel', states) := cways c atJump
        | throw (atSite "no jump by a node of the kernel" (pc := atJump.pc))
      if sel' ≠ sel ∨ sides.length < 2 then throw (atSite "the jump is by another node than the plan says" (pc := atJump.pc))
      -- The chain of tests, from node `ite`: each its `ite`, its test and
      -- the number the node is compared with.
      let depth := sides.length - 1
      let mut links : Array (Nat × Nat × Nat) := #[]
      let mut at_ := ite
      for _ in [0:depth] do
        match c.node at_ with
        | some (.ite e _ y) =>
          let some k := (List.range (states.length - 1)).find? fun k => eqNum c e sel k
            | throw (atSite "this node is no test against a number that the jump tells apart" (node := e))
          links := links.push (at_, e, k)
          at_ := y
        | _ => throw (atSite "this node is no branch of the chain the jump stands for" (node := at_))
      let i ← fresh
      let nameAt ← addState atJump
      -- A state for each place: several values of the node lead to one.
      let mut named : Array (CState × String) := #[]
      let mut names : Array String := #[]
      for st in states do
        match named.find? fun (st', _) => st' == st with
        | some (_, nm) => names := names.push nm
        | none =>
          let nm ← addState st
          named := named.push (st, nm)
          names := names.push nm
      addCheck s!"ways{i}" s!"waysOk μ {r.ctx} {n} {name} {nameAt} {sel} {list names.toList} {← addWitness wit}"
      for ((_, e, k), j) in links.toList.zipIdx do
        addCheck s!"test{i}x{j}" s!"eqNum {r.ctx} {e} {sel} {k}"
      -- The side the node's value `v` leads to, and the first value that leads to a side.
      let sideOf (v : Nat) : Nat := (links.toList.findIdx? fun (_, _, k) => k == v).getD depth
      let known := " ".intercalate (facts.map (·.name))
      -- A side ends by reading its state as the joined one, a test at a
      -- time from its own outwards, and going on from the join.
      let side (j : Nat) : List Fact → CState → String → String → GenM String := fun _ e nameEnd hEnd => do
        modify fun w => { w with ends := (nameEnd, e) :: w.ends }
        let join := if r.back.isSome || r.tree then s!"join{i}" else s!"join{i} cd {known}"
        let top := if j < depth then j else depth - 1
        let own := if j < depth then s!"(choose_sound {r.ctx}_ok c{i}x{j} choose{i}t{j} {hEnd})"
          else s!"(choose_sound {r.ctx}_ok c{i}x{depth - 1} choose{i}d {hEnd})"
        let out := (List.range top).reverse.foldl
          (fun acc k => s!"(choose_sound {r.ctx}_ok c{i}x{k} choose{i}f{k} {acc})") own
        return s!"({join} _ {out})"
      let before := (← get).joins.length
      let mut terms : Array String := #[]
      for (plan, j) in sides.zipIdx do
        let some v := (List.range states.length).find? fun v => sideOf v == j
          | throw (atSite s!"no value of this node leads to side {j} of the jump" (node := sel) (pc := atJump.pc))
        let own : List Fact := (List.range (min (j + 1) depth)).map fun k =>
          ⟨s!"c{i}x{k}", (links[k]?.map (·.2.1)).getD 0, k == j, none, false⟩
        terms := terms.push (← followTree μ c r (facts ++ own) (side j) plan (states.getD v atJump) (names.getD v "") s!"h{i}")
      let ends ← do
        let all := (← get).ends
        if all.length < sides.length then throw "a side of a jump by a node does not reach the join"
        modify fun w => { w with ends := all.drop sides.length }
        pure (all.take sides.length).reverse
      let some (_, end0) := ends.head? | throw "a jump by a node with no side"
      if ends.any fun (_, e) => e.pc ≠ end0.pc ∨ e.tags.length ≠ end0.tags.length then
        throw (atSite "the sides of the jump by this node do not meet" (node := sel))
      -- A slot the sides do not all hold the same is the chain's value;
      -- memory is what every side finds the same.
      let same (k : Nat) : Bool := ends.all fun (_, e) => e.tags[k]? == end0.tags[k]?
      let tagsAt (node : Nat) : List Tag := end0.tags.zipIdx.map fun (t, k) => if same k then t else .is node
      let mem : List Seg :=
        if ends.all fun (_, e) => e.mem = end0.mem then end0.mem
        else
          let common := (ends.drop 1).foldl (fun acc (_, e) => commonWrites acc e.mem) end0.mem
          if ends.all fun (_, e) => memSub common e.mem then common else []
      let joined : CState := ⟨end0.pc, tagsAt ite, mem⟩
      let nameJ ← addState joined
      -- The state read with the tests before test `k` known: the chain from there.
      let mut mids : Array String := #[nameJ]
      for k in [1:depth] do
        mids := mids.push (← addState ⟨end0.pc, tagsAt ((links[k]?.map (·.1)).getD 0), mem⟩)
      for ((nameEnd, _), j) in ends.zipIdx do
        if j < depth then
          addCheck s!"choose{i}t{j}" s!"chooseOk μ {r.ctx} {(links[j]?.map (·.2.1)).getD 0} true {nameEnd} {mids.getD j ""}"
        else
          addCheck s!"choose{i}d" s!"chooseOk μ {r.ctx} {(links[depth - 1]?.map (·.2.1)).getD 0} false {nameEnd} {mids.getD (depth - 1) ""}"
      if let (some (_, endT), some (_, endE), some (_, e, _)) := (ends[depth - 1]?, ends[depth]?, links[depth - 1]?) then
        modify fun w => { w with forks := (r.below, e, endT, endE, ⟨end0.pc, tagsAt ((links[depth - 1]?.map (·.1)).getD 0), mem⟩) :: w.forks }
      for k in [0:depth - 1] do
        addCheck s!"choose{i}f{k}" s!"chooseOk μ {r.ctx} {(links[k]?.map (·.2.1)).getD 0} false {mids.getD (k + 1) ""} {mids.getD k ""}"
      let inner := (← get).joins.length - before
      let restTerm ← follow μ c r facts atJoin rest joined nameJ "h"
      -- What holds from each place: the node's value there says how each
      -- test before the side's own went, and its own.
      let last := states.length - 1
      let way (v : Nat) : String :=
        let j := sideOf v
        let tests := (List.range (min (j + 1) depth)).map fun k =>
          if v = last then s!"have c{i}x{k} := eqNum_past {r.ctx}_ok test{i}x{k} hv (by decide)\n    "
          else s!"have c{i}x{k} := {if k == j then "eqNum_hit" else "eqNum_miss"} {r.ctx}_ok test{i}x{k} hv (by decide)\n    "
        let value := if v = last then "way_past hv (by decide)" else "way_is hv (by decide)"
        s!"(fun hv _ h{i} =>\n    have hv := {value}\n    {"".intercalate tests}{terms.getD j ""})"
      let ways := "⟨" ++ ",\n   ".intercalate ((List.range states.length).map way) ++ ",\n   trivial⟩"
      if let some q := r.back then
        let wr ← inRegionCheck r i s atJump name nameAt
        let rule := if r.region.isNone then "ways_to" else if r.span.isSome then "ways_at" else "ways_in"
        return s!"(have join{i} := fun (m : Machine) (h : StateOk μ cd {r.sem} {nameJ} m) =>\n    {restTerm}\n" ++
          s!"  {rule} {r.ctx}_ok {q} ways{i}{wr} {h}\n  {ways})"
      if r.tree then
        return s!"(have join{i} := fun (m : Machine) (h : StateOk μ cd {r.sem} {nameJ} m) =>\n    {restTerm}\n" ++
          s!"  ways_sound ctx_ok ways{i} {h}\n  {ways})"
      let binders := "".intercalate (facts.map fun f => " " ++ r.binder f)
      let text := s!"theorem join{i} (cd : Call){binders} (m : Machine)\n" ++
        s!"    (h : StateOk μ cd {r.sem} {nameJ} m) : Reaches cd ctx.code m {r.goal} :=\n  {restTerm}\n\n"
      modify fun w =>
        let inside := (w.joins.drop before).take inner
        { w with joins := w.joins.take before ++ w.joins.drop (before + inner) ++ [text] ++ inside }
      return s!"(ways_sound ctx_ok ways{i} {h}\n  {ways})"
    | .done n => throw s!"the code returns {n} steps into a piece that should jump by a node"
    | .fail n bad => throw (atSite s!"the checker refuses step {n} before a jump by a node" (pc := bad.pc))

end

/-- The check of one function of the kernel: its body's context, the states
    from its entry to its return, and what its code does, as a statement of
    its own. -/
def functionText (μ : Nat) (bodies : List Body) (c : Ctx) (main : Reading) (fn : FnPlan) : GenM String := do
  let f := fn.number
  let some body := bodyAt bodies f | throw (atSite "the kernel of words does not have the function" (unit := some (f + 1)))
  let cf : Ctx := ⟨ofList body.nodes, body.nodes.length, c.table, c.stop, c.code, []⟩
  let below := s!"(loopsBelow μ cd lowBodies {f})"
  let reading : Reading := { main with
    sem := s!"{below} (wcallEnv (args ++ [ρ, δ])) lowBody{f}", kernel := ⟨body.nodes, body.next, bodies, [], μ⟩,
    ctx := s!"fn{f}", back := some "hQ", below := some f, next := s!"lowNext{f}", args := fn.args, asks := [],
    region := some s!"region{f}", span := fn.at_.map fun _ => s!"span{f}" }
  let nats (l : List Nat) := list (l.map toString)
  let start : CState := ⟨fn.entry, fn.tags, []⟩
  if !(paramFree fn.args body.nodes && paramFree (fn.args + 1) body.nodes) then
    throw (atSite "the function reads a parameter after its arguments" (unit := some (f + 1)))
  let (lo, hi) := fn.bounds
  let before : Written ← get
  modify fun w => { w with defs := "", checks := "", wrote := [], exit := none, lastMem := none }
  let term ← followTree μ cf reading [] (fun _ _ _ _ => throw "JOIN in a function") fn.plan start s!"enter{f}" "h"
  let written : Written ← get
  let some (exitName, exit) := written.exit | throw (atSite "the function comes to no JUMP back" (unit := some (f + 1)))
  -- What the function may write: where the writes of its pieces lie, those
  -- of the functions it calls among them.
  let region ← match regionOf written.wrote [] with
    | .ok region => pure region
    | .error why => throw why
  modify fun w => { w with lastMem := before.lastMem, defs := before.defs, checks := before.checks, wrote := before.wrote, exit := before.exit,
                           regions := (f, region, exit) :: w.regions }
  let spanText := list (fn.span.map fun (j, off, len) => s!"({j}, {off}, {len})")
  let code := s!"FnCode μ cd ctx.code {below} lowBody{f} lowNext{f} {fn.args} {fn.entry} {nats fn.ins} {nats fn.outs} region{f} span{f} {lo} {hi} exit{f}"
  let results := s!"{nats fn.outs}.map (nth (wapplied μ cd {below} lowBody{f} lowNext{f} args))"
  -- A function that writes at literal offsets alone is followed with the
  -- rules for those: its region is its stretches.
  let regionOnly := if fn.at_.isSome then "" else
    s!"  have hQ : BackIn cd ctx.code region{f} _ := hQ\n"
  return s!"/-! Function {f}: body {f} of the kernel of words, entered at code offset {fn.entry}. -/\n\n" ++
    trieDef main.tree s!"fnT{f}" "Node" node cf.graph ++
    s!"abbrev fn{f} : Ctx := ⟨fnT{f}, {cf.nodes}, ctx.table, ctx.stop, ctx.code, []⟩\n\n" ++
    s!"theorem fn{f}_ok : CtxOk lowBody{f} fn{f} := ⟨{graphProof main.tree cf.nodes}, table_ok⟩\n\n" ++
    s!"theorem fnAt{f} : bodyAt lowBodies {f} = some (.plain lowBody{f} lowNext{f}) := rfl\n\n" ++
    s!"noncomputable def enter{f} : CState := {state start}\n\n" ++
    "/-- The stretches of memory the function may write, each an offset and a\n" ++
    "    length: it leaves the rest of memory as it finds it. -/\n" ++
    s!"noncomputable def region{f} : Region := {regionText region}\n\n" ++
    "/-- And the stretches past the address it is given, each the parameter, an\n" ++
    "    offset from it and a length. -/\n" ++
    s!"noncomputable def span{f} : Span := {spanText}\n\n" ++
    written.defs ++
    "/-- What the function remembers of memory at its last JUMP. -/\n" ++
    s!"noncomputable def exit{f} : List Seg := {exitName}.mem\n\n" ++
    written.checks ++
    s!"/-- What the code of function {f} does: from its entry, with the arguments and a\n" ++
    "    return address in its slots, it comes to that address with its results,\n" ++
    "    and memory outside its region as it was." ++
    (if fn.at_.isSome then
      s!" It takes an address `δ` too,\n    at least {lo} and below {hi}, and writes its results from there on: where the\n" ++
      s!"    writes `exit{f}`, read with `δ` given, find bytes of a node of the body,\n" ++
      "    memory holds those bytes of what the node is on the arguments."
    else "") ++ " -/\n" ++
    s!"theorem fncode{f} (cd : Call) :\n    {code} :=\n" ++
    s!"  fn_code (c := fn{f}) (by decide +kernel) (by decide +kernel) (by decide) fun args hk ρ hρ δ _ _ _ hQ _ h kont =>\n{regionOnly}  {term}\n\n" ++
    (if fn.at_.isSome then "" else
    s!"/-- FUNCTION {f}, of the code alone. Enter at offset {fn.entry} with the arguments\n" ++
    s!"    `args` and a return address `ρ` on the stack, the address on top and the\n" ++
    "    first argument under it, over anything. If `ρ` is a JUMPDEST and those\n" ++
    "    words are words, then whatever outcome is reached from `ρ` with the\n" ++
    "    function's results on the stack, the first on top, over what lay under\n" ++
    s!"    the arguments, and with memory as it was outside `region{f}`, is reached\n" ++
    s!"    from the entry. The results are those of body {f} of the kernel of words\n" ++
    "    applied to `args`. -/\n" ++
    s!"theorem fn{f}_returns (cd : Call) (args : List Nat) (hk : args.length = {fn.args}) (ρ : Nat)\n" ++
    s!"    (hρ : isDest ctx.code ρ = true) (hw : ∀ j, j ∈ {nats fn.ins} → nth (args ++ [ρ]) j < W)\n" ++
    "    (below : List Nat) (mem : Nat → Nat) (out : Outcome)\n" ++
    s!"    (hafter : ∀ mem', Kept region{f} mem mem' → Reaches cd ctx.code ⟨ρ, {results} ++ below, mem'⟩ out) :\n" ++
    s!"    Reaches cd ctx.code ⟨{fn.entry}, {nats fn.ins}.map (nth (args ++ [ρ])) ++ below, mem⟩ out :=\n" ++
    s!"  (fncode{f} cd).returns (by decide) (by decide) args hk ρ hρ hw below mem out hafter\n\n")

/-- All dense stubs branch over a three-byte empty revert. -/
def stubPCs (pc : Nat) : String :=
  s!"(pc := {pc}) (j := {pc+4}) (ok := {pc+8}) (_fail := by decide +kernel)"

/-- The artifact file of a kernel that branches, loops on an input or
    requires, from the optimizer's plan: the lower check follows the plan
    against the kernel of words, and the upper check carries the outcome to
    the source. -/
def structured (μ : Nat) (k : Src) (t : Target) (codeHex irText factsText plan : String)
    (stated : Option String := none) (witness : String := "")
    (links : List (Nat × Region × String) := []) (pins : String := "") (tree := false) : Except String String := do
  let original := if k.read then t.kernel else s!"(up (compile {t.kernel}))"
  let rw? ← readRewrite k.full original parseNode node witness
  let k := (rw?.map fun w => Src.ofRead w.kernel).getD k
  let t := if rw?.isSome then { t with kernel := "intermediate", imports := t.imports ++ ["Tarn.Proof.Rewrite"] ++ (if witness.startsWith "EDIT " then ["Tarn.Surface.Read", "Tarn.Gen.Gen", "Tarn.Proof.PrefixMul"] else []) } else t
  let l ← lowered μ k (fromHex codeHex) irText factsText
  let (parsed, after) ← parsePlan μ (plan.splitOn "\n")
  let fns ← parseFns μ after
  let source := k.names t.kernel
  let low := l.sem
  -- A kernel that asks of a loop that it did not fail is read from a
  -- function, and is held to what that asks as it is written.
  let asking := !l.asks.isEmpty
  if asking && !k.read then throw "a kernel written with `Build` asks of no loop that it did not fail"
  let goal := if asking then s!"(outcomeOf μ cd {low} ctx.outs reqs)" else s!"(outcomeOf μ cd {low} ctx.outs (upReqs reqs))"
  let mode := returnMode plan
  let dynamic := mode.dynamic
  if dynamic && (!k.read || stated.isSome) then throw "dynamic return needs a project entry"
  let t := if dynamic then { t with imports := mode.module :: t.imports } else t
  let reading : Reading := { tree, mode, sem := low, goal := returnGoal mode goal, kernel := ⟨l.nodes, l.outs, l.bodies, l.reqs, μ⟩, bodies := "lowBodies", fns := fns, asks := l.asks }
  let noJoin : List Fact → CState → String → String → GenM String := fun _ _ _ _ => throw "JOIN outside a branch"
  -- Each function first, in the order of their numbers: one that calls
  -- another comes after it. Then the kernel's own code.
  let job : GenM (String × String) := do
    let mut sections := ""
    for fn in fns do
      -- A remote frame supplies the same FnCode interface. Its region
      -- and empty landing list are checked by Dense.stub in the artifact.
      match links.lookup fn.number with
      | none => sections := sections ++ (← functionText μ l.bodies l.low reading fn)
      | some (region, text) =>
        modify fun w => { w with regions := (fn.number, region, []) :: w.regions }
        sections := sections ++ text
    return (sections, ← followTree μ l.low reading [] noJoin parsed ⟨0, [], []⟩ "s" "h")
  let ((sections, term), written) ← job.whole.mapError (trialError "Gen" "followTree" ·)
  let above ← (upper μ k l source tree).mapError (trialError "Gen" "upper" ·)
  -- The rules for a call and for what a loop does not see are in `Call.lean`:
  -- a file that uses neither imports what it did before there were any.
  let proof := written.checks ++ term ++ String.join written.joins
  let calls := !fns.isEmpty || ["under_to", "loop_to", "turnedOf_body"].any fun rule => (proof.splitOn rule).length > 1
  -- The rule for memory put aside over a loop is a module of its own.
  let aside := if written.put.isEmpty then [] else ["Tarn.Proof.Aside"]
  let mut out := header t ((if calls then ["Tarn.Proof.Refine", "Tarn.Proof.Call"] else ["Tarn.Proof.Refine"]) ++ aside) ++
    (rw?.map (·.defs)).getD "" ++ modulusDefs μ source.term ++ lowerDefs l codeHex tree
  if asking then
    out := out ++ "/-- What the kernel of words asks: a node required, with the data to revert\n"
    out := out ++ "    with, or of a loop that it did not fail. -/\n"
    out := out ++ s!"noncomputable abbrev reqs : List Req := {asksText l.asks}\n\n"
  else
    out := out ++ "/-- What the kernel of words requires, each with the data to revert with. -/\n"
    out := out ++ s!"noncomputable abbrev reqs : List (Nat × List Nat) := {requirements l.reqs}\n\n"
  out := out ++ pins
  let intro := out
  out := sections
  out := out ++ "noncomputable def s : CState := ⟨0, [], []⟩\n\n" ++ written.defs ++ written.checks ++ String.join written.joins
  out := out ++ "/-- The code does what the kernel of words says. -/\n"
  out := out ++ "theorem run (cd : Call) :\n"
  out := out ++ s!"    Runs cd ctx.code {reading.goal} :=\n"
  out := out ++ s!"  have h := start_ok μ cd {low}\n  {term}\n\n"
  out := out ++ above
  let askFacts := list (l.askFacts.map fun ks => list (ks.map toString))
  if asking then
    out := out ++ s!"theorem reqs_ok : asksOk μ frame src ctx factT {l.facts.length} {source.term}.requires reqs {askFacts} = true := by\n"
  else
    out := out ++ s!"theorem reqs_ok : reqsOk μ src factT {l.facts.length} {source.reqs} reqs {list (l.reqFacts.map toString)} = true := by\n"
  out := out ++ "  decide +kernel\n\n"
  let sem := s!"(Tarn.loopsOf {source.term}.modulus cd {source.term}.bodies) Tarn.noEnv {source.term}.nodes"
  out := out ++ "/-- On every calldata the code does what the source kernel says: it reverts\n"
  out := out ++ "    where a requirement fails, and returns the outputs where none does. -/\n"
  out := out ++ "theorem runs (cd : Call) :\n"
  if source.read then
    let finalGoal := returnGoal mode s!"(Tarn.Kernel.Compiled.outcome {original} cd)"
    out := out ++ s!"    Runs cd code {finalGoal} := by\n"
    if rw?.isSome then out := out ++ "  rw [← (rewritten cd).1]\n"
    out := out ++ "  unfold Tarn.Kernel.Compiled.outcome\n"
  else
    out := out ++ s!"    Runs cd code (Tarn.outcomeOf {source.term}.modulus cd {sem} {source.term}.outs {source.term}.requires) := by\n"
  out := out ++ "  rw [modulus_ok]\n  have h := run cd\n"
  if asking then
    out := out ++ s!"  rw [refine_asked (F := frame) (L := loopsOf μ cd {source.bodies}) (env := noEnv) src_ok ctx_ok\n"
    out := out ++ s!"    EnvRel.none {l.loops} facts_ok outs_ok reqs_ok, code_ok] at h\n"
  else
    out := out ++ s!"  rw [refine_outcome (F := frame) (L := loopsOf μ cd {source.bodies}) (env := noEnv) src_ok ctx_ok\n"
    out := out ++ s!"    EnvRel.none {l.loops} facts_ok outs_ok _ _ _ reqs_ok, code_ok] at h\n"
    -- A kernel read from a function asks in `Kernel.lean`'s terms: the pairs
    -- the check took are all of what it asks.
    if source.read then out := out ++ s!"  rw [show upReqs {source.reqs} = {source.term}.requires from by decide +kernel] at h\n"
    else out := out ++ s!"  rw [← outcome_src μ cd {source.term}]\n"
  out := out ++ "  exact h\n\n"
  if k.c.requires.isEmpty && !asking && !dynamic then
    out := out ++ "/-- The kernel requires nothing: on every calldata the code returns its outputs. -/\n"
    out := out ++ "theorem returns (cd : Call) :\n"
    if source.read then
      out := out ++ s!"    Returns cd code (Tarn.Kernel.Compiled.denote {original} cd) := by\n"
      out := out ++ "  have h := runs cd\n  unfold Tarn.Kernel.Compiled.outcome at h\n  unfold Tarn.Kernel.Compiled.denote\n"
    else
      out := out ++ s!"    Returns cd code ({source.term}.outs.map (Tarn.den {source.term}.modulus cd {sem})) := by\n"
      out := out ++ "  have h := runs cd\n"
    if source.read || !links.isEmpty then
      -- Standalone scalar proofs can also be split, with den irreducible.
      -- Use the empty-guard equation for the compiled kernel.
      out := out ++ s!"  rw [show {original}.requires = upReqs [] from by decide +kernel, outcomeOf_nil] at h\n  exact h\n\n"
    else
      out := out ++ s!"  rw [show {source.term}.requires = [] from by decide +kernel] at h\n  exact h\n\n"
  -- Where the kernel was read from a function, what the code does is said
  -- of the function: the reader's theorem that the kernel is the function,
  -- whichever kernel of the function this one is.
  if let some reader := stated then
    -- A function that may raise is stated by its outcome, though it never does.
    let (claim, proved) := if k.c.requires.isEmpty && !asking && !reader.endsWith ".outcome" then ("Returns", "returns")
      else ("Runs", "runs")
    out := out ++ "set_option linter.defProp false in\n"
    out := out ++ "/-- What the code does, as the function the kernel was read from is written. -/\n"
    out := out ++ s!"def function (cd : Call) := Eq.mp (congrArg ({claim} cd code) ({reader} cd)) ({proved} cd)\n\n"
  -- Only bundle proofs acquire the explicit chain premise. Lean checks
  -- that every use of a frame has the instance for that exact chain.
  if !links.isEmpty then out := out.replace "(cd : Call)" "(cd : Call) [Pins cd.chain]"
  return intro ++ out ++ s!"end\n\nend {t.namespace_}\n"

/-! ### A contract of several functions

The optimizer's plan of a contract:

    DISPATCH <steps>                     the selector is on the stack
    FUNCTION <selector> <steps> <entry>  steps up to the JUMPI on this selector,
                                         then from its target to the function's
                                         own code, where the stack is empty
    ...                                  the function's plan
    NONE <steps>                         from the last JUMPI not taken to the REVERT

Each function is followed as a kernel of its own, from its entry. -/

/-- A function of a contract: its selector, its kernel, and the Lean term for the kernel. -/
structure Fn where
  selector : Nat
  k : Src
  kernel : String

/-- The nodes a dispatcher computes: the first word, the number 224, the
    word's top four bytes, and for each function its selector and the
    comparison with it. -/
def dispatchNodes (sels : List Nat) : List Node :=
  [.word 0, .num 224, .op .shr [1, 0]] ++ go 3 sels
where
  go : Nat → List Nat → List Node
    | _, [] => []
    | at_, s :: rest => .num s :: .op .eq [at_, 2] :: go (at_ + 2) rest

/-- The lines of a contract's plan: the dispatcher's steps, each function's
    numbers and plan, and the steps to the final REVERT. -/
def planSections (lines : List String) : Except String (Nat × List (List Nat × List String) × Nat) := do
  let lines := lines.filter (!·.isEmpty)
  let (first, rest) ← match lines with
    | l :: rest => if l.startsWith "DISPATCH" then pure ((nats l).getD 0 0, rest) else throw "a contract's plan starts with DISPATCH"
    | [] => throw "an empty plan"
  let mut sections : List (List Nat × List String) := []
  let mut last : Option Nat := none
  for l in rest do
    if l.startsWith "FUNCTION" then
      sections := sections ++ [(nats l, [])]
    else if l.startsWith "NONE" then
      last := some ((nats l).getD 0 0)
    else
      match sections.reverse with
      | (head, body) :: before => sections := before.reverse ++ [(head, body ++ [l])]
      | [] => throw "a plan line before the first FUNCTION"
  match last with
  | some n => return (first, sections, n)
  | none => throw "a contract's plan ends with NONE"

/-- The parts of a text that follow each of its `X` lines. -/
def afterX (text : String) : List String :=
  ((text.splitOn "\n").foldl (fun (parts : List (List String)) line =>
    if line.startsWith "X" then parts ++ [[]] else
      match parts.reverse with
      | last :: before => before.reverse ++ [last ++ [line]]
      | [] => []) []).map ("\n".intercalate ·)

/-- The artifact file of a contract: the dispatcher's check, each function's,
    and `runs`. Each function is checked in two layers, with the kernel of
    words it was laid out from and its facts: its code against that kernel,
    and that kernel against the source. The dispatcher is words already. -/
def contract (fs : List Fn) (t : Target) (codeHex plan irText factsText : String) : Except String String := do
  -- The dispatcher computes words alone: any modulus does, and it gets the
  -- one a kernel has by default. Each function has its own.
  let μ := Compiled.empty.modulus
  let code := fromHex codeHex
  let (table, stop) := tableOf code
  let (first, sections, last) ← planSections (plan.splitOn "\n")
  if sections.length ≠ fs.length then
    throw s!"the plan has {sections.length} functions and the contract {fs.length}"
  let dn := dispatchNodes (fs.map (·.selector))
  let cD : Ctx := ⟨ofList dn, dn.length, table, stop, code, []⟩
  let fnsText := list (fs.map fun f => s!"({hex f.selector}, {f.kernel})")
  -- Functions read are of `Kernel.lean`, and what a call of them does is
  -- `dispatchOf`; a contract is of one kind.
  let read := fs.all (·.k.read)
  if !read && fs.any (·.k.read) then throw "a contract's functions are all written with `Build`, or all read"
  if fs.any fun f => f.k.read && upReqs f.k.c.requires != f.k.full.requires then
    throw "a function asks something that is no node required with fixed bytes"
  let rule := if read then "dispatchOf" else "dispatch"
  let goal := s!"({rule} {fnsText} cd)"
  let semD := "noLoops noEnv dnodes"
  let codeText := String.ofList (codeHex.toList.filter Char.isAlphanum)
  let (irs, known) := (afterX irText, afterX factsText)
  if irs.length ≠ fs.length ∨ known.length ≠ fs.length then
    throw "the kernels of words are not one for each function"
  let lowered ← (fs.zip (irs.zip known)).mapM fun (f, ir, facts) => lowered f.k.c.modulus f.k code ir facts
  let mut out := header t ["Tarn.Proof.Dispatch", "Tarn.Proof.Refine"] ++ modulusDef μ
  out := out ++ "instance : Modulus μ := ⟨by decide, by decide⟩\n\n"
  out := out ++ s!"/-- Bytecode length in bytes. -/\ndef codeLen : Nat := {code.length}\n\n"
  out := out ++ s!"/-- The bytecode as one big-endian number. -/\ndef codeNat : Nat :=\n  0x{codeText}\n\n"
  out := out ++ "/-- The deployed bytes. Irreducible so that only the kernel ever expands them. -/\n"
  out := out ++ "@[irreducible] def code : List Nat := bytesOf codeLen codeNat\n\n"
  out := out ++ "/-- The instruction at each code offset, with its length. -/\n"
  out := out ++ s!"def tableT : Trie (Instr × Nat) :=\n  {trie (fun (i, len) => s!"{instr i}, {len}") table}\n\n"
  out := out ++ tableProof code stop "tableT" s!"tableOk tableT {stop} code 0 0"
  out := out ++ "/-- What the dispatcher computes: the selector and a comparison for each function. -/\n"
  out := out ++ s!"def dnodes : List Node := {list (dn.map node)}\n\n"
  out := out ++ s!"def graphD : Trie Node :=\n  {trie node cD.graph}\n\n"
  out := out ++ s!"abbrev ctxD : Ctx := ⟨graphD, {dn.length}, tableT, {stop}, code, []⟩\n\n"
  out := out ++ "theorem ctxD_ok : CtxOk dnodes ctxD := ⟨by decide +kernel, table_ok⟩\n\n"

  -- The dispatcher: its prologue, then one test for each function.
  let mut at_ ← match advance μ cD first 0 ⟨0, [], []⟩ [2] with
    | .at _ s _ => pure s
    | _ => throw "the checker refuses the dispatcher's first steps"
  out := out ++ s!"def d0 : CState := {state at_}\n\n"
  out := out ++ s!"theorem pro : segOk μ ctxD {first} ⟨0, [], []⟩ d0 [2] = true := by decide +kernel\n\n"
  let mut entries : List CState := []
  let mut i := 0
  for (head, _) in sections do
    let (steps, entry) := (head.getD 1 0, head.getD 2 0)
    let r := 4 + 2 * i
    let s := (fs.map (·.selector)).getD i 0
    if head.getD 0 0 ≠ s then throw s!"function {i} of the plan has another selector than the contract's"
    let atJumpi ← match advance μ cD steps 0 at_ [r] with
      | .at _ s _ => pure s
      | _ => throw s!"the checker refuses the dispatcher's test of function {i}"
    let some (taken, fall) := cforkVal μ cD r atJumpi | throw s!"no branch on the selector of function {i}"
    let start ← match advance μ cD entry 0 taken [] with
      | .at _ s _ => pure s
      | _ => throw s!"the checker refuses the way into function {i}"
    if !start.tags.isEmpty ∨ !start.mem.isEmpty then throw s!"function {i} does not start from an empty stack"
    out := out ++ s!"def t{i} : CState := {state taken}\n\n"
    out := out ++ s!"def d{i + 1} : CState := {state fall}\n\n"
    out := out ++ s!"def e{i} : CState := {state start}\n\n"
    out := out ++ s!"theorem test{i} : forkValOk μ ctxD {steps} d{i} {r} t{i} d{i + 1} [{r}] = true := by decide +kernel\n\n"
    out := out ++ s!"theorem enter{i} : segOk μ ctxD {entry} t{i} e{i} [] = true := by decide +kernel\n\n"
    let facts := s!"(g := dnodes) (r := {r}) (n := {r - 1}) (s := {hex s})\n" ++
      "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n" ++
      "    (by decide) (by decide) c"
    out := out ++ s!"theorem hit{i} (cd : Call) (c : Chosen (den μ cd {semD} {r}) true) : selector cd = {hex s} :=\n"
    out := out ++ s!"  selector_hit {facts}\n\n"
    out := out ++ s!"theorem miss{i} (cd : Call) (c : Chosen (den μ cd {semD} {r}) false) : selector cd ≠ {hex s} :=\n"
    out := out ++ s!"  selector_miss {facts}\n\n"
    entries := entries ++ [start]
    at_ := fall
    i := i + 1
  if !revertOk μ cD last at_ [] [] then throw "the dispatcher does not revert on a selector no function has"
  out := out ++ s!"theorem none_reverts : revertOk μ ctxD {last} d{fs.length} [] [] = true := by decide +kernel\n\n"

  -- The selectors a path has passed, as binders and as rewrites.
  let passed (n : Nat) : String := "".intercalate ((List.range n).map fun j =>
    s!" (e{j} : selector cd ≠ {hex ((fs.map (·.selector)).getD j 0)})")
  let skips (n : Nat) : List String := (List.range n).map fun j => s!"{rule}_skip e{j}"

  -- Each function, as a kernel checked from its entry.
  i := 0
  for ((f, (_, body)), l) in (fs.zip sections).zip lowered do
    let some start := entries[i]? | throw "unreachable"
    let μ := f.k.c.modulus
    let (parsed, _) ← parsePlan μ body
    let noJoin : List Fact → CState → String → String → GenM String := fun _ _ _ _ => throw "JOIN outside a branch"
    out := out ++ s!"/-! Function {i}: `{f.kernel}`, selector {hex f.selector}. -/\n\nnamespace F{i}\n\n"
    let (c, low, source) := (l.low, l.sem, f.k.names f.kernel)
    let reading : Reading := { sem := low, goal := s!"(outcomeOf μ cd {low} ctx.outs (upReqs reqs))", kernel := ⟨l.nodes, l.outs, l.bodies, l.reqs, μ⟩, bodies := "lowBodies" }
    let (term, written) ← (follow μ c reading [] noJoin parsed start "s" "h").whole
    let above ← upper μ f.k l source
    out := out ++ modulusDefs μ source.term ++ wordDefs l
    out := out ++ s!"abbrev ctx : Ctx := ⟨graphT, {c.nodes}, tableT, {stop}, code, {list (c.outs.map toString)}⟩\n\n"
    out := out ++ "theorem graph_ok : graphOk lowNodes ctx.graph ctx.nodes = true := by decide +kernel\n\n"
    out := out ++ "theorem ctx_ok : CtxOk lowNodes ctx := ⟨graph_ok, table_ok⟩\n\n"
    out := out ++ "/-- What the kernel of words requires, each with the data to revert with. -/\n"
    out := out ++ s!"abbrev reqs : List (Nat × List Nat) := {requirements l.reqs}\n\n"
    out := out ++ s!"def s : CState := {state start}\n\n" ++ written.defs ++ written.checks ++ String.join written.joins
    out := out ++ "/-- From the function's entry the code does what the kernel of words says. -/\n"
    out := out ++ "theorem fn (cd : Call) (m : Machine)\n"
    out := out ++ s!"    (h : StateOk μ cd {low} s m) :\n    Reaches cd ctx.code m {reading.goal} :=\n  {term}\n\n"
    out := out ++ above
    out := out ++ s!"theorem reqs_ok : reqsOk μ src factT {l.facts.length} {source.reqs} reqs {list (l.reqFacts.map toString)} = true := by\n"
    out := out ++ "  decide +kernel\n\n"
    out := out ++ "/-- The same, as what a call with this selector does to the contract: the\n"
    out := out ++ "    kernel of words does what the source kernel does. -/\n"
    out := out ++ s!"theorem entry (cd : Call){passed i} (e : selector cd = {hex f.selector})\n"
    out := out ++ s!"    (m : Machine) (h : StateOk μ cd {low} s m) :\n    Reaches cd code m {goal} := by\n"
    out := out ++ "  have h' := fn cd m h\n"
    out := out ++ s!"  rw [refine_outcome (F := frame) (L := loopsOf μ cd {source.bodies}) (env := noEnv) src_ok ctx_ok\n"
    out := out ++ s!"    EnvRel.none {l.loops} facts_ok outs_ok _ _ _ reqs_ok] at h'\n"
    out := out ++ s!"  rw [{", ".intercalate (skips i ++ [s!"{rule}_hit e"])}]\n"
    if source.read then
      out := out ++ s!"  rw [show upReqs {source.reqs} = {source.term}.requires from by decide +kernel] at h'\n"
      out := out ++ "  unfold Tarn.Kernel.Compiled.outcome\n  rw [modulus_ok]\n  exact h'\n\n"
    else
      out := out ++ s!"  unfold outcome\n  rw [modulus_ok, ← outcome_src μ cd {source.term}]\n  exact h'\n\n"
    out := out ++ s!"end F{i}\n\n"
    i := i + 1

  -- No function has the selector.
  let n := fs.length
  out := out ++ s!"theorem none (cd : Call){passed n} (m : Machine)\n"
  out := out ++ s!"    (h : Reaches cd code m (.reverts [])) : Reaches cd code m {goal} := by\n"
  out := out ++ s!"  rw [{", ".intercalate (skips n ++ [s!"{rule}_none"])}]\n  exact h\n\n"
  let misses (k : Nat) : String := "".intercalate ((List.range k).map fun j => s!" (miss{j} cd c{j})")
  let mut chain := s!"(none cd{misses n} _ (revert_sound ctxD_ok none_reverts g{n}))"
  for back in List.range n do
    let j := n - 1 - back
    chain := s!"(forkVal_sound ctxD_ok test{j} g{j}\n" ++
      s!"  (fun c{j} _ a => seg_sound ctxD_ok enter{j} a fun m b =>\n" ++
      s!"    F{j}.entry cd{misses j} (hit{j} cd c{j}) m (empty_transfer b))\n" ++
      s!"  (fun c{j} _ g{j + 1} =>\n  {chain}))"
  out := out ++ "/-- The dispatcher and the functions, put together. -/\n"
  out := out ++ "theorem run (cd : Call) :\n"
  out := out ++ s!"    Runs cd ctxD.code {goal} :=\n"
  out := out ++ s!"  have h := start_ok μ cd {semD}\n"
  out := out ++ s!"  (seg_sound ctxD_ok pro h fun _ g0 =>\n  {chain})\n\n"
  out := out ++ "/-- On every calldata the code does what the contract says: what the function\n"
  out := out ++ "    with the call's selector does, and a revert if there is none. -/\n"
  out := out ++ "theorem runs (cd : Call) :\n"
  out := out ++ s!"    Runs cd code {goal} :=\n  run cd\n\n"
  return out ++ s!"end\n\nend {t.namespace_}\n"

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

/-- Offset of the first DUP whose next slot down holds something else: reaching
    one slot further for a copy of the same word changes nothing. -/
def tellingDup (μ : Nat) (c : Ctx) (code witness : List Nat) : Option Nat :=
  go code.length ⟨0, [], []⟩ witness
where
  go : Nat → CState → List Nat → Option Nat
    | 0, _, _ => none
    | fuel + 1, s, w =>
      let here := match decode (drop s.pc code) with
        | some (.dup j, _) => j < 16 && s.tags[j]?.isSome && s.tags[j - 1]? != s.tags[j]?
        | _ => false
      if here then some s.pc
      else match cstep μ c s w with
        | .next s' w' => go fuel s' w'
        | _ => none

/-- One-step corruptions, each of a different kind. `c` is the context of the
    honest code. -/
def mutants (μ : Nat) (c : Ctx) (code witness : List Nat) : List Mutant :=
  let flip (at_ : Nat) (f : Nat → Nat) : List Nat := code.set at_ (f (code.getD at_ 0))
  let wide (i : Instr) : Bool := match i with
    | .push v => 2 ^ 248 ≤ v
    | _ => false
  let swap := (List.range witness.length).find? fun i => witness.getD i 0 != witness.getD 0 0
  -- The first wide PUSH is the modulus; the second is a constant of the kernel.
  (match findInstr code wide 1 with
    | some (pc, _, len) => [⟨"one bit of a constant", flip (pc + len - 1) (· ^^^ 1), witness⟩]
    | none => []) ++
  -- The modulus itself, whatever its width: every reduction then takes another.
  (match findInstr code (· == .push μ) with
    | some (pc, _, len) => [⟨"one bit of the modulus", flip (pc + len - 1) (· ^^^ 1), witness⟩]
    | none => []) ++
  (match tellingDup μ c code witness with
    | some pc => [⟨"a DUP reaching one slot further", flip pc (· + 1), witness⟩]
    | none => []) ++
  (match findInstr code (· == .addmod) with
    | some (pc, _, _) => [⟨"an ADDMOD turned into MULMOD", flip pc (fun _ => 0x09), witness⟩]
    | none => []) ++
  (match findInstr code (· == .sub) with
    | some (pc, _, _) => [⟨"a SUB turned into ADD", flip pc (fun _ => 0x01), witness⟩]
    | none => []) ++
  (match findInstr code (· == .lt) with
    | some (pc, _, _) => [⟨"an LT turned into EQ", flip pc (fun _ => 0x14), witness⟩]
    | none => []) ++
  (match findInstr code (· == .eq) with
    | some (pc, _, _) => [⟨"an EQ turned into LT", flip pc (fun _ => 0x10), witness⟩]
    | none => []) ++
  (match findInstr code (· == .iszero) with
    | some (pc, _, _) => [⟨"an ISZERO turned into DUP1", flip pc (fun _ => 0x80), witness⟩]
    | none => []) ++
  (match findInstr code (· == .and) with
    | some (pc, _, _) => [⟨"an AND turned into EQ", flip pc (fun _ => 0x14), witness⟩]
    | none => []) ++
  (match findInstr code (· == .mul) with
    | some (pc, _, _) => [⟨"a MUL turned into ADD", flip pc (fun _ => 0x01), witness⟩]
    | none => []) ++
  (match findInstr code (· == .div) with
    | some (pc, _, _) => [⟨"a DIV turned into MOD", flip pc (fun _ => 0x06), witness⟩]
    | none => []) ++
  (match findInstr code (· == .mod) with
    | some (pc, _, _) => [⟨"a MOD turned into DIV", flip pc (fun _ => 0x04), witness⟩]
    | none => []) ++
  (match findInstr code (· == .or) with
    | some (pc, _, _) => [⟨"an OR turned into XOR", flip pc (fun _ => 0x18), witness⟩]
    | none => []) ++
  (match findInstr code (· == .xor) with
    | some (pc, _, _) => [⟨"an XOR turned into OR", flip pc (fun _ => 0x17), witness⟩]
    | none => []) ++
  (match findInstr code (· == .not) with
    | some (pc, _, _) => [⟨"a NOT turned into ISZERO", flip pc (fun _ => 0x15), witness⟩]
    | none => []) ++
  (match findInstr code (· == .shl) with
    | some (pc, _, _) => [⟨"an SHL turned into SHR", flip pc (fun _ => 0x1c), witness⟩]
    | none => []) ++
  (match findInstr code (· == .shr) with
    | some (pc, _, _) => [⟨"an SHR turned into SHL", flip pc (fun _ => 0x1b), witness⟩]
    | none => []) ++
  (match findInstr code (· == .sar) with
    | some (pc, _, _) => [⟨"an SAR turned into SHR", flip pc (fun _ => 0x1c), witness⟩]
    | none => []) ++
  (match findInstr code (· == .sdiv) with
    | some (pc, _, _) => [⟨"an SDIV turned into DIV", flip pc (fun _ => 0x04), witness⟩]
    | none => []) ++
  (match findInstr code (· == .smod) with
    | some (pc, _, _) => [⟨"an SMOD turned into MOD", flip pc (fun _ => 0x06), witness⟩]
    | none => []) ++
  (match findInstr code (· == .slt) with
    | some (pc, _, _) => [⟨"an SLT turned into LT", flip pc (fun _ => 0x10), witness⟩]
    | none => []) ++
  (match findInstr code (· == .exp) with
    | some (pc, _, _) => [⟨"an EXP turned into MUL", flip pc (fun _ => 0x02), witness⟩]
    | none => []) ++
  -- A PUSH of the place, then the MLOAD: the place one word further.
  (match findInstr code (· == .mload) with
    | some (pc, _, _) => [⟨"a word read from another place in memory", flip (pc - 1) (· ^^^ 0x20), witness⟩]
    | none => []) ++
  -- The length, a PUSH0 or a PUSH1 for the offset, then KECCAK256: one word more.
  (match findInstr code (· == .keccak) with
    | some (pc, _, _) =>
      [⟨"a hash over another length of memory", flip (if code.getD (pc - 1) 0 == 0x5f then pc - 2 else pc - 3) (· + 0x20), witness⟩]
    | none => []) ++
  -- The place of the second word hashed, pushed before its MSTORE: a word further.
  (match findInstr code (· == .keccak), findInstr code (· == .mstore) 1 with
    | some _, some (pc, _, _) => [⟨"a word of a hash stored in another place", flip (pc - 1) (· + 0x20), witness⟩]
    | _, _ => []) ++
  (match findInstr code (· == .cdsize) with
    | some (pc, _, _) => [⟨"a CALLDATASIZE turned into CALLVALUE", flip pc (fun _ => 0x34), witness⟩]
    | none => []) ++
  (match findInstr code (· == .callvalue) with
    | some (pc, _, _) => [⟨"a CALLVALUE turned into CALLDATASIZE", flip pc (fun _ => 0x36), witness⟩]
    | none => []) ++
  (match findInstr code (· == .jumpi) with
    | some (pc, _, _) => [⟨"a loop that jumps one byte past its JUMPDEST", flip (pc - 1) (· + 1), witness⟩]
    | none => []) ++
  (match swap with
    | some i => [⟨"two witness entries exchanged", code, (witness.set 0 (witness.getD i 0)).set i (witness.getD 0 0)⟩]
    | none => [])

/-- Where the checker refuses: the step count that reaches the refusal, and
    the highest code offset visited. Nothing if it accepts. -/
def refusal (μ : Nat) (c : Ctx) (witness : List Nat) : Option (Nat × Nat) :=
  go 1000000 0 0 ⟨0, [], []⟩ witness
where
  go : Nat → Nat → Nat → CState → List Nat → Option (Nat × Nat)
    | 0, _, _, _, _ => none
    | fuel + 1, steps, top, s, w =>
      match cstep μ c s w with
      | .next s' w' => go fuel (steps + 1) (max top s.pc) s' w'
      | .done => none
      | .fail => some (steps + 1, max top s.pc)

/-- What corrupted code is checked against: the kernel of words its code was
    laid out from. -/
structure Against where
  nodes : List Node
  outs : List Nat
  bodies : List Body

def Against.words (irText : String) : Except String Against :=
  (parseWords irText).map fun (nodes, outs, _, bodies) => ⟨nodes, outs, bodies⟩

def Against.context (a : Against) (code : List Nat) : Ctx :=
  let (table, stop) := tableOf code
  ⟨ofList a.nodes, a.nodes.length, table, stop, code, a.outs⟩

/-- The first MSTORE at a place that is a node and no literal: its offset,
    the node, and how many witness entries are taken before it. -/
def chosenStore (μ : Nat) (c : Ctx) (witness : List Nat) : Option (Nat × Nat × Nat) :=
  go 100000 ⟨0, [], []⟩ witness
where
  go : Nat → CState → List Nat → Option (Nat × Nat × Nat)
    | 0, _, _ => none
    | fuel + 1, s, w =>
      match c.instr s.pc, s.tags with
      | some (.mstore, _), .is o :: _ => some (s.pc, o, witness.length - w.length)
      | _, _ =>
        match cstep μ c s w with
        | .next s' w' => go fuel s' w'
        | _ => none

/-- Offset of the last instruction `p` picks before `pc`. -/
def lastBefore (code : List Nat) (p : Instr → Bool) (pc : Nat) : Option Nat :=
  go code.length 0 none
where
  go : Nat → Nat → Option Nat → Option Nat
    | 0, _, best => best
    | fuel + 1, at_, best =>
      if pc ≤ at_ then best
      else match decode (drop at_ code) with
        | some (i, len) => go fuel (at_ + len) (if p i then some at_ else best)
        | none => best

/-- Corruptions of a store at a place a bit chooses, which only the rule
    for it refuses: the code and the kernel of words agree up to the store.
    The two nodes it leaves, exchanged; the bit shifted by 6 and not by 5,
    which makes the places 0 and 64; and a word that is no bit in the bit's
    place: an XOR for a comparison, a NOT for an ISZERO, a mask of 3 for the
    mask of 1. -/
def storeMutants (μ : Nat) (a : Against) (code witness : List Nat) : List (Mutant × Option (List Node)) :=
  let c := a.context code
  match chosenStore μ c witness with
  | none => []
  | some (pc, o, taken) =>
    let exchanged := (witness.set taken (witness.getD (taken + 1) 0)).set (taken + 1) (witness.getD taken 0)
    let pushes (at_ v : Nat) : Bool := 2 ≤ at_ && code.getD (at_ - 2) 0 == 0x60 && code.getD (at_ - 1) 0 == v
    let rest : List (Mutant × Option (List Node)) := match c.node o with
      | some (.op .shl [k, b]) =>
        match lastBefore code (· == .shl) pc with
        | none => []
        | some shl =>
          let shifted : List (Mutant × Option (List Node)) :=
            if pushes shl 5 then
              [(⟨"a store at a place a bit shifted by another number chooses", code.set (shl - 1) 6, witness⟩,
                some (a.nodes.set k (.num 6)))]
            else []
          let turned (was : Instr) (byte : Nat) (now : Node) : List (Mutant × Option (List Node)) :=
            match lastBefore code (· == was) shl with
            | some at_ =>
              [(⟨"a store at a place chosen by a word that is no bit", code.set at_ byte, witness⟩, some (a.nodes.set b now))]
            | none => []
          let unbit : List (Mutant × Option (List Node)) := match c.node b with
            | some (.op .lt args) => turned .lt 0x18 (.op .xor args)
            | some (.op .slt args) => turned .slt 0x18 (.op .xor args)
            | some (.op .eq args) => turned .eq 0x18 (.op .xor args)
            | some (.op .iszero args) => turned .iszero 0x19 (.op .not args)
            | some (.op .and [x, y]) =>
              let one := if isNum c x 1 then x else y
              match lastBefore code (· == .and) shl with
              | some at_ =>
                if pushes at_ 1 then
                  [(⟨"a store at a place chosen by a word that is no bit", code.set (at_ - 1) 3, witness⟩,
                    some (a.nodes.set one (.num 3)))]
                else []
              | none => []
            | _ => []
          shifted ++ unbit
      | _ => []
    -- Only the store that leaves two `ite` nodes names them: `byteMutants`
    -- has the cases of a store at one of a bit's two places.
    match c.node o with
    | some (.op .shl _) => (⟨"the two words a store at a chosen place leaves, exchanged", code, exchanged⟩, none) :: rest
    | _ => []

/-- The states the checker goes through on the honest code, each with the
    witness it has left. -/
def trail (μ : Nat) (c : Ctx) (witness : List Nat) : List (CState × List Nat) :=
  go 100000 ⟨0, [], []⟩ witness []
where
  go : Nat → CState → List Nat → List (CState × List Nat) → List (CState × List Nat)
    | 0, _, _, acc => acc.reverse
    | fuel + 1, s, w, acc =>
      match cstep μ c s w with
      | .next s' w' => go fuel s' w' ((s, w) :: acc)
      | _ => ((s, w) :: acc).reverse

/-- Corruptions that only the rules on bytes of memory refuse (`cbytes`),
    each at the first instruction of its kind.
    A store at one of a bit's two places: the witness naming the place
    itself for the bit; and a word that is no bit in the bit's place, the
    code and the kernel of words agreeing up to the store.
    A copy of calldata: half as many bytes, so that half of the word stored
    there before stays in what the hash takes; and the witness naming
    another node for the calldata word.
    A byte stored one place off.
    A hash of bytes: from one byte later, of one byte fewer, and one whose
    words a bit places checked as if none did. -/
def byteMutants (μ : Nat) (a : Against) (code witness : List Nat) : List (Mutant × Option (List Node)) :=
  let c := a.context code
  let run := trail μ c witness
  let taken (w : List Nat) : Nat := witness.length - w.length
  let first (p : Instr → CState → List Nat → Bool) : Option (CState × List Nat) :=
    run.find? fun (s, w) => match c.instr s.pc with
      | some (i, _) => p i s w
      | none => false
  let pushed (pc v : Nat) : Bool := 2 ≤ pc && code.getD (pc - 2) 0 == 0x60 && code.getD (pc - 1) 0 == v
  let placed : List (Mutant × Option (List Node)) :=
    match first fun i s w => i == .mstore && (match s.tags with
      | .is p :: _ => (placesOf c (.is p) w).isSome
      | _ => false) with
    | some (⟨_, .is p :: _, _⟩, w@(b :: _)) =>
      let turned (byte : Nat) (now : Node) : List (Mutant × Option (List Node)) :=
        -- The instruction that makes the bit: the first that takes it from the witness.
        match (run.zip (run.drop 1)).find? fun ((_, before), (_, after)) =>
          before.head? == some b && after.length < before.length with
        | some ((made, _), _) =>
          [(⟨"a store at a place chosen by a word that is no bit", code.set made.pc byte, witness⟩,
            some (a.nodes.set b now))]
        | none => []
      (⟨"a store at a place said to rest on a word that is no bit", code, witness.set (taken w) p⟩, none) ::
        (match c.node b with
          | some (.op .and args) => turned 0x17 (.op .or args)
          | some (.op .lt args) => turned 0x18 (.op .xor args)
          | some (.op .slt args) => turned 0x18 (.op .xor args)
          | some (.op .eq args) => turned 0x18 (.op .xor args)
          | some (.op .iszero args) => turned 0x19 (.op .not args)
          | _ => [])
    | _ => []
  let copied : List (Mutant × Option (List Node)) :=
    match first fun i _ _ => i == .cdcopy with
    | some (⟨pc, _ :: _ :: .lit n :: _, _⟩, w) =>
      (match lastBefore code (· == .push n) pc with
        | some at_ =>
          if code.getD at_ 0 == 0x60 && n % 2 == 0 && 0 < n then
            [(⟨"a copy of half its bytes into what a hash takes: half of the word stored there before stays",
              code.set (at_ + 1) (n / 2), witness⟩, none)]
          else []
        | none => []) ++
      (if w.isEmpty then [] else
        [(⟨"a copy of a calldata word said to be another node", code, witness.set (taken w) 0⟩, none)])
    | _ => []
  let byte : List (Mutant × Option (List Node)) :=
    match first fun i _ _ => i == .mstore8 with
    | some (⟨pc, .lit o :: _, _⟩, _) =>
      if pushed pc o then [(⟨"a byte of a hash stored one place off", code.set (pc - 1) (o ^^^ 1), witness⟩, none)] else []
    | _ => []
  let hashed : List (Mutant × Option (List Node)) :=
    match first fun i _ w => i == .keccak && (match w with
      | r :: _ => (match c.node r with
        | some (.hash ..) => true
        | _ => false)
      | [] => false) with
    | some (⟨pc, .lit o :: .lit len :: _, _⟩, w@(r :: bw :: _)) =>
      (if pushed pc o then
        [(⟨"a hash of bytes from one byte later", code.set (pc - 1) (o + 1), witness⟩, none)] ++
          (if pushed (pc - 2) len && 0 < len then
            [(⟨"a hash of one byte fewer", code.set (pc - 3) (len - 1), witness⟩, none)]
          else [])
      else []) ++
      (if bw != r then
        [(⟨"a hash of words a bit places, checked as if none did", code, witness.set (taken w + 1) r⟩, none)]
      else [])
    | _ => []
  placed ++ copied ++ byte ++ hashed

/-- A file stating that the checker refuses each mutant. Each gets an honest
    instruction table, checked as far as the run goes, so that the refusal is
    the checker's and not a bad table's. `artifact` is the namespace of the
    artifact file, whose graph is reused. -/
def tamper (μ : Nat) (a : Against) (t : Target) (artifact : String) (codeHex : String) (witness : List Nat) :
    Except String String := do
  let code := fromHex codeHex
  let mut out := header t [] ++ modulusDef μ
  let mut j := 0
  for (m, nodes) in (mutants μ (a.context code) code witness).map (·, none) ++ storeMutants μ a code witness ++
      byteMutants μ a code witness do
    let told : Against := match nodes with
      | some nodes => { a with nodes := nodes }
      | none => a
    let full := told.context m.code
    let some (steps, top) := refusal μ full m.witness
      | throw s!"the checker accepts a corrupted artifact: {m.what}"
    let (table, stop) := tableOf m.code (top + 34)
    let wit := list ((m.witness.take steps).map toString)
    out := out ++ s!"/-! Refused: {m.what}. -/\n\n"
    out := out ++ s!"def codeNat{j} : Nat := 0x{toHex m.code}\n\n"
    out := out ++ s!"@[irreducible] def code{j} : List Nat := bytesOf {m.code.length} codeNat{j}\n\n"
    out := out ++ s!"def table{j} : Trie (Instr × Nat) :=\n  {trie (fun (i, len) => s!"{instr i}, {len}") table}\n\n"
    let graph ← match nodes with
      | some nodes => do
        out := out ++ s!"def graph{j} : Trie Node :=\n  {trie node (ofList nodes)}\n\n"
        pure s!"graph{j}"
      | none => pure s!"{artifact}.ctx.graph"
    out := out ++ s!"abbrev ctx{j} : Ctx := ⟨{graph}, {artifact}.ctx.nodes, table{j}, {stop}, code{j}, {artifact}.ctx.outs⟩\n\n"
    -- The mutant's table is honest: up to where the checker stops, in pieces like any long code's.
    out := out ++ tableProof m.code stop s!"table{j}" s!"tableOk ctx{j}.table ctx{j}.stop ctx{j}.code 0 0" s!"codeNat{j}"
      s!"code{j}" s!"honest{j}_"
    out := out ++ s!"example : refused μ ctx{j} {steps} ⟨0, [], []⟩ {wit} = true := by decide +kernel\n\n"
    j := j + 1
  return out ++ s!"end\n\nend {t.namespace_}\n"

/-- Offset of the first instruction `p` picks at or after `pc`. -/
def findFrom (code : List Nat) (p : Instr → Bool) (pc : Nat) : Option Nat :=
  go code.length pc
where
  go : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, pc =>
      match decode (drop pc code) with
      | some (i, len) => if p i then some pc else go fuel (pc + len)
      | none => none

/-- The first requirement of a plan that reaches it in straight pieces: the
    state its piece starts from, its node, the piece's steps and witness, and
    the steps from the failure edge to the REVERT. The optional second node
    belongs to a pair checked by one OR and JUMPI. -/
def firstRequire (μ : Nat) (c : Ctx) : Plan → CState → Except String (CState × Nat × Option Nat × Nat × List Nat × Nat)
  | .seg steps wit rest, s =>
    match advance μ c steps 0 s wit with
    | .at _ s' _ => firstRequire μ c rest s'
    | _ => .error "the checker does not follow the plan to its first requirement"
  | .require cond steps wit revert _, s => .ok (s, cond, none, steps, wit, revert)
  | .both x y steps wit _, s => .ok (s, x, some y, steps, wit, 3)
  | _, _ => .error "tamper cases need a kernel with no branch or loop on an input before its first requirement"

/-- A file stating that the checker refuses corruptions of a kernel's first
    requirement: one that never tests it, one that tests it and goes on where
    it fails, and one that reverts with other data, if it has any. Before
    them, corruptions of the arithmetic that leads to the requirement, each
    refused within the steps of that piece. Each is refused at the check that covers it in
    the honest proof, from the honest states. -/
def tamperRequire (μ : Nat) (a : Against) (t : Target) (artifact : String) (codeHex : String) (plan : Plan) :
    Except String String := do
  let code := fromHex codeHex
  let c := a.context code
  let (start, cond, pair, steps, wit, revert) ← firstRequire μ c plan ⟨0, [], []⟩
  let (n, atJumpi) ← match advance μ c steps 0 start wit with
    | .at n s _ => pure (n, s)
    | _ => throw "the checker does not reach the first requirement's JUMPI"
  let fork := fun ctx => match pair with
    | some y => bothZero μ ctx cond y atJumpi
    | none => reversedFork μ ctx cond atJumpi <|> cforkVal μ ctx cond atJumpi
  let some (holds, fails) := fork c
    | throw s!"no branch on node {cond} at code offset {atJumpi.pc}"
  let some jump := findFrom code (· == .jumpi) atJumpi.pc
    | throw "no JUMPI in the first requirement"
  let rule := if (reversedFork μ c cond atJumpi).isSome then "reversedForkOk" else "forkValOk"
  let rejected := fun (j : Nat) => match pair with
    | some y => s!"bothZero μ ctx{j} {cond} {y} before = none"
    | none => s!"{rule} μ ctx{j} {n} start {cond} holds fails wit = false"
  let atRevert ← match advance μ c revert 0 fails [] with
    | .at _ s _ => pure s
    | _ => throw "the checker does not reach the first requirement's REVERT"
  let some data := crevert c atRevert | throw "no REVERT the checker can read"
  let untested := code.set jump 0x56
  let unreverted := code.set atRevert.pc 0x5b
  -- The data's last byte: the failing side starts by pushing the data.
  let pushed := match decode (drop fails.pc code) with
    | some (.push _, len) => len
    | _ => 1
  let misnamed := code.set (fails.pc + pushed - 1) (code.getD (fails.pc + pushed - 1) 0 ^^^ 1)
  if (fork (a.context untested)).isSome then
    throw "the checker accepts a requirement that is never tested"
  if revertOk μ (a.context unreverted) revert fails [] data then
    throw "the checker accepts a failed requirement that does not revert"
  if !data.isEmpty ∧ revertOk μ (a.context misnamed) revert fails [] data then
    throw "the checker accepts a revert with other data"
  let mut out := header t [] ++ modulusDef μ
  out := out ++ s!"def start : CState := {state start}\n\n"
  out := out ++ s!"def holds : CState := {state holds}\n\n"
  out := out ++ s!"def fails : CState := {state fails}\n\n"
  out := out ++ s!"def wit : List Nat := {numbers wit}\n\n"
  -- Each case: what was done, the code, and the check that fails, given the
  -- number of its context.
  let mut cases : List (String × List Nat × (Nat → String)) := [
    ("the requirement's JUMPI turned into JUMP, so that it is never tested", untested,
      rejected),
    ("the requirement's REVERT turned into JUMPDEST, so that the code goes on where it fails", unreverted,
      fun j => s!"revertOk μ ctx{j} {revert} fails [] {bytes data} = false")]
  if pair.isSome then
    out := out ++ s!"def before : CState := {state atJumpi}\n\n"
    let masked := code.set atJumpi.pc 0x16
    if (fork (a.context masked)).isSome then throw "the checker accepts AND in a combined requirement"
    cases := cases ++ [("the OR of two failures turned into AND", masked, rejected)]
  if !data.isEmpty then
    cases := cases ++ [("one bit of the data the requirement reverts with", misnamed,
      fun j => s!"revertOk μ ctx{j} {revert} fails [] {bytes data} = false")]
  -- One instruction of each kind in the piece before the JUMPI, turned into another.
  let swaps : List (String × Instr × Nat) := [
    ("a MUL turned into ADD", .mul, 0x01), ("a MULMOD turned into ADDMOD", .mulmod, 0x08),
    ("a SUB turned into XOR", .sub, 0x18), ("an LT turned into EQ", .lt, 0x14),
    ("a NOT turned into ISZERO", .not, 0x15)]
  for (what, from_, to) in swaps do
    match findFrom code (· == from_) start.pc with
    | some pc =>
      if pc < atJumpi.pc then
        let mutant := code.set pc to
        if !refused μ (a.context mutant) n start wit then throw s!"the checker accepts a corrupted artifact: {what}"
        cases := cases ++ [(what, mutant, fun j => s!"refused μ ctx{j} {n} start wit = true")]
    | none => pure ()
  let mut j := 0
  for (what, mutant, check) in cases do
    -- An honest table as far as the checks go: the requirement and its REVERT.
    let (table, stop) := tableOf mutant (atRevert.pc + 34)
    out := out ++ s!"/-! Refused: {what}. -/\n\n"
    out := out ++ s!"@[irreducible] def code{j} : List Nat := bytesOf {mutant.length} 0x{toHex mutant}\n\n"
    out := out ++ s!"def table{j} : Trie (Instr × Nat) :=\n  {trie (fun (i, len) => s!"{instr i}, {len}") table}\n\n"
    out := out ++ s!"abbrev ctx{j} : Ctx := ⟨{artifact}.ctx.graph, {artifact}.ctx.nodes, table{j}, {stop}, code{j}, {artifact}.ctx.outs⟩\n\n"
    out := out ++ s!"example : tableOk ctx{j}.table ctx{j}.stop ctx{j}.code 0 0 = true := by decide +kernel\n\n"
    out := out ++ s!"example : {check j} := by decide +kernel\n\n"
    j := j + 1
  return out ++ s!"end\n\nend {t.namespace_}\n"

/-- The first loop of a plan that reaches it in straight pieces and
    requirements that hold: the state its piece starts from, and the loop's
    body, size, steps and witness up to the head, steps from the head to its
    JUMPI, and one turn's steps and witness. -/
def firstLoop (μ : Nat) (c : Ctx) : Plan → CState →
    Except String (CState × Nat × Nat × Nat × List Nat × (Nat × List Nat) × Nat × List Nat)
  | .seg steps wit rest, s =>
    match advance μ c steps 0 s wit with
    | .at _ s' _ => firstLoop μ c rest s'
    | _ => .error "the checker does not follow the plan to its first loop"
  | .both x y steps wit rest, s =>
    match advance μ c steps 0 s wit with
    | .at _ before _ =>
      match bothZero μ c x y before with
      | some (holds, _) => firstLoop μ c rest holds
      | none => .error "invalid combined requirement before loop"
    | _ => .error "invalid combined requirement before loop"
  | .require cond steps wit _ rest, s =>
    match advance μ c steps 0 s wit with
    | .at _ atJumpi _ =>
      match reversedFork μ c cond atJumpi <|> cforkVal μ c cond atJumpi with
      | some (holds, _) => firstLoop μ c rest holds
      | none => .error s!"no branch on node {cond} at code offset {atJumpi.pc}"
    | _ => .error "the checker does not follow the plan to its first loop"
  | .loop b _ size steps wit head order turn turnWit _, s => .ok (s, b, size, steps, wit, (head, order), turn, turnWit)
  | _, _ => .error "tamper cases need a kernel with no branch on an input before its first loop"

/-- Cases stating that the lower check refuses a loop of a kernel of words
    told wrongly, for the first loop of its plan: a turn said to leave other
    nodes as the next state, a loop said to start from other nodes, and a
    state after it said to be other nodes than the loop's results. The
    states are the honest ones, written out. Where the head keeps bytes of
    a word stored before the loop, two more: a head said to keep the whole
    of that word, part of which a turn writes over, and one said to keep a
    word of a component a turn changes. -/
def wordLoopCases (μ : Nat) (k : Src) (artifact codeHex irText factsText plan : String) : Except String String := do
  let l ← lowered μ k (fromHex codeHex) irText factsText
  let (parsed, _) ← parsePlan μ (plan.splitOn "\n")
  let c := l.low
  let (start, b, size, steps, wit, (head, order), turn, turnWit) ← firstLoop μ c parsed ⟨0, [], []⟩
  let some body := bodyAt l.bodies b | throw s!"the kernel of words has no loop body {b}"
  let some (count, init) := l.nodes.findSome? fun
      | wloop b' count init _ => if b' = b then some (count, init) else none
      | _ => none
    | throw s!"the kernel of words has no loop on body {b}"
  let arrive ← match advance μ c steps 0 start wit with
    | .at _ s _ => pure s
    | _ => throw "the checker does not reach the loop"
  -- What the loop's code does not see, a value read after it, is put aside
  -- as the artifact's proof puts it: the cases are about the slots it sees.
  let arrive : CState := { arrive with tags := arrive.tags.take (seenBy size arrive.tags) }
  let cb : Ctx := ⟨ofList body.nodes, body.nodes.length, c.table, c.stop, c.code, []⟩
  let (atHead, mid, lits) := headKeeping μ c cb body init size head order (some (turn, turnWit)) arrive
  let keeps := atHead.mem.length != lits.length
  let (_, exit, back) ← turnFrom μ cb size head turn turnWit atHead
  let result (shift : Nat) : Except String CState := do
    let tags ← exit.tags.mapM fun
      | .is j =>
        match loopNode l.nodes b count init j with
        | some at_ => pure (Tag.is (at_ + shift))
        | none => throw s!"the kernel of words has no node for component {j} of a loop"
      | other => pure other
    return ⟨exit.pc, tags, if keeps then lits else exit.mem⟩
  let after ← result 0
  let entered (init : List Nat) : Bool :=
    if keeps then entryKeeps μ c cb init size count arrive atHead mid else entryOk μ c cb init size count arrive atHead
  if !(entered init && stepOk cb body.next size atHead back &&
      exitOk c cb b count init size exit after) then
    throw "the lower check refuses the honest loop"
  let inside := s!"(⟨{artifact}.lowBodyT{b}, {cb.nodes}, {artifact}.ctx.table, {artifact}.ctx.stop, {artifact}.ctx.code, []⟩ : Ctx)"
  let numbers (ns : List Nat) : String := list (ns.map toString)
  let (next', init', after') := (body.next.map (· + 1), init.map (· + 1), ← result 1)
  if stepOk cb next' size atHead back then throw "the lower check accepts a turn told to leave other nodes"
  if entered init' then throw "the lower check accepts a loop told to start from other nodes"
  if exitOk c cb b count init size exit after' then throw "the lower check accepts other nodes as a loop's results"
  -- What a head keeps of memory, told wrongly. A turn leaves the writes it
  -- adds over whatever the head had.
  let added := back.mem.take (back.mem.length - atHead.mem.length)
  let memText (ws : List Seg) : String := list (ws.map fun w => s!"⟨{place w.place}, {w.len}, {tag w.tag}, {w.start}⟩")
  let changedAt (i : Nat) (w : Seg) : CState × CState :=
    let head' : CState := { atHead with mem := atHead.mem.take i ++ w :: atHead.mem.drop (i + 1) }
    (head', { back with mem := added ++ head'.mem })
  let keptCount := atHead.mem.length - lits.length
  let stated (what : String) (head' back' : CState) (which : String) : String :=
    s!"/-! Refused by the lower check: {what}. -/\n\n" ++
    s!"example : stepOk {inside} {numbers body.next} {size}\n    {state head'}\n    {state back'} = false := by\n  decide +kernel\n\n" ++
    s!"/-- It is this that refuses. -/\nexample : {which} = false := by\n  decide +kernel\n\n"
  -- The whole of a word of which the turn leaves only some bytes.
  let whole : Option String := (List.range keptCount).findSome? fun i =>
    match (atHead.mem[i]? : Option Seg) with
    | some (Seg.mk (.lit off) len t start) =>
      if len < 32 && start ≤ off then
        let (head', back') := changedAt i ⟨.lit (off - start), 32, t, 0⟩
        if memKept cb body.next size head'.mem && !memSub head'.mem back'.mem && !stepOk cb body.next size head' back' then
          some (stated "a head said to keep the whole of a word a turn writes over" head' back'
            s!"memSub {memText head'.mem}\n    {memText back'.mem}")
        else none
      else none
    | _ => none
  -- The same bytes, as a word of a component the turn changes.
  let moving : Option Nat := (List.range size).findSome? fun j =>
    match body.nodes.findIdx? (fun n => n == Node.wvar j), nth? body.next j with
    | some v, some o => if v != o then some v else none
    | _, _ => none
  let changing : Option String := match moving, atHead.mem.head? with
    | some v, some w =>
      if keptCount == 0 then none else
      let (head', back') := changedAt 0 { w with tag := .is v }
      if memSub head'.mem back'.mem && !memKept cb body.next size head'.mem && !stepOk cb body.next size head' back' then
        some (stated "a head said to keep a word of a component of the state a turn changes" head' back'
          s!"memKept {inside} {numbers body.next} {size}\n    {memText head'.mem}")
      else none
    | _, _ => none
  if keeps && (whole.isNone || changing.isNone) then
    throw "no tamper case could be written of what this loop's head keeps of memory"
  return (whole.getD "") ++ (changing.getD "") ++
    "/-! Refused by the lower check: a turn said to leave other nodes as the next state. -/\n\n" ++
    s!"example : stepOk {inside} {numbers next'} {size}\n    {state atHead}\n    {state back} = false := by\n  decide +kernel\n\n" ++
    "/-! Refused by the lower check: a loop said to start from other nodes. -/\n\n" ++
    (if keeps then
      s!"example : entryKeeps μ {artifact}.ctx {inside} {numbers init'} {size} {count}\n    {state arrive}\n    {state atHead}\n" ++
      s!"    {list (mid.map fun w => s!"⟨{place w.place}, {w.len}, {tag w.tag}, {w.start}⟩")} = false := by\n  decide +kernel\n\n"
    else
      s!"example : entryOk μ {artifact}.ctx {inside} {numbers init'} {size} {count}\n    {state arrive}\n    {state atHead} = false := by\n  decide +kernel\n\n") ++
    "/-! Refused by the lower check: a state after the loop said to be other nodes than its results. -/\n\n" ++
    s!"example : exitOk {artifact}.ctx {inside} {b} {count} {numbers init} {size}\n    {state exit}\n    {state after'} = false := by\n  decide +kernel\n\n"

/-- The first loop of a plan whose body asks or stops, down the sides of
    the branches before it: the state it is reached from, its body, size,
    steps and witness, its head, and its turn's plan. -/
partial def firstLeaves (μ : Nat) (c : Ctx) : Plan → CState →
    Option (CState × Nat × Nat × Nat × List Nat × (Nat × List Nat) × Plan)
  | .seg steps wit rest, s =>
    match advance μ c steps 0 s wit with
    | .at _ s' _ => firstLeaves μ c rest s'
    | _ => none
  | .both x y steps wit rest, s =>
    match advance μ c steps 0 s wit with
    | .at _ before _ =>
      match bothZero μ c x y before with
      | some (holds, _) => firstLeaves μ c rest holds
      | none => none
    | _ => none
  | .require cond steps wit _ rest, s =>
    match advance μ c steps 0 s wit with
    | .at _ atJumpi _ =>
      match reversedFork μ c cond atJumpi <|> cforkVal μ c cond atJumpi with
      | some (holds, _) => firstLeaves μ c rest holds
      | none => none
    | _ => none
  | .fork cond steps wit other taken _ _ _ _, s =>
    match advance μ c steps 0 s wit with
    | .at _ atJumpi _ =>
      match reversedFork μ c cond atJumpi <|> cforkVal μ c cond atJumpi with
      | some (sT, sE) => (firstLeaves μ c taken sT).orElse fun _ => firstLeaves μ c other sE
      | none => none
    | _ => none
  | .turns b _ size steps wit head order (.leaves turn) _, s => some (s, b, size, steps, wit, (head, order), turn)
  | _, _ => none

/-- What a turn's plan meets before its first branch that joins, on the
    path that goes on: its first way out, with what the path knows there,
    the node tested, the side that leaves, the state on that side, the
    way out and what follows on the other; and its first requirement,
    with what the path knows there, the node tested, the state where it
    fails and the steps to the REVERT. -/
structure TurnMet where
  leave : Option (List (Nat × Bool) × Nat × Bool × CState × Plan × CState × Plan) := none
  require : Option (List (Nat × Bool) × Nat × CState × Nat) := none

partial def turnMet (μ : Nat) (c : Ctx) (fuel : Nat) : Plan → CState → List (Nat × Bool) → TurnMet → TurnMet
  | .seg steps wit rest, s, K, met =>
    match advance μ c steps 0 s wit with
    | .at _ s' _ => turnMet μ c fuel rest s' K met
    | _ => met
  | .leave cond steps wit taken out rest, s, K, met =>
    match advance μ c steps 0 s wit with
    | .at _ atJumpi _ =>
      let fork := fun x => cforkVal μ c x atJumpi <|> turnJump μ c x atJumpi
      let cond := if (fork cond).isSome then cond else under c K fuel cond
      match fork cond with
      | some (sT, sE) =>
        let (sOut, sOn) := if taken then (sT, sE) else (sE, sT)
        let met := if met.leave.isSome then met else { met with leave := some (K, cond, taken, sOut, out, sOn, rest) }
        turnMet μ c fuel rest sOn (K ++ [(cond, !taken)]) met
      | none => met
    | _ => met
  | .require cond steps wit revert rest, s, K, met =>
    match advance μ c steps 0 s wit with
    | .at _ atJumpi _ =>
      let fork := fun x => cforkVal μ c x atJumpi <|> turnJump μ c x atJumpi
      let cond := if (fork cond).isSome then cond else under c K fuel cond
      match fork cond with
      | some (sT, sE) =>
        let met := if met.require.isSome then met else { met with require := some (K, cond, sE, revert) }
        turnMet μ c fuel rest sT (K ++ [(cond, true)]) met
      | none => met
    | _ => met
  | _, _, _, met => met

/-- Cases stating that the lower check refuses a turn of a loop whose body
    asks or stops told wrongly, for the first such loop of a plan. Of its
    first way out: said of a path that does not know how the test came
    out, and of the path where it came out the other way; the turn said
    to come back on the path that leaves; the exit reached with the state
    other than what the turn leaves; and where the turn
    then comes back in one piece, its end read without the test's
    outcome. Of its first requirement: the REVERT said to carry other
    bytes, and said of the path where the requirement holds; and, by the
    upper check, the requirement said to fail with other bytes than the
    source's. The states are the honest ones, written out. Nothing where
    the plan has no such loop. -/
def leaveCases (μ : Nat) (k : Src) (artifact codeHex irText factsText plan : String) :
    Except String (Option (String × Nat)) := do
  let l ← lowered μ k (fromHex codeHex) irText factsText
  let (parsed, _) ← parsePlan μ (plan.splitOn "\n")
  let c := l.low
  let some (start, b, size, steps, wit, (head, order), turn) := firstLeaves μ c parsed ⟨0, [], []⟩ | return none
  let some body := bodyAt l.bodies b | throw s!"the kernel of words has no loop body {b}"
  let some (_, init) := l.nodes.findSome? fun
      | wloop b' count init _ => if b' = b then some (count, init) else none
      | _ => none
    | throw s!"the kernel of words has no loop on body {b}"
  let arrive ← match advance μ c steps 0 start wit with
    | .at _ s _ => pure s
    | _ => throw "the checker does not reach the loop"
  let arrive : CState := { arrive with tags := arrive.tags.take (seenBy size arrive.tags) }
  let cb : Ctx := ⟨ofList body.nodes, body.nodes.length, c.table, c.stop, c.code, []⟩
  let (atHead, _, _) := headKeeping μ c cb body init size head order none arrive
  let (taken, exit) ← headFork μ cb size head atHead
  let fuel := cb.nodes + 1
  let breqs := downReqs body.requires
  let met := turnMet μ cb fuel turn taken [] {}
  let inside := s!"(⟨{artifact}.lowBodyT{b}, {cb.nodes}, {artifact}.ctx.table, {artifact}.ctx.stop, {artifact}.ctx.code, []⟩ : Ctx)"
  let numbers (ns : List Nat) : String := list (ns.map toString)
  let known (K : List (Nat × Bool)) : String := "[" ++ ", ".intercalate (K.map fun (x, nz) => s!"({x}, {nz})") ++ "]"
  let stopText := match body.stop with
    | some s => s!"(some {s})"
    | none => "none"
  let mut text := ""
  let mut cases := 0
  if let some (K, cond, out, sOut, way, sOn, rest) := met.leave then
    let (ns, witO) ← match way with
      | .out ns witO => pure (ns, witO)
      | _ => throw "tamper cases of a turn that leaves need its first way out in one piece"
    let left ← match advance μ cb ns 0 sOut witO with
      | .at _ s _ => pure s
      | _ => throw "the checker does not follow the turn's first way out"
    let there := K ++ [(cond, out)]
    let on := K ++ [(cond, !out)]
    if !leaveOk μ cb body.next size body.stop there fuel exit left then
      throw "the lower check refuses the honest turn that leaves"
    if leaveOk μ cb body.next size body.stop K fuel exit left then
      throw "the lower check accepts a way out on a path that does not know its test"
    if leaveOk μ cb body.next size body.stop on fuel exit left then
      throw "the lower check accepts a way out on the path that goes on"
    if goesOk cb body.stop there fuel then
      throw "the lower check accepts a turn that comes back on the path that leaves"
    -- Another state than the turn leaves there: as the turn found it; or
    -- what it leaves where it goes on; or its components in another order.
    let onward (e t : Tag) : Tag := match e with
      | .is vj =>
        match cb.node vj with
        | some (.wvar j) => (nth? body.next j).elim t fun o => .is (under cb on fuel o)
        | _ => t
      | _ => t
    let others : List (List Tag) :=
      [exit.tags, List.zipWith onward exit.tags left.tags, left.tags.drop 1 ++ left.tags.take 1, left.tags.reverse]
    let some tags' := others.find? fun tags => !leaveOk μ cb body.next size body.stop there fuel exit { left with tags := tags }
      | throw "no tamper case could be written of a way out with another state than the turn leaves"
    let left' : CState := { left with tags := tags' }
    let leaves (K : List (Nat × Bool)) (left : CState) : String :=
      s!"example : leaveOk μ {inside} {numbers body.next} {size} {stopText} {known K} {fuel}\n    {state exit}\n    {state left} = false := by\n  decide +kernel\n\n"
    text := text ++
      "/-! Refused by the lower check: a way out of a turn on a path that does not know how its test came out. -/\n\n" ++
      leaves K left ++
      "/-! Refused by the lower check: a way out of a turn on the path where the turn goes on. -/\n\n" ++
      leaves on left ++
      "/-! Refused by the lower check: a turn said to come back on the path that leaves. -/\n\n" ++
      s!"example : goesOk {inside} {stopText} {known there} {fuel} = false := by\n  decide +kernel\n\n" ++
      "/-! Refused by the lower check: a way out of a turn with another state than the turn leaves. -/\n\n" ++
      leaves there left'
    cases := cases + 4
    -- The turn's end, where the rest of the turn is one piece.
    if let .back nb witB := rest then
      if let .at _ back _ := advance μ cb nb 0 sOn witB then
        let read (hd t : Tag) : Tag := match hd with
          | .is vj =>
            match cb.node vj with
            | some (.wvar j) => (nth? body.next j).elim t Tag.is
            | _ => t
          | _ => t
        let chosen : CState := { back with tags := List.zipWith read atHead.tags back.tags }
        if !readOk μ cb on fuel back chosen then throw "the lower check refuses the honest end of a turn that leaves"
        if !readOk μ cb K fuel back chosen then
          text := text ++ "/-! Refused by the lower check: the end of a turn read as what the kernel's turn leaves without how the test came out. -/\n\n" ++
            s!"example : readOk μ {inside} {known K} {fuel}\n    {state back}\n    {state chosen} = false := by\n  decide +kernel\n\n"
          cases := cases + 1
  if let some (K, cond, sE, revert) := met.require then
    let data ← match advance μ cb revert 0 sE [] with
      | .at _ atRevert _ =>
        match crevert cb atRevert with
        | some data => pure data
        | none => throw "no REVERT the checker can read in the turn"
      | _ => throw "the checker does not reach the turn's first REVERT"
    let fails := K ++ [(cond, false)]
    let holds := K ++ [(cond, true)]
    let some (x, _) := breqs.find? fun (x, _) => !knowsOk cb fails fuel x true
      | throw "the turn's first REVERT is on a path where each requirement holds"
    if !(revertOk μ cb revert sE [] data && knowsOk cb fails fuel x false) then
      throw "the lower check refuses the honest REVERT of a turn"
    if revertOk μ cb revert sE [] (data ++ [1]) then throw "the lower check accepts a REVERT in a turn with other bytes"
    if knowsOk cb holds fuel x false then throw "the lower check accepts a REVERT in a turn where its requirement holds"
    text := text ++
      "/-! Refused by the lower check: a REVERT in a turn said to carry other bytes. -/\n\n" ++
      s!"example : revertOk μ {inside} {revert}\n    {state sE} [] {bytes (data ++ [1])} = false := by\n  decide +kernel\n\n" ++
      "/-! Refused by the lower check: a REVERT in a turn on the path where its requirement holds. -/\n\n" ++
      s!"example : knowsOk {inside} {known holds} {fuel} {x} false = false := by\n  decide +kernel\n\n"
    cases := cases + 2
    -- And above: the body's requirement with other bytes than the source's.
    if let (some cert, some (r, d)) := (l.bodyFacts[b]?, breqs.head?) then
      if let some srcBody := bodyAt k.c.bodies cert.src then
        let corrupted := (r, d ++ [1]) :: breqs.drop 1
        let (sc, T, m) := (bare srcBody.nodes, ofList cert.facts, cert.facts.length)
        if endsOk μ sc T m (downReqs srcBody.requires) corrupted cert.reqs srcBody.stop body.stop cert.stop then
          throw "the upper check accepts a requirement of a turn that fails with other bytes"
        let stop (s : Option Nat) : String := match s with
          | some s => s!"(some {s})"
          | none => "none"
        text := text ++
          "/-! Refused by the upper check: a requirement of a turn said to fail with other bytes than the source's. -/\n\n" ++
          s!"example : endsOk μ {artifact}.srcB{b} {artifact}.bfactT{b} {m} {requirements (downReqs srcBody.requires)}\n" ++
          s!"    {requirements corrupted} {numbers cert.reqs} {stop srcBody.stop} {stop body.stop} {numbers cert.stop} = false := by\n  decide +kernel\n\n"
        cases := cases + 1
  if cases = 0 then throw "tamper cases of a turn need a way out or a requirement before its first branch"
  return some (text, cases)

/-- A file stating that the checker refuses corruptions of a loop that reads
    a table: a table entry, the mask that keeps the index within the table,
    the shift that makes it an address, and the table's place in memory. Each
    is refused in the loop's body, from the state the corrupted code itself
    brings to the start of a turn. -/
def tamperLoop (μ : Nat) (a : Against) (t : Target) (codeHex : String) (plan : Plan) : Except String String := do
  let code := fromHex codeHex
  let honest := a.context code
  let (start, b, size, steps, wit, (head, order), turn, turnWit) ← firstLoop μ honest plan ⟨0, [], []⟩
  let some body := bodyAt a.bodies b | throw s!"the kernel has no loop body {b}"
  let inside (code : List Nat) : Ctx :=
    let (table, stop) := tableOf code
    ⟨ofList body.nodes, body.nodes.length, table, stop, code, []⟩
  -- The state a turn starts from, as this code's own prefix leaves memory.
  let arrive (code : List Nat) : Except String CState :=
    match advance μ (a.context code) steps 0 start wit with
    | .at _ s _ => .ok s
    | _ => .error "the checker does not reach the loop"
  let reached ← arrive code
  let turnStart (code : List Nat) : Except String CState := do
    let atHead := headState (← arrive code) size order
    match advance μ (inside code) head 0 atHead [] with
    | .at _ atJumpi _ =>
      match cfork (inside code) size atJumpi with
      | some (taken, _) => pure taken
      | none => throw "no branch on the loop's counter"
    | _ => throw "the checker does not reach the loop's JUMPI"
  let taken ← turnStart code
  -- Where the body masks, shifts and places the index, and where the table's data starts.
  let some andAt := findFrom code (· == .and) taken.pc | throw "the loop's body reads no table"
  let some shlAt := findFrom code (· == .shl) andAt | throw "the loop's body reads no table"
  if reached.mem.isEmpty then throw "the loop has no table in memory"
  let copyAt ← match findFrom code (· == .codecopy) 0 with
    | some pc => pure pc
    | none => throw "the code copies no table"
  -- The PUSH2 before the PUSH2 of the place and the CODECOPY holds the data's offset.
  let dataAt := code.getD (copyAt - 5) 0 * 256 + code.getD (copyAt - 4) 0
  let flip (at_ : Nat) (f : Nat → Nat) : List Nat := code.set at_ (f (code.getD at_ 0))
  let cases : List (String × List Nat) := [
    ("one bit of a table entry", flip (dataAt + 63) (· ^^^ 1)),
    ("a mask that lets the index pass the table's end", flip (andAt - 1) (fun m => 2 * m + 1)),
    ("a shift that is not a multiplication by 32", flip (shlAt - 1) (· - 1)),
    ("the table read 32 bytes from where it is", flip (shlAt + 3) (· + 32))]
  let mut out := header t [] ++ modulusDef μ
  out := out ++ s!"def bodyT : Trie Node :=\n  {trie node (inside code).graph}\n\n"
  out := out ++ s!"def wit : List Nat := {numbers turnWit}\n\n"
  let mut j := 0
  for (what, mutant) in cases do
    let c := inside mutant
    let from_ ← turnStart mutant
    if !refused μ c turn from_ turnWit then throw s!"the checker accepts a corrupted loop: {what}"
    out := out ++ s!"/-! Refused: {what}. -/\n\n"
    out := out ++ s!"@[irreducible] def code{j} : List Nat := bytesOf {mutant.length} 0x{toHex mutant}\n\n"
    out := out ++ s!"def table{j} : Trie (Instr × Nat) :=\n  {trie (fun (i, len) => s!"{instr i}, {len}") c.table}\n\n"
    out := out ++ s!"abbrev ctx{j} : Ctx := ⟨bodyT, {c.nodes}, table{j}, {c.stop}, code{j}, []⟩\n\n"
    out := out ++ s!"def turn{j} : CState := {state from_}\n\n"
    out := out ++ s!"example : tableOk ctx{j}.table ctx{j}.stop ctx{j}.code 0 0 = true := by decide +kernel\n\n"
    out := out ++ s!"example : refused μ ctx{j} {turn} turn{j} wit = true := by decide +kernel\n\n"
    j := j + 1
  return out ++ s!"end\n\nend {t.namespace_}\n"

/-- The state at the first piece `stop` picks, past the straight pieces and
    the calls before it, and on a side of a branch where none is before
    it: the side taken first; with that piece and what follows. -/
partial def reach (μ : Nat) (c : Ctx) (bodies : List Body) (fns : List FnPlan) (regions : List (Nat × Region × List Seg))
    (stop : Plan → Bool) :
    Plan → CState → Except String (CState × Plan)
  | p, s =>
    if stop p then .ok (s, p) else
    match p with
    | .seg steps wit rest =>
      match advance μ c steps 0 s wit with
      | .at _ s' _ => reach μ c bodies fns regions stop rest s'
      | _ => .error "the checker does not pass a piece"
    | .call f steps wit res rest =>
      match advance μ c steps 0 s wit, fns.find? (·.number == f) with
      | .at _ atJump _, some fn =>
        let (region, exit) := (regions.lookup f).getD ([], [])
        let next := ((bodyAt bodies f).map (·.next)).getD []
        reach μ c bodies fns regions stop rest (afterCall fn region exit next res atJump).2.2
      | _, _ => .error "the checker does not pass a call"
    | .fork cond steps wit other taken _ _ _ _ =>
      match advance μ c steps 0 s wit with
      | .at _ atJumpi _ =>
        match cforkVal μ c cond atJumpi with
        | some (sT, sE) =>
          match reach μ c bodies fns regions stop taken sT with
          | .ok found => .ok found
          | .error _ => reach μ c bodies fns regions stop other sE
        | none => .error "the checker does not pass a branch"
      | _ => .error "the checker does not pass a piece"
    | _ => .error "no such piece before a loop, a branch or the end"

/-- The offsets of the instructions from `pc` up to `stop`, in order. -/
def instrsFrom (code : List Nat) (pc stop : Nat) : List Nat :=
  go code.length pc []
where
  go : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc.reverse
    | fuel + 1, at_, acc =>
      if stop ≤ at_ then acc.reverse
      else match decode (drop at_ code) with
        | some (_, len) => go fuel (at_ + len) (at_ :: acc)
        | none => acc.reverse

/-- The corruptions only the rules for a call refuse, of a kernel that
    calls a function from straight code, its own or a function's: a return
    address that is no JUMPDEST; an argument in the slot of another at the
    call; the result named as another node of the kernel of words; a
    function whose last JUMP goes to its result and not to the address it
    was given; what was put aside under a loop coming back changed; and,
    of the rule for a branch, a function's JUMPI made a JUMP; and a region
    said to be less than the function's last piece writes. Of a function
    that writes its results at an address it is given: the function
    writing a result one byte beside its place (`beside`), a call that
    gives it an address below the bound it asks (`bounds`), and a state
    after the call that says the results lie elsewhere (`place`). Of a
    function that branches: a join said to remember a write that only one
    side of the branch made (`join`). Of one branch for several choices
    of one test: a side that tests another word than the requirement it
    is to test (`asked`), and a join that says two of the choices lie in
    each other's slot (`slots`). `kinds`
    are those the kernel must give rise to. Each is stated with what does
    pass: the mutant's instruction table, and the piece up to the JUMP. -/
def tamperCalls (μ : Nat) (a : Against) (t : Target) (codeHex plan : String)
    (kinds : List String := ["return", "argument", "result", "back", "under"]) : Except String String := do
  let code := fromHex codeHex
  let (main, after) ← parsePlan μ (plan.splitOn "\n")
  let fns ← parseFns μ after
  let ctxOf (nodes : List Node) (code : List Nat) : Ctx :=
    let (table, stop) := tableOf code
    ⟨ofList nodes, nodes.length, table, stop, code, []⟩
  -- The kernel's own code, then each function's: nodes, entry state, plan,
  -- and for a function its results' nodes and how many arguments it takes.
  let units : List (List Node × CState × Plan × Option (List Nat × Nat)) :=
    (a.nodes, ⟨0, [], []⟩, main, none) :: fns.filterMap fun fn =>
      (bodyAt a.bodies fn.number).map fun body =>
        (body.nodes, ⟨fn.entry, fn.tags, []⟩, fn.plan, some (body.next, fn.args))
  let nats (l : List Nat) := list (l.map toString)
  let memText (ws : List Seg) : String := list (ws.map segText)
  let spanText (P : Span) : String := list (P.map fun (j, off, len) => s!"({j}, {off}, {len})")
  -- What each function may write and what it leaves, as the artifact's own
  -- file works it out, for the code given.
  let reading : Reading := { sem := "", goal := "", kernel := ⟨a.nodes, a.outs, a.bodies, [], μ⟩, bodies := "lowBodies",
                             fns := fns }
  let followed (code : List Nat) : Except String Written := do
    let dry : GenM Unit := do
      for fn in fns do discard <| functionText μ a.bodies (ctxOf a.nodes code) reading fn
    let (_, followed) ← dry.whole
    return followed
  let followedWith (code : List Nat) : Except String (List (Nat × Region × List Seg)) := do
    return (← followed code).regions
  let regions ← followedWith code
  let lasts := (← followed code).lasts
  -- The joins of the functions, and of the kernel's own code where its
  -- plan is followed with no requirement known.
  let own : GenM Unit := do
    for fn in fns do discard <| functionText μ a.bodies (ctxOf a.nodes code) reading fn
    discard <| follow μ (a.context code) reading [] (fun _ _ _ _ => throw "JOIN outside a branch") main ⟨0, [], []⟩ "s" "h"
  let forks ← match own.whole with
    | .ok (_, written) => pure written.forks
    | .error _ => (·.forks) <$> followed code
  let mut out := header t ["Tarn.Proof.Call"] ++ modulusDef μ
  let mut j := 0
  let mut found : List String := []
  -- One mutant: its code, table and context under the names of case `j`.
  let defs (j : Nat) (what : String) (c : Ctx) : String :=
    s!"/-! Refused: {what}. -/\n\n" ++
    s!"@[irreducible] def code{j} : List Nat := bytesOf {c.code.length} 0x{toHex c.code}\n\n" ++
    s!"def table{j} : Trie (Instr × Nat) :=\n  {trie (fun (i, len) => s!"{instr i}, {len}") c.table}\n\n" ++
    s!"def graph{j} : Trie Node :=\n  {trie node c.graph}\n\n" ++
    s!"abbrev ctx{j} : Ctx := ⟨graph{j}, {c.nodes}, table{j}, {c.stop}, code{j}, []⟩\n\n" ++
    s!"example : tableOk ctx{j}.table ctx{j}.stop ctx{j}.code 0 0 = true := by decide +kernel\n\n"
  for (nodes, start, plan, fnOf) in units do
    let honest := ctxOf nodes code
    -- The first call this code makes from straight pieces.
    let isCall : Plan → Bool := fun
      | .call .. => true
      | _ => false
    if let .ok (s, .call f steps wit res _) := reach μ honest a.bodies fns regions isCall plan start then
      let some fn := fns.find? (·.number == f) | throw s!"the plan has no function {f}"
      let (region, exit) := (regions.lookup f).getD ([], [])
      let some callee := bodyAt a.bodies f | throw s!"the kernel has no body {f}"
      let (lo, hi) := fn.bounds
      let onStack (res : List Nat) : List Nat := if fn.at_.isSome then [] else res
      let some first := res.head? | throw "a call with no result"
      let some (wcall _ args _) := honest.node first | throw s!"node {first} is no result of a call"
      -- The check at a call, as text: of the function as it is, or as given.
      let claimed (j : Nat) (res : List Nat) (ret d lo : Nat) (exit land : List Seg) : String :=
        s!"callOk μ ctx{j} {f} {nats args} {nats fn.ins} {nats fn.outs} {nats (onStack res)} {fn.entry} {ret} " ++
        s!"{regionText region} {spanText fn.span} {d} {lo} {hi}\n    {memText exit}\n    {nats callee.next}\n    {memText land}"
      -- What a mutant's code comes to at the JUMP of the call, and the check there.
      let tried (j : Nat) (what : String) (mutant : List Nat) (ret : Nat) (res : List Nat) : Except String (Option String) := do
        let c := ctxOf nodes mutant
        match advance μ c steps 0 s wit with
        | .at n atJump _ =>
          let (d, land, came) := afterCall fn region exit callee.next res atJump
          let after : CState := { came with pc := ret }
          if callOk μ c f args fn.ins fn.outs (onStack res) fn.entry ret region fn.span d lo hi exit callee.next land atJump after then
            return none
          return some (defs j what c ++
            s!"def from{j} : CState := {state s}\n\ndef at{j} : CState := {state atJump}\n\n" ++
            s!"def after{j} : CState := {state after}\n\n" ++
            s!"example : segOk μ ctx{j} {n} from{j} at{j} {numbers wit} = true := by decide +kernel\n\n" ++
            s!"example : {claimed j res ret d lo exit land}\n    at{j} after{j} = false := by\n  decide +kernel\n\n")
        | _ => return none
      let .at _ atJump _ := advance μ honest steps 0 s wit | throw "the checker does not reach the call"
      let ret := atJump.pc + 1
      -- A return address one past the JUMPDEST.
      if !found.contains "return" && code.getD (ret + 1) 0 != 0x5b then
        let mutant := (code.set (atJump.pc - 5) ((ret + 1) / 256)).set (atJump.pc - 4) ((ret + 1) % 256)
        if let some text ← tried j "a call whose return address is no JUMPDEST" mutant (ret + 1) res then
          out := out ++ text
          j := j + 1
          found := "return" :: found
      -- The last move before the return address is pushed, one slot off:
      -- an argument lies where another is expected.
      if !found.contains "argument" then
        if let some at_ := (instrsFrom code s.pc (atJump.pc - 6)).getLast? then
          let opcode := code.getD at_ 0
          let family := opcode / 16
          if family == 8 || family == 9 then
            for other in [opcode - 1, opcode + 1] do
              if other / 16 == family && !(family == 9 && other == 0x90 - 1) && !found.contains "argument" then
                if let some text ← tried j "a call with an argument in the slot of another" (code.set at_ other) ret res then
                  out := out ++ text
                  j := j + 1
                  found := "argument" :: found
      -- The result said to be another node: another call's, or the one before.
      if !found.contains "result" then
        let others := (List.range nodes.length).filter fun n =>
          n != first && match honest.node n with
            | some (wcall f' _ _) => f' == f
            | _ => false
        let other := others.head?.getD (first - 1)
        if let some text ← tried j "a call whose result is said to be another node" code ret (other :: res.drop 1) then
          out := out ++ text
          j := j + 1
          found := "result" :: found
      -- The state after the call without the writes no longer known: a
      -- write made before the call, where the function may have written
      -- over it, would be found again.
      let (d, land, after) := afterCall fn region exit callee.next res atJump
      let passes (c : Ctx) (lo : Nat) (exit land : List Seg) (atJump after : CState) : Bool :=
        callOk μ c f args fn.ins fn.outs (onStack res) fn.entry ret region fn.span d lo hi exit callee.next land atJump after
      if !found.contains "forgotten" then
        let bare : CState := { after with mem := land ++ atJump.mem }
        let old := region.findSome? fun (off, _) => (wordTag none atJump.mem off).map fun t => (off, t)
        if let some (off, t) := old then
          if passes honest lo exit land atJump after && !passes honest lo exit land atJump bare &&
              (wordTag none after.mem off).isNone then
            let claim := claimed j res ret d lo exit land
            out := out ++ defs j "a call after which a write the function may have written over is still remembered" honest
            out := out ++ s!"def at{j} : CState := {state atJump}\n\ndef after{j} : CState := {state after}\n\n"
            out := out ++ s!"def bare{j} : CState := {state bare}\n\n"
            out := out ++ s!"example : {claim}\n    at{j} after{j} = true := by decide +kernel\n\n"
            out := out ++ s!"example : {claim}\n    at{j} bare{j} = false := by decide +kernel\n\n"
            out := out ++ "/-- Without the write no longer known, the write made before the call is found again. -/\n"
            out := out ++ s!"example : wordTag none bare{j}.mem {off} = some ({tag t}) := by decide +kernel\n\n"
            out := out ++ s!"example : wordTag none after{j}.mem {off} = none := by decide +kernel\n\n"
            j := j + 1
            found := "forgotten" :: found
      -- Of a function that writes its results at the address it is given.
      if let some (floor, _, _) := fn.at_ then
        -- The state after the call with the results said to lie 16 bytes on.
        if !found.contains "place" && !land.isEmpty then
          let moved := land.map fun w => match w.place with
            | .lit o => { w with place := .lit (o + 16) }
            | _ => w
          let other : CState := { after with mem := moved ++ after.mem.drop land.length }
          if passes honest lo exit land atJump after && !passes honest lo exit moved atJump other then
            out := out ++ defs j "a state after a call that says the function's results lie 16 bytes from where it wrote them" honest
            out := out ++ s!"def at{j} : CState := {state atJump}\n\ndef after{j} : CState := {state after}\n\n"
            out := out ++ s!"def other{j} : CState := {state other}\n\n"
            out := out ++ s!"example : {claimed j res ret d lo exit land}\n    at{j} after{j} = true := by decide +kernel\n\n"
            out := out ++ s!"example : {claimed j res ret d lo exit moved}\n    at{j} other{j} = false := by decide +kernel\n\n"
            j := j + 1
            found := "place" :: found
        -- The address pushed made one below what the function asks: the
        -- PUSH before the JUMP whose number is the address.
        if !found.contains "bounds" && floor > 0 then
          for at_ in (instrsFrom code s.pc atJump.pc).reverse do
            if found.contains "bounds" then break
            let opcode := code.getD at_ 0
            let width := opcode - 0x5f
            if 0x60 ≤ opcode && opcode ≤ 0x7f && floor - 1 < 256 ^ width then
              let low := floor - 1
              let mutant := (List.range width).foldl (fun acc b => acc.set (at_ + 1 + b) (low / 256 ^ (width - 1 - b) % 256)) code
              let c := ctxOf nodes mutant
              if let .at n atJump' _ := advance μ c steps 0 s wit then
                let (d', land', after') := afterCall fn region exit callee.next res atJump'
                let check (lo : Nat) : Bool :=
                  callOk μ c f args fn.ins fn.outs (onStack res) fn.entry ret region fn.span d' lo hi exit callee.next land' atJump' after'
                -- Only the bound refuses it: with none asked, the call passes.
                if d' == low && !check lo && check 0 then
                  out := out ++ defs j "a call that gives a function an address below the bound it asks" c
                  out := out ++ s!"def from{j} : CState := {state s}\n\ndef at{j} : CState := {state atJump'}\n\n"
                  out := out ++ s!"def after{j} : CState := {state after'}\n\n"
                  out := out ++ s!"example : segOk μ ctx{j} {n} from{j} at{j} {numbers wit} = true := by decide +kernel\n\n"
                  out := out ++ s!"example : {claimed j res ret d' lo exit land'}\n    at{j} after{j} = false := by decide +kernel\n\n"
                  out := out ++ "/-- It is the bound that refuses: a function that asked none would be called so. -/\n"
                  out := out ++ s!"example : {claimed j res ret d' 0 exit land'}\n    at{j} after{j} = true := by decide +kernel\n\n"
                  j := j + 1
                  found := "bounds" :: found
        -- The function's code with one result stored a byte beside its
        -- place: what it then leaves is not what the state after the call
        -- says, with the results where they should be.
        if !found.contains "beside" then
          let stop := ((fns.filter (·.entry > fn.entry)).map (·.entry)).foldl min code.length
          let inside := instrsFrom code fn.entry stop
          let stores := (inside.zip (inside.drop 1)).zip (inside.drop 2) |>.filter fun ((p, add), store) =>
            code.getD p 0 == 0x60 && code.getD add 0 == 0x01 && code.getD store 0 == 0x52 && add == p + 2
          for ((p, _), _) in stores do
            if found.contains "beside" then break
            let mutant := code.set (p + 1) (code.getD (p + 1) 0 + 1)
            if let .ok regions' := followedWith mutant then
              let (_, exit') := (regions'.lookup f).getD ([], [])
              let c := ctxOf nodes mutant
              if exit' != exit && !passes c lo exit' land atJump after && passes honest lo exit land atJump after then
                out := out ++ defs j "a function that writes a result one byte beside its place" c
                out := out ++ s!"def at{j} : CState := {state atJump}\n\ndef after{j} : CState := {state after}\n\n"
                out := out ++ "/-- What the function's code then leaves, at its last JUMP, is not what the\n"
                out := out ++ "    state after the call says of the results. -/\n"
                out := out ++ s!"example : {claimed j res ret d lo exit' land}\n    at{j} after{j} = false := by decide +kernel\n\n"
                j := j + 1
                found := "beside" :: found
    -- A function that ends in straight pieces: its last JUMP.
    if let some (next, k) := fnOf then
      let isRet : Plan → Bool := fun
        | .ret .. => true
        | _ => false
      if let .ok (s, .ret steps wit) := reach μ honest a.bodies fns regions isRet plan start then
        if let .at _ atJump _ := advance μ honest steps 0 s wit then
          if let some at_ := (instrsFrom code s.pc atJump.pc).getLast? then
            -- The SWAP that brings the return address to the top, taken out.
            if code.getD at_ 0 / 16 == 9 && !found.contains "back" then
              let c := ctxOf nodes (code.set at_ 0x5b)
              let outs := List.range next.length
              if !retOk μ c next k outs steps s wit then
                out := out ++ defs j "a function that jumps back to its result and not to its return address" c
                out := out ++ s!"def from{j} : CState := {state s}\n\n"
                out := out ++ s!"example : retOk μ ctx{j} {nats next} {k} {nats outs} {steps} from{j} {numbers wit} = false := by\n"
                out := out ++ "  decide +kernel\n\n"
                j := j + 1
                found := "back" :: found
    -- A function whose last piece writes memory: the region it is said to
    -- write, one byte short.
    if let some (next, k) := fnOf then
      let number := fns.find? fun fn => fn.entry == start.pc
      -- The function's last piece, as its own file follows it: past its
      -- branches too.
      if let (some (s, steps, wit, _), some fn) := (number.bind fun fn => lasts.lookup fn.number, number) then
        if let .at n atJump _ := advance μ honest steps 0 s wit then
          let (region, _) := (regions.lookup fn.number).getD ([], [])
          let span := fn.span
          -- One byte off a stretch at a literal offset, or off one past the address.
          let narrow : List (Region × Span) := ((List.range region.length).map fun i =>
            (region.take i ++ (region.drop i).head?.toList.filterMap (fun (off, len) => if len ≤ 1 then none else some (off, len - 1)) ++
              region.drop (i + 1), span)) ++ ((List.range span.length).map fun i =>
            (region, span.take i ++ (span.drop i).head?.toList.map (fun (p, off, len) => (p, off, len - 1)) ++ span.drop (i + 1)))
          let short := narrow.find? fun (R, P) => !writesIn R P s atJump
          if let some (R, P) := short then
            if !found.contains "region" && writesIn region span s atJump && retOk μ honest next k fn.outs steps s wit then
              out := out ++ defs j "a function said to write less of memory than its code does" honest
              out := out ++ s!"def from{j} : CState := {state s}\n\ndef at{j} : CState := {state atJump}\n\n"
              out := out ++ s!"example : segOk μ ctx{j} {n} from{j} at{j} {numbers wit} = true := by decide +kernel\n\n"
              out := out ++ s!"example : writesIn {regionText region} {spanText span} from{j} at{j} = true := by decide +kernel\n\n"
              out := out ++ s!"example : writesIn {regionText R} {spanText P} from{j} at{j} = false := by decide +kernel\n\n"
              j := j + 1
              found := "region" :: found
    -- A function that branches: the rule for a branch refuses in a function
    -- what it refuses in a kernel's own code. The JUMPI made a JUMP, so
    -- that the side not taken is never run.
    if fnOf.isSome && !found.contains "branch" then
      let isFork : Plan → Bool := fun
        | .fork .. => true
        | _ => false
      if let .ok (s, .fork cond steps wit ..) := reach μ honest a.bodies fns regions isFork plan start then
        if let .at n atJumpi _ := advance μ honest steps 0 s wit then
          if let some (sT, sE) := cforkVal μ honest cond atJumpi then
            let c := ctxOf nodes (code.set atJumpi.pc 0x56)
            if forkValOk μ honest n s cond sT sE wit && !forkValOk μ c n s cond sT sE wit then
              out := out ++ defs j "a branch in a function whose JUMPI is a JUMP, so that one side is never run" c
              out := out ++ s!"def from{j} : CState := {state s}\n\ndef taken{j} : CState := {state sT}\n\n"
              out := out ++ s!"def other{j} : CState := {state sE}\n\n"
              out := out ++ s!"example : forkValOk μ ctx{j} {n} from{j} {cond} taken{j} other{j} {numbers wit} = false := by\n"
              out := out ++ "  decide +kernel\n\n"
              j := j + 1
              found := "branch" :: found
    -- One branch for several choices of one test, with a requirement a
    -- side tests: a move before that test made another, so that the side
    -- tests another word. It is not the requirement's node, and read as
    -- that node by what the side knows of the test it is refused.
    if !found.contains "asked" then
      let isAsking : Plan → Bool := fun
        | .fork _ _ _ _ _ _ asked _ _ => !asked.isEmpty
        | _ => false
      if let .ok (s, .fork cond steps wit other taken _ asked _ _) := reach μ honest a.bodies fns regions isAsking plan start then
        if let (.at _ atJumpi _, true) := (advance μ honest steps 0 s wit, true) then
          if let some (sT, sE) := cforkVal μ honest cond atJumpi then
            let isAsked : Plan → Bool := fun
              | .require r .. => asked.contains r
              | _ => false
            let reread (r : Nat) (s : CState) : Option CState := match s.tags with
              | dest :: _ :: below => some ⟨s.pc, dest :: .is r :: below, s.mem⟩
              | _ => none
            for (side, from_, nz) in [(taken, sT, true), (other, sE, false)] do
              let .ok (s', .require r steps' wit' ..) := reach μ honest a.bodies fns regions isAsked side from_ | continue
              let (.at _ at_ _, true) := (advance μ honest steps' 0 s' wit', true) | continue
              let some read := reread r at_ | continue
              if !chooseOk μ honest cond nz at_ read then continue
              for p in (instrsFrom code s'.pc at_.pc).reverse do
                let opcode := code.getD p 0
                let family := opcode / 16
                if family != 8 && family != 9 then continue
                for moved in [opcode + 1, opcode - 1] do
                  if found.contains "asked" || moved / 16 != family then continue
                  let c := ctxOf nodes (code.set p moved)
                  let (.at n at' _, true) := (advance μ c steps' 0 s' wit', true) | continue
                  let some read' := reread r at' | continue
                  if at'.pc == at_.pc && segOk μ c n s' at' wit' && (cforkVal μ c r at').isNone &&
                      !chooseOk μ c cond nz at' read' then
                    out := out ++ defs j "a side of a branch for several choices that tests another word than the requirement it is to test" c
                    out := out ++ s!"def from{j} : CState := {state s'}\n\ndef at{j} : CState := {state at'}\n\n"
                    out := out ++ s!"def read{j} : CState := {state read'}\n\n"
                    out := out ++ s!"example : segOk μ ctx{j} {n} from{j} at{j} {numbers wit'} = true := by decide +kernel\n\n"
                    out := out ++ s!"/-- The word tested is not node {r}, the requirement. -/\n"
                    out := out ++ s!"example : (cforkVal μ ctx{j} {r} at{j}).isNone = true := by decide +kernel\n\n"
                    out := out ++ s!"/-- Nor is it what node {r} is on this side of the test of node {cond}: the\n"
                    out := out ++ "    slot read as that node is refused. -/\n"
                    out := out ++ s!"example : chooseOk μ ctx{j} {cond} {nz} at{j} read{j} = false := by decide +kernel\n\n"
                    j := j + 1
                    found := "asked" :: found
    -- A jump by a node to one of several places: the table's bytes for
    -- two of the node's values exchanged; every place one past its
    -- JUMPDEST; the witness naming another node than the one BYTE takes
    -- its index from; and the mask of the node widened.
    let isWays : Plan → Bool := fun
      | .ways .. => true
      | _ => false
    if let .ok (s, .ways sel ite steps wit sides _) := reach μ honest a.bodies fns regions isWays plan start then
      if let (.at n atJump _, true) := (advance μ honest steps 0 s wit, decide (sides.length ≥ 2)) then
        if let some (_, states) := cways honest atJump then
          let at_ := atJump.pc
          let depth := sides.length - 1
          let states' (l : List CState) : String := list (l.map state)
          -- The chain's tests: each its `ite`, its test and its number.
          let links : List (Nat × Nat × Nat) := Id.run do
            let mut out : List (Nat × Nat × Nat) := []
            let mut node := ite
            for _ in [0:depth] do
              if let some (.ite e _ y) := honest.node node then
                if let some k := (List.range (states.length - 1)).find? fun k => eqNum honest e sel k then
                  out := out ++ [(node, e, k)]
                node := y
            return out
          -- PUSH32 table, then the index or a SWAP1, BYTE, PUSH2 place, ADD
          -- or SUB, JUMP: the table is the last PUSH32 of the piece.
          let table := Id.run do
            let mut (q, last) := (s.pc, at_)
            for _ in [0:at_ - s.pc] do
              if q ≥ at_ then break
              let op := code.getD q 0
              if op == 0x7f then last := q + 1
              q := q + (if 0x60 ≤ op && op ≤ 0x7f then op - 0x5e else 1)
            return last
          if !found.contains "table" then
            for ((iteA, eA, kA), jA) in links.zipIdx do
              for ((_, _, kB), jB) in links.zipIdx do
                if found.contains "table" || kA == kB || code.getD (table + kA) 0 == code.getD (table + kB) 0 then continue
                let mutant := (code.set (table + kA) (code.getD (table + kB) 0)).set (table + kB) (code.getD (table + kA) 0)
                let c := ctxOf nodes mutant
                let (.at _ at' _, some (.seg mA wA .join), some (.seg mB wB .join)) :=
                  (advance μ c steps 0 s wit, sides[jA]?, sides[jB]?) | continue
                let some (_, led) := cways c at' | continue
                let (.at _ own _, .at _ other _) :=
                  (advance μ honest mA 0 (states.getD kA atJump) wA, advance μ c mB 0 (led.getD kA atJump) wB) | continue
                let mid : CState := ⟨own.pc, List.zipWith (joinTag iteA) own.tags other.tags, []⟩
                if !waysOk μ c n s at' sel states wit && waysOk μ c n s at' sel led wit &&
                    chooseOk μ c eA true own mid && !chooseOk μ c eA true other mid then
                  out := out ++ defs j "a table of places with the bytes for two values of the node exchanged" c
                  out := out ++ s!"def from{j} : CState := {state s}\n\ndef at{j} : CState := {state at'}\n\n"
                  out := out ++ s!"def said{j} : List CState := {states' states}\n\ndef led{j} : List CState := {states' led}\n\n"
                  out := out ++ s!"example : segOk μ ctx{j} {n} from{j} at{j} {numbers wit} = true := by decide +kernel\n\n"
                  out := out ++ "/-- The states the proof names are not where the jump leads. -/\n"
                  out := out ++ s!"example : waysOk μ ctx{j} {n} from{j} at{j} {sel} said{j} {numbers wit} = false := by decide +kernel\n\n"
                  out := out ++ s!"/-- Named as the code has them, the side the value {kA} leads to ends with\n"
                  out := out ++ s!"    another word than the chain's for it, which the side for {kA} does end with. -/\n"
                  out := out ++ s!"example : waysOk μ ctx{j} {n} from{j} at{j} {sel} led{j} {numbers wit} = true := by decide +kernel\n\n"
                  out := out ++ s!"def own{j} : CState := {state own}\n\ndef other{j} : CState := {state other}\n\n"
                  out := out ++ s!"def mid{j} : CState := {state mid}\n\n"
                  out := out ++ s!"example : chooseOk μ ctx{j} {eA} true own{j} mid{j} = true := by decide +kernel\n\n"
                  out := out ++ s!"example : chooseOk μ ctx{j} {eA} true other{j} mid{j} = false := by decide +kernel\n\n"
                  j := j + 1
                  found := "table" :: found
          if !found.contains "places" then
            let place := code.getD (at_ - 3) 0 * 256 + code.getD (at_ - 2) 0 + 1
            let c := ctxOf nodes ((code.set (at_ - 3) (place / 256)).set (at_ - 2) (place % 256))
            if let .at _ at' _ := advance μ c steps 0 s wit then
              if (cways c at').isNone && segOk μ c n s at' wit then
                out := out ++ defs j "a jump by a table to places that are no JUMPDEST" c
                out := out ++ s!"def from{j} : CState := {state s}\n\ndef at{j} : CState := {state at'}\n\n"
                out := out ++ s!"example : segOk μ ctx{j} {n} from{j} at{j} {numbers wit} = true := by decide +kernel\n\n"
                out := out ++ s!"example : cways ctx{j} at{j} = none := by decide +kernel\n\n"
                j := j + 1
                found := "places" :: found
          if !found.contains "node" then
            let other := if sel = 0 then 1 else sel - 1
            let wit' := wit.dropLast ++ [other]
            let fails (w : List Nat) : Bool := match advance μ honest steps 0 s w with
              | .fail .. => true
              | _ => false
            if wit.getLast? == some sel && fails wit' && !fails wit then
              out := out ++ defs j "a table read at a word said to be another node than the one it is" honest
              out := out ++ s!"def from{j} : CState := {state s}\n\n"
              out := out ++ s!"example : refused μ ctx{j} {n} from{j} {numbers wit'} = true := by decide +kernel\n\n"
              j := j + 1
              found := "node" :: found
          -- A table with a place for each value up to the number the node
          -- is masked with, and the mask said to be a wider one, in the
          -- code and in the kernel of words alike: the code still computes
          -- the node, and the values past the number have no place.
          if !found.contains "mask" then
            if let some (.op .and [x, y]) := honest.node sel then
              for k in [x, y] do
                let some (.num m) := honest.node k | continue
                let wide := 2 * m + 1
                for q in (List.range (at_ - s.pc)).map (· + s.pc) do
                  if found.contains "mask" || m ≥ 32 || code.getD q 0 != 0x60 || code.getD (q + 1) 0 != m then continue
                  let c := ctxOf (nodes.set k (.num wide)) (code.set (q + 1) wide)
                  if let .at _ at' _ := advance μ c steps 0 s wit then
                    if (cways c at').isNone && segOk μ c n s at' wit then
                      out := out ++ defs j "a jump by a table with a place for each value of a masked node, the mask a wider one" c
                      out := out ++ s!"def from{j} : CState := {state s}\n\ndef at{j} : CState := {state at'}\n\n"
                      out := out ++ s!"example : segOk μ ctx{j} {n} from{j} at{j} {numbers wit} = true := by decide +kernel\n\n"
                      out := out ++ s!"/-- The node is at most {wide} now, and the table leads to a JUMPDEST up to {m}. -/\n"
                      out := out ++ s!"example : waysOf ctx{j} {sel} = {waysOf c sel} := by decide +kernel\n\n"
                      out := out ++ s!"example : cways ctx{j} at{j} = none := by decide +kernel\n\n"
                      j := j + 1
                      found := "mask" :: found
    -- A function that starts with a loop: what lies under the loop's own
    -- slots, the return address among it, is put aside while the loop is
    -- followed. It must come back as it was.
    if let some (_, k) := fnOf then
      let loopOf : Plan → Option (Nat × Nat × List Nat) := fun
        | .loop _ _ size steps wit .. => some (size, steps, wit)
        | .turns _ _ size steps wit .. => some (size, steps, wit)
        | _ => none
      if let some (size, steps, wit) := loopOf plan then
        if let .at _ arrive _ := advance μ honest steps 0 start wit then
          let seen := seenBy size arrive.tags
          let hidden := arrive.tags.drop seen
          if !hidden.isEmpty && !found.contains "under" then
            let top : CState := ⟨arrive.pc, arrive.tags.take seen, arrive.mem⟩
            -- The return address said to be an argument.
            let changed := hidden.map fun
              | .exact j => if j == k then Tag.exact 0 else .exact j
              | other => other
            let after (under : List Tag) : CState := ⟨top.pc, top.tags ++ under, top.mem⟩
            if underOk seen arrive top top (after hidden) && !underOk seen arrive top top (after changed) then
              out := out ++ "/-! Refused: what was put aside under a loop, said to come back as something else. -/\n\n"
              out := out ++ s!"def at{j} : CState := {state arrive}\n\ndef top{j} : CState := {state top}\n\n"
              out := out ++ s!"def same{j} : CState := {state (after hidden)}\n\ndef other{j} : CState := {state (after changed)}\n\n"
              out := out ++ s!"example : underOk {seen} at{j} top{j} top{j} same{j} = true := by decide +kernel\n\n"
              out := out ++ s!"example : underOk {seen} at{j} top{j} top{j} other{j} = false := by decide +kernel\n\n"
              j := j + 1
              found := "under" :: found
  -- A join that remembers what both sides find the same, said to remember
  -- a write that one side made and the other did not.
  for (inside, cond, endT, endE, joined) in forks do
    let some f := inside | continue
    let some body := bodyAt a.bodies f | continue
    if found.contains "join" then break
    let c := ctxOf body.nodes code
    let literal (w : Seg) : Bool := match w.place with
      | .lit _ => true
      | _ => false
    let only (mine other : CState) (nz : Bool) : Option (CState × Bool) :=
      (mine.mem.find? fun w => literal w && !joined.mem.contains w &&
        !chooseOk μ c cond nz other { joined with mem := w :: joined.mem }).map fun w =>
          ({ joined with mem := w :: joined.mem }, nz)
    let some (more, nz) := (only endT endE false).orElse fun _ => only endE endT true | continue
    if chooseOk μ c cond true endT joined && chooseOk μ c cond false endE joined then
      out := out ++ defs j "a join said to remember a write that only one side of the branch made" c
      out := out ++ s!"def taken{j} : CState := {state endT}\n\ndef other{j} : CState := {state endE}\n\n"
      out := out ++ s!"def joined{j} : CState := {state joined}\n\ndef more{j} : CState := {state more}\n\n"
      out := out ++ s!"example : chooseOk μ ctx{j} {cond} true taken{j} joined{j} = true := by decide +kernel\n\n"
      out := out ++ s!"example : chooseOk μ ctx{j} {cond} false other{j} joined{j} = true := by decide +kernel\n\n"
      out := out ++ s!"example : chooseOk μ ctx{j} {cond} {nz} {if nz then "taken" else "other"}{j} more{j} = false := by decide +kernel\n\n"
      j := j + 1
      found := "join" :: found
  -- A join of one branch for several choices of one test: two of the
  -- choices said to lie in each other's slot.
  for (inside, cond, endT, endE, joined) in forks do
    if found.contains "slots" then break
    let known : Option (List Node) := match inside with
      | some f => (bodyAt a.bodies f).map Body.nodes
      | none => some a.nodes
    let some nodes := known | continue
    let c := ctxOf nodes code
    let chosen : List Nat := joined.tags.zipIdx.filterMap fun ((t : Tag), k) => match t with
      | Tag.is o => match c.node o with
        | some (.ite e _ _) => if e == cond then some k else none
        | _ => none
      | _ => none
    let (some p, some q) := (chosen[0]?, chosen[1]?) | continue
    let (some tp, some tq) := (joined.tags[p]?, joined.tags[q]?) | continue
    let crossed : CState := { joined with tags := (joined.tags.set p tq).set q tp }
    if chooseOk μ c cond true endT joined && chooseOk μ c cond false endE joined &&
        !chooseOk μ c cond true endT crossed && !chooseOk μ c cond false endE crossed then
      out := out ++ defs j "a join of one branch for two choices that says each lies in the other's slot" c
      out := out ++ s!"def taken{j} : CState := {state endT}\n\ndef other{j} : CState := {state endE}\n\n"
      out := out ++ s!"def joined{j} : CState := {state joined}\n\ndef crossed{j} : CState := {state crossed}\n\n"
      out := out ++ s!"example : chooseOk μ ctx{j} {cond} true taken{j} joined{j} = true := by decide +kernel\n\n"
      out := out ++ s!"example : chooseOk μ ctx{j} {cond} false other{j} joined{j} = true := by decide +kernel\n\n"
      out := out ++ s!"example : chooseOk μ ctx{j} {cond} true taken{j} crossed{j} = false := by decide +kernel\n\n"
      out := out ++ s!"example : chooseOk μ ctx{j} {cond} false other{j} crossed{j} = false := by decide +kernel\n\n"
      j := j + 1
      found := "slots" :: found
  for kind in kinds do
    if !found.contains kind then throw s!"no tamper case of the kind `{kind}` could be written for this kernel"
  return out ++ s!"end\n\nend {t.namespace_}\n"

/-- A file of what `asideOk` refuses, from an artifact whose plan puts
    memory aside over a loop: the state after the first such loop that
    still remembers what was stored before it where the loop may write. -/
def tamperAside (μ : Nat) (a : Against) (t : Target) (codeHex plan : String) : Except String String := do
  let code := fromHex codeHex
  let (main, after) ← parsePlan μ (plan.splitOn "\n")
  let fns ← parseFns μ after
  let ctxOf (nodes : List Node) (code : List Nat) : Ctx :=
    let (table, stop) := tableOf code
    ⟨ofList nodes, nodes.length, table, stop, code, []⟩
  let reading : Reading := { sem := "", goal := "", kernel := ⟨a.nodes, a.outs, a.bodies, [], μ⟩, bodies := "lowBodies",
                             fns := fns }
  let own : GenM Unit := do
    for fn in fns do discard <| functionText μ a.bodies (ctxOf a.nodes code) reading fn
    discard <| follow μ (a.context code) reading [] (fun _ _ _ _ => throw "JOIN outside a branch") main ⟨0, [], []⟩ "s" "h"
  let (_, written) ← own.whole
  let some (region, arrive, left, kept) := written.put.head? | throw "the plan puts no memory aside over a loop"
  let bare : CState := ⟨left.pc, left.tags, arrive.mem⟩
  if !asideOk region arrive left kept || asideOk region arrive left bare then
    throw "no tamper case of memory put aside could be written for this kernel"
  let mut out := header t ["Tarn.Proof.Aside"] ++ modulusDef μ
  out := out ++ "/-! Refused: a state after a loop that still remembers, where the loop may write, what was\n    stored before it. -/\n\n"
  out := out ++ s!"def region0 : Region := {regionText region}\n\ndef at0 : CState := {state arrive}\n\n"
  out := out ++ s!"def left0 : CState := {state left}\n\ndef kept0 : CState := {state kept}\n\n"
  out := out ++ s!"def bare0 : CState := {state bare}\n\n"
  out := out ++ "example : asideOk region0 at0 left0 kept0 = true := by decide +kernel\n\n"
  out := out ++ "example : asideOk region0 at0 left0 bare0 = false := by decide +kernel\n\n"
  -- A word stored before the loop where the loop writes: found if the
  -- state after still has it, and not found once it is put aside.
  let stored := arrive.mem.filterMap fun w => match w.place with
    | .lit off => if (wordTag none bare.mem off).isSome && (wordTag none kept.mem off).isNone then some off else none
    | _ => none
  if let some off := stored.head? then
    out := out ++ s!"/-- The word at {off}, stored before the loop, where the loop writes. -/\n"
    out := out ++ s!"example : (wordTag none bare0.mem {off}).isSome = true := by decide +kernel\n\n"
    out := out ++ s!"example : wordTag none kept0.mem {off} = none := by decide +kernel\n\n"
  return out ++ s!"end\n\nend {t.namespace_}\n"

/-- The witness in a file: its numbers, or those of a plan of one piece. -/
def witnessOf (μ : Nat) (text : String) : Except String (List Nat) :=
  if text.startsWith "END" then
    match parsePlan μ (text.splitOn "\n") with
    | .ok (.last _ wit, _) => .ok wit
    | .ok _ => .error "a plan that starts with END has more than one piece"
    | .error why => .error why
  else .ok (nats text)

/-- The tamper file of the lower check, from a witness or a plan. A plan of
    several pieces: the cases are about its first loop, if it has one, and
    else about its first requirement. -/
def corrupted (μ : Nat) (irText : String) (target : Target) (module code text : String) : Except String String := do
  let a ← Against.words irText
  if (text.splitOn "LOOP").length > 1 then
    (parsePlan μ (text.splitOn "\n")).bind fun (plan, _) => tamperLoop μ a target code plan
  else if (text.splitOn ":").length > 1 && !text.startsWith "END" then
    (parsePlan μ (text.splitOn "\n")).bind fun (plan, _) => tamperRequire μ a target module code plan
  else
    (witnessOf μ text).bind (tamper μ a target module code)

/-- From a file that names the kernel, `lake env lean --run <file>` and
    `artifact <namespace> <code.hex> <code.ir> <code.facts> <code.wit> <out.lean>`
    `structured <namespace> <code.hex> <code.ir> <code.facts> <code.plan> <out.lean>`
    `tamper <namespace> <artifact module> <code.hex> <code.ir> <code.wit> <out.lean>`
    `tamper-facts <namespace> <artifact module> <code.hex> <code.ir> <code.facts> [<code.plan>] <out.lean>`
    `tamper-calls <namespace> <code.hex> <code.ir> <code.plan> <out.lean>`
    where `tamper` takes, for `<code.wit>`, a plan as well: of one piece, or
    one that reaches a requirement or a loop that reads a table in straight
    pieces. -/
def main {α : Type} [Source α] (source : α) (kernel : String) (imports : List String) (args : List String)
    (stated : Option String := none) (tree := false) : IO UInt32 := do
  let k := Source.src source
  let μ := k.c.modulus
  if let .error why := modulusOk μ kernel then
    IO.eprintln (trialError "Gen" "main" why)
    return 1
  if k.read && !(k.full.requires.all fun
      | .nonzero _ _ [] | .ran _ | .ranIf _ _ => true
      | _ => false) then
    IO.eprintln (trialError "Gen" "requires" s!"{kernel} asks something that is no node required with fixed bytes, and no loop that it did not fail" (expected := true))
    return 1
  let numbers (file : String) : IO (List Nat) := do
    return ((← IO.FS.readFile file).splitOn " ").filterMap
      fun word => (String.ofList (word.toList.filter Char.isDigit)).toNat?
  let finish (outFile : String) (result : Except String String) : IO UInt32 :=
    match result with
    | .ok text => do
      IO.FS.writeFile outFile text
      return 0
    | .error why => do
      IO.eprintln (trialError "Gen" "main" why)
      return 1
  match args with
  | ["artifact", namespace_, hexFile, irFile, factsFile, witFile, outFile] =>
    finish outFile (artifact μ k ⟨kernel, imports, namespace_⟩ (← IO.FS.readFile hexFile) (← IO.FS.readFile irFile)
      (← IO.FS.readFile factsFile) (← numbers witFile) tree)
  | ["structured", namespace_, hexFile, irFile, factsFile, planFile, outFile] =>
    finish outFile (structured μ k ⟨kernel, imports, namespace_⟩ (← IO.FS.readFile hexFile)
      (← IO.FS.readFile irFile) (← IO.FS.readFile factsFile) (← IO.FS.readFile planFile) stated (← rewriteFile hexFile) (tree := tree))
  | ["tamper-facts", namespace_, module, hexFile, irFile, factsFile, outFile] =>
    let rw? ← IO.ofExcept (readRewrite k.full kernel parseNode node (← rewriteFile hexFile))
    let k := (rw?.map fun w => Src.ofRead w.kernel).getD k
    finish outFile (tamperFacts μ k ⟨kernel, imports ++ [module] ++ (if rw?.isSome then ["Tarn.Gen.Gen"] else []), namespace_⟩ module (← IO.FS.readFile hexFile)
      (← IO.FS.readFile irFile) (← IO.FS.readFile factsFile)
      ((rw?.map fun w => s!"open {module}\n{w.mutants}").getD ""))
  -- With the plan, for a kernel that loops: the lower check's loop rules too.
  | ["tamper-facts", namespace_, module, hexFile, irFile, factsFile, planFile, outFile] =>
    let (code, ir, facts) := (← IO.FS.readFile hexFile, ← IO.FS.readFile irFile, ← IO.FS.readFile factsFile)
    let plan ← IO.FS.readFile planFile
    let rw? ← IO.ofExcept (readRewrite k.full kernel parseNode node (← rewriteFile hexFile))
    let k := (rw?.map fun w => Src.ofRead w.kernel).getD k
    finish outFile do
      -- A loop whose body asks or stops has its own cases.
      let (more, extra) ← match ← leaveCases μ k module code ir facts plan with
        | some cases => pure cases
        | none => pure (← wordLoopCases μ k module code ir facts plan, 3)
      tamperFacts μ k ⟨kernel, imports ++ [module] ++ (if rw?.isSome then ["Tarn.Gen.Gen"] else []), namespace_⟩ module code ir facts (more ++ (rw?.map fun w => s!"open {module}\n{w.mutants}").getD "") extra
  | ["tamper-calls", namespace_, hexFile, irFile, planFile, outFile] =>
    let (code, ir, plan) := (← IO.FS.readFile hexFile, ← IO.FS.readFile irFile, ← IO.FS.readFile planFile)
    finish outFile do
      tamperCalls μ (← Against.words ir) ⟨kernel, imports, namespace_⟩ code plan
  | ["tamper-aside", namespace_, hexFile, irFile, planFile, outFile] =>
    let (code, ir, plan) := (← IO.FS.readFile hexFile, ← IO.FS.readFile irFile, ← IO.FS.readFile planFile)
    finish outFile do
      tamperAside μ (← Against.words ir) ⟨kernel, imports, namespace_⟩ code plan
  -- The same, for the kinds of case named: a kernel has those its code gives rise to.
  | "tamper-calls" :: namespace_ :: hexFile :: irFile :: planFile :: outFile :: kinds =>
    let (code, ir, plan) := (← IO.FS.readFile hexFile, ← IO.FS.readFile irFile, ← IO.FS.readFile planFile)
    finish outFile do
      tamperCalls μ (← Against.words ir) ⟨kernel, imports, namespace_⟩ code plan kinds
  | ["tamper", namespace_, module, hexFile, irFile, witFile, outFile] =>
    finish outFile (corrupted μ (← IO.FS.readFile irFile) ⟨kernel, imports ++ [module], namespace_⟩ module
      (← IO.FS.readFile hexFile) (← IO.FS.readFile witFile))
  | _ =>
    IO.eprintln "usage: artifact <namespace> <code.hex> <code.ir> <code.facts> <code.wit> <out.lean> | structured <namespace> <code.hex> <code.ir> <code.facts> <code.plan> <out.lean> | tamper <namespace> <artifact module> <code.hex> <code.ir> <code.wit> <out.lean> | tamper-facts <namespace> <artifact module> <code.hex> <code.ir> <code.facts> [<code.plan>] <out.lean> | tamper-calls <namespace> <code.hex> <code.ir> <code.plan> <out.lean>"
    return 1

/-- A file stating that the checker refuses a contract whose dispatcher
    compares with another selector than the first function's: one bit of the
    constant is flipped. It is refused at the test of that function, from the
    honest states of the artifact file. -/
def tamperContract (fs : List Fn) (t : Target) (artifact : String) (codeHex plan : String) :
    Except String String := do
  let μ := Compiled.empty.modulus
  let code := fromHex codeHex
  let (table, stop) := tableOf code
  let (first, sections, _) ← planSections (plan.splitOn "\n")
  let dn := dispatchNodes (fs.map (·.selector))
  let steps := (sections.head?.map (·.1)).getD [] |>.getD 1 0
  let d0 ← match advance μ ⟨ofList dn, dn.length, table, stop, code, []⟩ first 0 ⟨0, [], []⟩ [2] with
    | .at _ s _ => pure s
    | _ => throw "the checker refuses the dispatcher's first steps"
  -- DUP1, PUSH4 and its four bytes: the last of them.
  let at_ := d0.pc + 5
  let mutant := code.set at_ (code.getD at_ 0 ^^^ 1)
  let (table', stop') := tableOf mutant
  let mutated : Ctx := ⟨ofList dn, dn.length, table', stop', mutant, []⟩
  let honest (c : Ctx) : Bool := match advance μ c steps 0 d0 [4] with
    | .at _ s _ => (cforkVal μ c 4 s).isSome
    | _ => false
  if honest mutated then throw "the checker accepts a dispatcher that compares with another selector"
  let mut out := header t [] ++ modulusDef μ
  out := out ++ "/-! Refused: one bit of the first function's selector in the dispatcher. -/\n\n"
  out := out ++ s!"def codeNat0 : Nat := 0x{toHex mutant}\n\n"
  out := out ++ s!"@[irreducible] def code0 : List Nat := bytesOf {mutant.length} codeNat0\n\n"
  out := out ++ s!"def table0 : Trie (Instr × Nat) :=\n  {trie (fun (i, len) => s!"{instr i}, {len}") table'}\n\n"
  out := out ++ s!"abbrev ctx0 : Ctx := ⟨{artifact}.ctxD.graph, {artifact}.ctxD.nodes, table0, {stop'}, code0, []⟩\n\n"
  out := out ++ tableProof mutant stop' "table0" "tableOk ctx0.table ctx0.stop ctx0.code 0 0" "codeNat0" "code0" "honest0_"
  out := out ++ s!"example : forkValOk μ ctx0 {steps} {artifact}.d0 4 {artifact}.t0 {artifact}.d1 [4] = false := by decide +kernel\n\n"
  return out ++ s!"end\n\nend {t.namespace_}\n"

/-- From a file that names a contract's functions:
    `lake env lean --run <file> contract <namespace> <code.hex> <code.ir> <code.facts> <code.plan> <out.lean>`
    `lake env lean --run <file> tamper <namespace> <artifact module> <code.hex> <code.plan> <out.lean>` -/
def contractMain (fs : List Fn) (imports : List String) (args : List String) : IO UInt32 := do
  if let .error why := fs.forM fun f => modulusOk f.k.c.modulus f.kernel then
    IO.eprintln (trialError "Gen" "main" why)
    return 1
  let finish (outFile : String) (result : Except String String) : IO UInt32 :=
    match result with
    | .ok text => do
      IO.FS.writeFile outFile text
      return 0
    | .error why => do
      IO.eprintln (trialError "Gen" "main" why)
      return 1
  match args with
  | ["contract", namespace_, hexFile, irFile, factsFile, planFile, outFile] =>
    finish outFile (contract fs ⟨"", imports, namespace_⟩ (← IO.FS.readFile hexFile) (← IO.FS.readFile planFile)
      (← IO.FS.readFile irFile) (← IO.FS.readFile factsFile))
  | ["tamper", namespace_, module, hexFile, planFile, outFile] =>
    finish outFile (tamperContract fs ⟨"", imports ++ [module], namespace_⟩ module (← IO.FS.readFile hexFile)
      (← IO.FS.readFile planFile))
  | _ =>
    IO.eprintln "usage: contract <namespace> <code.hex> <code.ir> <code.facts> <code.plan> <out.lean> | tamper <namespace> <artifact module> <code.hex> <code.plan> <out.lean>"
    return 1

end Tarn.Kernel.Gen

/-! `Gen` under the name the examples' scripts call it by. -/
namespace Tarn.Gen

def main {α : Type} [Kernel.Gen.Source α] (k : α) (kernel : String) (imports : List String) (args : List String)
    (stated : Option String := none) (tree := false) : IO UInt32 :=
  Tarn.Kernel.Gen.main k kernel imports args stated tree

def contractMain (fs : List Kernel.Gen.Fn) (imports : List String) (args : List String) : IO UInt32 :=
  Tarn.Kernel.Gen.contractMain fs imports args

end Tarn.Gen

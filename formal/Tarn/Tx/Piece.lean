/- A local stock checker context over a suffix of the actual runtime.
   Only the prefix up to the next effect, transfer of control or size
   limit needs a table. PC-relative relocation never invents bytes. -/
import Tarn.Proof.Sound
import Tarn.Surface.Expr
import Tarn.Proof.WordBounds
import Tarn.Proof.Frame
import Tarn.Tx.Lift
import Tarn.Tx.Image

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame)

private local instance : Modulus P := ⟨by decide, by decide⟩

private def table : List Nat → Nat → Nat → Trie (Instr × Nat)
  | [], _, _ => .nil
  | _ :: rest, pc, n+1 => table rest (pc+1) n
  | op :: rest, pc, 0 =>
    match decode (op :: rest) with
    | some i => (table rest (pc+1) (i.2-1)).put (pc+1) pc i
    | none => .nil

def width : Nat → List Nat → Nat
  | 0, _ => 0
  | n+1, bs =>
    match decode bs with
    | some (.jump, _) | some (.jumpi, _) | some (.codecopy, _) | some (.extcodecopy, _)
    | some (.staticcall, _) => 0
    | some (.ret, _) | some (.revert, _) => 0
    | some (_, len) => len + width n (drop len bs)
    | none => 0

structure Graph where
  nodes : Trie Kernel.Node
  size : Nat

def Graph.Valid (g : List Kernel.Node) (x : Graph) := Kernel.graphOk g x.nodes x.size = true

def context (x : Graph) (bytes : List Nat) (n : Nat) : Ctx :=
  ⟨x.nodes, x.size, table (bytes.take n) 0 0, n, bytes, []⟩

-- The stock lower checker accepts EXTCODECOPY. Tx cuts its rule, so a
-- span cannot contain one.
private def localOp : Instr → Bool
  | .jump | .jumpi | .staticcall | .codecopy | .extcodecopy | .ret | .revert => false
  | _ => true

private def straight (c : Ctx) := (List.range c.stop).all fun pc =>
  match c.instr pc with
  | some (i, _) => localOp i
  | none => true

def piece (x : Graph) (bs : List Nat) (n : Nat) :=
  decide ((bs.take n).length = n) && pieceOk (context x bs n).table (bs.take n) 0 0 &&
    straight (context x bs n)

theorem context_ok {bs n x g} (v : Graph.Valid g x) (h : piece x bs n = true) :
    CtxOk g (context x bs n) := by
  obtain ⟨⟨size, ok⟩,_⟩ := (by simpa only [piece, Bool.and_eq_true] using h :
    (_ ∧ _) ∧ straight (context x bs n) = true)
  refine ⟨v, ?_⟩
  have he : tableOk (context x bs n).table n (bs.drop n) (0 + (bs.take n).length) 0 = true := by
    rw [of_decide_eq_true size, Nat.zero_add]
    cases bs.drop n <;> simp [tableOk]
  have t := table_pieces _ _ _ _ ok he
  rw [List.take_append_drop] at t
  exact t

structure Cache where
  base : Nat
  ctx : Ctx

structure Cache.Valid (g : List Kernel.Node) (code : List Nat) (p : Cache) : Prop where
  valid : CtxOk g p.ctx
  suffix : p.ctx.code = drop p.base code
  linear : straight p.ctx = true

theorem hit {p code g} (v : Cache.Valid g code p) {pc i len}
    (h : p.ctx.instr pc = some (i,len)) :
    EVM.fetch code (p.base + pc) = some (ofStock i,p.base + (pc+len)) := by
  have d := instr_decode v.valid h
  rw [v.suffix, drop_drop] at d
  rw [EVM.fetch_stock d,Nat.add_assoc]

def shift (base : Nat) (m : Machine) : Machine := {m with pc := base + m.pc}

private theorem relocate {cd : TxCall} {bs i pc m t} (ok : localOp i = true)
    (h : execI cd.toCall bs i pc m = .next t) (code base own ret) :
    EVM.execute cd code (frame (shift base m) own ret) (base+pc) (ofStock i) =
      .next (frame (shift base t) own ret) := by
  have run : execI cd.toCall code i (base+pc) (shift base m) = .next (shift base t) := by
    cases i <;> simp only [localOp] at ok <;> try contradiction
    all_goals simp only [execI, shift] at h ⊢
    all_goals repeat' first | cases h <;> rfl | split at h
  exact stock_next run own ret ⟨fun e => (by subst e; cases ok),fun e => (by subst e; cases ok)⟩

/-- The middle-of-frame form of lift_runs. Run the stock lower checker once
    on the suffix. The continuation sees the original frame and absolute PC. -/
theorem lift_segment {p code g} (v : Cache.Valid g code p)
    {cd : TxCall} {env : Kernel.Env} {own ret out} {b : CState} (t : List Nat)
    (k : ∀ m', StateOk P cd.toCall Kernel.noLoops env g b m' →
      From cd (code ++ t) (frame (shift p.base m') own ret) out) :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      StateOk P cd.toCall Kernel.noLoops env g s m → crun P p.ctx n s w = .at b →
      From cd (code ++ t) (frame (shift p.base m) own ret) out
  | 0, _, _, m, hs, h => by
    cases h
    exact k m hs
  | n+1, s, w, m, hs, h => by
    rw [crun] at h
    split at h <;> try contradiction
    rename_i s' w' st
    obtain ⟨m', step', hs'⟩ := cstep_next v.valid hs st
    apply onward _ (lift_segment v t k n s' w' m' hs' h)
    obtain ⟨_,_,raw,_⟩ := cstep_raw st
    unfold rawStep at raw
    split at raw <;> try contradiction
    rename_i i len hi
    have lt : s.pc < p.ctx.stop := by
      unfold Ctx.instr at hi
      split at hi <;> first | assumption | contradiction
    have ok := List.all_eq_true.mp v.linear s.pc (List.mem_range.mpr lt)
    simp only [hi] at ok
    simp only [Tarn.step,hs.1,instr_decode v.valid hi] at step'
    rw [EVM.step,show (frame (shift p.base m) own ret).pc = p.base + s.pc from congrArg (p.base + ·) hs.1,
      fetch_append (hit v hi) t]
    exact relocate ok step' (code ++ t) p.base own ret

end Tarn.Tx.DAG

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame)

structure Span where
  steps : Nat
  witness : List Nat
  deriving Repr

/-- Each successor drops one byte from the preceding suffix. Use the
    recursors directly so kernel checks of nearby PCs share the walk
    without constructing a match or a pair of indices at every byte. -/
private noncomputable def suffix (code : List Nat) : Nat → List Nat :=
  Nat.rec code (fun _ xs => List.rec [] (fun _ rest _ => rest) xs)

private def skipBytes (code : List Nat) (pc : Nat) := drop pc code

@[csimp] private theorem suffix_skip : suffix = skipBytes := by
  funext code pc
  induction pc with
  | zero => rfl
  | succ pc ih =>
    change List.rec (motive := fun _ : List Nat => List Nat) [] (fun _ rest _ => rest) (suffix code pc) = _
    rw [ih,skipBytes,skipBytes,← drop_drop]
    cases drop pc code <;> rfl

def suffixAt (code : List Nat) (pc : Nat) := suffix code pc

theorem suffix_eq (code : List Nat) (pc : Nat) : suffixAt code pc = drop pc code := by
  rw [suffixAt,suffix_skip]; rfl

def opcode (code : List Nat) (pc : Nat) : Option (EVM.Instr × Nat) :=
  (EVM.decode (suffixAt code pc)).map fun (i,len) => (i,pc+len)

theorem opcode_eq (code : List Nat) (pc : Nat) : opcode code pc = EVM.fetch code pc := by
  rw [opcode,suffix_eq,EVM.drop_eq]; rfl

def advance (x : Graph) (code : List Nat) (s : CState) (b : Span) : Option CState :=
  let bs := suffixAt code s.pc
  let len := width b.steps bs
  if piece x bs len then
    match crun P (context x bs len) b.steps {s with pc := 0} b.witness with
    | .at t => some {t with pc := s.pc + t.pc}
    | _ => none
  else none

abbrev At (g : List Kernel.Node) (cd : TxCall) (e : Kernel.Env) :=
  StateOk P cd.toCall Kernel.noLoops e g

theorem advance_ok {x g code s b t} (v : Graph.Valid g x) (h : advance x code s b = some t)
    {m cd e own ret out} (tail : List Nat) (hs : At g cd e s m)
    (k : ∀ m', At g cd e t m' → From cd (code ++ tail) (frame m' own ret) out) :
    From cd (code ++ tail) (frame m own ret) out := by
  unfold advance at h
  simp only [suffix_eq] at h
  split at h <;> try contradiction
  rename_i ok
  split at h <;> try contradiction
  rename_i a run
  cases h
  let p : Cache := ⟨s.pc,context x (drop s.pc code) (width b.steps (drop s.pc code))⟩
  have vp : Cache.Valid g code p := ⟨context_ok v ok,rfl,(Bool.and_eq_true_iff.mp ok).2⟩
  have eq : shift p.base {m with pc := 0} = m := by simp [p,shift,← hs.1]
  rw [← eq]
  refine lift_segment (b := a) vp tail ?_ b.steps {s with pc := 0} b.witness _ ⟨rfl,hs.2⟩ run
  exact fun u hu => k _ ⟨congrArg (p.base + ·) hu.1,hu.2⟩

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- The same, where memory outside `R` is known to be as it was. -/
theorem lift_kept {p code g} (v : Cache.Valid g code p) {R : Kernel.Region}
    {cd : TxCall} {env : Kernel.Env} {own ret out} {b : CState} (t : List Nat) (mem0 : Nat → Nat)
    (k : ∀ m', StateOk P cd.toCall Kernel.noLoops env g b m' → Kernel.Kept R mem0 m'.mem →
      From cd (code ++ t) (frame (shift p.base m') own ret) out) (hw : b.mem.all (segIn R []) = true) :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      StateOk P cd.toCall Kernel.noLoops env g s m → crun P p.ctx n s w = .at b →
      (Kernel.Kept R mem0 m.mem → From cd (code ++ t) (frame (shift p.base m) own ret) out) ∧ s.mem.all (segIn R []) = true
  | 0, _, _, m, hs, h => by
    cases h
    exact ⟨k m hs,hw⟩
  | n+1, s, w, m, hs, h => by
    rw [crun] at h
    split at h <;> try contradiction
    rename_i s' w' st
    obtain ⟨m', step', hs'⟩ := cstep_next v.valid hs st
    obtain ⟨go,all⟩ := lift_kept v t mem0 k hw n s' w' m' hs' h
    obtain ⟨r,hr,hin⟩ := raw_writes st all
    obtain ⟨add,he,_,hk⟩ := rawStep_grew v.valid hs hr step'
    rw [he] at hin
    refine ⟨fun kept => onward ?_ (go fun j hout => (hk j fun x hx cov => hout ?_).trans (kept j hout)),
      List.all_eq_true.mpr fun x hx => hin x (List.mem_append.mpr (.inr hx))⟩
    · obtain ⟨_,_,raw,_⟩ := cstep_raw st
      unfold rawStep at raw
      split at raw <;> try contradiction
      rename_i i len hi
      have lt : s.pc < p.ctx.stop := by
        unfold Ctx.instr at hi
        split at hi <;> first | assumption | contradiction
      have ok := List.all_eq_true.mp v.linear s.pc (List.mem_range.mpr lt)
      simp only [hi] at ok
      simp only [Tarn.step,hs.1,instr_decode v.valid hi] at step'
      rw [EVM.step,show (frame (shift p.base m) own ret).pc = p.base + s.pc from congrArg (p.base + ·) hs.1,
        fetch_append (hit v hi) t]
      exact relocate ok step' (code ++ t) p.base own ret
    · exact segIn_covers (P := []) (hin x (List.mem_append.mpr (.inl hx))) cov

theorem advance_kept {x g code s b t} (v : Graph.Valid g x) (h : advance x code s b = some t) {R : Kernel.Region}
    {m cd e own ret out} (tail : List Nat) (hs : At g cd e s m) (hw : t.mem.all (segIn R []) = true)
    (k : ∀ m', At g cd e t m' → Kernel.Kept R m.mem m'.mem → From cd (code ++ tail) (frame m' own ret) out) :
    From cd (code ++ tail) (frame m own ret) out := by
  unfold advance at h
  simp only [suffix_eq] at h
  split at h <;> try contradiction
  rename_i ok
  split at h <;> try contradiction
  rename_i a run
  cases h
  let p : Cache := ⟨s.pc,context x (drop s.pc code) (width b.steps (drop s.pc code))⟩
  have vp : Cache.Valid g code p := ⟨context_ok v ok,rfl,(Bool.and_eq_true_iff.mp ok).2⟩
  have eq : shift p.base {m with pc := 0} = m := by simp [p,shift,← hs.1]
  rw [← eq]
  exact (lift_kept (b := a) vp tail m.mem (fun u hu kept => k _ ⟨congrArg (p.base + ·) hu.1,hu.2⟩ kept) hw
    b.steps {s with pc := 0} b.witness {m with pc := 0} ⟨rfl,hs.2⟩ run).1 (Kernel.Kept.refl _ _)

end Tarn.Tx.DAG

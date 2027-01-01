/- Open regions of memory, whose lengths a proof knows only as nodes.

   The first region lies from the literal `base` on, and another can start
   where the one under it ends or some words past that. The bytes of the one on
   top are ghost array 0, and those at depth `k` are ghost array `k`.
   No node of a Tx graph reads these arrays. The checker remembers ordinary
   writes only below `base`. Above it, `Regions` gives each list an interval
   that cannot overlap another list or its reserved prefix.

   The graph carries cursors for the active list and, with `under`, the
   list immediately below it. A suspended table can be indexed in place.
   Its length and origin stay fixed until the inner list is handed over.

   `Grow` is what a flow does while a region is open and `Out` who takes the
   bytes. The end at the head of a loop follows from the index where each turn
   adds one word. Elsewhere it is a word that the loop carries. Where a loop runs
   in a turn of another both can add to a region, and what a turn can add is then
   counted by how often the inner one turns. That has to be known to be small. -/
import Tarn.Tx.Open
import Tarn.Tx.Data
import Tarn.Tx.Biased

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame segment)

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- A JUMP to the literal on top. It writes nothing. -/
def hop (code : List Nat) (s : CState) : Option CState :=
  match s.tags with
  | .lit d :: ts => cond (decide (opcode code s.pc = some (ofStock .jump,s.pc+1)) && isDest code d) (some ⟨d,ts,s.mem⟩) none
  | _ => none

theorem hop_ok {g code cd ex s t z k} (h : hop code s = some t)
    (next : Resume g code cd ex t z k) : Resume g code cd ex s z k := by
  intro e own m hz he hm
  simp only [hop,opcode_eq] at h
  split at h <;> try contradiction
  rename_i d ts tags
  cases ok : decide (EVM.fetch code s.pc = some (ofStock .jump,s.pc+1)) && isDest code d <;> rw [ok] at h <;> cases h
  obtain ⟨dec,dest⟩ := Bool.and_eq_true_iff.mp ok
  replace dec := ex.fetch (of_decide_eq_true dec)
  replace dest := ex.dest dest
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,r,eq,hx,hs⟩ := rel_cons stack
  change x = d at hx
  subst x
  refine onward ?_ (next e own ⟨d,r,m.mem⟩ hz he ⟨rfl,hs,hm.2.2⟩)
  exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,dest])

/-! ### The ghost -/

/-- An environment with other arrays. -/
def refill (e : Kernel.Env) (a : Nat → List Nat) : Kernel.Env := {e with arr := a}

abbrev fill (e : Kernel.Env) (bs : List Nat) : Kernel.Env := refill e fun _ => bs
abbrev contents (e : Kernel.Env) : List Nat := e.arr 0

/-- `bs` on top of the lists `a`. -/
def topped (bs : List Nat) (a : Nat → List Nat) : Nat → List Nat
  | 0 => bs
  | k+1 => a k

/-- Replace just the ghost list at depth `k`. Recursing through `topped`
    keeps the equations at depth zero and one definitional. -/
def setRegion (a : Nat → List Nat) : Nat → List Nat → Nat → List Nat
  | 0,bs => topped bs (fun i => a (i+1))
  | k+1,bs => topped (a 0) (setRegion (fun i => a (i+1)) k bs)

theorem setRegion_eq (a : Nat → List Nat) (k : Nat) (bs : List Nat) : setRegion a k bs k = bs := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih _

theorem setRegion_ne (a : Nat → List Nat) {k j : Nat} (bs : List Nat) (ne : j ≠ k) :
    setRegion a k bs j = a j := by
  induction k generalizing a j with
  | zero => cases j <;> first | rfl | contradiction
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih _ (fun eq => ne (congrArg Nat.succ eq))

/-- The bytes of the regions under the one on top. -/
abbrev unders (e : Kernel.Env) : Nat → List Nat := fun k => e.arr (k+1)

/-- `e` with `bs` in the region on top, and in those under it what they had. -/
abbrev lay (e : Kernel.Env) (bs : List Nat) : Kernel.Env := refill e (topped bs (unders e))

theorem lay_self (e : Kernel.Env) : lay e (contents e) = e :=
  congrArg (refill e) (funext fun k => by cases k <;> rfl)

theorem same_refill {ids e e'} (h : Same ids e e') (a) : Same ids (refill e a) (refill e' a) := by
  obtain ⟨f,rfl,hf⟩ := h
  exact ⟨f,rfl,hf⟩

/-- No node of a Tx graph reads the ghost. -/
theorem fill_value {g : Nodes} (h : g.all wordy = true) (cd : TxCall) (e : Kernel.Env) (a) (i : Nat) :
    value g cd (refill e a) i = value g cd e i := by
  have go : ∀ (g : Nodes) v av, g.all wordy = true →
      Kernel.evalFrom P cd.toCall Kernel.noLoops (refill e a) g v av = Kernel.evalFrom P cd.toCall Kernel.noLoops e g v av := by
    intro g
    induction g with
    | nil => intros; rfl
    | cons nd g ih =>
      intro v av h
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      have same : Kernel.evalNode P cd.toCall Kernel.noLoops (refill e a) v av nd =
          Kernel.evalNode P cd.toCall Kernel.noLoops e v av nd := by
        cases nd <;> first | rfl | (simp only [wordy] at h1; contradiction)
      rw [Kernel.evalFrom,Kernel.evalFrom,same,ih _ _ h2]
  show nth (Kernel.evalFrom _ _ _ _ g [] []).1 i = nth (Kernel.evalFrom _ _ _ _ g [] []).1 i
  rw [go g [] [] h]

/-- Tags that say nothing of an array. -/
def flat : Tag → Bool
  | .lit _ | .word _ | .is _ => true
  | _ => false

theorem flat_ok {g : Nodes} (h : g.all wordy = true) {cd : TxCall} {e : Kernel.Env} {a t x} (f : flat t = true)
    (ok : TagOk P cd.toCall Kernel.noLoops e g t x) : TagOk P cd.toCall Kernel.noLoops (refill e a) g t x := by
  cases t <;> simp only [flat] at f <;> try contradiction
  · exact ok
  · exact ⟨ok.1.trans (fill_value h cd e a _).symm,ok.2⟩
  · exact ok

theorem flat_stack {g : Nodes} (h : g.all wordy = true) {cd : TxCall} {e : Kernel.Env} {a} : ∀ {ts st}, ts.all flat = true →
    Stack g cd e ts st → Stack g cd (refill e a) ts st
  | [],[],_,_ => trivial
  | [],_::_,_,s => by cases s
  | _::_,[],_,s => by cases s
  | _::_,_::_,f,s => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp f
    exact ⟨flat_ok h a s.1,flat_stack h b s.2⟩

theorem of_cond {α : Type} {b : Bool} {x : Option α} {t : α} (h : cond b x none = some t) : b = true ∧ x = some t := by
  cases b
  · cases h
  · exact ⟨rfl,h⟩

/-! ### Memory below the buffer -/

/-- All that is remembered of memory lies below `base`. -/
def beneath (base : Nat) (ws : List Seg) : Bool := ws.all (segIn [(0,base)] [])

private theorem within_le {base off len} (h : within [(0,base)] off len = true) : off + len ≤ base := by
  simpa [within] using h

private theorem beneath_here {base : Nat} {w : Seg} {asm off} (h : segIn [(0,base)] [] w = true)
    (r : w.place.reach asm = .here off) : off + w.len ≤ base := by
  unfold segIn at h
  obtain ⟨place,len,tag,start⟩ := w
  cases place <;> simp only at h
  · cases r; exact within_le h
  · simp [withinPast] at h
  · rename_i b v o
    unfold Place.reach at r
    dsimp only at r
    split at r
    · split at r
      · split at r <;> cases r
        exact within_le h
      · cases r
    · cases r
  · cases r
  · cases h

private theorem word_below {base asm} : ∀ {ws : List Seg} {o t}, beneath base ws = true → wordTag asm ws o = some t → o + 32 ≤ base
  | [],_,_,_,h => by cases h
  | w::ws,o,t,b,h => by
    obtain ⟨b1,b2⟩ := Bool.and_eq_true_iff.mp b
    rw [wordTag] at h
    split at h
    · rename_i off r
      split at h
      · rename_i at_
        have := beneath_here b1 r
        omega
      · split at h
        · exact word_below b2 h
        · cases h
    · split at h
      · exact word_below b2 h
      · cases h
    · exact word_below b2 h
    · split at h
      · exact word_below b2 h
      · cases h

private theorem byte_below {base asm} : ∀ {ws : List Seg} {k t i}, beneath base ws = true → byteTag asm ws k = some (t,i) → k < base
  | [],_,_,_,_,h => by cases h
  | w::ws,k,t,i,b,h => by
    obtain ⟨b1,b2⟩ := Bool.and_eq_true_iff.mp b
    rw [byteTag] at h
    split at h
    · rename_i off r
      split at h
      · rename_i in_
        have := beneath_here b1 r
        omega
      · exact byte_below b2 h
    · split at h
      · cases h
      · exact byte_below b2 h
    · exact byte_below b2 h
    · split at h
      · exact byte_below b2 h
      · cases h

/-- What is known of memory below `base` survives a write past it. -/
theorem beneath_ok {base : Nat} {g : Nodes} {cd e ws mem mem'} (b : beneath base ws = true)
    (same : ∀ k, k < base → mem' k = mem k) (h : Holding g cd e ws mem) : Holding g cd e ws mem' := by
  intro asm ha
  obtain ⟨word,byte⟩ := h asm ha
  refine ⟨fun o t ht => ?_,fun k t i ht => ?_⟩
  · have := word_below b ht
    rw [loadWord_congr fun j hj => same (o+j) (by omega)]
    exact word o t ht
  · rw [same k (byte_below b ht)]
    exact byte k t i ht

/-! ### The open state -/

/-- The frame at depth `k` starts at `base k`. Its prefix can use the
    space down to `floor k`, where the next frame must end at the latest.
    Depth zero is the active frame, followed by `below` suspended frames.
    A saved frame keeps its bytes unless opened for fixed-length edits. -/
structure Regions where
  lit : Nat
  below : Nat
  base : Nat → Nat
  floor : Nat → Nat
  saved : Nat → Option (List Nat)
  /-- An indexed table promises its length, a frozen list all its bytes. -/
  edit : Nat → Bool
  low : ∀ k, lit ≤ floor k
  room : ∀ k, floor k ≤ base k
  sep : ∀ k, base (k+1) ≤ floor k

namespace Regions

abbrev at_ (gr : Regions) := gr.base 0
abbrev keep (gr : Regions) := gr.floor 0

def first (base : Nat) : Regions :=
  ⟨base,0,fun _ => base,fun _ => base,fun _ => none,fun _ => false,fun _ => Nat.le_refl _,fun _ => Nat.le_refl _,fun _ => Nat.le_refl _⟩

theorem first_le (gr : Regions) : gr.lit ≤ gr.keep := gr.low 0
theorem start (gr : Regions) : gr.lit ≤ gr.at_ := Nat.le_trans gr.first_le (gr.room 0)

private def cons {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | k+1 => xs k

/-- Open a frame above a reservation ending at `roof`. The caller either
    saves all its lists or leaves its active list open for more writes. -/
def push (gr : Regions) (roof n : Nat) (le : gr.at_ ≤ roof) (saved : Nat → Option (List Nat))
    (edit : Nat → Bool := fun _ => false) : Regions where
  lit := gr.lit
  below := gr.below + 1
  base := cons (roof + 32*n) gr.base
  floor := cons roof gr.floor
  saved := cons none saved
  edit := cons false edit
  low := by rintro (_|k); exact Nat.le_trans gr.start le; exact gr.low k
  room := by rintro (_|k); exact Nat.le_add_right _ _; exact gr.room k
  sep := by rintro (_|k); exact le; exact gr.sep k

/-- Move the active start while writing its prefix. -/
def withPrefix (gr : Regions) (c : Nat) : Regions :=
  {gr with
    base := cons (gr.keep+32*c) (fun k => gr.base (k+1))
    room := by rintro (_|k); exact Nat.le_add_right _ _; exact gr.room (k+1)}

theorem floor_le (gr : Regions) {j k : Nat} (h : j ≤ k) : gr.floor k ≤ gr.floor j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans (gr.room _) (Nat.le_trans (gr.sep _) ih)

/-- Only an unsaved frame can change length. -/
def Writable (gr : Regions) (k : Nat) : Prop :=
  k ≤ gr.below ∧ gr.saved k = none

def Keeps (edit : Bool) (old bs : List Nat) : Prop :=
  if edit then bs.length = old.length else bs = old

theorem Keeps.length {edit old bs} (h : Keeps edit old bs) : bs.length = old.length := by
  unfold Keeps at h
  split at h
  · exact h
  · rw [h]

/-- The suspended frames have disjoint bounded extents. Each is checked
    against its own ghost list, including frames below a writable one. -/
def Below (gr : Regions) (a : Nat → List Nat) (mem : Nat → Nat) : Prop :=
  ∀ k, k < gr.below →
    bytesAt mem (gr.base (k+1)) (a (k+1)).length = a (k+1) ∧
    gr.base (k+1) + (a (k+1)).length ≤ gr.floor k ∧
    ∀ bs, gr.saved (k+1) = some bs → Keeps (gr.edit (k+1)) bs (a (k+1))

theorem Below.keep {gr : Regions} {a mem mem'} (h : gr.Below a mem)
    (same : ∀ i, gr.lit ≤ i → i < gr.keep → mem' i = mem i) : gr.Below a mem' := by
  intro k hk
  obtain ⟨bytes,le,saved⟩ := h k hk
  refine ⟨(bytesAt_congr _ _ _ fun i hi => ?_).trans bytes,le,saved⟩
  have := gr.floor_le (Nat.zero_le k)
  have := gr.low (k+1)
  have := gr.room (k+1)
  rw [same _ (by omega) (by unfold Regions.keep; omega)]

/-- A write inside one frame preserves every other frame, irrespective of
    its depth. The caller supplies the new bytes and proves that they fit. -/
theorem Below.replace {gr : Regions} {a mem mem' k bs} (h : gr.Below a mem)
    (keep : ∀ old, gr.saved (k+1) = some old → Keeps (gr.edit (k+1)) old bs) (fits : gr.base (k+1) + bs.length ≤ gr.floor k)
    (bytes : bytesAt mem' (gr.base (k+1)) bs.length = bs)
    (outside : ∀ i, i < gr.base (k+1) ∨ gr.floor k ≤ i → mem' i = mem i) :
    gr.Below (setRegion a (k+1) bs) mem' := by
  intro j hj
  by_cases eq : j = k
  · subst j
    rw [setRegion_eq]
    exact ⟨bytes,fits,keep⟩
  rw [setRegion_ne _ _ (fun h => eq (Nat.succ.inj h))]
  obtain ⟨was,bound,saved⟩ := h j hj
  refine ⟨(bytesAt_congr _ _ _ fun i hi => ?_).trans was,bound,saved⟩
  apply congrArg (· % 256)
  apply outside
  rcases Nat.lt_or_gt_of_ne eq with lt | gt
  · exact .inr (Nat.le_trans (gr.floor_le lt) (Nat.le_trans (gr.room _) (Nat.le_add_right _ _)))
  · exact .inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _)
      (Nat.le_trans bound (Nat.le_trans (gr.floor_le gt) (gr.room _))))

/-- Opening a frame shifts the same byte and separation facts by one. -/
theorem Below.push {gr : Regions} {a mem roof n le saved edit} (h : gr.Below a mem)
    (bytes : bytesAt mem gr.at_ (a 0).length = a 0) (fits : gr.at_ + (a 0).length ≤ roof)
    (agree : ∀ k, k < gr.below+1 → ∀ bs, saved k = some bs → Keeps (edit k) bs (a k)) :
    (gr.push roof n le saved edit).Below (topped [] a) mem := by
  rintro (_|k) hk
  · exact ⟨bytes,fits,agree 0 hk⟩
  · have old := h k (Nat.lt_of_succ_lt_succ hk)
    exact ⟨old.1,old.2.1,agree (k+1) hk⟩

/-- Open a fixed-length parent. Existing permissions shift with their frames. -/
def suspend (gr : Regions) (roof n : Nat) (le : gr.at_ ≤ roof) (a : Nat → List Nat) : Regions :=
  gr.push roof n le (fun i => some (a i)) (cons true (fun i => gr.edit (i+1)))

theorem Below.pop {gr : Regions} {a b mem mem₀ roof n le} (old : gr.Below a mem₀)
    (h : (gr.suspend roof n le a).Below b mem) :
    bytesAt mem gr.at_ (b 1).length = b 1 ∧ gr.Below (fun k => b (k+1)) mem ∧
      ∀ k, k ≤ gr.below → (b (k+1)).length = (a k).length := by
  refine ⟨(h 0 (Nat.zero_lt_succ _)).1,?_,fun k hk => ((h k (Nat.lt_succ_of_le hk)).2.2 _ rfl).length⟩
  intro k hk
  obtain ⟨bytes,fits,keep⟩ := h (k+1) (Nat.succ_lt_succ hk)
  refine ⟨bytes,fits,fun bs hs => ?_⟩
  have back : Keeps (gr.edit (k+1)) (a (k+1)) (b (k+2)) := keep _ rfl
  have was := (old k hk).2.2 _ hs
  unfold Keeps at *
  split <;> simp_all only [ite_true,ite_false,Bool.false_eq_true] <;> exact back.trans was

end Regions

/-- What the region under the one on top can still take: so many bytes, or so
    many for each turn of a loop that has node `count` as its count. -/
inductive Room where
  | bytes (n : Nat)
  | turns (each count : Nat)
  deriving Repr, DecidableEq

/-- The nodes where the open regions end: the one on top and, if it grows too,
    the one under it, with the room that is left there. -/
structure Stop where
  top : Nat
  low : Option Nat := none
  room : Room := .bytes 0
  deriving Repr, DecidableEq

instance : Coe Nat Stop := ⟨({top := ·})⟩
/-- Where the region on top ends. -/
instance : CoeOut Stop Nat := ⟨Stop.top⟩

/-- What stays of the regions while their ends are bound again. -/
def Lies (gr : Regions) (low : Option Nat) (e : Kernel.Env) (mem : Nat → Nat) : Prop :=
  bytesAt mem gr.at_ (contents e).length = contents e ∧ gr.Below e.arr mem ∧
    (low.isSome = true → gr.Writable 1)

/-- The memory equation for any live depth, including the active list. -/
theorem Lies.read {gr low e mem} (h : Lies gr low e mem) (k : Nat) (hk : k ≤ gr.below) :
    bytesAt mem (gr.base k) (e.arr k).length = e.arr k := by
  cases k with
  | zero => exact h.1
  | succ j => exact (h.2.1 j hk).1

/-- Updating a suspended frame also leaves the active bytes intact. -/
theorem Lies.write {gr low e mem mem' k bs} {low' : Option Nat} (h : Lies gr low e mem)
    (free : gr.Writable (k+1)) (fits : gr.base (k+1) + bs.length ≤ gr.floor k)
    (bytes : bytesAt mem' (gr.base (k+1)) bs.length = bs)
    (outside : ∀ i, i < gr.base (k+1) ∨ gr.floor k ≤ i → mem' i = mem i)
    (same : low.isSome = low'.isSome) :
    Lies gr low' (refill e (setRegion e.arr (k+1) bs)) mem' := by
  refine ⟨(bytesAt_congr _ _ _ fun i _ => ?_).trans h.1,h.2.1.replace (fun _ eq => by rw [free.2] at eq; contradiction) fits bytes outside,fun is => h.2.2 (same.trans is)⟩
  have le := Nat.le_trans (gr.floor_le (Nat.zero_le k)) (gr.room 0)
  exact congrArg (· % 256) (outside _ (.inr (Nat.le_trans le (Nat.le_add_right _ _))))

/-- A contiguous slice starts with the deepest list. Each next list
    must start exactly at the end of the previous one. -/
def Regions.slice (gr : Regions) (a : Nat → List Nat) (k : Nat) : Nat → Option (List Nat)
  | 0 => some (a k)
  | n+1 => do
    let rest ← gr.slice a k n
    let j := k+(n+1)
    if gr.base j + (a j).length = gr.base (k+n) then some (a j ++ rest) else none

theorem Lies.take {gr low e mem k n bs} (h : Lies gr low e mem) (live : k+n ≤ gr.below)
    (span : gr.slice e.arr k n = some bs) : bytesAt mem (gr.base (k+n)) bs.length = bs := by
  induction n generalizing bs with
  | zero => cases span; exact h.read _ live
  | succ n ih =>
    simp only [Regions.slice,bind,Option.bind] at span
    split at span <;> try contradiction
    rename_i more eq
    split at span <;> try contradiction
    rename_i next
    cases span
    rw [List.length_append,bytesAt_add,h.read _ live,next,ih (by omega) eq]

private theorem prefix_bytes {mem at_ bs xs} (h : bytesAt mem at_ (bs ++ xs).length = bs ++ xs) :
    bytesAt mem at_ bs.length = bs := by
  rw [List.length_append,bytesAt_add] at h
  have eq := congrArg (List.take bs.length) h
  rwa [List.take_left' (bytesAt_length ..),List.take_left] at eq

/-- Trim a writable list to a prefix. The discarded bytes remain in
    memory but can no longer be indexed as part of that list. -/
theorem Lies.trim {gr low e mem k bs xs} (h : Lies gr low e mem)
    (free : k = 0 ∨ gr.Writable k) (was : e.arr k = bs ++ xs) :
    Lies gr low (refill e (setRegion e.arr k bs)) mem := by
  cases k with
  | zero =>
    have bytes := h.read 0 (Nat.zero_le _)
    rw [was] at bytes
    exact ⟨prefix_bytes bytes,h.2⟩
  | succ k =>
    have ok := free.resolve_left (by simp)
    obtain ⟨bytes,le,_⟩ := h.2.1 k ok.1
    rw [was] at bytes le
    rw [List.length_append] at le
    exact h.write ok (by omega) (prefix_bytes bytes) (fun _ _ => rfl) rfl

/-- A child owns its prefix only while handing over its own bytes. A take
    may lend the gap to the preceding region for the duration of the take. -/
private def Regions.lend (gr : Regions) (k : Nat) : Regions :=
  {gr with
    floor := fun j => if j = k then gr.base j else gr.floor j
    saved := fun j => if j = k+1 then none else gr.saved j
    low := fun j => by split; exact Nat.le_trans (gr.low j) (gr.room j); exact gr.low j
    room := fun j => by split; exact Nat.le_refl _; exact gr.room j
    sep := fun j => by split; exact Nat.le_trans (gr.sep j) (gr.room j); exact gr.sep j}

private theorem Lies.lend {gr low e mem} (h : Lies gr low e mem) (k : Nat) :
    Lies (gr.lend k) none e mem := by
  refine ⟨h.1,?_,nofun⟩
  intro j hj
  obtain ⟨bytes,fits,kept⟩ := h.2.1 j hj
  refine ⟨bytes,?_,?_⟩
  · simp only [Regions.lend]; split; exact Nat.le_trans fits (gr.room j); exact fits
  · simp only [Regions.lend]; split; exact fun _ => nofun; exact kept

private theorem Lies.repaid {gr low e mem mem' k} (old : Lies gr low e mem) (h : Lies (gr.lend k) none e mem') :
    Lies gr low e mem' :=
  ⟨h.1,fun j hj => ⟨(h.2.1 j hj).1,(old.2.1 j hj).2⟩,old.2.2⟩

/-- The symbolic cursors of the lists that can grow. -/
def Placed (g : Nodes) (cd : TxCall) (gr : Regions) (stop : Stop) (e : Kernel.Env) : Prop :=
  value g cd e stop.top = gr.at_ + (contents e).length ∧ ∀ l, stop.low = some l → value g cd e l = gr.base 1 + (e.arr 1).length

/-- The regions lie in memory from their starts on and end at the nodes of
    `stop`, and what is under them is as it was. -/
def Held (g : Nodes) (cd : TxCall) (gr : Regions) (stop : Stop) (e : Kernel.Env) (mem : Nat → Nat) : Prop :=
  Placed g cd gr stop e ∧ Lies gr stop.low e mem

/-- `Resume` with the buffer open. -/
def Going (g : Nodes) (w : Witness) (gr : Regions) (stop : Stop) (code : List Nat) (cd : TxCall) (ex : Extra) (s : CState)
    (z : Kernel.Env → Prop) (k : Tail) :=
  ∀ (e : Kernel.Env) own m, z e → Bounded e → At w.low cd e s m → Held g cd gr stop e m.mem →
    From cd (ex.full code) (frame m own ex.ret) (k e own)

/-- A straight span below the buffer may also preserve a fact about
    the memory above it, such as a saved calldata suffix. -/
def GoingWith (I : (Nat → Nat) → Prop) (g : Nodes) (w : Witness) (gr : Regions) (stop : Stop) (code : List Nat) (cd : TxCall) (ex : Extra) (s : CState)
    (z : Kernel.Env → Prop) (k : Tail) :=
  ∀ (e : Kernel.Env) own m, z e → Bounded e → At w.low cd e s m → Held g cd gr stop e m.mem → I m.mem →
    From cd (ex.full code) (frame m own ex.ret) (k e own)

/-- The environments of `z` with other bytes in the buffer. -/
def Grown (z : Kernel.Env → Prop) (f : Kernel.Env → List Nat) (e' : Kernel.Env) : Prop := ∃ e, z e ∧ e' = lay e (f e)

theorem Going.mono {g w gr stop code cd ex s k} {z z' : Kernel.Env → Prop} (h : ∀ e, z' e → z e)
    (r : Going g w gr stop code cd ex s z k) : Going g w gr stop code cd ex s z' k :=
  fun e own m hz => r e own m (h e hz)

/-- What every environment here says can be used for the run. -/
private theorem Going.of {g w gr stop code cd ex s k} {z : Kernel.Env → Prop} {p : Prop} (h : ∀ e, z e → p)
    (r : p → Going g w gr stop code cd ex s z k) : Going g w gr stop code cd ex s z k :=
  fun e own m hz => r (h e hz) e own m hz

/-- A rule that ends the frame needs nothing of the buffer. -/
theorem Resume.going {g w gr stop code cd ex s z k} (r : Resume w.low code cd ex s z k) :
    Going g w gr stop code cd ex s z k := fun e own m hz he hm _ => r e own m hz he hm

theorem held_kept {g cd gr stop e mem mem'} (same : ∀ k, gr.lit ≤ k → mem' k = mem k) (h : Held g cd gr stop e mem) :
    Held g cd gr stop e mem' :=
  ⟨h.1,(bytesAt_congr _ _ _ fun i _ => by rw [same _ (Nat.le_trans gr.start (Nat.le_add_right _ _))]).trans h.2.1,
    h.2.2.1.keep (fun i lo _ => same i lo),h.2.2.2⟩

/-- A write past all that lies under the region on top, which has `bs` then. -/
private theorem held_on {g : Nodes} {cd gr} {stop : Stop} {stop' e mem mem' bs} (gw : g.all wordy = true) (h : Held g cd gr stop e mem)
    (end_ : value g cd e stop' = gr.at_ + bs.length) (there : bytesAt mem' gr.at_ bs.length = bs)
    (same : ∀ k, k < gr.at_ → mem' k = mem k) :
    Held g cd gr {stop with top := stop'} (lay e bs) mem' :=
  ⟨⟨(fill_value gw cd e _ _).trans end_,fun l is => (fill_value gw cd e _ _).trans (h.1.2 l is)⟩,there,
    h.2.2.1.keep (fun k _ lt => same k (Nat.lt_of_lt_of_le lt (gr.room 0))),h.2.2.2⟩

/-- Open an empty buffer. The words that memory holds are remembered where all
    of them lie below it. -/
def begin (g : Nodes) (base stop : Nat) (s : CState) : Option CState :=
  let mem := remember flat s.mem
  cond (isNum (bare g) stop base && s.tags.all flat) (some {s with mem := cond (beneath base mem) mem []}) none

theorem begin_ok {g w base stop code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (h : begin g base stop s = some t) (next : Going g w (.first base) stop code cd ex t (fun e' => ∃ e, z e ∧ e' = fill e []) k) :
    Resume w.low code cd ex s z fun e own => k (fill e []) own := by
  intro e own m hz he hm
  obtain ⟨ok,h⟩ := of_cond h
  cases h
  obtain ⟨num,ts⟩ := Bool.and_eq_true_iff.mp ok
  refine next _ own m ⟨e,hz,rfl⟩ he ⟨hm.1,flat_stack lw ts hm.2.1,?_⟩ ⟨⟨?_,nofun⟩,rfl,fun _ h => absurd h (Nat.not_lt_zero _),nofun⟩
  · dsimp only
    cases beneath base (remember flat s.mem)
    · exact memOk_nil' _
    · exact remember_ok (fun t x f h => flat_ok lw f h) hm.2.2
  rw [fill_value gw]
  exact isNum_ok v.given num

/-- Close it. What is known of the stack and of memory holds with the arrays
    from before, too. -/
def shut (s : CState) : Option CState := cond (s.tags.all flat) (some {s with mem := remember flat s.mem}) none

theorem shut_ok {g : Nodes} {code cd} {ex : Extra} {s t a k} {z z' : Kernel.Env → Prop} (lw : g.all wordy = true)
    (h : shut s = some t) (to : ∀ e, z e → z' (refill e a)) (next : Resume g code cd ex t z' k) :
    Resume g code cd ex s z fun e => k (refill e a) := by
  intro e own m hz he hm
  obtain ⟨ts,h⟩ := of_cond h
  cases h
  exact next _ own m (to e hz) he ⟨hm.1,flat_stack lw ts hm.2.1,remember_ok (fun t x f h => flat_ok lw f h) hm.2.2⟩

/-! ### Rules that write nothing past `base` -/

/- Fixed tables share Grow's proof of the live bytes. The last segment
   records the constant width separately from scratch writes. regionAt
   rejects intervening writes reaching the table. A literal size cannot
   serve as a stock .arr proof about an unrelated graph node. -/
def fixedTable (ws : List Seg) : Option (Nat × Nat) :=
  match regionAt 0 ws 0 with
  | some (base,.lit n) => some (base,n)
  | _ => none

def stamp (ws : List Seg) : Option (Nat × Nat) → List Seg
  | none => ws
  | some (base,n) => ws ++ [⟨.region 0 base,0,.lit n,0⟩]

/-- The span checker checks just the scratch writes. -/
def tableScratch : List Seg → List Seg
  | [] => []
  | [⟨.region _ _,_,_,_⟩] => []
  | x::xs => x :: tableScratch xs

private theorem lastRegion (ws : List Seg) (j base n t start asm k) :
    wordTag asm (ws ++ [⟨.region j base,n,t,start⟩]) k = wordTag asm ws k ∧
    byteTag asm (ws ++ [⟨.region j base,n,t,start⟩]) k = byteTag asm ws k := by
  induction ws with
  | nil => simp [wordTag,byteTag,Place.reach]
  | cons x xs ih => simp only [List.cons_append,wordTag,byteTag,ih.1,ih.2, and_self]

private theorem tableScratch_tags (asm k) : ∀ ws,
    wordTag asm (tableScratch ws) k = wordTag asm ws k ∧ byteTag asm (tableScratch ws) k = byteTag asm ws k
  | [] => ⟨rfl,rfl⟩
  | x::xs => by
    have ih := tableScratch_tags asm k xs
    cases xs with
    | nil =>
      obtain ⟨place,len,tag,start⟩ := x
      cases place <;> simp [tableScratch,wordTag,byteTag,Place.reach]
    | cons y ys =>
      rw [tableScratch]
      simp only [wordTag,byteTag,ih.1,ih.2,and_self]
      simp

private theorem tableScratch_ok {g cd e ws mem} (h : Holding g cd e ws mem) : Holding g cd e (tableScratch ws) mem := by
  intro asm ha
  have ok := h asm ha
  exact ⟨fun o t ht => ok.1 o t ((tableScratch_tags asm o ws).1 ▸ ht),
    fun k t i ht => ok.2 k t i ((tableScratch_tags asm k ws).2 ▸ ht)⟩

private theorem stamp_ok {g cd e ws mem} (p) (h : Holding g cd e ws mem) : Holding g cd e (stamp ws p) mem := by
  match p with
  | none => exact h
  | some (base,n) =>
    intro asm ha
    have ok := h asm ha
    exact ⟨fun o t ht => ok.1 o t ((lastRegion ws 0 base 0 (.lit n) 0 asm o).1 ▸ ht),
      fun k t i ht => ok.2 k t i ((lastRegion ws 0 base 0 (.lit n) 0 asm k).2 ▸ ht)⟩

def withTable (s : CState) (p : Option (Nat × Nat)) : CState :=
  {s with mem := stamp s.mem p}

private theorem withTable_ok {g cd e s m} (p) (h : At g cd e s m) :
    At g cd e (withTable s p) m :=
  ⟨h.1,h.2.1,stamp_ok p h.2.2⟩

/-- A span with every write below the buffer. -/
def hold (w : Witness) (code : List Nat) (base : Nat) (s : CState) (b : Span) : Option CState :=
  (advance w.graph code {s with mem := tableScratch s.mem} b).bind fun t =>
    cond (beneath base t.mem) (some (withTable t (fixedTable s.mem))) none

theorem hold_ok {I : (Nat → Nat) → Prop} {g w} {gr : Regions} {stop code cd ex s b t z k} (v : Valid g w) (h : hold w code gr.lit s b = some t)
    (stable : ∀ (m m' : Nat → Nat), (∀ i, gr.lit ≤ i → m' i = m i) → I m → I m')
    (next : GoingWith I g w gr stop code cd ex t z k) : GoingWith I g w gr stop code cd ex s z k := by
  intro e own m hz he hm hh hi
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  cases ok : beneath gr.lit u.mem <;> rw [ok] at h <;> cases h
  refine advance_kept (x := w.graph) (g := w.low) (R := [(0,gr.lit)]) v.low.graph hu _ ⟨hm.1,hm.2.1,tableScratch_ok hm.2.2⟩ ok fun m' hm' kept => ?_
  have same : ∀ k, gr.lit ≤ k → m'.mem k = m.mem k := by
    intro k hk
    apply kept
    rintro ⟨p,hp,lo,lt⟩
    cases List.mem_singleton.mp hp
    simp only at lt
    omega
  exact next e own m' hz he (withTable_ok _ hm') (held_kept same hh) (stable _ _ same hi)

theorem jumps_open {g w gr stop code cd ex s ok a b k} {z : Kernel.Env → Prop} {n : Kernel.Env → Nat}
    (h : jumps code s ok = some (a,b))
    (top : ∀ ts st e, ok ts = true → Bounded e → Stack w.low cd e ts st → ∃ r, st = n e :: r ∧ Stack w.low cd e (drop 1 ts) r)
    (ha : Going g w gr stop code cd ex a (fun e => z e ∧ n e ≠ 0) k)
    (hb : Going g w gr stop code cd ex b (fun e => z e ∧ n e = 0) k) :
    Going g w gr stop code cd ex s z k := by
  intro e own m hz he hm hh
  simp only [jumps,opcode_eq] at h
  split at h <;> try contradiction
  rename_i d ts tags
  split at h <;> try contradiction
  rename_i ok
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨dec,dest,args⟩ := ok
  replace dec := ex.fetch dec
  replace dest := ex.dest dest
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,xs,eq,hx,tail⟩ := rel_cons stack
  change x = d at hx
  obtain ⟨r,rfl,hs⟩ := top ts xs e args he tail
  subst x
  by_cases zero : n e = 0
  · refine onward ?_ (hb e own ⟨s.pc+1,r,m.mem⟩ ⟨hz,zero⟩ he ⟨rfl,hs,hm.2.2⟩ hh)
    exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,zero,hm.1])
  · refine onward ?_ (ha e own ⟨d,r,m.mem⟩ ⟨hz,zero⟩ he ⟨rfl,hs,hm.2.2⟩ hh)
    exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,zero,dest])

/-- `zeroOf` names what is zero just where node `i` is not. `Control` keeps its
    own proof of this to itself. -/
private theorem zero_of {g : Nodes} {c : Ctx} {ts i r} {cd : TxCall} {e : Kernel.Env}
    (hc : CtxOk g c) (h : zeroOf c ts i = some r) :
    value g cd e i = 0 ↔ value g cd e r ≠ 0 := by
  unfold zeroOf at h
  split at h
  · rename_i q hq
    cases h
    unfold negatedTest at hq
    split at hq <;> try contradiction
    rename_i hn
    split at hq <;> try contradiction
    rename_i below
    cases hq
    have den := Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc hn) (⟨below,trivial⟩ : allBelow _ [_])
    simp only [List.map_cons,List.map_nil,Op.eval] at den
    change value g cd e i = if value g cd e r = 0 then 1 else 0 at den
    rw [den]
    split <;> simp [*]
  · split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i x y a b hi hr
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨hx,hy,ha,hb,rfl,rfl⟩ := ok
    cases h
    have di := Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc hi) (⟨hx,hy,trivial⟩ : allBelow _ [_,_])
    have dr := Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc hr) (⟨ha,hb,trivial⟩ : allBelow _ [_,_])
    simp only [List.map_cons,List.map_nil,Op.eval] at di dr
    change value g cd e i = if value g cd e x = value g cd e y then 1 else 0 at di
    change value g cd e r = value g cd e x ^^^ value g cd e y at dr
    rw [di,dr]
    by_cases eq : value g cd e x = value g cd e y
    · simp [eq]
    · have ne : value g cd e x ^^^ value g cd e y ≠ 0 := fun h => eq (by
        have h := congrArg (· ^^^ value g cd e y) h
        simpa [Nat.xor_assoc] using h)
      simp [eq,ne]

/-- `fork_to` with the buffer open. -/
theorem fork_open {g w gr stop code cd ex s i a b k} {z : Kernel.Env → Prop} (v : Valid g w)
    (h : fork g w code s i = some (a,b))
    (ha : Going g w gr stop code cd ex a (fun e => z e ∧ value g cd e i ≠ 0) k)
    (hb : Going g w gr stop code cd ex b (fun e => z e ∧ value g cd e i = 0) k) :
    Going g w gr stop code cd ex s z k := by
  unfold fork at h
  split at h
  · rename_i ways hj
    cases h
    exact jumps_open hj (fun _ _ _ ok he hs => wordOperand_ok v ok he hs) ha hb
  split at h <;> try contradiction
  rename_i r hr
  obtain ⟨⟨u,t⟩,hj,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  have lt : i < g.length := by
    apply Decidable.byContradiction
    intro no
    unfold jumps at hj
    split at hj <;> simp [no] at hj
  have flips : ∀ e, Bounded e → (value g cd e i = 0 ↔ value w.low cd e r ≠ 0) := by
    intro e he
    rw [← v.refines cd e i he lt]
    exact zero_of v.low hr
  refine jumps_open (n := fun e => value w.low cd e r) hj (fun ts st e ok he hs => ?_) ?_ ?_
  · obtain ⟨rest,eq,_,tail⟩ := exactAll_sound v.low _ _ _ (Bool.and_eq_true_iff.mp ok).2 hs
    exact ⟨rest,eq,tail⟩
  · exact fun e own m hz he hm => hb e own m ⟨hz.1,(flips e he).mpr hz.2⟩ he hm
  · exact fun e own m hz he hm => ha e own m ⟨hz.1,fun h => (flips e he).mp h hz.2⟩ he hm

/-- A loop uses the same exit with the buffer open. -/
theorem loopFork_open {g w gr stop code cd ex s i a b k} {z : Kernel.Env → Prop} (v : Valid g w)
    (h : loopFork g w code s i = some (a,b))
    (ha : Going g w gr stop code cd ex a (fun e => z e ∧ value g cd e i ≠ 0) k)
    (hb : Going g w gr stop code cd ex b (fun e => z e ∧ value g cd e i = 0) k) :
    Going g w gr stop code cd ex s z k := by
  obtain ⟨⟨a',b'⟩,hf,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  refine fork_open v hf ha ?_
  rintro e own ⟨pc,st,mem⟩ hz he ⟨rfl,hs,hm⟩ held
  exact loopExit_ok.mpr (hb e own ⟨_,st,mem⟩ hz he ⟨rfl,hs,hm⟩ held)

/-- No node of `stop` changes with words `ids`: where the regions end, and how
    many turns the lower one has room for. -/
def Stop.calm (stop : Stop) (g : Nodes) (ids : List Nat) : Bool :=
  (g.take (stop.top+1)).all (avoids ids) && stop.low.all (fun l => (g.take (l+1)).all (avoids ids)) &&
    match stop.room with
    | .bytes _ => true
    | .turns _ n => (g.take (n+1)).all (avoids ids)

private theorem Stop.calm_low {stop : Stop} {g ids l} (h : stop.calm g ids = true) (is : stop.low = some l) :
    (g.take (l+1)).all (avoids ids) = true := by
  simp only [Stop.calm,is,Option.all_some,Bool.and_eq_true] at h
  exact h.1.2

theorem placed_same {g : Nodes} {cd gr ids e e'} {stop : Stop} (fr : stop.calm g ids = true)
    (s : Same ids e e') (hh : Placed g cd gr stop e) : Placed g cd gr stop e' := by
  have top := steady (cd := cd) (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fr).1).1 (Nat.lt_succ_self _) s
  have low (l) (is : stop.low = some l) := steady (cd := cd) (Stop.calm_low fr is) (Nat.lt_succ_self _) s
  obtain ⟨f,rfl,_⟩ := s
  exact ⟨top.trans hh.1,fun l is => (low l is).trans (hh.2 l is)⟩

/-- The ends of the regions keep their values when words `ids` are bound. -/
theorem held_same {g : Nodes} {cd gr ids e e' mem} {stop : Stop} (fr : stop.calm g ids = true)
    (s : Same ids e e') (hh : Held g cd gr stop e mem) : Held g cd gr stop e' mem := by
  have ends := placed_same fr s hh.1
  obtain ⟨f,rfl,_⟩ := s
  exact ⟨ends,hh.2⟩

/-- What a region holds is not told by memory below it. -/
private theorem held_above {g cd gr stop e mem mem'} (low : 32 ≤ gr.lit) (same : ∀ k, 32 ≤ k → mem' k = mem k)
    (h : Held g cd gr stop e mem) : Held g cd gr stop e mem' := by
  exact held_kept (fun i hi => same i (Nat.le_trans low hi)) h

def loadB (g : Nodes) (w : Witness) (stop : Stop) (code : List Nat) (base : Nat) (fs : List Nat) (s : CState) (q : Read) (j : Nat) : Option CState :=
  cond (stop.calm g [j] && (q.single || Nat.ble 32 base)) (reads g w code s fs q j) none

/-- Two optional proof nodes following a ROM read give an exclusive upper
    bound. Recheck every literal, including the default for a missing entry. -/
def readFacts (g : Nodes) (q : Read) (j : Nat) (fs : List Nat) : List Nat :=
  let rest := kept g [j] fs
  match q with
  | .data xs _ =>
    let c := bare g
    match c.node (j+1) with
    | some (.num n) =>
      if 0 < n ∧ xs.all (Nat.blt · n) ∧ c.node j = some (.wvar j) ∧
          c.node (j+2) = some (.op .lt [j,j+1]) then (j+2)::rest else rest
    | _ => rest
  | _ => rest

private theorem table_lt {xs : List Nat} {n} (pos : 0 < n) (all : xs.all (Nat.blt · n) = true)
    (k : Nat) : xs.getD k 0 % W < n := by
  apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[k]? with
  | none => exact pos
  | some x => exact Nat.blt_eq.mp (List.all_eq_true.mp all x (List.mem_of_getElem? h))

private theorem readFacts_ok {g cd e fs} (lo : Low g cd e fs) (q : Read) (j : Nat)
    (own : Own) (ex : Extra) :
    Low g cd (bindWord e j (q.get cd own ex (value g cd e))) (readFacts g q j fs) := by
  have known := kept_ok lo (same_bind e j (q.get cd own ex (value g cd e)))
  unfold readFacts
  dsimp only
  split
  · rename_i xs i
    split
    · rename_i n bound
      split
      · rename_i ok
        obtain ⟨pos,all,node,test⟩ := ok
        let u := bindWord e j (xs.getD (value g cd e i) 0 % W)
        have a : value g cd u j = xs.getD (value g cd e i) 0 % W :=
          (Kernel.den_wvar _ _ _ _ _ (ctx_node (bare_ok g) node)).trans (bound_at ..)
        have b : value g cd u (j+1) = n := Kernel.den_num _ _ _ _ _ (ctx_node (bare_ok g) bound)
        have yes : value g cd u (j+2) = if value g cd u j < value g cd u (j+1) then 1 else 0 :=
          Kernel.den_op P cd.toCall Kernel.noLoops u g (ctx_node (bare_ok g) test)
            (⟨by omega,by omega,trivial⟩ : allBelow _ [_,_])
        rw [a,b,ite_eq_left (table_lt pos all _)] at yes
        exact known.test (Nat.le_of_eq yes) (by change value g cd u (j+2) ≠ 0; rw [yes]; decide)
      · exact known
    · exact known
  · exact known

theorem load_open {z g w gr stop code base fs cd ex s q j t k} (v : Valid g w) (hb : gr.lit = base) (h : loadB g w stop code base fs s q j = some t)
    (lo : ∀ e, z e → Low g cd e fs)
    (next : Going g w gr stop code cd ex t (fun e => Reach [j] z e ∧ Low g cd e (readFacts g q j fs)) k) :
    Going g w gr stop code cd ex s z fun e own => k (bindWord e j (q.get cd own ex (value g cd e))) own := by
  intro e own m hz he hm hh
  have facts := readFacts_ok (lo e hz) q j own ex
  obtain ⟨ok,h⟩ := of_cond h
  obtain ⟨calm,room⟩ := Bool.and_eq_true_iff.mp ok
  unfold reads at h
  split at h
  · obtain ⟨m',hm',same,run⟩ := dataAt_run (ex := ex) (own := own) v h he hm (lo e hz)
    have low : 32 ≤ gr.lit := hb ▸ Nat.le_of_ble_eq_true room
    exact run _ (next _ own m' ⟨reach_bind hz j _,facts⟩ (bounded he (Nat.mod_lt _ (by decide))) hm'
      (held_above low same (held_same calm (same_bind _ _ _) hh)))
  simp only [load,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨one,dec,args,node,fr⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  let a := q.get cd own ex (value g cd e)
  have ha : a < W := by
    cases q <;> first
      | exact Nat.mod_lt _ (by decide)
      | exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^160)) (by decide : 2^160 < W)
  refine onward (m' := frame ⟨s.pc+1,a::rest,m.mem⟩ own ex.ret) ?_
    (next _ _ _ ⟨reach_bind hz j a,facts⟩ (bounded he ha) ⟨rfl,bound v ha node fr hs,rebind_mem fr a hm.2.2⟩ (held_same calm (same_bind _ _ _) hh))
  rw [EVM.step,show (frame m own ex.ret).pc = s.pc from hm.1,dec]
  obtain ⟨pc,st,mem⟩ := m
  simp only at eq
  subst st
  cases q <;> first | rfl | exact congrArg (fun a => EVM.Action.next ⟨_,a :: rest,mem,own,ex.ret⟩) (Nat.mod_mod _ _).symm | exact nomatch one

def lookB (g : Nodes) (w : Witness) (stop : Stop) (code : List Nat) (s : CState) (q : Look) (j : Nat) : Option CState :=
  cond (stop.calm g [j]) (look g w code s q j) none

theorem look_open {z g w gr stop code cd ex s q j t k} (v : Valid g w) (h : lookB g w stop code s q j = some t)
    (next : Going g w gr stop code cd ex t (Reach [j] z) k) :
    Going g w gr stop code cd ex s z fun e own => q.eval (value g cd e) own fun n => k (bindWord e j n) own := by
  intro e own m hz he hm hh
  obtain ⟨fs,h'⟩ := of_cond h
  simp only [look,opcode_eq] at h'
  split at h' <;> try contradiction
  rename_i ok
  cases h'
  obtain ⟨dec,args,node,fr⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only at eq
  subst eq
  have go (n : Nat) : From cd (ex.full code) (frame ⟨s.pc+1,n % W :: rest,mem⟩ own ex.ret) (k (bindWord e j (n % W)) own) :=
    have lt : n % W < W := Nat.mod_lt _ (by decide)
    next _ _ _ (reach_bind hz j _) (bounded he lt) ⟨rfl,bound v lt node fr hs,rebind_mem fr _ hm.2.2⟩ (held_same fs (same_bind _ _ _) hh)
  cases q <;> simp only [Look.eval] <;> rw [From] <;>
    exact ⟨1,_,by simp only [segment,EVM.step,frame,dec,Look.op,Look.args,EVM.execute,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append],go⟩

/-- RETURNDATACOPY of a word to a place below `base` that the region keeps
    clear of. -/
def sayB (g : Nodes) (w : Witness) (stop : Stop) (code : List Nat) (base : Nat) (s : CState) (at_ j : Nat) : Option CState :=
  cond (stop.calm g [j]) ((copy g w code s at_ j).bind fun t => cond (beneath base t.mem) (some t) none) none

theorem say_open {z g w gr stop code base cd ex s at_ j t k} (v : Valid g w) (hb : gr.lit = base) (h : sayB g w stop code base s at_ j = some t)
    (next : Going g w gr stop code cd ex t (Reach [j] z) k) :
    Going g w gr stop code cd ex s z fun e own => if value g cd e at_ + 32 ≤ ex.ret.length then
      k (bindWord e j (replyAt ex.ret (value g cd e at_))) own else .halts := by
  intro e own m hz he hm hh
  obtain ⟨calm,h⟩ := of_cond h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨low,h⟩ := of_cond h
  cases h
  simp only [copy,opcode_eq] at hu
  split at hu <;> try contradiction
  rename_i dst o len ts tags
  split at hu <;> try contradiction
  rename_i ok
  cases hu
  obtain ⟨⟨dec,args,rfl⟩,node,fr⟩ := ok
  replace dec := ex.fetch dec
  have under : dst + 32 ≤ base := beneath_here (asm := none) (Bool.and_eq_true_iff.mp (by rw [← List.all_cons]; exact low)).1 rfl
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨_,_,eq,ha,h1⟩ := rel_cons stack
  obtain ⟨b,_,rfl,hb',h2⟩ := rel_cons h1
  obtain ⟨_,r,rfl,hc,h3⟩ := rel_cons h2
  cases ha; cases hc
  obtain ⟨_,at_eq,_⟩ := pop v args he (st := [b]) ⟨hb',trivial⟩
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at at_eq
  dsimp only
  rw [← at_eq.1]
  split
  · rename_i enough
    have lt := loadWord_lt (fun i => (ex.ret.drop b).getD i 0) 0
    have top := bound (cd := cd) (e := e) v lt node fr h3
    have len : min 32 (ex.ret.drop b).length = 32 := by
      rw [List.length_drop]; exact Nat.min_eq_left (by omega)
    have out (k : Nat) (hk : k < dst ∨ dst + 32 ≤ k) : copyBytes (ex.ret.drop b) dst 32 m.mem k = m.mem k := by
      simp only [copyBytes,len]
      rw [ite_eq_right (by omega)]
    refine onward (m' := frame ⟨s.pc+1,r,copyBytes (ex.ret.drop b) dst 32 m.mem⟩ own ex.ret)
      (by simp only [EVM.step,frame,hm.1,dec,EVM.execute,eq,ite_eq_left enough,EVM.reply_part _ _ _ _ _ enough])
      (next _ _ _ (reach_bind hz j _) (bounded he lt) ⟨rfl,top.2,fun asm given => ?_⟩
        (held_kept (fun k hk => out k (.inr (by omega))) (held_same calm (same_bind _ _ _) hh)))
    refine holds_here (w := Seg.word dst _) (a := dst) rfl top.1 (fun k h1 h2 => ?_)
      out (fun _ _ => lt) (rebind_mem fr _ hm.2.2 asm given)
    have h2' : k < dst + 32 := h2
    rw [Nat.zero_add,getD_loadWord _ 0 (by omega : k - dst < 32)]
    simp only [copyBytes,len]
    rw [ite_eq_left ⟨h1,h2'⟩,Nat.mod_mod,Nat.zero_add]
  · rename_i short
    rw [From]
    exact ⟨1,by simp only [segment,EVM.step,frame,hm.1,dec,EVM.execute,eq,short,ite_false]⟩

/-! ### Rules that write at the end -/

/-- Node `i` is node `a` and `n` more. Where both are numbers so is the sum:
    the tags of the check know it as such. -/
def plus (c : Ctx) (i a n : Nat) : Bool :=
  match c.node i with
  | some (.op .add [x,y]) => decide (x = a ∧ x < i ∧ y < i) && isNum c y n
  | some (.num b) => match c.node a with
    | some (.num x) => Nat.beq b (wadd x n)
    | _ => false
  | _ => false

theorem plus_ok {g cd e i a n} (hc : CtxOk g (bare g)) (h : plus (bare g) i a n = true) :
    value g cd e i = wadd (value g cd e a) n := by
  unfold plus at h
  split at h
  · rename_i x y nd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,lx,ly⟩,hy⟩ := h
    have d : value g cd e i = wadd (value g cd e x) (value g cd e y) :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
    rw [d,isNum_ok hc hy]
  · rename_i b nd
    split at h
    · rename_i x na
      rw [show value g cd e i = b from Kernel.den_num _ _ _ _ _ (ctx_node hc nd),
        show value g cd e a = x from Kernel.den_num _ _ _ _ _ (ctx_node hc na)]
      exact Nat.eq_of_beq_eq_true h
    · cases h
  · cases h

/-- What the rules below ask of what is left on the stack and of memory. -/
def tidy (base : Nat) (ts : List Tag) (mem : List Seg) : Bool :=
  ts.all flat && beneath base (remember flat mem)

private theorem filled_state {w : Witness} {base cd e bs ts st mem mem' ws pc} (lw : w.low.all wordy = true) (ok : tidy base ts ws = true)
    (hs : Stack w.low cd e ts st) (hm : Holding w.low cd e ws mem) (same : ∀ k, k < base → mem' k = mem k) :
    At w.low cd (refill e bs) ⟨pc,ts,remember flat ws⟩ ⟨pc,st,mem'⟩ := by
  simp only [tidy,Bool.and_eq_true] at ok
  obtain ⟨f,b⟩ := ok
  exact ⟨rfl,flat_stack lw f hs,beneath_ok b same (remember_ok (fun t x f h => flat_ok lw f h) hm)⟩

/-- MSTORE of node `x` at the end. -/
def putWord (g : Nodes) (w : Witness) (code : List Nat) (base stop stop' x cap : Nat) (s : CState) : Option CState :=
  let pc := PackedCall.boundedPc code s.pc 1 cap
  let ts := drop 2 s.tags
  if opcode code pc = some (ofStock .mstore,pc+1) ∧ operands g w s.tags [stop,x] = true ∧
      plus (bare g) stop' stop 32 = true ∧ tidy base ts s.mem = true then
    some ⟨pc+1,ts,remember flat s.mem⟩ else none

theorem putWord_ok {g w gr} {stop : Stop} {stop' x code cd ex s t z k cap} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (h : putWord g w code gr.lit stop.top stop' x cap s = some t)
    (small : ∀ e, z e → gr.at_ + (contents e).length + 32 < W)
    (capOk : ∀ e, z e → gr.at_ + (contents e).length ≤ cap)
    (next : Going g w gr {stop with top := stop'} code cd ex t (Grown z fun e => contents e ++ bytesOf 32 (value g cd e x)) k) :
    Going g w gr stop code cd ex s z fun e own => k (lay e (contents e ++ bytesOf 32 (value g cd e x))) own := by
  intro e own m hz he hm hh
  have ⟨⟨hstop,_⟩,hmem,_⟩ := hh
  have lo := gr.start
  simp only [putWord,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args,more,tid⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  have small := small e hz
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
  subst eq
  have len : (bytesOf 32 (value g cd e x)).length = 32 := bytesOf_length _ _
  have top := capOk e hz
  refine PackedCall.boundedPc_ok (slot := 1) ex rfl (by rw [hstop]; exact top : value g cd e stop.top ≤ cap) ?_
  refine onward (m' := frame ⟨(PackedCall.boundedPc code s.pc 1 cap)+1,rest,storeWord mem (value g cd e stop.top) (value g cd e x)⟩ own ex.ret) (step_next dec rfl)
    (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid hs hm.2.2 fun k hk => ?_) (held_on gw hh ?_ ?_ (fun k hk => storeWord_out _ _ _ (.inl (by rw [hstop]; omega)))))
  · exact storeWord_out _ _ _ (.inl (by rw [hstop]; omega))
  · rw [plus_ok v.given more,hstop]
    show wadd _ 32 = gr.at_ + (contents e ++ _).length
    rw [List.length_append,len]
    exact (Nat.mod_eq_of_lt (show gr.at_ + (contents e).length + 32 < W by omega) : wadd (gr.at_ + (contents e).length) 32 = _).trans (Nat.add_assoc ..)
  · show bytesAt _ gr.at_ (contents e ++ _).length = contents e ++ _
    rw [List.length_append,len,bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hmem
      exact congrArg (· % 256) (storeWord_out _ _ _ (.inl (by rw [hstop]; omega)))
    · show bytesAt (storeWord mem _ _) _ 32 = _
      rw [← hstop,bytesAt_word,loadWord_store_same,Nat.mod_eq_of_lt (value_lt gw he cd x)]

/-- `stop'` is past `len` bytes from `stop` on and the zeros that fill them. -/
def padded (c : Ctx) (i a len : Nat) : Bool :=
  match c.node i with
  | some (.op .add [x,y]) => decide (x = a ∧ x < i ∧ y < i) && filled c y len
  | _ => false

/-- Node `i` is `a + b`. -/
def sumOf (c : Ctx) (i a b : Nat) : Bool :=
  match c.node i with
  | some (.op .add [x,y]) => decide (x = a ∧ y = b ∧ x < i ∧ y < i)
  | _ => false

/-- MSTORE of a zero where `len` bytes will end, then CALLDATACOPY of them to
    the end of the buffer. Padding of the caller is not copied. -/
def putBytes (g : Nodes) (w : Witness) (code : List Nat) (base stop stop' off len last : Nat) (s : CState) : Option CState :=
  match s.tags with
  | a :: .lit z :: b :: c :: d :: ts =>
    if (opcode code s.pc = some (ofStock .mstore,s.pc+1) ∧ opcode code (s.pc+1) = some (ofStock .cdcopy,s.pc+2) ∧ z = 0) ∧
        operands g w [a,b,c,d] [last,stop,off,len] = true ∧ sumOf (bare g) last stop len = true ∧
        padded (bare g) stop' stop len = true ∧ tidy base ts s.mem = true then
      some ⟨s.pc+2,ts,remember flat s.mem⟩ else none
  | _ => none

theorem zeros (f : Nat → Nat) : ∀ n o, (∀ i, i < n → f (o+i) = 0) → bytesAt f o n = List.replicate n 0
  | 0,_,_ => rfl
  | n+1,o,h => by
    simp only [bytesAt,List.replicate_succ]
    rw [zeros f n (o+1) fun i hi => by rw [Nat.add_assoc,Nat.add_comm 1 i]; exact h (i+1) (by omega)]
    rw [show f o = 0 from h 0 (by omega)]

theorem putBytes_ok {g w gr} {stop : Stop} {stop' off len last code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true)
    (lw : w.low.all wordy = true) (h : putBytes g w code gr.lit stop.top stop' off len last s = some t)
    (near : ∀ e, z e → value g cd e len < 2^160) (small : ∀ e, z e → gr.at_ + (contents e).length < 2^241)
    (next : Going g w gr {stop with top := stop'} code cd ex t (Grown z fun e => contents e ++
      (bytesAt cd.data (value g cd e off) (value g cd e len) ++ Tx.padding (value g cd e len))) k) :
    Going g w gr stop code cd ex s z fun e own => k (lay e (contents e ++
      (bytesAt cd.data (value g cd e off) (value g cd e len) ++ Tx.padding (value g cd e len)))) own := by
  intro e own m hz he hm hh
  have ⟨⟨hstop,_⟩,hmem,_⟩ := hh
  have lo := gr.start
  unfold putBytes at h
  split at h <;> try contradiction
  rename_i a z0 b c d ts tags
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨p0,p1,rfl⟩,args,hlast,more,tid⟩ := ok
  rw [opcode_eq] at p0 p1
  replace p0 := ex.fetch p0
  replace p1 := ex.fetch p1
  have near := near e hz
  have small := small e hz
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x0,_,eq,h0,s1⟩ := rel_cons stack
  obtain ⟨x1,_,rfl,h1,s2⟩ := rel_cons s1
  obtain ⟨x2,_,rfl,h2,s3⟩ := rel_cons s2
  obtain ⟨x3,_,rfl,h3,s4⟩ := rel_cons s3
  obtain ⟨x4,rest,rfl,h4,s5⟩ := rel_cons s4
  cases h1
  obtain ⟨_,vals,_⟩ := pop v args he (st := [x0,x2,x3,x4]) ⟨h0,h2,h3,h4,trivial⟩
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at vals
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := vals
  have big : 2^241 + 2^161 < W := by decide
  have vlast : value g cd e last = value g cd e stop.top + value g cd e len := by
    unfold sumOf at hlast
    split at hlast <;> try contradiction
    rename_i x y nd
    obtain ⟨rfl,rfl,lx,ly⟩ := of_decide_eq_true hlast
    have d : value g cd e last = wadd (value g cd e _) (value g cd e y) :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node v.given nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
    rw [d]; exact Nat.mod_eq_of_lt (by omega)
  have pad : (32 - value g cd e len % 32) % 32 < 32 := Nat.mod_lt _ (by decide)
  have vstop : value g cd e stop' = value g cd e stop.top + (value g cd e len + (32 - value g cd e len % 32) % 32) := by
    unfold padded at more
    split at more <;> try contradiction
    rename_i x y nd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at more
    obtain ⟨⟨rfl,lx,ly⟩,hy⟩ := more
    have d : value g cd e stop' = wadd (value g cd e _) (value g cd e y) :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node v.given nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
    rw [d,filled_ok v.given near hy]; exact Nat.mod_eq_of_lt (by omega)
  rw [hstop] at vlast vstop
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only at eq
  subst eq
  have low : ∀ k, k < gr.at_ + (contents e).length → copyData cd.data (value g cd e off) (value g cd e stop.top) (value g cd e len) (storeWord mem (value g cd e last) 0) k = mem k := by
    intro k hk
    simp only [copyData]
    rw [ite_eq_right (by omega),storeWord_out _ _ _ (.inl (by omega))]
  have padLen : (Tx.padding (value g cd e len)).length = (32 - value g cd e len % 32) % 32 := List.length_replicate ..
  refine onward (m' := frame ⟨s.pc+1,_,storeWord mem (value g cd e last) 0⟩ own ex.ret) (step_next p0 rfl) <|
    onward (m' := frame ⟨s.pc+2,rest,copyData cd.data (value g cd e off) (value g cd e stop.top) (value g cd e len) (storeWord mem (value g cd e last) 0)⟩ own ex.ret) (step_next p1 rfl)
      (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid s5 hm.2.2 fun k hk => low k (by omega)) (held_on gw hh ?_ ?_ (fun k hk => low k (by omega))))
  · rw [vstop]
    show _ = gr.at_ + (contents e ++ _).length
    rw [List.length_append,List.length_append,bytesAt_length,padLen]; omega
  · show bytesAt _ gr.at_ (contents e ++ _).length = contents e ++ _
    rw [List.length_append,List.length_append,bytesAt_length,padLen,bytesAt_add,bytesAt_add _ (value g cd e len)]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hmem
      exact congrArg (· % 256) (low _ (by omega))
    congr 1
    · refine bytesAt_congr _ _ _ fun i hi => ?_
      simp only [copyData]
      rw [ite_eq_left ⟨by omega,by omega⟩,Nat.mod_mod,hstop]
      congr 2; omega
    · refine zeros _ _ _ fun i hi => ?_
      simp only [copyData]
      rw [ite_eq_right (by omega),storeWord_in _ _ _ (by omega) (by omega)]
      have all : ∀ i : Fin 32, (bytesOf 32 0).getD i.val 0 = 0 := by decide
      exact all ⟨_,by omega⟩

/-- CALLDATACOPY of `len` bytes to the end, with nothing after them. -/
def putRaw (g : Nodes) (w : Witness) (code : List Nat) (base stop stop' off len cap amount : Nat) (s : CState) : Option CState :=
  let pc := PackedCall.boundedPc code (PackedCall.boundedPc code s.pc 1 cap) 3 amount
  let ts := drop 3 s.tags
  if opcode code pc = some (ofStock .cdcopy,pc+1) ∧ operands g w s.tags [stop,off,len] = true ∧
      sumOf (bare g) stop' stop len = true ∧ tidy base ts s.mem = true then
    some ⟨pc+1,ts,remember flat s.mem⟩ else none

theorem putRaw_ok {g w gr} {stop : Stop} {stop' off len code cd ex s t z k cap amount} (v : Valid g w) (gw : g.all wordy = true)
    (lw : w.low.all wordy = true) (h : putRaw g w code gr.lit stop.top stop' off len cap amount s = some t)
    (small : ∀ e, z e → gr.at_ + (contents e).length + value g cd e len < W)
    (capOk : ∀ e, z e → gr.at_ + (contents e).length ≤ cap)
    (amountOk : ∀ e, z e → value g cd e len ≤ amount)
    (next : Going g w gr {stop with top := stop'} code cd ex t
      (Grown z fun e => contents e ++ bytesAt cd.data (value g cd e off) (value g cd e len)) k) :
    Going g w gr stop code cd ex s z fun e own =>
      k (lay e (contents e ++ bytesAt cd.data (value g cd e off) (value g cd e len))) own := by
  intro e own m hz he hm hh
  have ⟨⟨hstop,_⟩,hmem,_⟩ := hh
  have lo := gr.start
  simp only [putRaw,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args,more,tid⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  have small := small e hz
  have vstop : value g cd e stop' = gr.at_ + (contents e).length + value g cd e len := by
    unfold sumOf at more
    split at more <;> try contradiction
    rename_i x y nd
    obtain ⟨rfl,rfl,lx,ly⟩ := of_decide_eq_true more
    have d : value g cd e stop' = wadd (value g cd e _) (value g cd e y) :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node v.given nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
    rw [d,hstop]; exact Nat.mod_eq_of_lt small
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
  subst eq
  have low : ∀ k, k < gr.at_ + (contents e).length →
      copyData cd.data (value g cd e off) (value g cd e stop.top) (value g cd e len) mem k = mem k := by
    intro k hk
    simp only [copyData]
    rw [ite_eq_right (by omega)]
  have top := capOk e hz
  refine PackedCall.boundedPc_ok (slot := 1) ex rfl (by rw [hstop]; exact top : value g cd e stop.top ≤ cap) ?_
  refine PackedCall.boundedPc_ok (slot := 3) ex rfl (amountOk e hz) ?_
  refine onward (m' := frame ⟨(PackedCall.boundedPc code (PackedCall.boundedPc code s.pc 1 cap) 3 amount)+1,rest,copyData cd.data (value g cd e off) (value g cd e stop.top) (value g cd e len) mem⟩ own ex.ret)
    (step_next dec rfl) (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid hs hm.2.2 fun k hk => low k (by omega)) (held_on gw hh ?_ ?_ (fun k hk => low k (by omega))))
  · rw [vstop]
    show _ = gr.at_ + (contents e ++ _).length
    rw [List.length_append,bytesAt_length]; omega
  · show bytesAt _ gr.at_ (contents e ++ _).length = contents e ++ _
    rw [List.length_append,bytesAt_length,bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hmem
      exact congrArg (· % 256) (low _ (by omega))
    · refine bytesAt_congr _ _ _ fun i hi => ?_
      simp only [copyData]
      rw [ite_eq_left ⟨by omega,by omega⟩,Nat.mod_mod,hstop]
      congr 2; omega

/-- Node `y` has the last `n` bytes of node `x` as its first ones, and zeros
    after them. -/
def raised (c : Ctx) (y x n : Nat) : Bool :=
  match c.node y with
  | some (.op .shl [f,z]) => decide (z = x ∧ f < y ∧ z < y) && isNum c f (8*(32-n))
  | some (.num b) => match c.node x with
    | some (.num a) => Nat.beq b (wshl (8*(32-n)) a)
    | _ => false
  | _ => false

theorem raised_ok {g cd e y x n} (hc : CtxOk g (bare g)) (h : raised (bare g) y x n = true) :
    value g cd e y = wshl (8*(32-n)) (value g cd e x) := by
  unfold raised at h
  split at h
  · rename_i f z nd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,lf,lz⟩,hf⟩ := h
    have d : value g cd e y = wshl (value g cd e f) (value g cd e z) :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lf,lz,trivial⟩ : allBelow _ [_,_])
    rw [d,isNum_ok hc hf]
  · rename_i b nd
    split at h
    · rename_i a na
      rw [show value g cd e y = b from Kernel.den_num _ _ _ _ _ (ctx_node hc nd),
        show value g cd e x = a from Kernel.den_num _ _ _ _ _ (ctx_node hc na)]
      exact Nat.eq_of_beq_eq_true h
    · cases h
  · cases h

/-- The first `n` bytes of a word that was beyond so far to the left. -/
theorem raised_bytes {n : Nat} (x : Nat) (pos : 0 < n) (le : n ≤ 32) :
    (bytesOf 32 (wshl (8*(32-n)) x)).take n = bytesOf n x := by
  have cut : bytesOf 32 (wshl (8*(32-n)) x) = bytesOf n (wshl (8*(32-n)) x >>> (8*(32-n))) ++ bytesOf (32-n) (wshl (8*(32-n)) x) := by
    have := Kernel.bytesOf_split n (32-n) (wshl (8*(32-n)) x)
    rwa [show n + (32-n) = 32 by omega] at this
  have mod (v : Nat) : bytesOf n (v % 256^n) = bytesOf n v := by
    have := Kernel.bytesOf_beNat (bytesOf n v) (fun b hb => Kernel.bytesOf_lt n v b hb)
    rwa [bytesOf_length,Kernel.beNat_bytesOf] at this
  have low : wshl (8*(32-n)) x >>> (8*(32-n)) = x % 256^n := by
    show (if 8*(32-n) < 256 then x * 2^(8*(32-n)) % W else 0) >>> _ = _
    rw [ite_eq_left (by omega),Nat.shiftRight_eq_div_pow,show W = 2^(8*(32-n)) * 256^n by
      rw [show (256 : Nat)^n = 2^(8*n) by rw [show (256 : Nat) = 2^8 by decide,← Nat.pow_mul],← Nat.pow_add,
        show 8*(32-n) + 8*n = 256 by omega]; rfl,
      Nat.mul_comm x,Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  rw [cut,low,mod]
  exact List.take_left' (bytesOf_length _ _)

/-- MSTORE of node `y` at the end, whose first `n` bytes are kept: the last
    ones of node `x`. -/
def putPart (g : Nodes) (w : Witness) (code : List Nat) (base stop stop' n x y cap : Nat) (s : CState) : Option CState :=
  let pc := PackedCall.boundedPc code s.pc 1 cap
  let ts := drop 2 s.tags
  if (0 < n ∧ n < 32) ∧ opcode code pc = some (ofStock .mstore,pc+1) ∧ operands g w s.tags [stop,y] = true ∧
      raised (bare g) y x n = true ∧ plus (bare g) stop' stop n = true ∧ tidy base ts s.mem = true then
    some ⟨pc+1,ts,remember flat s.mem⟩ else none

theorem putPart_ok {g w gr} {stop : Stop} {stop' n x y code cd ex s t z k cap} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (h : putPart g w code gr.lit stop.top stop' n x y cap s = some t)
    (small : ∀ e, z e → gr.at_ + (contents e).length + 32 < W)
    (capOk : ∀ e, z e → gr.at_ + (contents e).length ≤ cap)
    (next : Going g w gr {stop with top := stop'} code cd ex t (Grown z fun e => contents e ++ bytesOf n (value g cd e x)) k) :
    Going g w gr stop code cd ex s z fun e own => k (lay e (contents e ++ bytesOf n (value g cd e x))) own := by
  intro e own m hz he hm hh
  have ⟨⟨hstop,_⟩,hmem,_⟩ := hh
  have lo := gr.start
  simp only [putPart,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨pos,lt⟩,dec,args,up,more,tid⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  have small := small e hz
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
  subst eq
  have len : (bytesOf n (value g cd e x)).length = n := bytesOf_length _ _
  have top := capOk e hz
  refine PackedCall.boundedPc_ok (slot := 1) ex rfl (by rw [hstop]; exact top : value g cd e stop.top ≤ cap) ?_
  refine onward (m' := frame ⟨(PackedCall.boundedPc code s.pc 1 cap)+1,rest,storeWord mem (value g cd e stop.top) (value g cd e y)⟩ own ex.ret) (step_next dec rfl)
    (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid hs hm.2.2 fun k hk => ?_) (held_on gw hh ?_ ?_ (fun k hk => storeWord_out _ _ _ (.inl (by rw [hstop]; omega)))))
  · exact storeWord_out _ _ _ (.inl (by rw [hstop]; omega))
  · rw [plus_ok v.given more,hstop]
    show wadd _ n = gr.at_ + (contents e ++ _).length
    rw [List.length_append,len]
    exact (Nat.mod_eq_of_lt (show gr.at_ + (contents e).length + n < W by omega) : wadd (gr.at_ + (contents e).length) n = _).trans (Nat.add_assoc ..)
  · show bytesAt _ gr.at_ (contents e ++ _).length = contents e ++ _
    rw [List.length_append,len,bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hmem
      exact congrArg (· % 256) (storeWord_out _ _ _ (.inl (by rw [hstop]; omega)))
    · show bytesAt (storeWord mem _ _) _ n = _
      rw [← hstop,← bytesAt_take _ _ (Nat.le_of_lt lt),bytesAt_word,loadWord_store_same,Nat.mod_eq_of_lt (value_lt gw he cd y),
        raised_ok v.given up]
      exact raised_bytes _ pos (Nat.le_of_lt lt)

/-- The first `n` bytes of a reply. -/
def replied (n : Nat) (data : List Nat) : List Nat := (data.take n).map (· % 256)

/-- RETURNDATACOPY of the first `len` bytes of the last reply to the end. With
    `full` a zero goes where they will end before that, and the buffer then
    ends after a whole word, as for `putBytes`. -/
def putReply (g : Nodes) (w : Witness) (code : List Nat) (base stop stop' : Nat) (full : Bool) (len last : Nat) (s : CState) : Option CState :=
  match full,s.tags with
  | true,a :: .lit z :: b :: .lit o :: d :: ts =>
    if (opcode code s.pc = some (ofStock .mstore,s.pc+1) ∧ opcode code (s.pc+1) = some (EVM.Instr.retcopy,s.pc+2) ∧ z = 0 ∧ o = 0) ∧
        operands g w [a,b,d] [last,stop,len] = true ∧ sumOf (bare g) last stop len = true ∧
        padded (bare g) stop' stop len = true ∧ tidy base ts s.mem = true then
      some ⟨s.pc+2,ts,remember flat s.mem⟩ else none
  | false,b :: .lit o :: d :: ts =>
    if (opcode code s.pc = some (EVM.Instr.retcopy,s.pc+1) ∧ o = 0) ∧ operands g w [b,d] [stop,len] = true ∧
        sumOf (bare g) stop' stop len = true ∧ tidy base ts s.mem = true then
      some ⟨s.pc+1,ts,remember flat s.mem⟩ else none
  | _,_ => none

private theorem sumOf_ok {g cd e i a b} (hc : CtxOk g (bare g)) (h : sumOf (bare g) i a b = true) :
    value g cd e i = wadd (value g cd e a) (value g cd e b) := by
  unfold sumOf at h
  split at h <;> try contradiction
  rename_i x y nd
  obtain ⟨rfl,rfl,lx,ly⟩ := of_decide_eq_true h
  exact Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])

/-- What `putReply` appends. -/
def Replied (full : Bool) (n : Nat) (data : List Nat) : List Nat := replied n data ++ cond full (Tx.padding n) []

theorem putReply_ok {g w gr} {stop : Stop} {stop' full len last code cd} {ex : Extra} {s t z k} (v : Valid g w) (gw : g.all wordy = true)
    (lw : w.low.all wordy = true) (h : putReply g w code gr.lit stop.top stop' full len last s = some t)
    (near : ∀ e, z e → value g cd e len < 2^160) (small : ∀ e, z e → gr.at_ + (contents e).length < 2^241)
    (next : Going g w gr {stop with top := stop'} code cd ex t (Grown (fun e => z e ∧ value g cd e len ≤ ex.ret.length)
      fun e => contents e ++ Replied full (value g cd e len) ex.ret) k) :
    Going g w gr stop code cd ex s z fun e own => if value g cd e len ≤ ex.ret.length then
      k (lay e (contents e ++ Replied full (value g cd e len) ex.ret)) own else .halts := by
  intro e own m hz he hm hh
  have ⟨⟨hstop,_⟩,hmem,_⟩ := hh
  have lo := gr.start
  have near := near e hz
  have small := small e hz
  have big : 2^241 + 2^161 < W := by decide
  have stack := hm.2.1
  have pad : (32 - value g cd e len % 32) % 32 < 32 := Nat.mod_lt _ (by decide)
  -- The copy itself, over a memory that is the old one below the end.
  have copied (μ : Nat → Nat) (fits : value g cd e len ≤ ex.ret.length) (low : ∀ k, k < gr.at_ + (contents e).length → μ k = m.mem k) :
      bytesAt (copyBytes (ex.ret.drop 0) (value g cd e stop.top) (value g cd e len) μ) gr.at_ ((contents e).length + value g cd e len) =
        contents e ++ replied (value g cd e len) ex.ret := by
    have least : min (value g cd e len) ex.ret.length = value g cd e len := Nat.min_eq_left fits
    rw [bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hmem
      simp only [copyBytes,List.drop_zero,least]
      rw [ite_eq_right (by omega),low _ (by omega)]
    · have cut := bytesAt_cut (copyBytes (ex.ret.drop 0) (value g cd e stop.top) (value g cd e len) μ) (ex.ret.map (· % 256))
        (value g cd e len) (gr.at_ + (contents e).length) 0 (by simpa using fits) (fun i hi => by
          simp only [copyBytes,List.drop_zero,least]
          rw [ite_eq_left ⟨by omega,by omega⟩,Nat.mod_mod,hstop,Nat.add_sub_cancel_left,Nat.zero_add]
          have lt : i < ex.ret.length := by omega
          rw [getD_of_lt _ lt,getD_of_lt _ (show i < (ex.ret.map (· % 256)).length by simpa using lt),List.getElem_map])
      rw [cut,List.drop_zero,replied,List.map_take]
  have length (fits : value g cd e len ≤ ex.ret.length) : (replied (value g cd e len) ex.ret).length = value g cd e len := by
    rw [replied,List.length_map,List.length_take,Nat.min_eq_left fits]
  have below (μ : Nat → Nat) (k : Nat) (hk : k < gr.at_ + (contents e).length) :
      copyBytes (ex.ret.drop 0) (value g cd e stop.top) (value g cd e len) μ k = μ k := by
    simp only [copyBytes]
    rw [ite_eq_right (by omega)]
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  unfold putReply at h
  split at h <;> try contradiction
  · rename_i a z0 b o d ts tags
    split at h <;> try contradiction
    rename_i ok
    cases h
    obtain ⟨⟨p0,p1,rfl,rfl⟩,args,hlast,more,tid⟩ := ok
    rw [opcode_eq] at p0 p1
    replace p0 := ex.fetch p0
    replace p1 := ex.fetch p1
    rw [tags] at stack
    obtain ⟨x0,_,eq,h0,s1⟩ := rel_cons stack
    obtain ⟨x1,_,rfl,h1,s2⟩ := rel_cons s1
    obtain ⟨x2,_,rfl,h2,s3⟩ := rel_cons s2
    obtain ⟨x3,_,rfl,h3,s4⟩ := rel_cons s3
    obtain ⟨x4,rest,rfl,h4,s5⟩ := rel_cons s4
    cases h1; cases h3
    obtain ⟨_,vals,_⟩ := pop v args he (st := [x0,x2,x4]) ⟨h0,h2,h4,trivial⟩
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at vals
    obtain ⟨rfl,rfl,rfl,_⟩ := vals
    simp only at eq
    subst eq
    have vlast : value g cd e last = value g cd e stop.top + value g cd e len := by
      rw [sumOf_ok v.given hlast]; exact Nat.mod_eq_of_lt (by omega)
    have vstop : value g cd e stop' = value g cd e stop.top + (value g cd e len + (32 - value g cd e len % 32) % 32) := by
      unfold padded at more
      split at more <;> try contradiction
      rename_i x y nd
      simp only [Bool.and_eq_true,decide_eq_true_eq] at more
      obtain ⟨⟨rfl,lx,ly⟩,hy⟩ := more
      have d : value g cd e stop' = wadd (value g cd e _) (value g cd e y) :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node v.given nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
      rw [d,filled_ok v.given near hy]; exact Nat.mod_eq_of_lt (by omega)
    refine onward (m' := frame ⟨s.pc+1,_,storeWord mem (value g cd e last) 0⟩ own ex.ret) (step_next p0 rfl) ?_
    dsimp only
    split
    · rename_i fits
      have padLen : (Tx.padding (value g cd e len)).length = (32 - value g cd e len % 32) % 32 := List.length_replicate ..
      have low : ∀ k, k < gr.at_ + (contents e).length → storeWord mem (value g cd e last) 0 k = mem k :=
        fun k hk => storeWord_out _ _ _ (.inl (by omega))
      refine onward (m' := frame ⟨s.pc+2,rest,copyBytes (ex.ret.drop 0) (value g cd e stop.top) (value g cd e len) (storeWord mem (value g cd e last) 0)⟩ own ex.ret)
        (by simp only [EVM.step,frame,p1,EVM.execute,EVM.reply_part _ _ 0 _ _ (by omega : 0 + value g cd e len ≤ ex.ret.length)]
            exact ite_eq_left (by omega))
        (next _ own _ ⟨e,⟨hz,fits⟩,rfl⟩ he (filled_state lw tid s5 hm.2.2 fun k hk => by rw [below _ _ (by omega),low _ (by omega)]) (held_on gw hh ?_ ?_
          (fun k hk => (below _ _ (by omega)).trans (low _ (by omega)))))
      · rw [vstop,hstop]
        show _ = gr.at_ + (contents e ++ (replied _ _ ++ Tx.padding _)).length
        rw [List.length_append,List.length_append,length fits,padLen]; omega
      · show bytesAt _ gr.at_ (contents e ++ (replied _ _ ++ Tx.padding _)).length = contents e ++ (replied _ _ ++ Tx.padding _)
        rw [List.length_append,List.length_append,length fits,padLen,← Nat.add_assoc,bytesAt_add,copied _ fits low,← List.append_assoc]
        congr 1
        refine zeros _ _ _ fun i hi => ?_
        simp only [copyBytes,List.drop_zero,Nat.min_eq_left fits]
        rw [ite_eq_right (by omega),storeWord_in _ _ _ (by omega) (by omega)]
        have all : ∀ i : Fin 32, (bytesOf 32 0).getD i.val 0 = 0 := by decide
        exact all ⟨_,by omega⟩
    · rename_i short
      rw [From]
      exact ⟨1,by simp only [segment,EVM.step,frame,p1,EVM.execute,show ¬ (0 + value g cd e len ≤ ex.ret.length) by omega,ite_false]⟩
  · rename_i b o d ts tags
    split at h <;> try contradiction
    rename_i ok
    cases h
    obtain ⟨⟨p0,rfl⟩,args,more,tid⟩ := ok
    rw [opcode_eq] at p0
    replace p0 := ex.fetch p0
    rw [tags] at stack
    obtain ⟨x2,_,eq,h2,s3⟩ := rel_cons stack
    obtain ⟨x3,_,rfl,h3,s4⟩ := rel_cons s3
    obtain ⟨x4,rest,rfl,h4,s5⟩ := rel_cons s4
    cases h3
    obtain ⟨_,vals,_⟩ := pop v args he (st := [x2,x4]) ⟨h2,h4,trivial⟩
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at vals
    obtain ⟨rfl,rfl,_⟩ := vals
    simp only at eq
    subst eq
    have vstop : value g cd e stop' = value g cd e stop.top + value g cd e len := by
      rw [sumOf_ok v.given more]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only
    split
    · rename_i fits
      refine onward (m' := frame ⟨s.pc+1,rest,copyBytes (ex.ret.drop 0) (value g cd e stop.top) (value g cd e len) mem⟩ own ex.ret)
        (by simp only [EVM.step,frame,p0,EVM.execute,EVM.reply_part _ _ 0 _ _ (by omega : 0 + value g cd e len ≤ ex.ret.length)]
            exact ite_eq_left (by omega))
        (next _ own _ ⟨e,⟨hz,fits⟩,rfl⟩ he (filled_state lw tid s5 hm.2.2 fun k hk => below _ _ (by omega)) (held_on gw hh ?_ ?_ (fun k hk => below _ _ (by omega))))
      · rw [vstop,hstop]
        show _ = gr.at_ + (contents e ++ (replied _ _ ++ [])).length
        rw [List.append_nil,List.length_append,length fits]; omega
      · show bytesAt _ gr.at_ (contents e ++ (replied _ _ ++ [])).length = contents e ++ (replied _ _ ++ [])
        rw [List.append_nil,List.length_append,length fits]
        exact copied _ fits fun _ _ => rfl
    · rename_i short
      rw [From]
      exact ⟨1,by simp only [segment,EVM.step,frame,p0,EVM.execute,show ¬ (0 + value g cd e len ≤ ex.ret.length) by omega,ite_false]⟩

/-- MSTORE of node `x` at the end of the region under the one on top. -/
def putUnder (g : Nodes) (w : Witness) (code : List Nat) (base at_ at' x : Nat) (s : CState) : Option CState :=
  let ts := drop 2 s.tags
  if opcode code s.pc = some (ofStock .mstore,s.pc+1) ∧ operands g w s.tags [at_,x] = true ∧
      plus (bare g) at' at_ 32 = true ∧ tidy base ts s.mem = true then
    some ⟨s.pc+1,ts,remember flat s.mem⟩ else none

/-- `e` with `bs` more in the region under the one on top. -/
abbrev layUnder (e : Kernel.Env) (bs : List Nat) : Kernel.Env :=
  refill e (setRegion e.arr 1 (e.arr 1 ++ bs))

theorem putUnder_ok {g w gr top at_ at'} {room room' : Room} {x code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (h : putUnder g w code gr.lit at_ at' x s = some t)
    (small : ∀ e, z e → gr.base 1 + (e.arr 1).length + 32 ≤ gr.keep)
    (next : Going g w gr {top, low := some at', room := room'} code cd ex t (fun e' => ∃ e, z e ∧ e' = layUnder e (bytesOf 32 (value g cd e x))) k) :
    Going g w gr {top, low := some at_, room} code cd ex s z fun e own => k (layUnder e (bytesOf 32 (value g cd e x))) own := by
  intro e own m hz he hm hh
  have bytes := hh.2.read 1 (hh.2.2.2 rfl).1
  obtain ⟨⟨htop,hlow⟩,lies⟩ := hh
  have hlow := hlow _ rfl
  change value g cd e top = _ at htop
  change value g cd e at_ = _ at hlow
  have lo := Nat.le_trans (gr.low 1) (gr.room 1)
  have ro : gr.keep ≤ gr.at_ := gr.room 0
  simp only [putUnder,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args,more,tid⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  have small := small e hz
  have top_ := value_lt gw he cd top
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
  subst eq
  have len : (bytesOf 32 (value g cd e x)).length = 32 := bytesOf_length _ _
  have out (k) (hk : k < gr.base 1 + (e.arr 1).length ∨ gr.keep ≤ k) :
      storeWord mem (value g cd e at_) (value g cd e x) k = mem k := storeWord_out _ _ _ (by rw [hlow]; omega)
  have below : At w.low cd (layUnder e (bytesOf 32 (value g cd e x))) ⟨s.pc+1,drop 2 s.tags,remember flat s.mem⟩
      ⟨s.pc+1,rest,storeWord mem (value g cd e at_) (value g cd e x)⟩ := by
    simp only [tidy,Bool.and_eq_true] at tid
    exact ⟨rfl,flat_stack lw tid.1 hs,beneath_ok tid.2 (fun k hk => out k (.inl (by omega))) (remember_ok (fun t x f h => flat_ok lw f h) hm.2.2)⟩
  refine onward (m' := frame ⟨s.pc+1,rest,storeWord mem (value g cd e at_) (value g cd e x)⟩ own ex.ret) (step_next dec rfl)
    (next _ own _ ⟨e,hz,rfl⟩ he below ⟨⟨(fill_value gw cd e _ _).trans htop,?_⟩,?_⟩)
  · rintro _ ⟨⟩
    refine (fill_value gw cd e _ _).trans ?_
    show _ = gr.base 1 + (e.arr 1 ++ _).length
    rw [plus_ok v.given more,hlow,List.length_append,len]
    exact (Nat.mod_eq_of_lt (show gr.base 1 + (e.arr 1).length + 32 < W by omega) : wadd (gr.base 1 + (e.arr 1).length) 32 = _).trans (Nat.add_assoc ..)
  · refine lies.write (k := 0) (bs := e.arr 1 ++ bytesOf 32 (value g cd e x)) (lies.2.2 rfl) ?_ ?_
      (fun i hi => out i (hi.imp_left fun lt => Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _))) rfl
    · rw [List.length_append,len,← Nat.add_assoc]; exact small
    show bytesAt _ (gr.base 1) (e.arr 1 ++ _).length = e.arr 1 ++ _
    rw [List.length_append,len,bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans bytes
      exact congrArg (· % 256) (out _ (.inl (by omega)))
    · show bytesAt (storeWord mem _ _) _ 32 = _
      rw [← hlow,bytesAt_word,loadWord_store_same,Nat.mod_eq_of_lt (value_lt gw he cd x)]

/-! ### Rules that hand the bytes over -/

/-- Node `i` is where the buffer ends less `n`. -/
def less (c : Ctx) (i stop n : Nat) : Bool :=
  (Nat.beq n 0 && Nat.beq i stop) || match c.node i with
  | some (.op .sub [x,y]) => decide (x = stop ∧ x < i ∧ y < i) && isNum c y n
  | _ => false

theorem less_ok {g cd e i a n} (hc : CtxOk g (bare g)) (h : less (bare g) i a n = true) (le : n ≤ value g cd e a)
    (lt : value g cd e a < W) : value g cd e i = value g cd e a - n := by
  unfold less at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
    rw [Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1]; rfl
  split at h <;> try contradiction
  rename_i x y nd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,lx,ly⟩,hy⟩ := h
  have d : value g cd e i = wsub (value g cd e x) (value g cd e y) :=
    (Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])).trans (by simp [wsub,Op.eval,W,Nat.add_comm])
  rw [d,isNum_ok hc hy]
  unfold wsub
  change (W + value g cd e x - n) % W = _
  rw [show W + value g cd e x - n = (value g cd e x - n) + W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

/-- The words right below the buffer, which go with it. With a selector the
    first four bytes are the end of a word of their own. -/
structure Lead where
  sel : Option Nat := none
  xs : List Nat := []
  deriving Repr, DecidableEq

def Lead.bytes (v : Nat → Nat) (l : Lead) : List Nat :=
  match l.sel with
  | none => wordsBytes (l.xs.map v)
  | some s => callData (v s) (l.xs.map v)

/-- From `off` on, `len` bytes are the words and all of the buffer. -/
def Lead.lies (g : Nodes) (w : Witness) (base stop size : Nat) (s : CState) (l : Lead) (off : Nat) (len : Tag) : Bool :=
  (match l.sel with
    | none => decide (off + 32 * l.xs.length = base) && allBelowB g.length l.xs &&
        checkOuts P (bare w.low) s.mem off (l.xs.map w.atN)
    | some sel => decide (28 ≤ off ∧ off - 28 + 32 * (l.xs.length+1) = base) && allBelowB g.length (sel::l.xs) &&
        checkOuts P (bare w.low) s.mem (off-28) ((sel::l.xs).map w.atN)) &&
    less (bare g) size stop off && wordOperand g w [len] size

theorem Lead.lies_ok {g w base stop} {bs : List Nat} {size s l off len cd e m n} (v : Valid g w) (gw : g.all wordy = true)
    (h : Lead.lies g w base stop size s l off len = true) (he : Bounded e) (hm : At w.low cd e s m)
    (hstop : value g cd e stop = base + bs.length) (hmem : bytesAt m.mem base bs.length = bs) (hn : TagOk P cd.toCall Kernel.noLoops e w.low len n) :
    bytesAt m.mem off n = l.bytes (value g cd e) ++ bs := by
  obtain ⟨sel,xs⟩ := l
  simp only [Lead.lies,Bool.and_eq_true] at h
  obtain ⟨⟨h,hsize⟩,args⟩ := h
  obtain ⟨_,vals,_⟩ := wordOperand_ok v args he (st := [n]) ⟨hn,trivial⟩
  simp only [List.cons.injEq] at vals
  have top := value_lt gw he cd stop
  cases sel with
  | none =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨place,lt⟩,outs⟩ := h
    have words := checkOuts_sound v.low hm.2.2 _ _ outs
    rw [List.length_map,refs v cd e he xs lt] at words
    have vn : n = 32 * xs.length + bs.length := by
      rw [vals.1,less_ok v.given hsize (by omega) top]; omega
    rw [vn,bytesAt_add,bytesAt_words,words,place,hmem]
    rfl
  | some sel =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨big,place⟩,lt⟩,outs⟩ := h
    have words := checkOuts_sound v.low hm.2.2 _ _ outs
    rw [List.length_map,refs v cd e he _ lt] at words
    simp only [List.length_cons,readWords,List.map_cons,List.cons.injEq] at words
    have vn : n = 4 + 32 * xs.length + bs.length := by
      rw [vals.1,less_ok v.given hsize (by omega) top]; omega
    have t := typed_bytes m.mem (off-28) xs.length
    rw [Nat.sub_add_cancel big,words.1,show readWords m.mem (off-28+32) _ = _ from words.2] at t
    rw [vn,bytesAt_add,t,show off + (4 + 32 * xs.length) = base by omega,hmem]
    rfl

/-- Who takes the bytes. RETURN and REVERT end the frame. The hash becomes
    word `j`, and so does the status of a call. With `close` no one does: what
    follows has no use for them. -/
inductive Out where
  | ret
  | revert
  | log (topics : List Nat)
  | hash (j : Nat)
  | ask (q : Ask) (j : Nat)
  | close
  deriving Repr, DecidableEq

def Out.eval (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) (bs : Kernel.Env → List Nat) (o : Out)
    (k : List Nat → Tail) : Tail := fun e s =>
  match o with
  | .ret => output (bs e) s
  | .revert => .reverts (bs e)
  | .log ts => if cd.static then .halts else k ex.ret e (s.emit ⟨ts.map (v e),bs e⟩)
  | .hash j => k ex.ret (bindWord e j (cd.chain.hash (bs e) % W)) s
  | .ask q j => q.eval cd (v e) s (bs e) fun d a s => k d (bindWord e j a) s
  | .close => k ex.ret e s

def Out.binds : Out → List Nat
  | .hash j | .ask _ j => [j]
  | _ => []

/-- It leaves the return buffer as it was. -/
def Out.still : Out → Bool
  | .ask .. => false
  | _ => true

/-- The instruction that takes the bytes, which `lies` finds at an offset and
    of a length. `go` checks what follows it. -/
def Out.check (g : Nodes) (w : Witness) (code : List Nat) (lies : Tag → Tag → Bool) (near : Nat → Bool)
    (s : CState) (go : CState → Bool) (o : Out) : Bool :=
  match o,s.tags with
  | .ret,off :: len :: _ => decide (opcode code s.pc = some (ofStock .ret,s.pc+1)) && lies off len
  | .revert,off :: len :: _ => decide (opcode code s.pc = some (ofStock .revert,s.pc+1)) && lies off len
  | .log topics,off :: len :: ts =>
    decide (opcode code s.pc = some (.log topics.length,s.pc+1)) && lies off len && operands g w ts topics &&
      go ⟨s.pc+1,drop topics.length ts,s.mem⟩
  | .hash j,off :: len :: ts =>
    let r := w.atN j
    decide (opcode code s.pc = some (ofStock .keccak,s.pc+1)) && lies off len &&
      decide ((bare w.low).node r = some (.wvar j)) && fresh w.low j r ts &&
      go ⟨s.pc+1,.is r :: ts,remember (live r) s.mem⟩
  | .ask q j,ts => (dial g w code s.pc ts s.mem q j near lies).any go
  | .close,_ => go s
  | _,_ => false

theorem Out.check_ok {g w lies near code cd} {ex : Extra} {s go o} {bs : Kernel.Env → List Nat} {k : List Nat → Tail} {e own m}
    (v : Valid g w) (h : Out.check g w code lies near s go o = true)
    (small : ∀ i, near i = true → value g cd e i < 2^160) (he : Bounded e) (hm : At w.low cd e s m)
    (there : ∀ off len a n, lies off len = true → TagOk P cd.toCall Kernel.noLoops e w.low off a →
      TagOk P cd.toCall Kernel.noLoops e w.low len n → bytesAt m.mem a n = bs e)
    (next : ∀ d t, go t = true → (o.still = true → d = ex.ret) → ∀ e' own' m', Same o.binds e e' → Bounded e' →
      At w.low cd e' t m' → m'.mem = m.mem → From cd (ex.full code) (frame m' own' d) (k d e' own')) :
    From cd (ex.full code) (frame m own ex.ret) (o.eval (value g cd) cd ex bs k e own) := by
  have stack := hm.2.1
  unfold Out.check at h
  split at h
  · rename_i off len ts tags
    obtain ⟨dec,lies⟩ := Bool.and_eq_true_iff.mp h
    replace dec := ex.fetch ((opcode_eq ..).symm.trans (of_decide_eq_true dec))
    rw [tags] at stack
    obtain ⟨o,_,eq,ho,s1⟩ := rel_cons stack
    obtain ⟨n,_,rfl,hn,_⟩ := rel_cons s1
    show From _ _ _ (output (bs e) own)
    rw [← there _ _ _ _ lies ho hn,output_mem]
    split
    · rename_i whole
      exact ⟨1,step_done (i := .ret) (out := .returns _) (hm.1.symm ▸ dec) (by simp only [execI,eq,whole,ite_true])⟩
    · rename_i part
      exact ⟨1,step_done (i := .ret) (out := .raw _) (hm.1.symm ▸ dec) (by simp only [execI,eq,part,ite_false])⟩
  · rename_i off len ts tags
    obtain ⟨dec,lies⟩ := Bool.and_eq_true_iff.mp h
    replace dec := ex.fetch ((opcode_eq ..).symm.trans (of_decide_eq_true dec))
    rw [tags] at stack
    obtain ⟨o,_,eq,ho,s1⟩ := rel_cons stack
    obtain ⟨n,_,rfl,hn,_⟩ := rel_cons s1
    show From _ _ _ (.reverts (bs e))
    rw [← there _ _ _ _ lies ho hn,From]
    exact ⟨1,step_done (i := .revert) (out := .reverts _) (hm.1.symm ▸ dec) (by simp only [execI,eq])⟩
  · rename_i topics off len ts tags
    simp only [Bool.and_eq_true,decide_eq_true_eq,opcode_eq] at h
    obtain ⟨⟨⟨dec,lies⟩,args⟩,on⟩ := h
    replace dec := ex.fetch dec
    rw [tags] at stack
    obtain ⟨o,_,eq,ho,s1⟩ := rel_cons stack
    obtain ⟨n,_,rfl,hn,s2⟩ := rel_cons s1
    obtain ⟨r,rfl,tail⟩ := pop v args he s2
    have count : topics.length ≤ (topics.map (value g cd e) ++ r).length := by simp
    have taken : (topics.map (value g cd e) ++ r).take topics.length = topics.map (value g cd e) :=
      List.take_left' (List.length_map _)
    have left : (topics.map (value g cd e) ++ r).drop topics.length = r := List.drop_left' (List.length_map _)
    show From _ _ _ (if cd.static then .halts else _)
    rw [← there _ _ _ _ lies ho hn]
    split
    · rename_i yes
      refine ⟨1,?_⟩
      simp only [segment,EVM.step,frame,hm.1,dec,EVM.execute,eq,count,yes,ite_true]
    · rename_i no
      refine onward ?_ (next ex.ret _ on (fun _ => rfl) _ _ ⟨s.pc+1,r,m.mem⟩ (.refl _ _) he ⟨rfl,tail,hm.2.2⟩ rfl)
      simp only [EVM.step,frame,hm.1,dec,EVM.execute,eq,count,taken,left,ite_true,ite_eq_right no]
  · rename_i j off len ts tags
    simp only [Bool.and_eq_true,decide_eq_true_eq,opcode_eq] at h
    obtain ⟨⟨⟨⟨dec,lies⟩,node⟩,fr⟩,on⟩ := h
    replace dec := ex.fetch dec
    rw [tags] at stack
    obtain ⟨o,_,eq,ho,s1⟩ := rel_cons stack
    obtain ⟨n,r,rfl,hn,s2⟩ := rel_cons s1
    have lt : cd.chain.hash (bs e) % W < W := Nat.mod_lt _ (by decide)
    refine onward (m' := frame ⟨s.pc+1,_::r,m.mem⟩ own ex.ret) ?_
      (next ex.ret _ on (fun _ => rfl) _ _ _ (same_bind e j _) (bounded he lt) ⟨rfl,bound v lt node fr s2,rebind_mem fr _ hm.2.2⟩ rfl)
    rw [← there _ _ _ _ lies ho hn]
    simp only [EVM.step,frame,hm.1,dec,EVM.ofStock,EVM.execute,eq]
  · obtain ⟨t,called,on⟩ := Option.any_eq_true _ _ |>.mp h
    refine dial_ok (z := (e = ·)) (M := (· = m.mem)) v called small (fun d e' own' m' r => ?_) rfl he stack fun off len a n lies ho hn =>
      ⟨m.mem,there _ _ _ _ lies ho hn,hm.2.2,rfl,fun r run => ?_⟩
    · obtain ⟨_,rfl,s⟩ := r
      exact next d t on nofun e' own' m' s
    · rwa [← hm.1] at run
  · exact next ex.ret s h (fun _ => rfl) e own m (.refl _ _) he hm rfl
  · contradiction

/-! ### Regions on top of others

A region can start where the one under it ends, or some words past that. Its
start is no literal then, and the words that go before its bytes are written
into that room right before they are handed over, the last of them first. -/

/-- Where a region starts: after `room` words past node `end_` of the one under
    it, or at the literal `base` with none. -/
structure Stand where
  over : Option (Nat × Nat) := none
  /-- The region starts below this. -/
  most : Nat
  /-- The end and origin of each suspended list, nearest first. -/
  parents : List (Nat × Option (Nat × Nat)) := []
  deriving Repr, DecidableEq

def Stand.above (up : Stand) (stop n most : Nat) : Stand :=
  ⟨some (stop,n),most,(stop,up.over) :: up.parents⟩

/-- Node `i` is node `a` and `n` more, which can be nothing. -/
def beyond (c : Ctx) (i a n : Nat) : Bool := (Nat.beq n 0 && Nat.beq i a) || plus c i a n

theorem beyond_ok {g : Nodes} (gw : g.all wordy = true) {cd e i a n} (he : Bounded e) (h : beyond (bare g) i a n = true) :
    value g cd e i = wadd (value g cd e a) n := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
    rw [Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1]
    exact (Nat.mod_eq_of_lt (value_lt gw he cd a)).symm
  · exact plus_ok (bare_ok g) h

/-- Node `i` is node `a` less node `b`. -/
def gap (c : Ctx) (i a b : Nat) : Bool :=
  match c.node i with
  | some (.op .sub [x,y]) => decide (x = a ∧ y = b ∧ x < i ∧ y < i)
  | some (.num n) => match c.node a,c.node b with
    | some (.num x),some (.num y) => Nat.beq (n+y) x
    | _,_ => false
  | _ => false

theorem gap_ok {g cd e i a b} (h : gap (bare g) i a b = true) (le : value g cd e b ≤ value g cd e a) (lt : value g cd e a < W) :
    value g cd e i = value g cd e a - value g cd e b := by
  have hc := bare_ok g
  unfold gap at h
  split at h
  · rename_i x y nd
    obtain ⟨rfl,rfl,lx,ly⟩ := of_decide_eq_true h
    have d : value g cd e i = wsub (value g cd e x) (value g cd e y) :=
      (Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])).trans (by simp [wsub,Op.eval,W,Nat.add_comm])
    rw [d]
    change (W + value g cd e x - value g cd e y) % W = _
    rw [show W + value g cd e x - value g cd e y = (value g cd e x - value g cd e y) + W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · rename_i n nd
    split at h <;> try contradiction
    rename_i x y na nb
    rw [show value g cd e i = n from Kernel.den_num _ _ _ _ _ (ctx_node hc nd),show value g cd e a = x from Kernel.den_num _ _ _ _ _ (ctx_node hc na),
      show value g cd e b = y from Kernel.den_num _ _ _ _ _ (ctx_node hc nb)]
    have := Nat.eq_of_beq_eq_true h
    omega
  · contradiction

/-- The words before the bytes, and in a region on another the nodes where each
    is written and where the first byte is. -/
structure Front where
  lead : Lead := {}
  places : List Nat := []
  off : Nat := 0
  /-- Include the open list before the temporary suffix. -/
  across : Bool := false
  /-- Shallowest frame and number of boundaries crossed by a take. -/
  span : Nat × Nat := (0,0)
  /-- Temporary words in the gap before a live child. -/
  extra : List (Nat × Nat) := []
  deriving Repr, DecidableEq

/-- Concatenate from low to high memory. The graph checks every boundary
    before using these bytes as a single operand. -/
def gathered (a : Nat → List Nat) (k : Nat) : Nat → List Nat
  | 0 => a k
  | n+1 => a (k+(n+1)) ++ gathered a k n

def Stand.frame (up : Stand) (stop : Stop) : Nat → Option (Nat × Option (Nat × Nat))
  | 0 => some (stop.top,up.over)
  | d+1 => up.parents[d]?

def Stand.range (up : Stand) (stop : Stop) (k : Nat) : Nat → Option (Nat × Option (Nat × Nat))
  | 0 => up.frame stop k
  | n+1 => match up.range stop k n, up.frame stop (k+(n+1)) with
    | some (last,some (at_,0)),some (prev,origin) => if prev = at_ then some (last,origin) else none
    | _,_ => none

/-- The words after the selected region, with each new end cursor. -/
def trailing (v : Nat → Nat) : List Nat → List (Nat × Nat) → List Nat
  | bs,[] => bs
  | bs,(x,_)::xs => trailing v (bs ++ bytesOf 32 (v x)) xs

def trailWord (g : Nodes) (w : Witness) (code : List Nat) (base stop stop' x : Nat) (s : CState) : Option CState :=
  let ts := drop 2 s.tags
  if opcode code s.pc = some (ofStock .mstore,s.pc+1) ∧ operands g w s.tags [stop,x] = true ∧
      plus (bare g) stop' stop 32 = true ∧ tidy base ts s.mem = true then
    some ⟨s.pc+1,ts,remember flat s.mem⟩ else none

def trail (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (go : CState → Option CState) :
    List (Nat × Nat) → Nat → CState → Option (Nat × CState)
  | [],last,s => (shut s).map (last,·)
  | (x,last')::xs,last,s => ((trailWord g w code base last last' x s).bind go).bind (trail g w code base go xs last')

/-- A suffix can use at most the gap to the next live frame. -/
def Stand.finish (up : Stand) (stop : Stop) (g : Nodes) (w : Witness) (code : List Nat) (base : Nat)
    (go : CState → Option CState) (f : Front) (last : Nat) (s : CState) : Option (Nat × CState) :=
  if f.extra.isEmpty then some (last,s) else
    match f.span with
    | (k+1,0) => do
      let (_,some (end_,room)) ← up.frame stop k | none
      if end_ = last ∧ f.extra.length ≤ room then trail g w code base go f.extra last s else none
    | _ => none

def Lead.words (l : Lead) : List Nat := l.sel.toList ++ l.xs

/-- MSTORE of node `x` at node `p`, which lies in the room. -/
def putFront (g : Nodes) (w : Witness) (code : List Nat) (base p x cap : Nat) (s : CState) : Option CState :=
  let ts := drop 2 s.tags
  let pc := PackedCall.boundedPc code s.pc 1 cap
  if opcode code pc = some (ofStock .mstore,pc+1) ∧ operands g w s.tags [p,x] = true ∧ tidy base ts s.mem = true then
    some ⟨pc+1,ts,remember flat s.mem⟩ else none

/-- The words before the bytes, the last one first. `c` words of the room are
    free, and `go` is the code from one write to the next. -/
def fronts (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (go : CState → Option CState) (o cap : Nat) :
    Nat → List (Nat × Nat) → CState → Option CState
  | _,[],s => some s
  | c+1,(x,p)::l,s => cond (beyond (bare g) p o (32*c)) (((putFront g w code base p x cap s).bind go).bind (fronts g w code base go o cap c l)) none
  | 0,_::_,_ => none

/-- `bs` with the words of `l` before it. -/
def faced (v : Nat → Nat) (l : List (Nat × Nat)) (bs : List Nat) : List Nat := l.foldl (fun a p => bytesOf 32 (v p.1) ++ a) bs

private theorem faced_words (v : Nat → Nat) (bs : List Nat) : ∀ xs ps : List Nat, xs.length = ps.length →
    faced v (xs.zip ps).reverse bs = wordsBytes (xs.map v) ++ bs := by
  intro xs ps len
  rw [faced,List.foldl_reverse]
  induction xs generalizing ps with
  | nil => rfl
  | cons x xs ih =>
    cases ps with
    | nil => cases len
    | cons p ps =>
      show bytesOf 32 (v x) ++ List.foldr _ bs (xs.zip ps) = (bytesOf 32 (v x) ++ wordsBytes (xs.map v)) ++ bs
      rw [ih ps (Nat.succ.inj len),List.append_assoc]

theorem fronts_ok {g w code cd} {ex : Extra} {go : CState → Option CState} {o cap} {stop : Stop} {t} {R : Own → Run} (v : Valid g w)
    (gw : g.all wordy = true) (lw : w.low.all wordy = true) {gr : Regions}
    (way : ∀ {gr' : Regions} {s t} {stop : Stop} {z k}, gr'.lit = gr.lit → go s = some t → Going g w gr' stop code cd ex t z k → Going g w gr' stop code cd ex s z k) :
    ∀ l c s (e : Kernel.Env) own m, fronts g w code gr.lit go o cap c l s = some t → Bounded e → At w.low cd e s m →
      value g cd e o = gr.keep → gr.keep + 32*c ≤ cap → Held g cd (gr.withPrefix c) stop e m.mem →
      (∀ own m', l.length ≤ c → At w.low cd (lay e (faced (value g cd e) l (contents e))) t m' →
        Held g cd (gr.withPrefix (c-l.length)) stop (lay e (faced (value g cd e) l (contents e))) m'.mem →
        From cd (ex.full code) (frame m' own ex.ret) (R own)) →
      From cd (ex.full code) (frame m own ex.ret) (R own)
  | [],c,s,e,own,m,h,he,hm,_,_,hh,next => by
    simp only [fronts,Option.some.injEq] at h
    subst h
    have same : lay e (faced (value g cd e) [] (contents e)) = e := lay_self e
    rw [same] at next
    exact next own m (Nat.zero_le _) hm hh
  | (x,p)::l,0,s,e,own,m,h,he,hm,ho,limit,hh,next => by cases h
  | (x,p)::l,c+1,s,e,own,m,h,he,hm,ho,limit,hh,next => by
    obtain ⟨here,h⟩ := of_cond h
    obtain ⟨u,h,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',hput,hgo⟩ := Option.bind_eq_some_iff.mp h
    simp only [putFront,opcode_eq] at hput
    split at hput <;> try contradiction
    rename_i ok
    cases hput
    obtain ⟨dec,args,tid⟩ := ok
    replace dec := ex.fetch dec
    obtain ⟨r,eq,hs⟩ := pop v args he hm.2.1
    have ⟨⟨hstop,_⟩,hmem,_⟩ := hh
    have top := value_lt gw he cd stop.top
    change value g cd e stop.top = gr.keep + 32*(c+1) + (contents e).length at hstop
    have hp : value g cd e p = gr.keep + 32*c := by
      rw [beyond_ok gw he here,ho]; exact Nat.mod_eq_of_lt (show gr.keep + 32*c < W by omega)
    have le := gr.first_le
    obtain ⟨pc,st,mem⟩ := m
    have hpc : pc = s.pc := hm.1
    subst hpc
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
    subst eq
    have len : (bytesOf 32 (value g cd e x)).length = 32 := bytesOf_length _ _
    refine PackedCall.boundedPc_ok (slot := 1) ex rfl (by rw [hp]; omega : value g cd e p ≤ cap) ?_
    refine onward (m' := frame ⟨PackedCall.boundedPc code s.pc 1 cap + 1,r,storeWord mem (value g cd e p) (value g cd e x)⟩ own ex.ret) (step_next dec rfl) ?_
    let bs := bytesOf 32 (value g cd e x) ++ contents e
    let e1 := lay e bs
    have vals : value g cd e1 = value g cd e := funext fun i => fill_value gw cd e _ i
    refine way (gr' := gr.withPrefix c) (stop := stop) (z := (e1 = ·)) (k := fun _ => R) rfl hgo ?_ e1 own _ rfl he
      (filled_state lw tid hs hm.2.2 fun k hk => storeWord_out _ _ _ (.inl (by rw [hp]; omega))) ⟨⟨?_,?_⟩,?_,?_,?_⟩
    · rintro _ own' m' rfl _ hm' hh'
      have go := fronts_ok (R := R) v gw lw way l c u e1 own' m' rest he hm' (by rw [vals]; exact ho) (by omega) hh'
      rw [vals] at go
      refine go fun own2 m2 le hm2 hh2 => next own2 m2 (Nat.succ_le_succ le) hm2 ?_
      rw [List.length_cons,Nat.add_sub_add_right]
      exact hh2
    · rw [vals,hstop]
      show _ = gr.keep + 32*c + bs.length
      rw [List.length_append,len]; omega
    · exact fun l is => (congrFun vals _).trans (hh.1.2 l is)
    · show bytesAt _ (gr.keep+32*c) bs.length = bs
      rw [List.length_append,len,bytesAt_add,← hp]
      congr 1
      · rw [bytesAt_word,loadWord_store_same,Nat.mod_eq_of_lt (value_lt gw he cd x)]
      · refine Eq.trans ?_ hmem
        rw [hp]
        show bytesAt _ _ _ = bytesAt mem (gr.keep+32*(c+1)) _
        rw [show gr.keep+32*c+32 = gr.keep+32*(c+1) by omega]
        exact bytesAt_congr _ _ _ fun i _ => congrArg (· % 256) (storeWord_out _ _ _ (.inr (by omega)))
    · exact hh.2.2.1.keep fun k _ hk => storeWord_out _ _ _ (.inl (by rw [hp]; exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)))
    · exact hh.2.2.2

/-- Hands a region over: the words of `f` and then its bytes, `size` in all,
    to `o`. `next` checks what follows, where the region can still be open. -/
def Front.hand (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (go : CState → Option CState) (over : Option (Nat × Nat))
    (cap : Nat) (f : Front) (stop size : Nat) (near : Nat → Bool) (o : Out) (next : CState → Bool) (s : CState) : Bool :=
  let after := fun r => (shut r).any next
  -- Closing discards the frame without presenting an offset or length.
  if o = .close then after s else
  match over with
  | none => f.places.isEmpty && o.check g w code (atLit (f.lead.lies g w base stop size s)) near s after
  | some (end_,n) =>
    let ws := f.lead.words
    decide (ws.length = f.places.length ∧ ws.length ≤ n) && allBelowB g.length ws &&
      beyond (bare g) f.off end_ (32*(n-ws.length) + (if f.lead.sel.isSome then 28 else 0)) && gap (bare g) size stop f.off &&
      (fronts g w code base go end_ cap n (ws.zip f.places).reverse s).any fun t =>
        o.check g w code (fun a l => operands g w [a,l] [f.off,size]) near t after

/-- A slice starting in a suspended region cannot write a prefix in
    another live frame. Only the literal base uses a prefix here. -/
def Front.sliceAt (g : Nodes) (w : Witness) (base last size : Nat) (s : CState)
    (f : Front) : Option (Nat × Nat) → Tag → Tag → Bool
  | none => atLit (f.lead.lies g w base last size s)
  | some (o,n) => fun a l => decide (f.lead = {}) && beyond (bare g) f.off o (32*n) &&
      gap (bare g) size last f.off && operands g w [a,l] [f.off,size]

/-- What a check knows of the ground of the region on top. -/
def Stand.Top (up : Stand) (g : Nodes) (cd : TxCall) (gr : Regions) (e : Kernel.Env) : Prop :=
  match up.over with
  | none => gr.lit = gr.at_
  | some (o,n) => value g cd e o = gr.keep ∧ gr = gr.withPrefix n

/-- The end of every indexed frame is still given by its node. The start
    is either the literal base or an offset from an earlier end. -/
def Stand.Fits (up : Stand) (g : Nodes) (cd : TxCall) (gr : Regions) (e : Kernel.Env) : Prop :=
  up.Top g cd gr e ∧ ∀ k pair, up.parents[k]? = some pair →
    k < gr.below ∧ gr.edit (k+1) = true ∧ (∃ bs, gr.saved (k+1) = some bs ∧ value g cd e pair.1 = gr.base (k+1) + bs.length) ∧
    match pair.2 with
    | none => gr.lit = gr.base (k+1)
    | some (o,n) => value g cd e o + 32*n = gr.base (k+1)

/-- The bytes and a selector's word before them, without the 28 zeros. -/
private theorem faced_lead (v : Nat → Nat) (l : Lead) (bs : List Nat) :
    (wordsBytes (l.words.map v) ++ bs).drop (if l.sel.isSome then 28 else 0) = l.bytes v ++ bs := by
  obtain ⟨sel,xs⟩ := l
  cases sel with
  | none => rfl
  | some s =>
    show ((bytesOf 32 (v s) ++ wordsBytes (xs.map v)) ++ bs).drop 28 = (bytesOf 4 (v s) ++ wordsBytes (xs.map v)) ++ bs
    rw [show bytesOf 32 (v s) = _ from bytesOf_split 28 4 (v s),List.append_assoc,List.append_assoc,List.append_assoc]
    exact List.drop_left' (bytesOf_length _ _)

private theorem Out.eval_fill {g : Nodes} (gw : g.all wordy = true) (cd : TxCall) (ex : Extra) (f : Lead) (o : Out) (k : List Nat → Tail)
    (e : Kernel.Env) (bs : List Nat) (s : Own) :
    o.eval (value g cd) cd ex (fun e' => f.bytes (value g cd e') ++ contents e) (fun d e' => k d (lay e' (contents e))) (lay e bs) s =
      o.eval (value g cd) cd ex (fun e' => f.bytes (value g cd e') ++ contents e') k e s := by
  have vals : value g cd (lay e bs) = value g cd e := funext fun i => fill_value gw cd e _ i
  have back (e' : Kernel.Env) (h : e'.arr = e.arr) : lay (refill e' (topped bs (unders e))) (contents e) = e' := by
    refine Eq.trans ?_ (lay_self e')
    show refill e' (topped (e.arr 0) fun k => e.arr (k+1)) = refill e' (topped (e'.arr 0) fun k => e'.arr (k+1))
    rw [h]
  cases o <;> simp only [Out.eval,vals]
  · rw [back e rfl]
  · exact congrFun (congrArg (k ex.ret) (back (bindWord e _ _) rfl)) s
  · congr 1
    funext d a s
    exact congrFun (congrArg (k d) (back (bindWord e _ a) rfl)) s
  · rw [back e rfl]

theorem hand_ok {g w code cd} {ex : Extra} {go : CState → Option CState} {over f} {stop : Stop} {size near o next s z} {k : List Nat → Tail}
    (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true) {gr : Regions} {most}
    (way : ∀ {gr' : Regions} {s t} {stop : Stop} {z k}, gr'.lit = gr.lit → go s = some t → Going g w gr' stop code cd ex t z k → Going g w gr' stop code cd ex s z k)
    (h : Front.hand g w code gr.lit go over most f stop.top size near o next s = true)
    (limit : gr.at_ ≤ most)
    (fit : ∀ e, z e → (∀ i, near i = true → value g cd e i < 2^160) ∧ Stand.Top ⟨over,most,[]⟩ g cd gr e)
    (then_ : ∀ d t, next t = true → (o.still = true → d = ex.ret) → ∀ e own m, Reach o.binds (fun e => z e ∧ Placed g cd gr stop e) e → Bounded e → (∀ a, At w.low cd (refill e a) t m) →
      Lies gr stop.low e m.mem → From cd (ex.full code) (frame m own d) (k d e own)) :
    Going g w gr stop code cd ex s z (o.eval (value g cd) cd ex (fun e => f.lead.bytes (value g cd e) ++ contents e) k) := by
  intro e own m hz he hm hh
  obtain ⟨small,fits⟩ := fit e hz
  have arr {e'} (s : Same o.binds e e') : e'.arr = e.arr := by obtain ⟨_,rfl,_⟩ := s; rfl
  unfold Front.hand at h
  dsimp only at h
  split at h
  · subst o
    obtain ⟨t,ht,hn⟩ := Option.any_eq_true _ _ |>.mp h
    obtain ⟨ts,ht⟩ := of_cond ht
    cases ht
    refine then_ ex.ret _ hn (fun _ => rfl) e own m ⟨e,⟨hz,hh.1⟩,.refl _ _⟩ he
      (fun a => ⟨hm.1,flat_stack lw ts hm.2.1,?_⟩) hh.2
    exact remember_ok (fun t x f h => flat_ok lw f h) hm.2.2
  split at h
  · obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp h
    refine Out.check_ok v h small he hm (fun off len a n lies ho hn => ?_) fun d t hn st e' own' m' s h' hm' mem => ?_
    · cases off <;> try contradiction
      cases ho
      rw [fits] at lies
      exact Lead.lies_ok v gw lies he hm hh.1.1 hh.2.1 hn
    · obtain ⟨u,hu,hn⟩ := Option.any_eq_true _ _ |>.mp hn
      obtain ⟨ts,hu⟩ := of_cond hu
      cases hu
      refine then_ d _ hn st e' own' m' ⟨e,⟨hz,hh.1⟩,s⟩ h' (fun a => ⟨hm'.1,flat_stack lw ts hm'.2.1,?_⟩) ?_
      · exact remember_ok (fun t x f h => flat_ok lw f h) hm'.2.2
      · rw [Lies,contents,arr s,mem]; exact hh.2
  · rename_i end_ n
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨len,le⟩,below⟩,hoff⟩,hsize⟩,h⟩ := h
    obtain ⟨t,hf,h⟩ := Option.any_eq_true _ _ |>.mp h
    obtain ⟨ho,same⟩ := fits
    have count : ((f.lead.words.zip f.places).reverse).length = f.lead.words.length := by
      rw [List.length_reverse,List.length_zip,← len,Nat.min_self]
    refine fronts_ok (R := o.eval (value g cd) cd ex (fun e => f.lead.bytes (value g cd e) ++ contents e) k e) v gw lw way _ _ _ e own m hf he hm ho
      (by rw [same] at limit; exact limit) (by rw [← same]; exact hh) fun own1 m1 _ hm1 hh1 => ?_
    rw [faced_words _ _ _ _ len] at hm1 hh1
    rw [count] at hh1
    generalize hbs : wordsBytes (f.lead.words.map (value g cd e)) ++ contents e = bs at hm1 hh1
    rw [← Out.eval_fill gw cd ex f.lead o k e bs]
    have vals (i) : value g cd (lay e bs) i = value g cd e i := fill_value gw cd e _ i
    have he1 : Bounded (lay e bs) := he
    have skip : (if f.lead.sel.isSome then 28 else 0) ≤ bs.length := by
      rw [← hbs]
      obtain ⟨⟨sel,xs⟩,_,_,_⟩ := f
      cases sel with
      | none => exact Nat.zero_le _
      | some s =>
        show 28 ≤ ((bytesOf 32 _ ++ wordsBytes _) ++ _).length
        rw [List.length_append,List.length_append,bytesOf_length]; omega
    generalize hc : (if f.lead.sel.isSome then 28 else 0) = c at *
    obtain ⟨⟨hstop,_⟩,hmem,under,lower⟩ := hh1
    have top := value_lt gw he cd stop.top
    rw [vals] at hstop
    change value g cd e stop.top = gr.keep + 32*(n-f.lead.words.length) + bs.length at hstop
    have voff : value g cd e f.off = gr.keep + 32*(n-f.lead.words.length) + c := by
      rw [beyond_ok gw he hoff,ho]
      exact (Nat.mod_eq_of_lt (show gr.keep + (32*(n-f.lead.words.length) + c) < W by omega)).trans (Nat.add_assoc ..).symm
    have vsize : value g cd e size = bs.length - c := by
      rw [gap_ok hsize (by omega) top]; omega
    have cut : bytesAt m1.mem (gr.keep + 32*(n-f.lead.words.length) + c) (bs.length - c) = bs.drop c := by
      have all : bytesAt m1.mem (gr.keep + 32*(n-f.lead.words.length)) (c + (bs.length - c)) = bs := by
        rw [show c + (bs.length - c) = bs.length by omega]; exact hmem
      rw [bytesAt_add] at all
      exact ((congrArg (List.drop c) all).symm.trans (List.drop_left' (bytesAt_length _ _ _))).symm
    refine Out.check_ok v h (fun i hi => by rw [vals]; exact small i hi) he1 hm1 (fun off len' a n' lies ha hn => ?_)
      fun d t hn st e' own' m' s h' hm' mem => ?_
    · obtain ⟨_,is,_⟩ := pop v lies he1 (st := [a,n']) ⟨ha,hn,trivial⟩
      simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq,vals] at is
      rw [is.1,is.2.1,voff,vsize,cut,show value g cd (lay e bs) = value g cd e from funext vals,← hbs,← hc]
      exact faced_lead _ _ _
    · obtain ⟨u,hu,hn⟩ := Option.any_eq_true _ _ |>.mp hn
      obtain ⟨ts,hu⟩ := of_cond hu
      cases hu
      have was : e'.arr = topped bs (unders e) := by obtain ⟨_,rfl,_⟩ := s; rfl
      have s2 : Same o.binds e (lay e' (contents e)) := by
        have := same_refill s e.arr
        rwa [show lay e' (contents e) = refill e' e.arr by rw [← lay_self (refill e' e.arr)]; show refill e' (topped _ fun k => e'.arr (k+1)) = _; rw [was]; rfl]
      have any (a) : At w.low cd (refill e' a) {t with mem := remember flat t.mem} m' :=
        ⟨hm'.1,flat_stack lw ts hm'.2.1,remember_ok (fun t x f h => flat_ok lw f h) hm'.2.2⟩
      refine then_ d _ hn st (lay e' (contents e)) own' m' ⟨e,⟨hz,hh.1⟩,s2⟩ h' any ?_
      · rw [Lies,contents,arr s2,mem]
        refine ⟨?_,under,lower⟩
        have split : bytesAt m1.mem (gr.keep + 32*(n-f.lead.words.length)) (32*f.lead.words.length + (contents e).length) = bs := by
          have len : bs.length = 32*f.lead.words.length + (contents e).length := by
            rw [← hbs,List.length_append,wordsBytes_length,List.length_map]
          rw [← len]; exact hmem
        rw [bytesAt_add,← hbs] at split
        have tail := List.append_inj_right' split (bytesAt_length _ _ _)
        rw [same]
        show bytesAt m1.mem (gr.keep + 32*n) _ = _
        rw [show gr.keep + 32*n = gr.keep + 32*(n-f.lead.words.length) + 32*f.lead.words.length by omega]
        exact tail

/-! ### A loop that adds a word each turn -/

/-- `iterate` with the bytes that the turns before left, in the region on top
    and in those under it. -/
def grow (turn : Nat → List Nat → List Nat → (Nat → List Nat) → (List Nat → List Nat → (Nat → List Nat) → Own → Run) → Own → Run)
    (fin : List Nat → List Nat → (Nat → List Nat) → Own → Run) (n : Nat) : Nat → List Nat → List Nat → (Nat → List Nat) → Own → Run
  | 0, xs, bs, us => fin xs bs us
  | r+1, xs, bs, us => turn (n - min (r+1) n) xs bs us (grow turn fin n r)

/-- A turn goes on in one of two ways: to `rest` with its index in place of the
    count, or to the next one. -/
def Head.evalB (h : Head) (v : Kernel.Env → Nat → Nat) (body : Tail → Tail → Tail) (rest : Tail) : Tail := fun e =>
  grow (fun m ys bs us k => body (fun e' => rest (refill (h.env e m (h.js.map e'.word)) (topped (contents e') (unders e'))))
      (fun e' => k (h.js.map e'.word) (contents e') (unders e')) (refill (h.env e m ys) (topped bs us)))
    (fun ys bs us => rest (refill (h.env e (v e h.count) ys) (topped bs us))) (v e h.count) (v e h.count) (h.xs.map (v e)) (contents e) (unders e)

/-- The environments that turns lead to: words of `ids` bound again, and other
    bytes in the buffer. -/
def ReachB (ids : List Nat) (z : Kernel.Env → Prop) (e' : Kernel.Env) : Prop :=
  ∃ e a, z e ∧ Same ids (refill e a) e'

theorem same_lay {ids e e'} (h : Same ids e e') (bs : List Nat) : Same ids (lay e bs) (lay e' bs) := by
  have arr : e'.arr = e.arr := by obtain ⟨_,rfl,_⟩ := h; rfl
  show Same ids (refill e _) (refill e' (topped bs fun k => e'.arr (k+1)))
  rw [arr]; exact same_refill h _

theorem same_arr {ids e a e'} (h : Same ids (refill e a) e') : e'.arr = a := by
  obtain ⟨f,rfl,_⟩ := h; rfl

/-- The arrays of `e`, the one on top apart. -/
theorem unders_same {e e' : Kernel.Env} (h : e.arr = e'.arr) : unders e = unders e' := congrArg (fun a k => a (k+1)) h
theorem topped_self (e : Kernel.Env) : topped (contents e) (unders e) = e.arr := funext fun k => by cases k <;> rfl

private theorem mem_of {x : Nat} : ∀ {xs : List Nat}, elem x xs = true → x ∈ xs
  | [],h => by cases h
  | y::ys,h => by
    unfold elem at h
    split at h
    · subst x; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of h)

/-- At the head the buffer ends `32 * i` past `start`, a node that no turn
    changes, and after a turn one word later. -/
def paced (g : Nodes) (h : Head) (body : List Nat) (start at_ last : Nat) : Bool :=
  (match (bare g).node at_ with
    | some (.op .add [o,p]) => decide (p = start ∧ o < at_ ∧ p < at_) && (match (bare g).node o with
      | some (.op .shl [f,i]) => decide (i = h.i ∧ f < o ∧ i < o) && isNum (bare g) f 5
      | _ => false)
    | _ => false) && plus (bare g) last at_ 32 && (g.take (start+1)).all (avoids (h.ids ++ body))

private theorem paced_ok {g h body start at_ last} (ok : paced g h body start at_ last = true) (cd : TxCall) (e : Kernel.Env) :
    value g cd e at_ = wadd (wshl 5 (value g cd e h.i)) (value g cd e start) ∧
    value g cd e last = wadd (value g cd e at_) 32 ∧ (g.take (start+1)).all (avoids (h.ids ++ body)) = true := by
  have hc := bare_ok g
  simp only [paced,Bool.and_eq_true] at ok
  obtain ⟨⟨ok,more⟩,free⟩ := ok
  refine ⟨?_,plus_ok hc more,free⟩
  split at ok <;> try contradiction
  rename_i o p nd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,lo,lp⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i f i no
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,lf,li⟩,hf⟩ := ok
  have da : value g cd e at_ = wadd (value g cd e o) (value g cd e p) :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lo,lp,trivial⟩ : allBelow _ [_,_])
  have d : value g cd e o = Tarn.Op.shl.eval [value g cd e f,value g cd e h.i] :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc no) (⟨lf,li,trivial⟩ : allBelow _ [_,_])
  rw [da,d,isNum_ok hc hf]
  rfl

/-- What says where the region ends at the head of each turn. -/
inductive Pace where
  /-- A turn adds one word, and the region ends at node `last` after it. -/
  | words (last : Nat)
  /-- The end is a word that the loop carries, or the same node all along where
      the turns leave the region as it was. A turn adds `room` bytes at most. -/
  | bytes (room : Nat)
  deriving Repr, DecidableEq

def Pace.room : Pace → Nat
  | .words _ => 32
  | .bytes n => n

/-- The node where the region ends after a turn. -/
def Pace.last (at_ : Nat) : Pace → Nat
  | .words l => l
  | .bytes _ => at_

/-- The end does not follow from the index, which can then be any word. -/
def Pace.free : Pace → Bool
  | .words _ => false
  | .bytes _ => true

/-- `x` goes with `y`. -/
def paired (xs ys : List Nat) (x y : Nat) : Bool := (xs.zip ys).any fun p => Nat.beq p.1 x && Nat.beq p.2 y

private theorem paired_mem {xs ys x y} (h : paired xs ys x y = true) : (x,y) ∈ xs.zip ys := by
  obtain ⟨p,m,h⟩ := List.any_eq_true.mp h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  rwa [← Nat.eq_of_beq_eq_true h1,← Nat.eq_of_beq_eq_true h2]

/-- `x` in a turn: the word that the loop carries it in, or `x` itself. -/
def Head.heir (h : Head) (x : Nat) : Nat := (((h.xs.zip h.js).find? (Nat.beq x ·.1)).map (·.2)).getD x

/-- A region ends at node `x` before a loop and at `y` at each head: a word that
    the loop carries, or the same node. -/
def Head.heeds (g : Nodes) (h : Head) (body : List Nat) (x y : Nat) : Bool :=
  paired h.js h.xs y x || (Nat.beq x y && (g.take (x+1)).all (avoids (h.ids ++ body)))

/-- As `Pace.ok`. -/
private theorem heeds_ok {g h body x y cd e} (ok : Head.heeds g h body x y = true) (gw : g.all wordy = true)
    (vars : ∀ j ∈ h.ids, ∀ e, value g cd e j = e.word j) (nd : h.ids.Nodup) (len : h.js.length = h.xs.length) (he : Bounded e) :
    (∀ a, value g cd (refill (h.env e 0 (h.xs.map (value g cd e))) a) y = value g cd e x) ∧
    (∀ e1 e2 a1 a2, Same (h.ids ++ body) (refill e a1) e1 → Same (h.ids ++ body) (refill e a2) e2 → (∀ j ∈ h.js, e2.word j = e1.word j) →
      value g cd e2 y = value g cd e1 y) := by
  rcases Bool.or_eq_true_iff.mp ok with m | m
  · have m := paired_mem m
    have mem : y ∈ h.js := (List.of_mem_zip m).1
    have word (e') := vars y (List.mem_cons_of_mem _ mem) e'
    refine ⟨fun bs => ?_,fun e1 e2 _ _ _ _ js => ?_⟩
    · rw [word]
      have := carried (bindWord e h.i 0) h.js (h.xs.map (value g cd e)) (List.nodup_cons.mp nd).2 (by simpa using len) (y,value g cd e x) (by
        rw [List.zip_map_right]; exact List.mem_map.mpr ⟨_,m,rfl⟩)
      exact this.trans (Nat.mod_eq_of_lt (value_lt gw he cd _))
    · rw [word,word]; exact js _ mem
  · obtain ⟨is,free⟩ := Bool.and_eq_true_iff.mp m
    cases Nat.eq_of_beq_eq_true is
    have keep {e' a} (s : Same (h.ids ++ body) (refill e a) e') : value g cd e' x = value g cd e x := by
      rw [steady free (Nat.lt_succ_self _) s,fill_value gw]
    refine ⟨fun a => keep (a := a) (same_refill ?_ a),fun e1 e2 _ _ s1 s2 _ => (keep s2).trans (keep s1).symm⟩
    exact ((same_bind e h.i 0).trans (same_carry _ h.js _) (by simp) (fun _ h => List.mem_cons_of_mem _ h)).trans (.refl [] _)
      (fun j hj => List.mem_append_left _ hj) (by simp)

def Pace.holds (g : Nodes) (h : Head) (body : List Nat) (start at_ : Nat) : Pace → Bool
  | .words last => paced g h body start at_ last
  | .bytes _ => h.heeds g body start at_

/-- Where the region ends at the first head, at two states of one turn and at
    the head after it. -/
private theorem Pace.ok {g h body start at_ cd e} (p : Pace) (ok : p.holds g h body start at_ = true) (gw : g.all wordy = true)
    (vars : ∀ j ∈ h.ids, ∀ e, value g cd e j = e.word j) (nd : h.ids.Nodup) (len : h.js.length = h.xs.length) (he : Bounded e) :
    (∀ a, value g cd (refill (h.env e 0 (h.xs.map (value g cd e))) a) at_ = value g cd e start) ∧
    (∀ e1 e2 a1 a2, Same (h.ids ++ body) (refill e a1) e1 → Same (h.ids ++ body) (refill e a2) e2 → (∀ j ∈ h.js, e2.word j = e1.word j) →
      (e2.word h.i = e1.word h.i → value g cd e2 at_ = value g cd e1 at_) ∧
      (∀ m, p.free = true ∨ m < 2^160 → e1.word h.i = m → e2.word h.i = m+1 → value g cd e2 at_ = value g cd e1 (p.last at_))) := by
  obtain ⟨ni,njs⟩ := List.nodup_cons.mp nd
  have first (m ys) : (h.env e m ys).word h.i = m := ((same_carry _ h.js ys).word ni).trans (bound_at _ _ _)
  have envSame (m ys) : Same h.ids e (h.env e m ys) :=
    (same_bind e h.i m).trans (same_carry _ h.js ys) (by simp [Head.ids]) (fun _ h => List.mem_cons_of_mem _ h)
  cases p with
  | bytes n =>
    obtain ⟨first,on⟩ := heeds_ok (cd := cd) ok gw vars nd len he
    exact ⟨first,fun e1 e2 a1 a2 s1 s2 js => ⟨fun _ => on e1 e2 a1 a2 s1 s2 js,fun _ _ _ _ => on e1 e2 a1 a2 s1 s2 js⟩⟩
  | words last =>
    have at' {e' a} (s : Same (h.ids ++ body) (refill e a) e') : value g cd e' at_ = wadd (wshl 5 (e'.word h.i)) (value g cd e start) := by
      rw [(paced_ok ok cd e').1,vars h.i (List.mem_cons_self ..),steady (paced_ok ok cd e).2.2 (Nat.lt_succ_self _) s,fill_value gw]
    have shl {m} (hm : m ≤ 2^160) : wshl 5 m = 32*m := by
      show (if 5 < 256 then m * 2^5 % W else 0) = _
      have big : 2^166 < W := by decide
      rw [ite_eq_left (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
    refine ⟨fun bs => ?_,fun e1 e2 _ _ s1 s2 _ => ⟨fun i => ?_,fun m lt i1 i2 => ?_⟩⟩
    · rw [at' (a := bs) ((same_refill (envSame 0 _) bs).trans (.refl [] _) (fun j hj => List.mem_append_left _ hj) (by simp))]
      rw [show (refill (h.env e 0 (h.xs.map (value g cd e))) bs).word h.i = 0 from first _ _,shl (by omega)]
      show (0 + _) % W = _
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (value_lt gw he cd _)
    · rw [at' s1,at' s2,i]
    · have lt : m < 2^160 := lt.resolve_left nofun
      show _ = value g cd e1 last
      rw [(paced_ok ok cd e1).2.1,at' s1,at' s2,i1,i2,shl (by omega),shl (by omega)]
      show (32*(m+1) + _) % W = ((32*m + _) % W + 32) % W
      rw [Nat.mod_add_mod]
      congr 1; omega

/-- Both have a region under the one on top, and `f` holds of its ends, or none
    has one. -/
def heirs (f : Nat → Nat → Bool) : Option Nat → Option Nat → Bool
  | none,none => true
  | some x,some y => f x y
  | _,_ => false

private theorem heirs_ok {f} : ∀ {a b : Option Nat}, heirs f a b = true →
    a.isSome = b.isSome ∧ ∀ y, b = some y → ∃ x, a = some x ∧ f x y = true
  | none,none,_ => ⟨rfl,nofun⟩
  | some x,some _,h => ⟨rfl,fun _ is => ⟨x,rfl,by cases is; exact h⟩⟩
  | none,some _,h | some _,none,h => by cases h

/-- The nodes at which the regions end after a turn of `pace`. -/
def Stop.after (stop : Stop) (pace : Pace) : Stop := {stop with top := pace.last stop.top}

/-- Where the regions end at the head of each turn, and where they do before
    the loop. -/
def Stop.leads (start at_ : Stop) (g : Nodes) (h : Head) (body : List Nat) (pace : Pace) : Bool :=
  pace.holds g h body start.top at_.top && heirs (h.heeds g body) start.low at_.low

/-- State `b`, right after a loop, says nothing of what a turn binds but for
    the words `js` that it carries. -/
def settles (w : Witness) (js ids : List Nat) (b : CState) : Bool :=
  let n := (w.low.takeWhile (avoids (ids.filter (!elem · js)))).length
  b.tags.all (lasting n) && keeps n b.mem b.mem

theorem lasting_stack {g : Nodes} {n ids cd e e'} (free : (g.take n).all (avoids ids) = true) (s : Same ids e e') :
    ∀ {ts st}, ts.all (lasting n) = true → Stack g cd e ts st → Stack g cd e' ts st
  | [],[],_,_ => trivial
  | [],_::_,_,h => by cases h
  | _::_,[],_,h => by cases h
  | t::_,_::_,f,h => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp f
    refine ⟨?_,lasting_stack free s b h.2⟩
    have hx := h.1
    cases t <;> simp only [lasting] at a <;> try contradiction
    · exact hx
    · exact ⟨hx.1.trans (steady free (Nat.blt_eq.mp a) s).symm,hx.2⟩
    · exact ⟨hx.1.trans (steady free (Nat.blt_eq.mp a) s).symm,hx.2⟩
    · exact hx

private theorem settles_ok {w : Witness} {js ids b cd e e' m} (h : settles w js ids b = true)
    (s : Same (ids.filter (!elem · js)) e e') (hm : At w.low cd e b m) : At w.low cd e' b m := by
  obtain ⟨tags,mem⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨hm.1,lasting_stack (taken _ _) s tags hm.2.1,keeps_again mem (taken _ _) s hm.2.2⟩

private theorem test_le {g w} {h : Head} {ids s t cd e} (ok : headOk g w h ids s t = true) : value g cd e h.test ≤ 1 := by
  simp only [headOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_,_⟩,_⟩,_⟩,_⟩,_,_,_,ntest⟩,_⟩,btest⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ok
  rw [show value g cd e h.test = _ from Kernel.den_op _ _ _ _ _ ntest (allBelowB_sound _ btest)]
  show (if _ < _ then 1 else 0) ≤ 1
  split <;> decide

/-- `o` is where a turn leaves to: the state `b` right after the last one. A
    turn can leave another reply than it found, of which `R` is known. `I n m`
    is what the regions have at the head of turn `m` of `n`, and `J` after the
    loop. -/
theorem loop_open {g w gr code cd} {start at_ : Stop} {ex : Extra} {h : Head} {pace : Pace} {ids s t back a b z} {body : Tail → Tail → Tail} {rest : Tail}
    {R : List Nat → Prop} (v : Valid g w) (ok : headOk g w h ids s t = true) (paces : start.leads at_ g h ids pace = true)
    (plain : t.tags.all flat = true ∧ remember flat t.mem = t.mem ∧ w.low.all wordy = true) (eq : back = turned w h t)
    (few : ∀ e, z e → Bounded e → pace.free = true ∨ value g cd e h.count < 2^160) {I : Nat → Nat → (Nat → List Nat) → Prop} {J : (Nat → List Nat) → Prop}
    (small : ∀ e, z e → Bounded e → I (value g cd e h.count) 0 e.arr) (done : ∀ n a, I n n a → J a)
    (test : ∀ d (z : Kernel.Env → Prop) k,
      Going g w gr at_ code cd {ex with ret := d} a (fun e => z e ∧ value g cd e h.test ≠ 0) k →
      Going g w gr at_ code cd {ex with ret := d} b (fun e => z e ∧ value g cd e h.test = 0) k →
      Going g w gr at_ code cd {ex with ret := d} t z k)
    (turn : ∀ d, R d → ∀ n m, m < n → ∀ (z' : Kernel.Env → Prop) o k,
      (∀ e, z' e → ReachB h.ids z e ∧ I n m e.arr ∧ value g cd e h.test ≠ 0 ∧
        value g cd e h.i ≤ value g cd e h.count ∧ Bounded e) →
      (settles w h.js ids b = true → ∀ d, R d → Going g w gr at_ code cd {ex with ret := d} b (fun e => ReachB ids z' e ∧ J e.arr) o) →
      (∀ d, R d → Going g w gr (at_.after pace) code cd {ex with ret := d} back (fun e => ReachB ids z' e ∧ I n (m+1) e.arr) k) →
      Going g w gr at_ code cd {ex with ret := d} a z' (body o k))
    (after : ∀ d, R d → Going g w gr at_ code cd {ex with ret := d} b
      (fun e => ReachB h.ids z e ∧ J e.arr ∧ value g cd e h.i ≤ value g cd e h.count ∧ Bounded e) rest)
    (first : R ex.ret) :
    Going g w gr start code cd ex s z (h.evalB (value g cd) body rest) := by
  subst eq
  simp only [headOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨tt,nd,len⟩,known⟩,vars⟩,out⟩,nstart,none',nup,ntest⟩,bup⟩,btest⟩,_⟩,sm⟩,free⟩,enter⟩,again⟩ := ok
  intro e own m hz he hm ⟨hstart,hmem⟩
  have low := taken (avoids (h.ids ++ ids)) w.low
  have node {j} (hj : j ∈ h.ids) (e') : value g cd e' j = e'.word j :=
    Kernel.den_wvar _ _ _ _ _ (of_decide_eq_true (List.all_eq_true.mp vars j hj))
  obtain ⟨paces,heirs⟩ := Bool.and_eq_true_iff.mp paces
  obtain ⟨at0,ats⟩ := pace.ok paces (cd := cd) sm (fun j hj e' => node hj e') nd len he
  obtain ⟨same,heirs⟩ := heirs_ok heirs
  have low0 (a) (l) (is : at_.low = some l) : value g cd (refill (h.env e 0 (h.xs.map (value g cd e))) a) l = gr.base 1 + (e.arr 1).length := by
    obtain ⟨x,a1,heirs⟩ := heirs l is
    exact ((heeds_ok heirs (cd := cd) sm (fun j hj e' => node hj e') nd len he).1 a).trans (hstart.2 _ a1)
  have lown (l) (is : at_.low = some l) : ∀ e1 e2 a1 a2, Same (h.ids ++ ids) (refill e a1) e1 → Same (h.ids ++ ids) (refill e a2) e2 →
      (∀ j ∈ h.js, e2.word j = e1.word j) → value g cd e2 l = value g cd e1 l := by
    obtain ⟨x,_,heirs⟩ := heirs l is
    exact (heeds_ok heirs (cd := cd) sm (fun j hj e' => node hj e') nd len he).2
  obtain ⟨ni,njs⟩ := List.nodup_cons.mp nd
  have envSame (m ys) : Same h.ids e (h.env e m ys) :=
    (same_bind e h.i m).trans (same_carry _ h.js ys) (by simp [Head.ids]) (fun _ h => List.mem_cons_of_mem _ h)
  have envLt {m} (hm : m < W) (ys) : Bounded (h.env e m ys) := carry_lt _ _ (bind_lt he _ hm)
  have index (m ys) : (h.env e m ys).word h.i = m :=
    ((same_carry _ h.js ys).word ni).trans (bound_at _ _ _)
  have small := small e hz he
  let N := value g cd e h.count
  have hN : N < W := value_lt sm he cd _
  have count (m ys a) : value g cd (refill (h.env e m ys) a) h.count = N := by
    rw [fill_value sm]
    refine steady free (Nat.lt_succ_self _) ((envSame m ys).trans (.refl [] _) ?_ (by simp))
    exact fun j hj => List.mem_append_left _ hj
  have testAt (m ys a) : value g cd (refill (h.env e m ys) a) h.test = if m < N then 1 else 0 := by
    rw [show value g cd (refill (h.env e m ys) a) h.test = _ from
      Kernel.den_op _ _ _ _ _ ntest (allBelowB_sound _ btest)]
    show Tarn.Op.lt.eval [value g cd _ h.i,value g cd _ h.count] = _
    rw [count,node (by simp [Head.ids])]
    show Tarn.Op.lt.eval [(h.env e m ys).word h.i,N] = _
    rw [index]; rfl
  have upto {m} (le : m ≤ N) (ys a) : value g cd (refill (h.env e m ys) a) h.i ≤ value g cd (refill (h.env e m ys) a) h.count ∧
      Bounded (refill (h.env e m ys) a) := by
    refine ⟨?_,envLt (Nat.lt_of_le_of_lt le hN) ys⟩
    rw [count,node (by simp [Head.ids])]
    show (h.env e m ys).word h.i ≤ N
    rw [index]; exact le
  let O : Nat → Tail := fun m e' => rest (refill (h.env e m (h.js.map e'.word)) (topped (contents e') (unders e')))
  let T : Nat → List Nat → List Nat → (Nat → List Nat) → (List Nat → List Nat → (Nat → List Nat) → Own → Run) → Own → Run :=
    fun m ys bs us k => body (O m) (fun e' => k (h.js.map e'.word) (contents e') (unders e')) (refill (h.env e m ys) (topped bs us))
  let F : List Nat → List Nat → (Nat → List Nat) → Own → Run := fun ys bs us => rest (refill (h.env e N ys) (topped bs us))
  have wideSame (m ys a) : Same (h.ids ++ ids) (refill e a) (refill (h.env e m ys) a) :=
    (same_refill (envSame m ys) a).trans (.refl [] _) (fun j hj => List.mem_append_left _ hj) (by simp)
  have held (m) {e1 : Kernel.Env} (h1 : Bounded e1) (a) : ∀ j ∈ h.js, (refill (h.env e m (h.js.map e1.word)) a).word j = e1.word j :=
    fun j hj => (carried (bindWord e h.i m) h.js (h.js.map e1.word) njs (by simp) (j,e1.word j) (zip_map hj)).trans (Nat.mod_eq_of_lt (h1 _))
  have main : ∀ r, r ≤ N → ∀ ys bs us d, R d → I N (N - min r N) (topped bs us) →
      Going g w gr at_ code cd {ex with ret := d} t
      (fun e' => e' = refill (h.env e (N - min r N) ys) (topped bs us)) (fun _ => grow T F N r ys bs us) := by
    intro r
    induction r with
    | zero =>
      intro _ ys bs us d hd hbs
      refine test d _ _ ?_ ?_
      · rintro e' s' m' ⟨rfl,ne⟩ he' hm'
        exact absurd (by rw [testAt]; simp) ne
      · rintro e' s' m' ⟨rfl,_⟩ he' hm'
        rw [Nat.zero_min,Nat.sub_zero] at he' hm' hbs ⊢
        exact after d hd _ _ _ ⟨⟨e,_,hz,same_refill (envSame N ys) _⟩,done N _ hbs,upto (Nat.le_refl _) _ _⟩ he' hm'
    | succ r ih =>
      intro le ys bs us d hd hbs
      have cur : N - min (r+1) N = N - (r+1) := by rw [Nat.min_eq_left le]
      have nxt : N - min r N = N - (r+1) + 1 := by rw [Nat.min_eq_left (by omega)]; omega
      have lt : pace.free = true ∨ N - min (r+1) N < 2^160 := (few e hz he).imp_right fun h => by omega
      generalize hM : N - min (r+1) N = M at *
      refine test d _ _ ?_ ?_
      · rintro e' s' m' ⟨rfl,ne⟩ he' hm'
        refine cast (by rw [grow,hM]) (turn d hd N M (by omega) (fun x => x = refill (h.env e M ys) (topped bs us)) (O M)
          (fun e' => grow T F N r (h.js.map e'.word) (contents e') (unders e')) ?_ ?_ ?_ _ s' _ rfl he' hm')
        · rintro _ rfl
          exact ⟨⟨e,_,hz,same_refill (envSame M ys) _⟩,hbs,ne,upto (by omega) _ _⟩
        · rintro free' d1 hd1 e1 s1 m1 ⟨⟨_,b1,rfl,same⟩,bnd⟩ h1 hm1 ⟨⟨hs1,hl1⟩,hb1⟩
          cases (same_arr same : e1.arr = b1)
          have same' : Same ids (refill (h.env e M ys) e1.arr) e1 := same
          have iAt : e1.word h.i = M := by rw [same'.word (not_mem out)]; exact index _ _
          have e1Same : Same (h.ids ++ ids) (refill e e1.arr) e1 :=
            (same_refill (envSame _ ys) e1.arr).trans same' (fun j hj => List.mem_append_left _ hj) (fun j hj => List.mem_append_right _ hj)
          -- The words as `rest` has them, for those of the turn itself.
          have there : Same (ids.filter (!elem · h.js)) e1 (refill (h.env e M (h.js.map e1.word)) e1.arr) := by
            obtain ⟨f,eq,_⟩ := e1Same.symm.trans (wideSame M (h.js.map e1.word) e1.arr) (fun _ h => h) (fun _ h => h)
            refine ⟨f,eq,fun j hj => ?_⟩
            rw [show f j = (h.env e M (h.js.map e1.word)).word j from (congrArg (fun x : Kernel.Env => x.word j) eq).symm]
            by_cases i : j = h.i
            · subst i; rw [iAt]; exact index _ _
            by_cases js : j ∈ h.js
            · exact held M h1 e1.arr j js
            · have no : j ∉ h.ids := fun m => (List.mem_cons.mp m).elim i js
              have no' : j ∉ ids := fun m => hj (List.mem_filter.mpr ⟨m,by
                cases k : elem j h.js
                · rfl
                · exact absurd (mem_of k) js⟩)
              exact ((envSame _ _).word no).trans (((same'.word no').trans ((envSame _ ys).word no)).symm)
          show From _ _ _ (rest (refill (h.env e _ (h.js.map e1.word)) (topped (contents e1) (unders e1))) s1)
          rw [topped_self]
          refine after d1 hd1 _ s1 m1 ⟨⟨e,e1.arr,hz,same_refill (envSame _ _) e1.arr⟩,bnd,upto (by omega) _ _⟩ (envLt (by omega) _) (settles_ok free' there hm1) ⟨⟨?_,fun l is => ?_⟩,hb1⟩
          · rw [((ats _ _ _ _ e1Same (wideSame M _ e1.arr) (held M h1 e1.arr)).1 ((index _ _).trans iAt.symm))]
            exact hs1
          · rw [lown l is _ _ _ _ e1Same (wideSame M _ e1.arr) (held M h1 e1.arr)]
            exact hl1 l is
        rintro d1 hd1 e1 s1 m1 ⟨⟨_,b1,rfl,same⟩,bnd⟩ h1 hm1 ⟨⟨hs1,hl1⟩,hb1⟩
        cases (same_arr same : e1.arr = b1)
        have same' : Same ids (refill (h.env e M ys) e1.arr) e1 := same
        have iAt : e1.word h.i = M := by rw [same'.word (not_mem out)]; exact index _ _
        have e1Same : Same (h.ids ++ ids) (refill e e1.arr) e1 :=
          (same_refill (envSame _ ys) e1.arr).trans same' (fun j hj => List.mem_append_left _ hj) (fun j hj => List.mem_append_right _ hj)
        have nxt : N - min r N = M + 1 := by omega
        have lt' : N - min r N < W := by omega
        have all : Same (h.ids ++ ids) e1 (refill (h.env e (N - min r N) (h.js.map e1.word)) e1.arr) :=
          e1Same.symm.trans (wideSame _ _ e1.arr) (fun _ h => h) (fun _ h => h)
        refine ih (by omega) (h.js.map e1.word) (contents e1) (unders e1) d1 hd1 (by rw [nxt,topped_self]; exact bnd) _ s1 m1 rfl (envLt lt' _) ?_ ?_
        · rw [topped_self]
          refine ⟨hm1.1,slots_ok v h1 (show Bounded (refill _ e1.arr) from envLt lt' _) low all ?_ again hm1.2.1,keeps_again known low all hm1.2.2⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · show (h.env e (N - min r N) _).word h.i = _
            rw [index,nxt,show value g cd e1 h.up = _ from Kernel.den_op _ _ _ _ _ nup (allBelowB_sound _ bup)]
            show _ = Tarn.Op.add.eval [value g cd e1 h.i,value g cd e1 _]
            rw [node (by simp [Head.ids]),show value g cd e1 _ = 1 from Kernel.den_num _ _ _ _ _ none',iAt]
            exact (add_one (by omega)).symm
          · obtain ⟨eq,mem⟩ := diag hp
            rw [← eq,node (List.mem_cons_of_mem _ mem)]
            exact held _ h1 e1.arr _ mem
        · rw [topped_self]
          refine ⟨⟨?_,fun l is => ?_⟩,hb1⟩
          · rw [(ats _ _ _ _ e1Same (wideSame _ _ e1.arr) (held _ h1 e1.arr)).2 M lt iAt ((index _ _).trans nxt)]
            exact hs1
          · rw [lown l is _ _ _ _ e1Same (wideSame _ _ e1.arr) (held _ h1 e1.arr)]
            exact hl1 l is
      · rintro e' s' m' ⟨rfl,eq⟩ he' hm'
        rw [testAt,ite_eq_left (by omega)] at eq
        contradiction
  have start := main N (Nat.le_refl _) (h.xs.map (value g cd e)) (contents e) (unders e) ex.ret first (by rw [Nat.min_self,Nat.sub_self,topped_self]; exact small)
  rw [Nat.min_self,Nat.sub_self,topped_self] at start
  have at0' : At w.low cd (h.env e 0 (h.xs.map (value g cd e))) t m := by
    refine ⟨hm.1.trans tt.symm,slots_ok v he (envLt (by decide) _) low
      ((envSame 0 _).trans (.refl [] _) (fun j hj => List.mem_append_left _ hj) (by simp)) ?_ enter hm.2.1,
      keeps_ok known low ((envSame 0 _).trans (.refl [] _) (fun j hj => List.mem_append_left _ hj) (by simp)) hm.2.2⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (index _ _).trans (Kernel.den_num _ _ _ _ _ nstart).symm
    · have mem : (p.1,value g cd e p.2) ∈ h.js.zip (h.xs.map (value g cd e)) := by
        rw [List.zip_map_right]
        exact List.mem_map.mpr ⟨p,hp,rfl⟩
      refine (carried _ h.js _ njs (by simpa using len) _ mem).trans (Nat.mod_eq_of_lt (value_lt sm he cd _))
  refine start _ own m rfl (envLt (by decide) _)
    ⟨at0'.1,flat_stack plain.2.2 plain.1 at0'.2.1,plain.2.1 ▸ remember_ok (fun t x f h => flat_ok plain.2.2 f h) at0'.2.2⟩ ⟨⟨(at0 _).trans hstart.1,low0 _⟩,hmem.1,hmem.2.1,fun is => hmem.2.2 (same.trans is)⟩

/-- A region ends at node `stop` before `js` are bound to `ys`, and at node
    `goal` after that: the same node, which reads none of them, or one of them
    that is bound to `stop`. -/
def comes (g : Nodes) (stop goal : Nat) (js ys : List Nat) : Bool :=
  (Nat.beq stop goal && (g.take (stop+1)).all (avoids js)) ||
    (paired js ys goal stop && decide ((bare g).node goal = some (.wvar goal)))

/-- `ends` with the regions open, which end at `goal` where the next turn
    starts. -/
def endsB (g : Nodes) (w : Witness) (stop goal : Stop) (code : List Nat) (s t : CState) (js ys : List Nat) : Bool :=
  (comes g stop.top goal.top js ys && heirs (comes g · · js ys) stop.low goal.low) && ends g w code s t js ys

theorem ends_open {g w gr code cd} {stop goal : Stop} {ex : Extra} {s t js ys z k} (v : Valid g w)
    (h : endsB g w stop goal code s t js ys = true) (next : Going g w gr goal code cd ex t (Reach js z) k) :
    Going g w gr stop code cd ex s z fun e => k (assign e js (ys.map (value g cd e))) := by
  intro e own m hz he hm hh
  obtain ⟨fs,h⟩ := Bool.and_eq_true_iff.mp h
  simp only [ends,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
  obtain ⟨⟨nd,len⟩,ts,back,⟨words,known⟩,ok⟩ := h
  refine backStack_ok v back hm (fun r hs => ?_)
  have same := same_assign e js (ys.map (value g cd e))
  have lt : Bounded (assign e js (ys.map (value g cd e))) := assign_lt _ _ he fun x hx => by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact value_lt words he cd y
  have at_ (p) (hp : p ∈ js.zip ys) : (assign e js (ys.map (value g cd e))).word p.1 = value g cd e p.2 := by
    refine assigned e js _ nd (by simpa using len) (p.1,value g cd e p.2) ?_
    rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have comes {x y} (fs : comes g x y js ys = true) : value g cd (assign e js (ys.map (value g cd e))) y = value g cd e x := by
    rcases Bool.or_eq_true_iff.mp fs with fs | fs
    · obtain ⟨is,free⟩ := Bool.and_eq_true_iff.mp fs
      cases Nat.eq_of_beq_eq_true is
      exact steady free (Nat.lt_succ_self _) same
    · obtain ⟨is,node⟩ := Bool.and_eq_true_iff.mp fs
      exact (Kernel.den_wvar _ _ _ _ _ (ctx_node (bare_ok g) (of_decide_eq_true node))).trans (at_ _ (paired_mem is))
  have ending : Held g cd gr goal (assign e js (ys.map (value g cd e))) m.mem := by
    obtain ⟨top,low⟩ := Bool.and_eq_true_iff.mp fs
    obtain ⟨both,low⟩ := heirs_ok low
    have arr : (assign e js (ys.map (value g cd e))).arr = e.arr := by obtain ⟨_,eq,_⟩ := same; rw [eq]
    simp only [Held,Placed,Lies,contents,arr]
    refine ⟨⟨(comes top).trans hh.1.1,fun l is => ?_⟩,hh.2.1,hh.2.2.1,fun is => hh.2.2.2 (both.trans is)⟩
    obtain ⟨x,a1,low⟩ := low l is
    exact (comes low).trans (hh.1.2 _ a1)
  refine next _ own ⟨t.pc,r,m.mem⟩ ⟨e,hz,same⟩ lt
    ⟨rfl,?_,keeps_ok known (taken _ _) same hm.2.2⟩ ending
  exact slots_ok v he lt (taken _ _) same at_ ok hs

/-- The jump of `hop`. -/
theorem hop_open {I : (Nat → Nat) → Prop} {g w} {gr : Regions} {stop code cd ex s t z k} (h : hop code s = some t)
    (next : GoingWith I g w gr stop code cd ex t z k) : GoingWith I g w gr stop code cd ex s z k := by
  intro e own m hz he hm hh hi
  simp only [hop,opcode_eq] at h
  split at h <;> try contradiction
  rename_i d ts tags
  obtain ⟨ok,h⟩ := of_cond h
  cases h
  obtain ⟨dec,dest⟩ := Bool.and_eq_true_iff.mp ok
  replace dec := ex.fetch (of_decide_eq_true dec)
  replace dest := ex.dest dest
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,r,eq,hx,hs⟩ := rel_cons stack
  change x = d at hx
  subst x
  refine onward ?_ (next e own ⟨d,r,m.mem⟩ hz he ⟨rfl,hs,hm.2.2⟩ hh hi)
  exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,dest])

/-- Word `i` of the bytes `bs`. -/
def cellOf (bs : List Nat) (i : Nat) : Nat := loadWord (fun k => bs.getD k 0) (32*i)

/-- `bs` with `ws` from byte `o` on, no longer than before. -/
def splice (bs : List Nat) (o : Nat) (ws : List Nat) : List Nat := (bs.take o ++ (ws ++ bs.drop (o+ws.length))).take bs.length

theorem splice_length (bs ws : List Nat) (o) : (splice bs o ws).length = bs.length := by
  simp only [splice,List.length_append,List.length_take,List.length_drop]; omega

theorem splice_in {bs ws : List Nat} {o} (h : o + ws.length ≤ bs.length) : splice bs o ws = bs.take o ++ (ws ++ bs.drop (o+ws.length)) :=
  List.take_of_length_le (by simp only [List.length_append,List.length_take,List.length_drop]; omega)

/-! ### What a flow does while the buffer is open -/

/-- Room for `each` bytes in each of `count` turns, past the region on top. Node
    `roof` is where it ends. -/
structure Wide where
  roof : Nat
  each : Nat
  count : Nat
  deriving Repr, DecidableEq

/-- Each write names the node where the buffer ends after it. `bytes` also
    names where the bytes themselves end, before the zeros, and so does a
    `reply`. -/
inductive Grow where
  /-- The bytes are complete, and node `size` is how many are handed over. -/
  | done (size : Nat)
  | read (q : Read) (id : Nat) (next : Grow)
  | look (q : Look) (id : Nat) (next : Grow)
  /-- The word of the last reply at the offset in node `off`, as `Flow.reply`. -/
  | said (off id : Nat) (next : Grow)
  | require (cond : Nat) (data : List Nat) (next : Grow)
  | fork (cond : Nat) (yes no : Grow)
  /-- The word of node `x`. -/
  | put (x stop : Nat) (next : Grow)
  /-- Storage changes the world but leaves all regions in memory. -/
  | write (temp : Bool) (x y : Nat) (next : Grow)
  /-- Read word `i` of `n` at `depth` into `j`. Its address is node `a`. -/
  | peek (depth i n a j : Nat) (next : Grow)
  /-- The word of node `x` in place of word `i` of the `n`. -/
  | poke (depth i n a x : Nat) (next : Grow)
  /-- The word of node `x` in the region under the one on top. -/
  | under (x stop : Nat) (next : Grow)
  /-- `len` bytes of the calldata and zeros up to whole words. -/
  | bytes (off len last stop : Nat) (next : Grow)
  /-- `len` bytes of the calldata alone. -/
  | raw (off len stop : Nat) (next : Grow)
  /-- The last `n` bytes of node `x`, which node `y` has as its first ones. -/
  | part (n x y stop : Nat) (next : Grow)
  /-- The first `len` bytes of the last reply, and where `full` zeros up to
      whole words. It halts where the reply is shorter. -/
  | reply (full : Bool) (len last stop : Nat) (next : Grow)
  /-- The region ends at node `at_` when a turn starts, as `pace` has it. -/
  | loop (h : Head) (at_ : Nat) (pace : Pace) (body rest : Grow)
  | next (js ys : List Nat)
  /-- A turn that adds no word and is the last: what follows the loop is next.
      The index says how many words there are. -/
  | leave (js ys : List Nat)
  /-- Another region on top of this one, from node `start` on, `room` words
      past the end of this one. `steps` fill it and `out` takes it. With `wide`
      this one grows in the turns of a loop meanwhile, and `start` is so many
      words past the end of the room for that. -/
  | built (start room : Nat) (wide : Option Wide) (steps : Grow) (front : Front) (out : Out) (next : Grow)
  /-- Hands `size` bytes over and goes on with the region as it is. -/
  | take (front : Front) (size : Nat) (out : Out) (next : Grow)
  /-- The region is empty again and ends at node `stop`, where it starts. -/
  | clear (stop : Nat) (next : Grow)
  /-- Ends the frame with all bytes of the last reply. -/
  | relay (ok : Bool)
  deriving Repr, DecidableEq

/-- `o` is what follows the loop around, and `k` the end of a turn or, in no
    loop, what takes the bytes. -/
def Grow.run (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) : Grow → Tail → Tail → Tail
  | .done _,_,k => k
  | .read q j p,o,k => fun e s => run v cd ex p o k (bindWord e j (q.get cd s ex (v e))) s
  | .look q j p,o,k => fun e s => q.eval (v e) s fun n => run v cd ex p o k (bindWord e j n) s
  | .said off j p,o,k => fun e s => if v e off + 32 ≤ ex.ret.length then
      run v cd ex p o k (bindWord e j (replyAt ex.ret (v e off))) s else .halts
  | .require i data p,o,k => fun e s => if v e i = 0 then .reverts data else run v cd ex p o k e s
  | .fork i a b,o,k => fun e s => if v e i = 0 then run v cd ex b o k e s else run v cd ex a o k e s
  | .write temp x y p,o,k => fun e s =>
    if cd.static then .halts else run v cd ex p o k e (update temp s (v e x) (v e y))
  | .put x _ p,o,k => fun e => run v cd ex p o k (lay e (contents e ++ bytesOf 32 (v e x)))
  | .peek d i _ _ j p,o,k => fun e => run v cd ex p o k (bindWord e j (cellOf (e.arr d) (v e i)))
  | .poke d i _ _ x p,o,k => fun e => run v cd ex p o k (refill e (setRegion e.arr d (splice (e.arr d) (32 * v e i) (bytesOf 32 (v e x)))))
  | .under x _ p,o,k => fun e => run v cd ex p o k (layUnder e (bytesOf 32 (v e x)))
  | .bytes off len _ _ p,o,k => fun e =>
    run v cd ex p o k (lay e (contents e ++ (bytesAt cd.data (v e off) (v e len) ++ Tx.padding (v e len))))
  | .raw off len _ p,o,k => fun e => run v cd ex p o k (lay e (contents e ++ bytesAt cd.data (v e off) (v e len)))
  | .part n x _ _ p,o,k => fun e => run v cd ex p o k (lay e (contents e ++ bytesOf n (v e x)))
  | .reply full len _ _ p,o,k => fun e s => if v e len ≤ ex.ret.length then
      run v cd ex p o k (lay e (contents e ++ Replied full (v e len) ex.ret)) s else .halts
  | .loop h _ _ body rest,o,k => h.evalB v (run v cd ex body) (run v cd ex rest o k)
  | .next js ys,_,k => fun e => k (assign e js (ys.map (v e)))
  | .leave js ys,o,_ => fun e => o (assign e js (ys.map (v e)))
  | .built _ _ wide b f out p,o,k => fun e => run v cd ex b (fun _ _ => .halts)
      (out.eval v cd ex (fun e => f.lead.bytes (v e) ++ contents e) fun d e2 => run v cd {ex with ret := d} p o k
        (refill e2 (if wide.isNone && f.across then e.arr else unders e2)))
      (refill e (if wide.isNone && f.across then e.arr else topped [] e.arr))
  | .take f _ out p,o,k => out.eval v cd ex (fun e => f.lead.bytes (v e) ++ trailing (v e) (gathered e.arr f.span.1 f.span.2) f.extra) fun d => run v cd {ex with ret := d} p o k
  | .clear _ p,o,k => fun e => run v cd ex p o k (lay e [])
  | .relay ok,_,_ => fun _ s => if ok then output (replyBytes ex.ret) s else .reverts (replyBytes ex.ret)

/-- In no loop. -/
def Grow.eval (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) (p : Grow) (k : Tail) : Tail :=
  p.run v cd ex (fun _ _ => .halts) k

/-- The words it may bind. -/
def Grow.binds : Grow → List Nat
  | .read _ j p | .look _ j p | .said _ j p | .peek _ _ _ _ j p => j :: p.binds
  | .require _ _ p | .write _ _ _ p | .put _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p | .reply _ _ _ _ p => p.binds
  | .fork _ a b => a.binds ++ b.binds
  | .loop h _ _ _ rest => h.ids ++ rest.binds
  | .next js _ | .leave js _ => js
  | .done _ | .relay _ => []
  | .built _ _ _ b _ out p => b.binds ++ out.binds ++ p.binds
  | .take _ _ out p => out.binds ++ p.binds
  | .clear _ p => p.binds

/-- It leaves the return buffer as it was. -/
def Grow.still : Grow → Bool
  | .read _ _ p | .look _ _ p | .said _ _ p | .require _ _ p | .write _ _ _ p | .put _ _ p | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p
  | .raw _ _ _ p | .part _ _ _ _ p | .reply _ _ _ _ p | .clear _ p => p.still
  | .fork _ a b | .loop _ _ _ a b => a.still && b.still
  | .built _ _ _ b _ out p => b.still && out.still && p.still
  | .take _ _ out p => out.still && p.still
  | .next _ _ | .leave _ _ | .done _ | .relay _ => true

/-- It reads nothing of the last reply that it finds. -/
def Grow.deaf : Grow → Bool
  | .read .retSize _ _ | .read (.padded _) _ _ | .said _ _ _ | .reply _ _ _ _ _ | .relay _ => false
  | .read _ _ p | .look _ _ p | .require _ _ p | .write _ _ _ p | .put _ _ p | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p
  | .raw _ _ _ p | .part _ _ _ _ p | .clear _ p => p.deaf
  | .fork _ a b => a.deaf && b.deaf
  | .loop _ _ _ body rest => body.deaf && rest.deaf
  | .built _ _ _ b _ out p => b.deaf && (!out.still || p.deaf)
  | .take _ _ out p => !out.still || p.deaf
  | .next _ _ | .leave _ _ | .done _ => true

/-- A reply that no one looks at makes no difference to who takes the bytes. -/
theorem Out.eval_ret (v cd) (ex : Extra) (d : List Nat) (bs) (o : Out) (k k' : List Nat → Tail)
    (h : o.still = true → k d = k' ex.ret) (h' : o.still = false → k = k') :
    o.eval v cd {ex with ret := d} bs k = o.eval v cd ex bs k' := by
  cases o <;> simp only [Out.still] at h h' <;> first
    | (rw [h' trivial]; rfl)
    | (funext e s; simp only [Out.eval,h trivial])

private theorem Grow.deaf_run (v cd) (ex : Extra) (d : List Nat) : ∀ (p : Grow) (o k : Tail), p.deaf = true →
    p.run v cd {ex with ret := d} o k = p.run v cd ex o k
  | .read q j p,o,k,h => by
    cases q <;> first
      | cases h
      | (funext e s; simp only [Grow.run,Read.get]; rw [deaf_run v cd ex d p o k h])
  | .look _ _ p,o,k,h | .require _ _ p,o,k,h | .write _ _ _ p,o,k,h | .put _ _ p,o,k,h | .peek _ _ _ _ _ p,o,k,h | .poke _ _ _ _ _ p,o,k,h | .under _ _ p,o,k,h | .bytes _ _ _ _ p,o,k,h | .raw _ _ _ p,o,k,h
  | .part _ _ _ _ p,o,k,h | .clear _ p,o,k,h => by
    funext e s; simp only [Grow.run]; rw [deaf_run v cd ex d p o k h]
  | .take f _ out p,o,k,h => by
    simp only [Grow.run]
    refine Out.eval_ret v cd ex d _ out _ _ (fun st => ?_) fun _ => rfl
    simp only [Grow.deaf,st,Bool.not_true,Bool.false_or] at h
    rw [deaf_run v cd ex d p o k h,deaf_run v cd ex ex.ret p o k h]
  | .built _ _ _ b f out p,o,k,h => by
    simp only [Grow.deaf,Bool.and_eq_true] at h
    funext e s; simp only [Grow.run]
    rw [deaf_run v cd ex d b _ _ h.1]
    refine congrFun (congrFun (congrArg _ (Out.eval_ret v cd ex d _ out _ _ (fun st => ?_) fun _ => rfl)) _) s
    have h := h.2
    simp only [st,Bool.not_true,Bool.false_or] at h
    rw [deaf_run v cd ex d p o k h,deaf_run v cd ex ex.ret p o k h]
  | .fork _ a b,o,k,h => by
    simp only [Grow.deaf,Bool.and_eq_true] at h
    funext e s; simp only [Grow.run]
    rw [deaf_run v cd ex d a o k h.1,deaf_run v cd ex d b o k h.2]
  | .loop _ _ _ a p,o,k,h => by
    simp only [Grow.deaf,Bool.and_eq_true] at h
    simp only [Grow.run]
    rw [deaf_run v cd ex d p o k h.2,funext fun o => funext fun k => deaf_run v cd ex d a o k h.1]
  | .said _ _ _,_,_,h | .reply _ _ _ _ _,_,_,h | .relay _,_,_,h => by cases h
  | .next _ _,_,_,_ | .leave _ _,_,_,_ | .done _,_,_,_ => rfl

theorem Grow.deaf_eval (v cd) (ex : Extra) (d : List Nat) (p : Grow) (k : Tail) (h : p.deaf = true) :
    p.eval v cd {ex with ret := d} k = p.eval v cd ex k := p.deaf_run v cd ex d _ k h

/-- What a layout gives while the buffer is open: the code up to the next
    step, the state where paths meet, and a way out that reverts. -/
structure Way where
  /-- Total image and immutable bytes in a runtime. Creation has no bound. -/
  suffix : Option Nat := none
  go : CState → Option CState
  join : CState → Option CState
  bad : CState → List Nat → Bool

/-- Where the turns of a loop end. -/
structure Turn where
  /-- Where the region ends after a turn, which is below `most`, and the state
      at the head. -/
  last : Stop
  most : Nat
  head : CState
  /-- Where it ends when a turn leaves the loop, the state after the loop, and
      what `settles` says of it. -/
  at_ : Stop
  past : CState
  free : Bool

/-- What `js` bind is not in the end of the region under this one. -/
def stableOrigin (g : Nodes) (js : List Nat) : Option (Nat × Nat) → Bool
  | none => true
  | some (o,_) => (g.take (o+1)).all (avoids js)

def Stand.calm (up : Stand) (g : Nodes) (js : List Nat) : Bool :=
  stableOrigin g js up.over && up.parents.all fun p =>
    (g.take (p.1+1)).all (avoids js) && stableOrigin g js p.2

/-- Node `i` is where the region starts. -/
def Stand.starts (up : Stand) (g : Nodes) (base i : Nat) : Bool :=
  match up.over with
  | none => isNum (bare g) i base
  | some (o,n) => beyond (bare g) i o (32*n)

/-- The literal where the region starts, if it lies on no other. -/
def Stand.literal (up : Stand) (base : Nat) : Option Nat := match up.over with
  | none => some base
  | some _ => none

/-- What a turn of the loop with node `count` as its count can add under the
    region on top, and what is left of the room after the loop. -/
def Room.split (count : Nat) : Room → Option (Nat × Nat)
  | .bytes n => some (0,n)
  | .turns each c => cond (Nat.beq c count) (some (each,0)) none

/-- Node `i` is node `a` and `each` for each of `n`. -/
def reserved (c : Ctx) (i a each n : Nat) : Bool :=
  match c.node i with
  | some (.op .add [x,y]) => decide (x = a ∧ x < i ∧ y < i) && (match c.node y with
    | some (.op .mul [p,q]) => decide (q = n ∧ p < y ∧ q < y) && isNum c p each
    | _ => false)
  | _ => false

theorem reserved_ok {g : Nodes} {cd e i a each n} (h : reserved (bare g) i a each n = true) :
    value g cd e i = wadd (value g cd e a) (wmul each (value g cd e n)) := by
  have hc := bare_ok g
  unfold reserved at h
  split at h <;> try contradiction
  rename_i x y nd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,lx,ly⟩,h⟩ := h
  split at h <;> try contradiction
  rename_i p q ny
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,lp,lq⟩,h⟩ := h
  have d : value g cd e i = wadd (value g cd e x) (value g cd e y) :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
  have d2 : value g cd e y = wmul (value g cd e p) (value g cd e q) :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc ny) (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
  rw [d,d2,isNum_ok hc h]

/-- The least of `b` and what test `t`, which came out true, says that word `n`
    is at most. -/
def limit (c : Ctx) (n b t : Nat) : Nat :=
  let least (m : Nat) := cond (Nat.ble m b) m b
  match c.node t with
  | some (.op .lt [p,q]) => match c.node q with
    | some (.num m) => cond (Nat.beq p n && Nat.blt p t && Nat.blt q t) (least m) b
    | _ => b
  | some (.op .iszero [y]) => match c.node y with
    | some (.op .lt [p,q]) => match c.node p with
      | some (.num m) => cond (Nat.beq q n && Nat.blt y t && Nat.blt p y && Nat.blt q y) (least m) b
      | _ => b
    | _ => b
  | _ => b

/-- The most that word `n` can be with facts `fs`: what it is, where it is a
    constant, or the least that they say. -/
def stated (c : Ctx) (fs : List Nat) (n : Nat) : Nat :=
  match c.node n with
  | some (.num m) => m
  | _ => fs.foldl (limit c n) (cond (elem n fs) (2^160) W)

/-- A raw copy can use a masked length even in a suffix, where
    only its own bound is available, not bounds for every live word. -/
def copyBound (c : Ctx) (fs : List Nat) (n : Nat) : Nat :=
  let b := stated c fs n
  match c.node n with
  | some (.op .and [x,y]) =>
    if x < n ∧ y < n then
      match c.node x with
      | some (.num m) => Bounds.least b m
      | _ => match c.node y with
        | some (.num m) => Bounds.least b m
        | _ => b
    else b
  | _ => b

/-- The same, and where that leaves more than 2^64 also what follows from how
    the word is made. A bound above 2^160 is of no use to a loop. -/
def atMost (c : Ctx) (fs : List Nat) (n : Nat) : Nat :=
  let b := stated c fs n
  cond (Nat.ble b (2^64)) b (
    let m := (bounds c fs 8 n).hi
    cond (Nat.ble m (2^160)) (Bounds.least b m) (
      let r := Bounds.rounded c (bounds c fs 6) 5 n
      cond (Nat.blt r (2^160)) (Bounds.least b r) b))

private theorem least_ok {v m b : Nat} (any : v ≤ b) (h : v ≤ m) : v ≤ cond (Nat.ble m b) m b := by
  cases Nat.ble m b
  · exact any
  · exact h

private theorem limit_ok {g cd e fs n b t} (l : Low g cd e fs) (mem : t ∈ fs) (any : value g cd e n ≤ b) :
    value g cd e n ≤ limit (bare g) n b t := by
  have hc := bare_ok g
  have true_ := l.tests t mem
  unfold limit
  dsimp only
  split
  · rename_i p q nd
    split
    · rename_i m nq
      cases ok : Nat.beq p n && Nat.blt p t && Nat.blt q t
      · exact any
      simp only [Bool.and_eq_true,Nat.blt_eq] at ok
      obtain ⟨⟨is,lp⟩,lq⟩ := ok
      cases Nat.eq_of_beq_eq_true is
      refine least_ok any ?_
      have den : value g cd e t = if value g cd e n < value g cd e q then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
      have ne := true_ (by unfold isTest; rw [nd])
      rw [den,show value g cd e q = m from Kernel.den_num _ _ _ _ _ (ctx_node hc nq)] at ne
      by_cases lt : value g cd e n < m
      · exact Nat.le_of_lt lt
      · rw [ite_eq_right lt] at ne; exact absurd rfl ne
    · exact any
  · rename_i y nd
    split
    · rename_i p q ny
      split
      · rename_i m np
        cases ok : Nat.beq q n && Nat.blt y t && Nat.blt p y && Nat.blt q y
        · exact any
        simp only [Bool.and_eq_true,Nat.blt_eq] at ok
        obtain ⟨⟨⟨is,ly⟩,lp⟩,lq⟩ := ok
        cases Nat.eq_of_beq_eq_true is
        refine least_ok any ?_
        have den : value g cd e t = if value g cd e y = 0 then 1 else 0 :=
          Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨ly,trivial⟩ : allBelow _ [_])
        have den' : value g cd e y = if value g cd e p < value g cd e n then 1 else 0 :=
          Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc ny) (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
        have ne := true_ (by unfold isTest; rw [nd])
        rw [den,den',show value g cd e p = m from Kernel.den_num _ _ _ _ _ (ctx_node hc np)] at ne
        by_cases lt : m < value g cd e n
        · rw [ite_eq_left lt,ite_eq_right (by decide)] at ne; exact absurd rfl ne
        · exact Nat.le_of_not_lt lt
      · exact any
    · exact any
  · exact any

private theorem limits_ok {g cd e fs n} (l : Low g cd e fs) : ∀ (ts : List Nat) b, (∀ t ∈ ts, t ∈ fs) → value g cd e n ≤ b →
    value g cd e n ≤ ts.foldl (limit (bare g) n) b
  | [],_,_,h => h
  | t::ts,_,sub,h => limits_ok l ts _ (fun t h => sub t (List.mem_cons_of_mem _ h)) (limit_ok l (sub t (List.mem_cons_self ..)) h)

private theorem stated_ok {g cd e fs} (n) (l : Low g cd e fs) (lt : value g cd e n < W) : value g cd e n ≤ stated (bare g) fs n := by
  unfold stated
  split
  · rename_i m nd
    exact Nat.le_of_eq (Kernel.den_num _ _ _ _ _ (ctx_node (bare_ok g) nd))
  · refine limits_ok l fs _ (fun _ h => h) ?_
    cases is : elem n fs
    · rw [Bool.cond_false]; exact Nat.le_of_lt lt
    · rw [Bool.cond_true]; exact Nat.le_of_lt (l.small _ (mem_of is))

private theorem copyBound_ok {g cd e fs} (n) (l : Low g cd e fs) (lt : value g cd e n < W) :
    value g cd e n ≤ copyBound (bare g) fs n := by
  have h := stated_ok n l lt
  unfold copyBound
  dsimp only
  split
  · rename_i x y nd
    split
    · rename_i below
      have den : value g cd e n = wand (value g cd e x) (value g cd e y) :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) nd)
          (⟨below.1,below.2,trivial⟩ : allBelow _ [_,_])
      split
      · rename_i m hx
        apply Bounds.le_least h
        rw [den]
        exact Nat.le_trans Nat.and_le_left (Nat.le_of_eq (Kernel.den_num _ _ _ _ _ (ctx_node (bare_ok g) hx)))
      · split
        · rename_i m hy
          apply Bounds.le_least h
          rw [den]
          exact Nat.le_trans Nat.and_le_right (Nat.le_of_eq (Kernel.den_num _ _ _ _ _ (ctx_node (bare_ok g) hy)))
        · exact h
    · exact h
  · exact h

private theorem atMost_ok {g cd e fs} (n) (l : Low g cd e fs) (lt : ∀ i, value g cd e i < W) : value g cd e n ≤ atMost (bare g) fs n := by
  have h := stated_ok n l (lt n)
  unfold atMost
  dsimp only
  cases Nat.ble (stated (bare g) fs n) (2^64)
  · cases Nat.ble (bounds (bare g) fs 8 n).hi (2^160)
    · cases Nat.blt (Bounds.rounded (bare g) (bounds (bare g) fs 6) 5 n) (2^160)
      · exact h
      · exact Bounds.le_least h (Bounds.rounded_ok (bounds_ok l lt 6) lt 5 n)
    · exact Bounds.le_least h (bounds_ok l lt 8 n).2
  · exact h

/-- Word `n` is known to be below 2^160. -/
def few (c : Ctx) (fs : List Nat) (n : Nat) : Bool := elem n fs || Nat.blt (atMost c fs n) (2^160)

private theorem few_ok {g cd e fs n} (h : few (bare g) fs n = true) (l : Low g cd e fs) (lt : ∀ i, value g cd e i < W) : value g cd e n < 2^160 := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact l.small _ (mem_of h)
  · exact Nat.lt_of_le_of_lt (atMost_ok n l lt) (Nat.blt_eq.mp h)

/-- Node `y` compares two words. -/
def compares (c : Ctx) (y : Nat) : Bool := match c.node y with
  | some (.op .lt _) => true
  | _ => false

/-- `fs` with the comparisons that came out true where `x` did, or did not, and
    the zeros of those that came out false. -/
def tested (c : Ctx) : Nat → Bool → Nat → List Nat → List Nat
  | 0,_,_,fs => fs
  | n+1,yes,x,fs => match c.node x with
    | some (.op .lt [p,q]) => if yes then cond (Nat.blt p x && Nat.blt q x) (x::fs) fs
      else if c.node (x+1) = some (.op .iszero [x]) then (x+1)::fs else fs
    | some (.op .iszero [y]) => cond (Nat.blt y x) (tested c n (!yes) y (cond (yes && compares c y) (x::fs) fs)) fs
    | some (.op .and [p,q]) => cond (yes && Nat.blt p x && Nat.blt q x) (tested c n true q (tested c n true p fs)) fs
    | _ => fs

private theorem tested_ok {g cd e} (hc : CtxOk g (bare g)) : ∀ n yes x fs, Low g cd e fs →
    (yes = true ↔ value g cd e x ≠ 0) → Low g cd e (tested (bare g) n yes x fs)
  | 0,_,_,_,l,_ => l
  | n+1,yes,x,fs,l,h => by
    unfold tested
    split
    · rename_i p q nd
      split
      case isFalse no =>
        split
        · rename_i node
          have zero := Decidable.not_not.mp (mt h.mpr no)
          have one : value g cd e (x+1) = 1 := by
            unfold value at zero ⊢
            rw [den_op _ _ _ _ _ (ctx_node hc node) ⟨Nat.lt_succ_self x,trivial⟩]
            simp only [List.map_cons,List.map_nil,zero]
            rfl
          exact l.test (Nat.le_of_eq one) (by rw [one]; decide)
        · exact l
      rename_i yes'
      cases ok : Nat.blt p x && Nat.blt q x
      · exact l
      simp only [Bool.and_eq_true,Nat.blt_eq] at ok
      obtain ⟨lp,lq⟩ := ok
      have den : value g cd e x = if value g cd e p < value g cd e q then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
      exact l.test (by rw [den]; split <;> decide) (h.mp yes')
    · rename_i y nd
      cases lt : Nat.blt y x
      · exact l
      have den : value g cd e x = if value g cd e y = 0 then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨Nat.blt_eq.mp lt,trivial⟩ : allBelow _ [_])
      refine tested_ok hc n _ y _ (by
        cases ok : yes && compares (bare g) y
        · exact l
        · exact l.test (by rw [den]; split <;> decide) (h.mp (Bool.and_eq_true_iff.mp ok).1)) ?_
      rw [den] at h
      cases yes <;> by_cases z : value g cd e y = 0 <;> simp_all
    · rename_i p q nd
      cases ok : yes && Nat.blt p x && Nat.blt q x
      · exact l
      simp only [Bool.and_eq_true,Nat.blt_eq] at ok
      obtain ⟨⟨rfl,lp⟩,lq⟩ := ok
      have den : value g cd e x = value g cd e p &&& value g cd e q :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
      have ne := h.mp rfl
      rw [den] at ne
      refine tested_ok hc n _ q _ (tested_ok hc n _ p fs l ⟨fun _ z => ne ?_,fun _ => rfl⟩) ⟨fun _ z => ne ?_,fun _ => rfl⟩
      · rw [z,Nat.zero_and]
      · rw [z,Nat.and_zero]
    · exact l

/-- What a test on the way says inside a region. -/
def learnt (g : Nodes) (yes : Bool) (i : Nat) (fs : List Nat) : List Nat := tested (bare g) 16 yes i (learn (bare g) 16 yes i fs)

/-- In a turn and after the loop its index is at most the count. -/
def tallied (g : Nodes) (h : Head) (fs : List Nat) : List Nat := cond (few (bare g) fs h.count) (note (bare g) h.i fs) fs

private theorem tallied_ok {g cd e fs} {h : Head} (l : Low g cd e fs) (le : value g cd e h.i ≤ value g cd e h.count)
    (lt : ∀ i, value g cd e i < W) : Low g cd e (tallied g h fs) := by
  unfold tallied
  cases f : few (bare g) fs h.count
  · exact l
  · exact l.note (Nat.lt_of_le_of_lt le (few_ok f l lt))

/-! ### A table

The region on top as an array of words. A turn can read and write any of them,
and the region stays as long as it is. The test that the index is below the
number of words is a step of the source, and here a fact. -/

/-- Node `x` is 32 times node `i`. -/
def words32 (c : Ctx) (x i : Nat) : Bool :=
  match c.node x with
  | some (.op .shl [f,j]) => decide (j = i ∧ f < x ∧ i < x) && isNum c f 5
  | some (.num a) => match c.node i with
    | some (.num b) => Nat.beq a (wshl 5 b)
    | _ => false
  | _ => false

private theorem words32_ok {g cd e x i} (hc : CtxOk g (bare g)) (h : words32 (bare g) x i = true) :
    value g cd e x = wshl 5 (value g cd e i) := by
  unfold words32 at h
  split at h
  · rename_i f j nd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,lf,li⟩,hf⟩ := h
    have d : value g cd e x = Tarn.Op.shl.eval [value g cd e f,value g cd e j] :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lf,li,trivial⟩ : allBelow _ [_,_])
    rw [d,isNum_ok hc hf]; rfl
  · rename_i a nd
    split at h
    · rename_i b ni
      rw [show value g cd e x = a from Kernel.den_num _ _ _ _ _ (ctx_node hc nd),
        show value g cd e i = b from Kernel.den_num _ _ _ _ _ (ctx_node hc ni)]
      exact Nat.eq_of_beq_eq_true h
    · cases h
  · cases h

/-- Node `a` is `32 * i` past a node that is `first`. Where the region starts at
    the literal `lit` the sum can be a number. -/
private def directSpot (c : Ctx) (first : Nat → Bool) (lit : Option Nat) (a i : Nat) : Bool :=
  match c.node a with
  | some (.op .add [x,y]) => decide (x < a ∧ y < a) && ((words32 c x i && first y) || (first x && words32 c y i))
  | some (.num b) => match lit,c.node i with
    | some z,some (.num n) => Nat.beq b (wadd (wshl 5 n) z)
    | _,_ => false
  | _ => false

private theorem wadd_comm (a b : Nat) : wadd a b = wadd b a := congrArg (· % W) (Nat.add_comm a b)

private theorem directSpot_ok {g cd e a i first lit A} (hc : CtxOk g (bare g)) (h : directSpot (bare g) first lit a i = true)
    (hf : ∀ x, first x = true → value g cd e x = A) (hl : ∀ z, lit = some z → z = A) :
    value g cd e a = wadd (wshl 5 (value g cd e i)) A := by
  unfold directSpot at h
  split at h
  · rename_i x y nd
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    obtain ⟨⟨lx,ly⟩,h⟩ := h
    have d : value g cd e a = wadd (value g cd e x) (value g cd e y) :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [d,words32_ok hc h1,hf _ h2]
    · rw [d,words32_ok hc h2,hf _ h1,wadd_comm]
  · rename_i b nd
    split at h
    · rename_i z n ni
      rw [show value g cd e a = b from Kernel.den_num _ _ _ _ _ (ctx_node hc nd),
        show value g cd e i = n from Kernel.den_num _ _ _ _ _ (ctx_node hc ni),← hl z rfl]
      exact Nat.eq_of_beq_eq_true h
    · cases h
  · cases h


private theorem advance_word (x y z : Nat) :
    wadd (wadd (wshl 5 x) z) (wshl 5 y) = wadd (wshl 5 (wadd x y)) z := by
  simp only [wshl, ite_eq_left (show 5 < 256 by decide), wadd]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.add_mul]
  rw [Nat.add_right_comm]


/-- A fixed displacement from another cell can reuse its byte address.
    The index is still checked against the table length independently. -/
private def spotFrom (c : Ctx) (first : Nat → Bool) (lit : Option Nat) : Nat → Nat → Nat → Bool
  | 0,a,i => directSpot c first lit a i
  | fuel+1,a,i => directSpot c first lit a i ||
    match c.node a,c.node i with
    | some (.op .add [prev,step]),some (.op .add [j,d]) =>
      decide (prev < a ∧ step < a ∧ j < i ∧ d < i) && words32 c step d && spotFrom c first lit fuel prev j
    | _,_ => false

def spot (c : Ctx) (first : Nat → Bool) (lit : Option Nat) (a i : Nat) : Bool :=
  spotFrom c first lit 4 a i

private theorem spot_ok {g cd e a i first lit A} (hc : CtxOk g (bare g)) (h : spot (bare g) first lit a i = true)
    (hf : ∀ x, first x = true → value g cd e x = A) (hl : ∀ z, lit = some z → z = A) :
    value g cd e a = wadd (wshl 5 (value g cd e i)) A := by
  unfold spot at h
  generalize 4 = fuel at h
  induction fuel generalizing a i with
  | zero => exact directSpot_ok hc h hf hl
  | succ fuel ih =>
    rw [spotFrom] at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact directSpot_ok hc h hf hl
    split at h
    · rename_i prev step j d na ni
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨lp,ls,lj,ld⟩,hd⟩,hp⟩ := h
      have addr : value g cd e a = wadd (value g cd e prev) (value g cd e step) :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc na) (⟨lp,ls,trivial⟩ : allBelow _ [_,_])
      have idx : value g cd e i = wadd (value g cd e j) (value g cd e d) :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc ni) (⟨lj,ld,trivial⟩ : allBelow _ [_,_])
      rw [addr,idx,ih hp,words32_ok hc hd,advance_word]
    · cases h

/-- Cheap literal and direct test checks before computing bounds. -/
private def directlyBelow (c : Ctx) (fs : List Nat) (i n : Nat) : Bool :=
  (match c.node i,c.node n with
    | some (.num a),some (.num b) => Nat.blt a b
    | _,_ => false) ||
  fs.any fun t => match c.node t with
    | some (.op .lt [x,y]) => decide (x = i ∧ y = n ∧ x < t ∧ y < t)
    | _ => false

private theorem directlyBelow_ok {g cd e fs i n} (l : Low g cd e fs) (hc : CtxOk g (bare g)) (h : directlyBelow (bare g) fs i n = true) :
    value g cd e i < value g cd e n := by
  unfold directlyBelow at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · split at h
    · rename_i a b ni nn
      rw [show value g cd e i = a from Kernel.den_num _ _ _ _ _ (ctx_node hc ni),
        show value g cd e n = b from Kernel.den_num _ _ _ _ _ (ctx_node hc nn)]
      exact Nat.blt_eq.mp h
    · cases h
  · obtain ⟨t,mem,h⟩ := List.any_eq_true.mp h
    split at h
    · rename_i x y nd
      obtain ⟨rfl,rfl,lx,ly⟩ := of_decide_eq_true h
      have ne := l.tests t mem (by unfold isTest; rw [nd])
      have d : value g cd e t = if value g cd e x < value g cd e y then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
      rw [d] at ne
      split at ne
      · assumption
      · exact absurd rfl ne
    · cases h

def isBelow (c : Ctx) (fs : List Nat) (i n : Nat) : Bool :=
  directlyBelow c fs i n || ordered c fs i n 1 || belowBySub c fs i n || belowMod c fs i n || belowReverse c fs i n || belowByCases c fs i n

private theorem isBelow_ok {g cd e fs i n} (l : Low g cd e fs) (lt : ∀ j, value g cd e j < W)
    (h : isBelow (bare g) fs i n = true) : value g cd e i < value g cd e n := by
  simp only [isBelow,Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact directlyBelow_ok l (bare_ok g) h
  · exact ordered_ok l lt h
  · exact belowBySub_ok l lt h
  · exact belowMod_ok l lt h
  · exact belowReverse_ok l lt h
  · exact belowByCases_ok l lt h

/-- Node `a` is where word `i` of the region lies, which ends after `n` words. -/
def inTable (c : Ctx) (first : Nat → Bool) (lit : Option Nat) (fs : List Nat) (stop a i n : Nat) : Bool :=
  spot c first lit a i && spot c first lit stop n && isBelow c fs i n && few c fs n

/-- Reuse the same word and bound checks at every depth. -/
def Stand.cell (up : Stand) (g : Nodes) (base : Nat) (fs : List Nat) (stop : Stop) (depth a i n : Nat) : Bool :=
  match depth with
  | 0 => inTable (bare g) (up.starts g base) (up.literal base) fs stop.top a i n
  | k+1 => up.parents[k]?.any fun (last,origin) =>
    let start : Stand := {over := origin, most := 0}
    inTable (bare g) (start.starts g base) (start.literal base) fs last a i n

/-- MLOAD of the word at node `a`, which becomes word `j`. -/
def peekAt (g : Nodes) (w : Witness) (stop : Stop) (code : List Nat) (a j : Nat) (s : CState) : Option CState :=
  let r := w.atN j
  let ts := drop 1 s.tags
  if stop.calm g [j] = true ∧ opcode code s.pc = some (ofStock .mload,s.pc+1) ∧ operands g w s.tags [a] = true ∧
      (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r ts = true then
    some ⟨s.pc+1,.is r :: ts,stamp (remember (live r) s.mem) (fixedTable s.mem)⟩ else none

/-- MSTORE of node `x` at node `a`, which lies in the region. -/
def pokeAt (g : Nodes) (w : Witness) (code : List Nat) (base a x cap : Nat) (s : CState) : Option CState :=
  let pc := PackedCall.boundedPc code s.pc 1 cap
  let ts := drop 2 s.tags
  if opcode code pc = some (ofStock .mstore,pc+1) ∧ operands g w s.tags [a,x] = true ∧ tidy base ts s.mem = true then
    some ⟨pc+1,ts,stamp (remember flat s.mem) (fixedTable s.mem)⟩ else none

private theorem cell_mem {mem : Nat → Nat} {at_ i : Nat} {bs : List Nat} (h : bytesAt mem at_ bs.length = bs) (fits : 32*i+32 ≤ bs.length) :
    loadWord mem (at_+32*i) = cellOf bs i := by
  have get (k) (hk : k < bs.length) : bs.getD k 0 = mem (at_+k) % 256 := by
    have : (bytesAt mem at_ bs.length).getD k 0 = mem (at_+k) % 256 := bytesAt_getD _ _ _ _ hk
    rwa [h] at this
  unfold cellOf loadWord
  refine congrArg (beNat · 0) (bytesAt_congr _ _ _ fun k hk => ?_)
  show _ = bs.getD (32*i+k) 0 % 256
  rw [get _ (by omega),Nat.mod_mod,Nat.add_assoc]

theorem peek_ok {g w gr} {stop : Stop} {d a i j code cd ex s t z k} (v : Valid g w)
    (h : peekAt g w stop code a j s = some t)
    (there : ∀ e, z e → Bounded e → ∀ mem, Held g cd gr stop e mem → d ≤ gr.below ∧ value g cd e a = gr.base d + 32 * value g cd e i ∧ 32 * value g cd e i + 32 ≤ (e.arr d).length)
    (next : Going g w gr stop code cd ex t (Reach [j] z) k) :
    Going g w gr stop code cd ex s z fun e own => k (bindWord e j (cellOf (e.arr d) (value g cd e i))) own := by
  intro e own m hz he hm hh
  simp only [peekAt,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨calm,dec,args,node,fr⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  obtain ⟨live,at_,fits⟩ := there e hz he _ hh
  have ha : cellOf (e.arr d) (value g cd e i) < W := loadWord_lt _ _
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
  subst eq
  refine onward (m' := frame ⟨s.pc+1,cellOf (e.arr d) (value g cd e i)::rest,mem⟩ own ex.ret) ?_
    (next _ _ _ (reach_bind hz j _) (bounded he ha) ⟨rfl,bound v ha node fr hs,stamp_ok _ (rebind_mem fr _ hm.2.2)⟩ (held_same calm (same_bind _ _ _) hh))
  refine step_next dec ?_
  simp only [execI]
  rw [at_,cell_mem (hh.2.read d live) fits]

private theorem length_setRegion (a : Nat → List Nat) (d : Nat) (bs : List Nat) (len : bs.length = (a d).length) (k : Nat) :
    (setRegion a d bs k).length = (a k).length := by
  by_cases eq : k = d
  · rw [eq,setRegion_eq,len]
  · rw [setRegion_ne _ _ eq]

theorem poke_ok {g w gr} {stop : Stop} {d a i x code cd ex s t z k cap} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (h : pokeAt g w code gr.lit a x cap s = some t)
    (there : ∀ e, z e → Bounded e → ∀ mem, Held g cd gr stop e mem → (d = 0 ∨ gr.edit d = true) ∧ d ≤ gr.below ∧ value g cd e a = gr.base d + 32 * value g cd e i ∧ 32 * value g cd e i + 32 ≤ (e.arr d).length)
    (capOk : ∀ e, z e → gr.at_ + (contents e).length ≤ cap)
    (next : Going g w gr stop code cd ex t (fun e' => ∃ e, z e ∧ e' =
      refill e (setRegion e.arr d (splice (e.arr d) (32 * value g cd e i) (bytesOf 32 (value g cd e x))))) k) :
    Going g w gr stop code cd ex s z fun e own =>
      k (refill e (setRegion e.arr d (splice (e.arr d) (32 * value g cd e i) (bytesOf 32 (value g cd e x))))) own := by
  intro e own m hz he hm hh
  have lo := Nat.le_trans (gr.low d) (gr.room d)
  simp only [pokeAt,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args,tid⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  obtain ⟨edit,live,at_,fits⟩ := there e hz he _ hh
  have hmem := hh.2.read d live
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
  subst eq
  have len : (bytesOf 32 (value g cd e x)).length = 32 := bytesOf_length _ _
  have all := splice_length (e.arr d) (bytesOf 32 (value g cd e x)) (32 * value g cd e i)
  let bs := splice (e.arr d) (32 * value g cd e i) (bytesOf 32 (value g cd e x))
  let mem' := storeWord mem (value g cd e a) (value g cd e x)
  have bytes : bytesAt mem' (gr.base d) bs.length = bs := by
    unfold mem' bs
    rw [all,at_]
    generalize ho : 32 * value g cd e i = o at fits
    have cut : (e.arr d).length = o + (32 + ((e.arr d).length - (o+32))) := by omega
    have part (p n) (h : p + n ≤ (e.arr d).length) : bytesAt mem (gr.base d+p) n = ((e.arr d).drop p).take n := by
      have : bytesAt mem (gr.base d) (p + (n + ((e.arr d).length - (p+n)))) = e.arr d := by
        rw [show p + (n + ((e.arr d).length - (p+n))) = (e.arr d).length by omega]; exact hmem
      rw [← this,bytesAt_add,List.drop_left' (bytesAt_length ..),bytesAt_add,List.take_left' (bytesAt_length ..)]
    rw [splice_in (by rw [len]; exact fits)]
    conv => lhs; rw [cut,bytesAt_add,bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun k hk => congrArg (· % 256) (storeWord_out _ _ _ (.inl (by omega)))).trans ?_
      exact part 0 o (by omega)
    congr 1
    · rw [bytesAt_word,loadWord_store_same,Nat.mod_eq_of_lt (value_lt gw he cd x)]
    · rw [len]
      refine (bytesAt_congr _ _ _ fun k hk => congrArg (· % 256) (storeWord_out _ _ _ (.inr (by omega)))).trans ?_
      rw [show gr.base d + o + 32 = gr.base d + (o+32) by omega,part _ _ (by omega)]
      exact List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)

  have top := capOk e hz
  have limit : value g cd e a ≤ cap := by
    rw [at_]
    cases d with
    | zero =>
      change gr.base 0 + (e.arr 0).length ≤ cap at top
      omega
    | succ j =>
      have bound := (hh.2.2.1 j live).2.1
      have le := Nat.le_trans (gr.floor_le (Nat.zero_le j)) (gr.room 0)
      unfold Regions.at_ at top
      omega
  refine PackedCall.boundedPc_ok (slot := 1) ex rfl limit ?_
  refine onward (m' := frame ⟨(PackedCall.boundedPc code s.pc 1 cap)+1,rest,mem'⟩ own ex.ret) (step_next dec rfl)
    (next _ own _ ⟨e,hz,rfl⟩ he (withTable_ok _ (filled_state lw tid hs hm.2.2 fun k hk =>
      storeWord_out _ _ _ (.inl (by rw [at_]; omega)))) ?_)
  have len := length_setRegion e.arr d bs all
  refine ⟨⟨(fill_value gw cd e _ _).trans (hh.1.1.trans (congrArg _ (len 0).symm)),
    fun l is => (fill_value gw cd e _ _).trans ((hh.1.2 l is).trans (congrArg _ (len 1).symm))⟩,?_⟩
  cases d with
  | zero =>
    exact ⟨bytes,hh.2.2.1.keep (fun i _ hi => storeWord_out _ _ _ (.inl
      (Nat.lt_of_lt_of_le hi (Nat.le_trans (gr.room _) (by rw [at_]; exact Nat.le_add_right _ _))))),hh.2.2.2⟩
  | succ j =>
    have bound := (hh.2.2.1 j live).2.1
    have ok := edit.resolve_left (by simp)
    have outside (i) (h : i < gr.base (j+1) ∨ gr.floor j ≤ i) : mem' i = mem i :=
      storeWord_out _ _ _ (by rw [at_]; omega)
    refine ⟨(bytesAt_congr _ _ _ fun i _ => ?_).trans hh.2.1,
      hh.2.2.1.replace ?_ (by rw [all]; exact bound) bytes outside,hh.2.2.2⟩
    · have le := Nat.le_trans (gr.floor_le (Nat.zero_le j)) (gr.room 0)
      exact congrArg (· % 256) (outside _ (.inr (Nat.le_trans le (Nat.le_add_right _ _))))
    · intro old eq
      unfold Regions.Keeps
      simp only [ok,ite_true]
      exact all.trans ((hh.2.2.1 j live).2.2 _ eq).length

/-- A temporary suffix is written immediately after the active list. Its
    writes cannot replace any byte of the list the caller will keep. -/
def Grow.suffix : Grow → Bool
  | .done _ => true
  | .put _ _ p | .raw _ _ _ p | .bytes _ _ _ _ p => p.suffix
  | _ => false

/-- The sole turn appends one zero word. There is no carried state besides
    the index and no way out before the last turn. -/
def zeroTurn (g : Nodes) (h : Head) (start at_ : Nat) (pace : Pace) (body : Grow) : Bool :=
  match pace,body with
  | .words last,.put x end_ (.next [] []) =>
    decide (h.js = [] ∧ h.xs = [] ∧ last = end_ ∧ (bare g).node h.i = some (.wvar h.i)) &&
    isNum (bare g) x 0 && paced g h [] start at_ last
  | _,_ => false

private theorem zeroTurn_run {g h start at_ pace body} (ok : zeroTurn g h start at_ pace body = true)
    (cd : TxCall) (ex : Extra) (rest : Tail) (e : Kernel.Env) :
    h.evalB (value g cd) (body.run (value g cd) cd ex) rest e =
      rest (lay (bindWord e h.i (value g cd e h.count))
        (contents e ++ List.replicate (32 * value g cd e h.count) 0)) := by
  unfold zeroTurn at ok
  split at ok <;> try contradiction
  rename_i last x end_
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨js,xs,_,_⟩,zero⟩,_⟩ := ok
  have z (u : Kernel.Env) : value g cd u x = 0 := isNum_ok (bare_ok g) zero
  have word : bytesOf 32 0 = List.replicate 32 0 := by decide
  unfold Head.evalB
  simp only [js,xs,List.map_nil,Head.env,carry,Grow.run,assign,z,word]
  generalize value g cd e h.count = n
  suffices ∀ m bs, grow (fun _ _ bs us k => k [] (bs ++ List.replicate 32 0) us)
      (fun _ bs us => rest (refill (bindWord e h.i n) (topped bs us))) n m [] bs (unders e) =
      rest (lay (bindWord e h.i n) (bs ++ List.replicate (32*m) 0)) from this n (contents e)
  intro m
  induction m with
  | zero => intro bs; simp only [grow,Nat.mul_zero,List.replicate_zero,List.append_nil]; rfl
  | succ m ih =>
    intro bs
    rw [grow,ih,List.append_assoc,Nat.mul_succ]
    rfl

/-- From a literal at or past the last byte of the full runtime all
    CODECOPY reads are zero, including the first one. -/
private theorem pastCode {code : List Nat} {off : Nat} (h : code.length ≤ off) (i : Nat) :
    EVM.bytesFrom code off i = 0 := by
  simp [EVM.bytesFrom,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : code.length ≤ off+i)]

def allocation (g : Nodes) (base first count : Nat) : Option (Nat × Nat) :=
  if isNum (bare g) first base then
    match (bare g).node count with
    | some (.num n) => some (base,n)
    | _ => none
  else none

/-- The operands are the current end on top of the count. The count
    remains as the final loop index. The literal includes all bytes after
    the instructions. No bound is supplied for creation code. -/
def zeroCopy (g : Nodes) (w : Witness) (code : List Nat) (suffix : Option Nat)
    (base : Nat) (stop : Stop) (h : Head) (s : CState) : Option CState :=
  match suffix,opcode code (s.pc+5) with
  | some bytes,some (.push off,q) =>
    let ts := drop 2 s.tags
    let r := w.atN h.i
    if (opcode code s.pc = some (.dup 2,s.pc+1) ∧
        opcode code (s.pc+1) = some (.push 5,s.pc+3) ∧
        opcode code (s.pc+3) = some (.shl,s.pc+4) ∧
        opcode code (s.pc+4) = some (.swap 1,s.pc+5) ∧
        opcode code q = some (.swap 1,q+1) ∧ opcode code (q+1) = some (.codecopy,q+2)) ∧
        code.length + bytes ≤ off ∧ operands g w s.tags [stop.top,h.count] = true ∧
        (bare w.low).node r = some (.wvar h.i) ∧ fresh w.low h.i r ts = true ∧
        tidy base ts (remember (live r) s.mem) = true then
      some ⟨q+2,.is r :: ts,stamp (remember flat (remember (live r) s.mem)) (allocation g base stop.top h.count)⟩ else none
  | _,_ => none

private theorem zeroSteps {code cd pc q off own dst n mem run} {ex : Extra} {st : List Nat}
    (d0 : opcode code pc = some (.dup 2,pc+1)) (d1 : opcode code (pc+1) = some (.push 5,pc+3))
    (d2 : opcode code (pc+3) = some (.shl,pc+4)) (d3 : opcode code (pc+4) = some (.swap 1,pc+5))
    (d4 : opcode code (pc+5) = some (.push off,q)) (d5 : opcode code q = some (.swap 1,q+1))
    (d6 : opcode code (q+1) = some (.codecopy,q+2))
    (size : (ex.full code).length ≤ off) (len : wshl 5 n = 32*n)
    (next : From cd (ex.full code) (frame ⟨q+2,n::st,EVM.write mem dst (32*n) (fun _ => 0)⟩ own ex.ret) run) :
    From cd (ex.full code) (frame ⟨pc,dst::n::st,mem⟩ own ex.ret) run := by
  rw [opcode_eq] at d0 d1 d2 d3 d4 d5 d6
  refine onward (step_next (i := .dup 2) (m' := ⟨pc+1,n::dst::n::st,mem⟩) (ex.fetch d0) rfl) <|
    onward (step_next (i := .push 5) (ex.fetch d1) rfl) <|
    onward (step_next (i := .shl) (m' := ⟨pc+4,wshl 5 n::dst::n::st,mem⟩) (ex.fetch d2) rfl) <|
    onward (step_next (i := .swap 1) (m' := ⟨pc+5,dst::wshl 5 n::n::st,mem⟩) (ex.fetch d3) rfl) <|
    onward (step_next (i := .push off) (ex.fetch d4) rfl) <|
    onward (step_next (i := .swap 1) (m' := ⟨q+1,dst::off::wshl 5 n::n::st,mem⟩) (ex.fetch d5) rfl) <|
    onward (step_next (i := .codecopy) (m' := ⟨q+2,n::st,EVM.write mem dst (32*n) (fun _ => 0)⟩) (ex.fetch d6) ?_) next
  rw [← show EVM.bytesFrom (ex.full code) off = fun _ => 0 from funext (pastCode size),← len]
  rfl

/-- The copy takes the place of every turn. -/
def zeroLoop (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (o : Way)
    (h : Head) (at_ : Nat) (pace : Pace) (body : Grow) (up : Stand) (fs : List Nat)
    (stop : Stop) (B : Nat) (s : CState) : Option CState :=
  cond (o.suffix.isSome && zeroTurn g h stop.top at_ pace body && Nat.ble B (2^241) &&
        few (bare g) fs h.count && up.calm g [h.i] && stop.calm g [h.i])
    ((o.go s).bind (zeroCopy g w code o.suffix base stop h)) none

/-- After a zero fill, the final index equals the count. Keep the exit
    comparison as a lower bound on the size of the table. -/
def filledFacts (g : Nodes) (h : Head) (fs : List Nat) : List Nat :=
  let facts := note (bare g) h.i (kept g [h.i] fs)
  let c := bare g
  match c.node h.count with
  | some (.num _) =>
    if h.i < h.test ∧ h.count < h.test ∧
      c.node h.test = some (.op .lt [h.i,h.count]) ∧
      c.node (h.test+1) = some (.op .iszero [h.test]) then (h.test+1)::facts else facts
  | _ => facts

private theorem filledFacts_ok {g cd e u fs} {h : Head}
    (l : Low g cd u (note (bare g) h.i (kept g [h.i] fs)))
    (eq : value g cd u h.i = value g cd e h.count) : Low g cd u (filledFacts g h fs) := by
  unfold filledFacts
  dsimp only
  split <;> try exact l
  rename_i count hc
  split <;> try exact l
  rename_i ok
  obtain ⟨hi,hn,test,exit⟩ := ok
  have num (a) : value g cd a h.count = count := Kernel.den_num _ _ _ _ _ (ctx_node (bare_ok g) hc)
  have cmp : value g cd u h.test = if value g cd u h.i < value g cd u h.count then 1 else 0 :=
    Kernel.den_op P cd.toCall Kernel.noLoops u g (ctx_node (bare_ok g) test) (⟨hi,hn,trivial⟩ : allBelow _ [_,_])
  have done : value g cd u (h.test+1) = if value g cd u h.test = 0 then 1 else 0 :=
    Kernel.den_op P cd.toCall Kernel.noLoops u g (ctx_node (bare_ok g) exit) (⟨Nat.lt_succ_self _,trivial⟩ : allBelow _ [_])
  simp only [cmp,eq,num,Nat.lt_irrefl,ite_false,ite_true] at done
  exact l.test (Nat.le_of_eq done) (by rw [done]; decide)

/-- A raw copy starting at zero can take a full word length. Charge the
    whole address space so a later append still needs a non-wrapping end. -/
def rawRoom (B len : Nat) (fs : List Nat) : Bool :=
  Nat.ble B 1 || (Nat.ble B (2^241) && elem len fs)

private theorem rawRoom_ok {g cd e fs B start len} (gw : g.all wordy = true)
    (he : Bounded e) (low : Low g cd e fs) (lt : start < B)
    (ok : rawRoom B len fs = true) :
    start + value g cd e len < W ∧ value g cd e len ≤ copyBound (bare g) fs len := by
  have bound := value_lt gw he cd len
  have big : 2^241 + 2^160 < W := by decide
  simp only [rawRoom,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
  have width := copyBound_ok _ low bound
  cases near : elem len fs
  · simp only [near,Bool.false_eq_true,and_false,or_false] at ok
    exact ⟨by omega,width⟩
  · have := low.small _ (mem_of near)
    exact ⟨by omega,width⟩

/-- `fs` are what is known, as in `checkFrom`. The region on top stands on
    `up`, and ends below `B` and at node `stop`. `turn` is where a turn of the
    loop around ends. `fin` checks what takes the bytes. The steps of the region
    under this one are checked for that one: it is as it was, or longer by what
    `under` wrote. What a turn adds counts as often as `atMost` says that the
    loop turns, so a loop in a turn of another needs a test that its count is
    small, and one whose turns leave the region alone needs none. The index of a
    turn is small where the count is. A region can end where the last step left
    it: nothing in the code says that one is closed. -/
def Grow.check (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (o : Way) :
    Grow → (List Nat → Stop → Nat → CState → Bool) → Stand → List Nat → Stop → Nat → CState → Option Turn → Bool
  | .done size,fin,_,fs,stop,_,s,turn => turn.isNone && ((o.go s).any (fin fs stop size) || fin fs stop size s)
  | .read q j p,fin,up,fs,stop,B,s,turn => up.calm g [j] && ((o.go s).bind fun t => loadB g w stop code base fs t q j).any
      (check g w code base o p fin up (readFacts g q j fs) stop B · turn)
  | .look q j p,fin,up,fs,stop,B,s,turn => up.calm g [j] && ((o.go s).bind fun t => lookB g w stop code t q j).any
      (check g w code base o p fin up (kept g [j] fs) stop B · turn)
  | .said off j p,fin,up,fs,stop,B,s,turn => up.calm g [j] && ((o.go s).bind fun t => sayB g w stop code base t off j).any
      (check g w code base o p fin up (kept g [j] fs) stop B · turn)
  | .require i data p,fin,up,fs,stop,B,s,turn => (o.go s).any fun t => (DAG.fork g w code t i).any fun (a,b) =>
      o.bad b data && check g w code base o p fin up (learnt g true i fs) stop B a turn
  | .fork i a b,fin,up,fs,stop,B,s,turn => (o.go s).any fun t => (DAG.fork g w code t i).any fun (x,y) =>
      check g w code base o a fin up (learnt g true i fs) stop B x turn &&
      check g w code base o b fin up (learnt g false i fs) stop B y turn
  | .write temp x y p,fin,up,fs,stop,B,s,turn => ((o.go s).bind (store g w code · temp x y)).any
      (check g w code base o p fin up fs stop B · turn)
  | .put x stop' p,fin,up,fs,stop,B,s,turn => Nat.ble B (2^241) && ((o.go s).bind (putWord g w code base stop.top stop' x B)).any
      (check g w code base o p fin up fs {stop with top := stop'} (B+32) · turn)
  | .peek d i n a j p,fin,up,fs,stop,B,s,turn => up.calm g [j] && up.cell g base fs stop d a i n &&
      ((o.go s).bind (peekAt g w stop code a j)).any (check g w code base o p fin up (kept g [j] fs) stop B · turn)
  | .poke d i n a x p,fin,up,fs,stop,B,s,turn => up.cell g base fs stop d a i n &&
      ((o.go s).bind (pokeAt g w code base a x B)).any (check g w code base o p fin up fs stop B · turn)
  | .under x stop' p,fin,up,fs,stop,B,s,turn => match stop.low,stop.room with
    | some l,.bytes n => Nat.ble 32 n && ((o.go s).bind (putUnder g w code base l stop' x)).any
      (check g w code base o p fin up fs {stop with low := some stop', room := .bytes (n-32)} B · turn)
    | _,_ => false
  | .bytes off len last stop' p,fin,up,fs,stop,B,s,turn => Nat.ble B (2^241) && elem len fs &&
      ((o.go s).bind (putBytes g w code base stop.top stop' off len last)).any
        (check g w code base o p fin up fs {stop with top := stop'} (B+(2^160+32)) · turn)
  | .raw off len stop' p,fin,up,fs,stop,B,s,turn => rawRoom B len fs &&
      ((o.go s).bind (putRaw g w code base stop.top stop' off len B (copyBound (bare g) fs len))).any
        (check g w code base o p fin up fs {stop with top := stop'} (B+copyBound (bare g) fs len) · turn)
  | .part n x y stop' p,fin,up,fs,stop,B,s,turn => Nat.ble B (2^241) && ((o.go s).bind (putPart g w code base stop.top stop' n x y B)).any
      (check g w code base o p fin up fs {stop with top := stop'} (B+32) · turn)
  | .reply full len last stop' p,fin,up,fs,stop,B,s,turn => Nat.ble B (2^241) && elem len fs &&
      ((o.go s).bind (putReply g w code base stop.top stop' full len last)).any
        (check g w code base o p fin up fs {stop with top := stop'} (B+(2^160+32)) · turn)
  | .loop h at_ pace body rest,fin,up,fs,stop,B,s,turn =>
      ((zeroLoop g w code base o h at_ pace body up fs stop B s).any fun t =>
        check g w code base o rest fin up (filledFacts g h fs) {stop with top := at_}
          (B+32*atMost (bare g) fs h.count) t turn) ||
      let far := B + atMost (bare g) fs h.count*pace.room
      let head := fun n => ({top := at_, low := stop.low.map h.heir, room := .bytes n} : Stop)
      Nat.ble B (2^241) && (pace.free || few (bare g) fs h.count) && (body.still || (body.deaf && rest.deaf)) && up.calm g h.ids &&
      (stop.room.split h.count).any fun (each,left) =>
      (o.go s).any fun t => (o.join t).any fun j => headOk g w h body.binds t j && stop.leads (head left) g h body.binds pace &&
        j.tags.all flat && decide (remember flat j.mem = j.mem) && (o.go j).any fun u =>
          (DAG.loopFork g w code u h.test).any fun (a,b) =>
            check g w code base o body (fun _ _ _ _ => false) {up with most := far} (h.test :: tallied g h (kept g h.ids fs)) (head each) far a
              (some ⟨(head left).after pace,far+pace.room,turned w h j,head left,b,settles w h.js body.binds b⟩) &&
            check g w code base o rest fin up (tallied g h (kept g h.ids fs)) (head left) (far+pace.room) b turn
  | .next js ys,_,_,_,stop,B,s,turn => turn.any fun q => Nat.ble B q.most && (o.go s).any fun t =>
      endsB g w stop q.last code t q.head js ys
  | .leave js ys,_,_,_,stop,B,s,turn => turn.any fun q => q.free && Nat.ble B q.most && (o.go s).any fun t =>
      endsB g w stop q.at_ code t q.past js ys
  | .built start room none b f out p,fin,up,fs,stop,B,s,turn =>
      if f.across then
        b.suffix && up.calm g out.binds && stop.calm g out.binds &&
          check g w code base o b (fun _ stop' size t => f.hand g w code base o.go up.over up.most stop'.top size (elem · fs) out
            (check g w code base o p fin up (kept g out.binds fs) stop B · turn) t) up fs stop B s none
      else
      let ids := b.binds ++ out.binds
      Nat.ble B (2^241) && Nat.ble room (2^32) && (b.still || !out.still || p.deaf) && up.calm g ids && stop.calm g ids &&
      beyond (bare g) start stop.top (32*room) && s.tags.all flat &&
        check g w code base o b (fun fs' stop' size t => f.hand g w code base o.go (some (stop.top,room)) (B+32*room) stop'.top size (elem · fs') out
            (check g w code base o p fin up (kept g out.binds fs') stop B · turn) t)
          (up.above stop.top room (B+32*room)) fs start (B+32*room) {s with mem := remember flat s.mem} none
  | .built start room (some ⟨roof,each,count⟩) b f out p,fin,up,fs,stop,B,s,turn =>
      let ids := b.binds ++ out.binds
      let far := B + each*2^160
      Nat.ble B (2^240) && Nat.ble room (2^32) && Nat.ble each (2^32) && stop.low.isNone && few (bare g) fs count &&
      (b.still || !out.still || p.deaf) && up.calm g ids && reserved (bare g) roof stop.top each count &&
      beyond (bare g) start roof (32*room) && s.tags.all flat &&
        check g w code base o b (fun fs' stop' size t => stop'.low.any fun l => (g.take (l+1)).all (avoids out.binds) &&
            f.hand g w code base o.go (some (roof,room)) (far+32*room) stop'.top size (elem · fs') out
              (check g w code base o p fin up (kept g out.binds fs') l far · turn) t)
          ⟨some (roof,room),far+32*room,[]⟩ fs {top := start, low := some stop.top, room := .turns each count} (far+32*room)
          {s with mem := remember flat s.mem} none
  | .take f size out p,fin,up,fs,stop,B,s,turn => up.calm g out.binds && stop.calm g out.binds && (o.go s).any fun t =>
      let next := (check g w code base o p fin up (kept g out.binds fs) stop B · turn)
      if f.span == (0,0) then f.extra.isEmpty && f.hand g w code base o.go up.over up.most stop.top size (elem · fs) out next t
      else (up.range stop f.span.1 f.span.2).any fun (last,origin) =>
        (up.finish stop g w code base o.go f last t).any fun (end_,u) =>
          out.check g w code (f.sliceAt g w base end_ size u origin) (elem · fs) u (fun r => (shut r).any next)
  | .clear stop' p,fin,up,fs,stop,_,s,turn => up.starts g base stop' && s.tags.all flat &&
      check g w code base o p fin up fs {stop with top := stop'} up.most {s with mem := remember flat s.mem} turn
  | .relay ok,_,_,_,_,_,s,_ => (o.go s).any (relays code · ok)

/-- A fact is used as what it says of a word. -/
instance {g cd e fs} : CoeFun (Low g cd e fs) fun _ => ∀ i ∈ fs, value g cd e i < 2^160 := ⟨Low.small⟩

def Room.size (g : Nodes) (cd : TxCall) (e : Kernel.Env) : Room → Nat
  | .bytes n => n
  | .turns each n => each * value g cd e n

/-- The region under the one on top has its room, and `u0` bytes more that are
    held back. -/
def Roomy (g : Nodes) (cd : TxCall) (gr : Regions) (stop : Stop) (u0 : Nat) (e : Kernel.Env) : Prop :=
  stop.low.isSome = true → gr.base 1 + (e.arr 1).length + stop.room.size g cd e + u0 ≤ gr.keep

/-- What the check knows of an environment. `t0` bytes are held back for the
    turns that are left, and `u0` in the region under the one on top. -/
def Inside (g : Nodes) (cd : TxCall) (gr : Regions) (up : Stand) (fs : List Nat) (stop : Stop) (B t0 u0 : Nat) (e : Kernel.Env) : Prop :=
  Low g cd e fs ∧ gr.at_ + (contents e).length + t0 < B ∧ gr.at_ + t0 < up.most ∧ up.Fits g cd gr e ∧ Roomy g cd gr stop u0 e

private theorem reachB_self {z : Kernel.Env → Prop} (ids) (e) (h : z e) : ReachB ids z e := ⟨e,e.arr,h,.refl _ _⟩

private theorem reachB_reach {xs ys zs} {z : Kernel.Env → Prop} (hx : ∀ j ∈ xs, j ∈ zs) (hy : ∀ j ∈ ys, j ∈ zs) (e)
    (h : ReachB ys (Reach xs z) e) : ReachB zs z e := by
  obtain ⟨b,bs,⟨a,ha,s⟩,t⟩ := h
  exact ⟨a,bs,ha,(same_refill s bs).trans t hx hy⟩

private theorem reachB_reachB {xs ys zs} {z : Kernel.Env → Prop} (hx : ∀ j ∈ xs, j ∈ zs) (hy : ∀ j ∈ ys, j ∈ zs) (e)
    (h : ReachB ys (ReachB xs z) e) : ReachB zs z e := by
  obtain ⟨b,bs,⟨a,_,ha,s⟩,t⟩ := h
  exact ⟨a,bs,ha,(same_refill s bs).trans t hx hy⟩

private theorem reachB_grown {ids f} {z : Kernel.Env → Prop} (e) (h : ReachB ids (Grown z f) e) : ReachB ids z e := by
  obtain ⟨_,bs,⟨a,ha,rfl⟩,s⟩ := h
  exact ⟨a,bs,ha,s⟩

private theorem reachB_laid {ids} {z : Kernel.Env → Prop} {f : Kernel.Env → Nat → List Nat} (e)
    (h : ReachB ids (fun e' => ∃ e, z e ∧ e' = refill e (f e)) e) : ReachB ids z e := by
  obtain ⟨_,bs,⟨a,ha,rfl⟩,s⟩ := h
  exact ⟨a,bs,ha,s⟩

private theorem reachB_le {xs ys} {z z' : Kernel.Env → Prop} (h : ∀ j ∈ xs, j ∈ ys) (le : ∀ e, z' e → z e) (e)
    (r : ReachB xs z' e) : ReachB ys z e := by
  obtain ⟨a,bs,ha,f,rfl,hf⟩ := r
  exact ⟨a,bs,le a ha,f,rfl,fun j hj => hf j fun m => hj (h j m)⟩

theorem low_fill {g cd e fs a} (gw : g.all wordy = true) (l : Low g cd e fs) : Low g cd (refill e a) fs :=
  ⟨fun i m => by rw [fill_value gw]; exact l.small i m,fun i m => by rw [fill_value gw]; exact l.tests i m⟩

private theorem fits_map {g cd gr e e'} {up : Stand} (h : up.Fits g cd gr e)
    (same : ∀ o, up.over.map Prod.fst = some o → value g cd e' o = value g cd e o)
    (below : ∀ p ∈ up.parents, value g cd e' p.1 = value g cd e p.1 ∧
        ∀ o, p.2.map Prod.fst = some o → value g cd e' o = value g cd e o) : up.Fits g cd gr e' := by
  obtain ⟨top,parents⟩ := h
  constructor
  · unfold Stand.Top at *
    split <;> rename_i eq <;> simp only [eq] at top
    · exact top
    · rw [same _ (by rw [eq]; rfl)]; exact top
  intro k p hp
  obtain ⟨hk,edit,⟨bs,hs,len⟩,start⟩ := parents k p hp
  obtain ⟨last,first⟩ := below p (List.mem_of_getElem? hp)
  refine ⟨hk,edit,⟨bs,hs,last.trans len⟩,?_⟩
  split <;> rename_i eq <;> simp only [eq] at start
  · exact start
  · rw [first _ (by rw [eq]; rfl)]; exact start

private theorem fits_fill {g cd gr e a} {up : Stand} (gw : g.all wordy = true) (l : up.Fits g cd gr e) : up.Fits g cd gr (refill e a) :=
  fits_map l (fun _ _ => fill_value gw ..) fun _ _ => ⟨fill_value gw ..,fun _ _ => fill_value gw ..⟩

private theorem fits_same {g cd gr e e' ids} {up : Stand} (ok : up.calm g ids = true) (s : Same ids e e') (l : up.Fits g cd gr e) :
    up.Fits g cd gr e' := by
  have atOrigin (p) (ok : stableOrigin g ids p = true) (o) (eq : p.map Prod.fst = some o) : value g cd e' o = value g cd e o := by
    obtain _ | ⟨x,n⟩ := p <;> cases eq
    exact steady ok (Nat.lt_succ_self _) s
  obtain ⟨top,ps⟩ := Bool.and_eq_true_iff.mp ok
  refine fits_map l (atOrigin _ top) fun p m => ?_
  obtain ⟨stop,first⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ps p m)
  exact ⟨steady stop (Nat.lt_succ_self _) s,atOrigin _ first⟩

private theorem fits_above {g cd gr e mem} {up : Stand} (fits : up.Fits g cd gr e) (below : gr.Below e.arr mem) (o n most)
    (end_ : value g cd e o = gr.at_ + (contents e).length) (le : gr.at_ ≤ value g cd e o) :
    (up.above o n most).Fits g cd (gr.suspend (value g cd e o) n le e.arr) e := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  rintro (_|k) p hp
  · cases hp
    refine ⟨Nat.zero_lt_succ _,rfl,⟨_,rfl,end_⟩,?_⟩
    have top := fits.1
    change (match up.over with
      | none => gr.lit = gr.at_
      | some (o,n) => value g cd e o + 32*n = gr.at_)
    unfold Stand.Top at top
    split <;> rename_i eq <;> rw [eq] at top
    · exact top
    · obtain ⟨a,b⟩ := top
      rw [a,b]; rfl
  · obtain ⟨hk,edit,⟨bs,hs,eq⟩,first⟩ := fits.2 k p hp
    rw [← ((below k hk).2.2 bs hs).length] at eq
    exact ⟨Nat.succ_lt_succ hk,edit,⟨_,rfl,eq⟩,first⟩

private theorem size_same {g : Nodes} {cd ids e e'} {stop : Stop} (ok : stop.calm g ids = true) (s : Same ids e e') :
    stop.room.size g cd e' = stop.room.size g cd e := by
  have ok := (Bool.and_eq_true_iff.mp ok).2
  cases is : stop.room with
  | bytes n => rfl
  | turns each n =>
    rw [is] at ok
    exact congrArg (each * ·) (steady ok (Nat.lt_succ_self _) s)

private theorem size_fill {g : Nodes} (gw : g.all wordy = true) (cd : TxCall) (e : Kernel.Env) (a) (r : Room) :
    r.size g cd (refill e a) = r.size g cd e := by
  cases r with
  | bytes n => rfl
  | turns each n => exact congrArg (each * ·) (fill_value gw cd e a n)

/-- What a `Way` has to be, for each region that is open over it. -/
structure Way.Ok (o : Way) (g : Nodes) (w : Witness) (base : Nat) (code : List Nat) (cd : TxCall) : Prop where
  go : ∀ {ex : Extra} {gr : Regions} {s t stop z k}, gr.lit = base → o.go s = some t →
    Going g w gr stop code cd ex t z k → Going g w gr stop code cd ex s z k
  bad : ∀ {ex : Extra} {s data z}, o.bad s data = true → Resume w.low code cd ex s z fun _ _ => .reverts data

private theorem inside_same {g cd gr up fs B t0 u0 js a e} {stop : Stop} (ok : up.calm g js = true) (calm : stop.calm g js = true)
    (fit : Inside g cd gr up fs stop B t0 u0 a) (s : Same js a e) : Inside g cd gr up (kept g js fs) stop B t0 u0 e := by
  obtain ⟨low,len,most,fits,room⟩ := fit
  refine ⟨kept_ok low s,?_⟩
  have fits := fits_same ok s fits
  have size := size_same (cd := cd) calm s
  obtain ⟨f,rfl,_⟩ := s
  exact ⟨len,most,fits,fun is => by rw [size]; exact room is⟩

private theorem inside_reach {g cd gr up fs B t0 u0 js} {stop : Stop} {z : Kernel.Env → Prop} (ok : up.calm g js = true)
    (calm : stop.calm g js = true) (fit : ∀ e, z e → Inside g cd gr up fs stop B t0 u0 e) (e) (h : Reach js z e) :
    Inside g cd gr up (kept g js fs) stop B t0 u0 e :=
  let ⟨a,ha,s⟩ := h; inside_same ok calm (fit a ha) s

private theorem inside_grown {g cd gr up fs B t0 u0 n f} {stop : Stop} {stop'} {z : Kernel.Env → Prop} (gw : g.all wordy = true)
    (fit : ∀ e, z e → Inside g cd gr up fs stop B t0 u0 e) (len : ∀ e, z e → (f e).length ≤ (contents e).length + n) (e)
    (h : Grown z f e) : Inside g cd gr up fs {stop with top := stop'} (B+n) t0 u0 e := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨low,room,most,fits,left⟩ := fit a ha
  refine ⟨low_fill gw low,?_,most,fits_fill gw fits,fun is => by rw [size_fill gw]; exact left is⟩
  have := len a ha
  show gr.at_ + (f a).length + t0 < _
  omega

private theorem inside_yes {g w cd gr up fs B t0 u0 i} {stop : Stop} {z : Kernel.Env → Prop} (v : Valid g w) (fit : ∀ e, z e → Inside g cd gr up fs stop B t0 u0 e) (e)
    (h : z e ∧ value g cd e i ≠ 0) : Inside g cd gr up (learnt g true i fs) stop B t0 u0 e :=
  ⟨tested_ok v.given _ _ i _ (learn_ok v.given _ _ i fs (fit e h.1).1 (by simp [h.2])) (by simp [h.2]),(fit e h.1).2⟩

private theorem inside_no {g w cd gr up fs B t0 u0 i} {stop : Stop} {z : Kernel.Env → Prop} (v : Valid g w) (fit : ∀ e, z e → Inside g cd gr up fs stop B t0 u0 e) (e)
    (h : z e ∧ value g cd e i = 0) : Inside g cd gr up (learnt g false i fs) stop B t0 u0 e :=
  ⟨tested_ok v.given _ _ i _ (learn_ok v.given _ _ i fs (fit e h.1).1 (by simp [h.2])) (by simp [h.2]),(fit e h.1).2⟩

private theorem starts_ok {g w cd gr up e i base} (v : Valid g w) (gw : g.all wordy = true) (he : Bounded e) (hb : gr.lit = base)
    (fits : Stand.Fits up g cd gr e) (lt : gr.at_ < W) (h : up.starts g base i = true) : value g cd e i = gr.at_ := by
  unfold Stand.starts at h
  have fits := fits.1
  unfold Stand.Top at fits
  split at h <;> rename_i eq <;> simp only [eq] at fits
  · rw [isNum_ok v.given h,← fits,hb]
  · rw [beyond_ok gw he h,fits.1]
    rw [fits.2] at lt ⊢
    exact Nat.mod_eq_of_lt lt

private theorem lands {A L i n : Nat} (hi : i < n) (hn : n < 2^160) (top : A + L < W) (hs : A + L = (32*n + A) % W) :
    (32*i + A) % W = A + 32*i ∧ 32*i + 32 ≤ L := by
  have w : W = 2^256 := rfl
  rw [w] at top hs ⊢
  have small : 32*n + A < 2^256 := by
    rcases Nat.lt_or_ge (32*n + A) (2^256) with h | h
    · exact h
    · exact absurd hs (by omega)
  rw [Nat.mod_eq_of_lt small] at hs
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega,by omega⟩

private theorem times {x} (h : x < 2^160) : wshl 5 x = 32 * x := by
  unfold wshl
  rw [ite_eq_left (by decide),show x * 2^5 = 32 * x by omega]
  exact Nat.mod_eq_of_lt (by omega)

/-- Where word `i` lies, for a node that `inTable` accepts. -/
private theorem inTable_ok {g w cd gr up fs a i n base e} {stop : Stop} (v : Valid g w) (gw : g.all wordy = true) (he : Bounded e)
    (hb : gr.lit = base) (h : inTable (bare g) (up.starts g base) (up.literal base) fs stop.top a i n = true) (low : Low g cd e fs)
    (fits : Stand.Fits up g cd gr e) (at_ : Placed g cd gr stop e) :
    value g cd e a = gr.at_ + 32 * value g cd e i ∧ 32 * value g cd e i + 32 ≤ (contents e).length := by
  simp only [inTable,Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha,hs⟩,hi⟩,hn⟩ := h
  have ends := at_.1
  have top := value_lt gw he cd stop.top
  have lt : gr.at_ < W := by omega
  have first x h := starts_ok (i := x) v gw he hb fits lt h
  have lit z (h : up.literal base = some z) : z = gr.at_ := by
    unfold Stand.literal at h
    have fits := fits.1
    unfold Stand.Top at fits
    split at h <;> cases h
    rename_i eq
    simp only [eq] at fits
    rw [← hb,fits]
  have hi := isBelow_ok low (value_lt gw he cd) hi
  have hn := few_ok hn low (value_lt gw he cd)
  have ha := spot_ok v.given ha first lit
  have hs := spot_ok v.given hs first lit
  rw [times (Nat.lt_trans hi hn)] at ha
  rw [times hn,ends] at hs
  rw [ends] at top
  have both := lands hi hn top hs
  exact ⟨ha.trans both.1,both.2⟩

private def AtBase (g : Nodes) (cd : TxCall) (gr : Regions) (e : Kernel.Env) (d : Nat) : Option (Nat × Nat) → Prop
  | none => gr.lit = gr.base d
  | some (o,n) => value g cd e o + 32*n = gr.base d

private theorem frame_ok {g cd gr up e mem k last origin} {stop : Stop}
    (fits : Stand.Fits up g cd gr e) (held : Held g cd gr stop e mem)
    (h : up.frame stop k = some (last,origin)) :
    k ≤ gr.below ∧ value g cd e last = gr.base k + (e.arr k).length ∧ AtBase g cd gr e k origin := by
  cases k with
  | zero =>
    cases h
    refine ⟨Nat.zero_le _,held.1.1,?_⟩
    have top := fits.1
    unfold Stand.Top at top
    split at top <;> rename_i eq <;> rw [eq]
    · exact top
    · rw [top.2]; exact congrArg (· + _) top.1
  | succ k =>
    obtain ⟨hk,_,⟨bs,hs,len⟩,first⟩ := fits.2 k _ h
    refine ⟨hk,?_,?_⟩
    · rw [((held.2.2.1 k hk).2.2 bs hs).length]; exact len
    · cases origin <;> exact first

private theorem range_ok {g cd gr up e mem k n last origin} {stop : Stop}
    (fits : Stand.Fits up g cd gr e) (held : Held g cd gr stop e mem)
    (h : up.range stop k n = some (last,origin)) :
    k+n ≤ gr.below ∧ value g cd e last = gr.base (k+n) + (gathered e.arr k n).length ∧
      AtBase g cd gr e (k+n) origin ∧ gr.slice e.arr k n = some (gathered e.arr k n) := by
  induction n generalizing origin with
  | zero =>
    obtain ⟨hk,len,first⟩ := frame_ok fits held h
    exact ⟨hk,len,first,rfl⟩
  | succ n ih =>
    rw [Stand.range] at h
    split at h <;> try contradiction
    rename_i last' at_ prev first tail head
    split at h <;> try contradiction
    · rename_i eq
      subst prev
      cases h
      obtain ⟨_,len,base,span⟩ := ih tail
      obtain ⟨hk,prev,start⟩ := frame_ok fits held head
      change value g cd e at_ + 32*0 = _ at base
      have adj : gr.base (k+(n+1)) + (e.arr (k+(n+1))).length = gr.base (k+n) := prev.symm.trans base
      refine ⟨hk,?_,start,?_⟩
      · rw [gathered,List.length_append,← Nat.add_assoc,adj]; exact len
      · simp [Regions.slice,span,adj,gathered]

private theorem trail_ok {g w code o cd} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    {gr : Regions} (way : Way.Ok o g w gr.lit code cd) {ex : Extra} {k : Nat} {top last' t}
    (free : gr.Writable (k+1)) {R : Own → Run} :
    ∀ xs last s (e : Kernel.Env) own m, trail g w code gr.lit o.go xs last s = some (last',t) →
      Bounded e → At w.low cd e s m → Held g cd gr (top : Nat) e m.mem →
      value g cd e last = gr.base (k+1) + (e.arr (k+1)).length →
      value g cd e last + 32*xs.length ≤ gr.floor k →
      (∀ own m', (∀ a, At w.low cd (refill e a) t m') →
        let bs := trailing (value g cd e) (e.arr (k+1)) xs
        value g cd e last' = gr.base (k+1) + bs.length →
        Lies gr none (refill e (setRegion e.arr (k+1) bs)) m'.mem →
        From cd (ex.full code) (frame m' own ex.ret) (R own)) →
      From cd (ex.full code) (frame m own ex.ret) (R own)
  | [],last,s,e,own,m,h,he,hm,hh,len,_,next => by
    simp only [trail,Option.map_eq_some_iff] at h
    obtain ⟨u,hu,eq⟩ := h
    cases eq
    obtain ⟨ts,hu⟩ := of_cond hu
    cases hu
    refine next own m (fun a => ⟨hm.1,flat_stack lw ts hm.2.1,remember_ok (fun t x f h => flat_ok lw f h) hm.2.2⟩) len ?_
    have eq : setRegion e.arr (k+1) (e.arr (k+1)) = e.arr := by
      funext j
      by_cases h : j = k+1
      · rw [h,setRegion_eq]
      · exact setRegion_ne _ _ h
    rw [trailing,eq]; exact hh.2
  | (x,p)::xs,last,s,e,own,m,h,he,hm,hh,len,room,next => by
    obtain ⟨u,h,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',put,go⟩ := Option.bind_eq_some_iff.mp h
    simp only [trailWord,opcode_eq] at put
    split at put <;> try contradiction
    rename_i ok
    cases put
    obtain ⟨dec,args,more,tid⟩ := ok
    replace dec := ex.fetch dec
    obtain ⟨st,eq,hs⟩ := pop v args he hm.2.1
    have lo := Nat.le_trans (gr.low (k+1)) (gr.room (k+1))
    have high : gr.floor k ≤ gr.at_ := Nat.le_trans (gr.floor_le (Nat.zero_le _)) (gr.room 0)
    have ht : value g cd e top = gr.at_ + (contents e).length := hh.1.1
    have bound := value_lt gw he cd top
    rw [List.length_cons] at room
    have hp : value g cd e p = value g cd e last + 32 := by
      rw [plus_ok v.given more]; exact Nat.mod_eq_of_lt (show value g cd e last + 32 < W by omega)
    obtain ⟨pc,stack,mem⟩ := m
    have hpc : pc = s.pc := hm.1
    subst hpc
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
    subst eq
    let bs := e.arr (k+1) ++ bytesOf 32 (value g cd e x)
    let a := refill e (setRegion e.arr (k+1) bs)
    have vals : value g cd a = value g cd e := funext fun i => fill_value gw cd e _ i
    have arr : a.arr (k+1) = bs := setRegion_eq ..
    have size : bs.length = (e.arr (k+1)).length + 32 := by unfold bs; rw [List.length_append,bytesOf_length]
    refine onward (m' := frame ⟨s.pc+1,st,storeWord mem (value g cd e last) (value g cd e x)⟩ own ex.ret) (step_next dec rfl) ?_
    refine way.go (gr := gr) (stop := (top : Nat)) (z := (a = ·)) (k := fun _ => R) rfl go ?_ a own _ rfl he
      (filled_state lw tid hs hm.2.2 fun i hi => storeWord_out _ _ _ (.inl (by omega))) ⟨⟨by rw [vals]; exact ht,nofun⟩,?_⟩
    · rintro _ own' m' rfl _ hm' hh'
      refine trail_ok v gw lw way free xs p u a own' m' rest he hm' hh' (by rw [vals,arr]; omega) (by rw [vals]; omega) ?_
      intro own2 m2 hm2 bs₂ end_ lies
      unfold bs₂ at end_ lies
      simp only [vals,arr] at end_ lies
      refine next own2 m2 hm2 end_ ?_
      let b := trailing (value g cd e) bs xs
      have eq : setRegion a.arr (k+1) b = setRegion e.arr (k+1) b := by
        funext j
        by_cases hj : j = k+1
        · rw [hj,setRegion_eq,setRegion_eq]
        · rw [setRegion_ne _ _ hj,setRegion_ne _ _ hj]; exact setRegion_ne _ _ hj
      rw [eq] at lies; exact lies
    · refine hh.2.write (bs := bs) free (by omega) ?_ (fun i hi => storeWord_out _ _ _ (by omega)) rfl
      unfold bs
      rw [List.length_append,bytesOf_length,bytesAt_add]
      congr 1
      · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans (hh.2.read _ free.1)
        exact congrArg (· % 256) (storeWord_out _ _ _ (.inl (by omega)))
      · show bytesAt (storeWord mem _ _) _ 32 = _
        rw [← len,bytesAt_word,loadWord_store_same,Nat.mod_eq_of_lt (value_lt gw he cd x)]

private theorem trailing_append (v : Nat → Nat) (bs : List Nat) (xs : List (Nat × Nat)) :
    ∃ more, trailing v bs xs = bs ++ more := by
  induction xs generalizing bs with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons x xs ih =>
    obtain ⟨more,h⟩ := ih (bs ++ bytesOf 32 (v x.1))
    exact ⟨_,h.trans (List.append_assoc ..)⟩

/-- Check the writes into a reserved gap and restore the original frame
    before the continuation can index it again. -/
private theorem finish_ok {g w code o cd} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    {gr : Regions} (way : Way.Ok o g w gr.lit code cd) {ex : Extra} {up : Stand} {stop : Stop} {f : Front}
    {last origin last' s t e own m} {R : Own → Run} (fits : up.Fits g cd gr e)
    (span : up.range stop f.span.1 f.span.2 = some (last,origin))
    (h : up.finish stop g w code gr.lit o.go f last s = some (last',t))
    (he : Bounded e) (hm : At w.low cd e s m) (hh : Held g cd gr stop e m.mem)
    (next : ∀ own m', At w.low cd e t m' → Held g cd gr stop e m'.mem →
      let bs := trailing (value g cd e) (gathered e.arr f.span.1 f.span.2) f.extra
      value g cd e last' = gr.base (f.span.1+f.span.2) + bs.length →
      bytesAt m'.mem (gr.base (f.span.1+f.span.2)) bs.length = bs →
      From cd (ex.full code) (frame m' own ex.ret) (R own)) :
    From cd (ex.full code) (frame m own ex.ret) (R own) := by
  obtain ⟨live,len,_,adj⟩ := range_ok fits hh span
  unfold Stand.finish at h
  split at h
  · rename_i nil
    cases h
    rw [List.isEmpty_iff.mp nil] at next
    exact next own m hm hh len (hh.2.take live adj)
  split at h <;> try contradiction
  rename_i k eq
  rw [eq] at next live len span
  simp only [bind,Option.bind] at h
  split at h <;> try contradiction
  rename_i pair frame
  obtain ⟨_,_ | ⟨end_,room⟩⟩ := pair
  · contradiction
  dsimp only at h
  split at h <;> try contradiction
  rename_i ok
  obtain ⟨rfl,space⟩ := ok
  obtain ⟨_,_,base⟩ := frame_ok fits hh frame
  change value g cd e end_ + 32*room = gr.base k at base
  have free : (gr.lend k).Writable (k+1) := ⟨live,by simp [Regions.lend]⟩
  refine trail_ok v gw lw (gr := gr.lend k) (top := stop.top) way free f.extra end_ s e own m h he hm
    ⟨⟨hh.1.1,nofun⟩,hh.2.lend k⟩ len ?_ ?_
  · simp only [Regions.lend,ite_true]; omega
  intro own' m' hm' bs size lies
  have bytes := lies.read (k+1) free.1
  simp only [refill,setRegion_eq] at bytes
  obtain ⟨xs,add⟩ := trailing_append (value g cd e) (e.arr (k+1)) f.extra
  have trim := lies.trim (.inr free) (bs := e.arr (k+1)) (xs := xs) (by simp only [refill,setRegion_eq]; exact add)
  have back : setRegion (setRegion e.arr (k+1) bs) (k+1) (e.arr (k+1)) = e.arr := by
    funext j
    by_cases hj : j = k+1
    · rw [hj,setRegion_eq]
    · rw [setRegion_ne _ _ hj,setRegion_ne _ _ hj]
  change Lies _ _ (refill e (setRegion (setRegion e.arr (k+1) bs) (k+1) (e.arr (k+1)))) _ at trim
  rw [back] at trim
  exact next own' m' (hm' e.arr) ⟨hh.1,hh.2.repaid trim⟩ size bytes

private theorem cell_ok {g w cd gr up fs d a i n base e mem} {stop : Stop} (v : Valid g w) (gw : g.all wordy = true) (he : Bounded e)
    (hb : gr.lit = base) (h : Stand.cell up g base fs stop d a i n = true) (low : Low g cd e fs)
    (fits : Stand.Fits up g cd gr e) (held : Held g cd gr stop e mem) :
    d ≤ gr.below ∧ value g cd e a = gr.base d + 32 * value g cd e i ∧ 32 * value g cd e i + 32 ≤ (e.arr d).length := by
  cases d with
  | zero => exact ⟨Nat.zero_le _,inTable_ok v gw he hb h low fits held.1⟩
  | succ k =>
    obtain ⟨⟨last,origin⟩,hp,h⟩ := Option.any_eq_true _ _ |>.mp h
    obtain ⟨hk,len,start⟩ := frame_ok (k := k+1) fits held hp
    let loc : Stand := ⟨origin,0,[]⟩
    change inTable _ (loc.starts g base) (loc.literal base) _ last _ _ _ = true at h
    simp only [inTable,Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha,hs⟩,hi⟩,hn⟩ := h
    have top := value_lt gw he cd last
    rw [len] at top
    have first (x) (h : loc.starts g base x = true) : value g cd e x = gr.base (k+1) := by
      cases origin with
      | none => rw [isNum_ok v.given h,← hb]; exact start
      | some pair =>
        obtain ⟨o,n⟩ := pair
        change value g cd e o + 32*n = gr.base (k+1) at start
        rw [beyond_ok gw he h]
        exact (Nat.mod_eq_of_lt (show value g cd e o + 32*n < W by omega)).trans start
    have lit (z) (h : loc.literal base = some z) : z = gr.base (k+1) := by
      cases origin <;> cases h
      rw [← hb]; exact start
    have hi := isBelow_ok low (value_lt gw he cd) hi
    have hn := few_ok hn low (value_lt gw he cd)
    have ha := spot_ok v.given ha first lit
    have hs := spot_ok v.given hs first lit
    rw [times (Nat.lt_trans hi hn)] at ha
    rw [times hn,len] at hs
    have both := lands hi hn top hs
    exact ⟨hk,ha.trans both.1,both.2⟩

/-- What follows the steps of a region: the check of what takes the bytes, the
    next turn of the loop around, and what a turn that leaves goes to. The
    reply can be another one where the steps are not `quiet`. -/
private structure Ends (g : Nodes) (w : Witness) (code : List Nat) (cd : TxCall) (ret : List Nat) (ex : Extra) (fin : List Nat → Stop → Nat → CState → Bool)
    (gr : Regions) (up : Stand) (t0 u0 : Nat) (turn : Option Turn) (quiet : Bool) (z : Kernel.Env → Prop) (out k : Tail) : Prop where
  last : turn = none → ∀ d, (quiet = true → d = ret) → ∀ fs (stop : Stop) size t z', fin fs stop size t = true →
    (∀ e, z' e → (Low g cd e fs ∧ up.Fits g cd gr e ∧ Roomy g cd gr stop u0 e) ∧ z e) → Going g w gr stop code cd {ex with ret := d} t z' k
  back : ∀ q, turn = some q → ∀ d, (quiet = true → d = ret) →
    Going g w gr q.last code cd {ex with ret := d} q.head
      (fun e => z e ∧ gr.at_ + (contents e).length + t0 < q.most ∧ (q.last.low.isSome = true → gr.base 1 + (e.arr 1).length + u0 ≤ gr.keep)) k
  left : ∀ q, turn = some q → q.free = true → ∀ d, (quiet = true → d = ret) →
    Going g w gr q.at_ code cd {ex with ret := d} q.past
      (fun e => z e ∧ gr.at_ + (contents e).length + t0 < q.most ∧ (q.at_.low.isSome = true → gr.base 1 + (e.arr 1).length + u0 ≤ gr.keep)) out

private theorem Ends.mono {g w code cd ret ret' ex fin gr up t0 u0 turn q q' z z' out k} (h : Ends g w code cd ret ex fin gr up t0 u0 turn q z out k)
    (le : ∀ e, z' e → z e) (still : ∀ d, (q' = true → d = ret') → q = true → d = ret) : Ends g w code cd ret' ex fin gr up t0 u0 turn q' z' out k :=
  ⟨fun n d hd _ _ _ _ _ hf l => h.last n d (still d hd) _ _ _ _ _ hf fun e hz => ⟨(l e hz).1,le e (l e hz).2⟩,
    fun q ht d hd => (h.back q ht d (still d hd)).mono fun e hz => ⟨le e hz.1,hz.2⟩,
    fun q ht fr d hd => (h.left q ht fr d (still d hd)).mono fun e hz => ⟨le e hz.1,hz.2⟩⟩

private theorem Ends.on {g w code cd ret ex fin gr up t0 u0 turn q z out k} (h : Ends g w code cd ret ex fin gr up t0 u0 turn q z out k) (d) :
    Ends g w code cd ret {ex with ret := d} fin gr up t0 u0 turn q z out k := ⟨h.last,h.back,h.left⟩

private theorem Grow.suffix_ok {g w code o cd} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    {gr : Regions} (way : Way.Ok o g w gr.lit code cd) {ex : Extra} {up : Stand} {fs fin} {k : Tail} :
    ∀ (b : Grow) (stop : Stop) B s (e : Kernel.Env), b.suffix = true →
    b.check g w code gr.lit o fin up fs stop B s none = true → gr.at_ + (contents e).length < B → Low g cd e fs →
    (∀ last size t xs, fin fs {stop with top := last} size t = true →
      Going g w gr {stop with top := last} code cd ex t (· = lay e (contents e ++ xs)) k) →
    Going g w gr stop code cd ex s (· = e) (b.eval (value g cd) cd ex k)
  | .done size,stop,B,s,e,_,h,_,_,onward_ => by
    simp only [Grow.check,Option.isNone_none,Bool.true_and,Bool.or_eq_true,Option.any_eq_true] at h
    have done {t} (h : fin fs stop size t = true) := onward_ stop.top size t [] h
    simp only [List.append_nil,lay_self] at done
    rcases h with ⟨t,ht,h⟩ | h
    · exact way.go rfl ht (done h)
    · exact done h
  | .put x last b,stop,B,s,e,ok,h,lt,low,onward_ => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨room,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    let ws := bytesOf 32 (value g cd e x)
    have len : ws.length = 32 := bytesOf_length ..
    refine way.go rfl ht (putWord_ok v gw lw hu ?_ (by rintro _ rfl; omega) ?_)
    · rintro _ rfl
      have big : 2^241 + 32 < W := by decide
      omega
    refine (suffix_ok v gw lw way b _ _ _ (lay e (contents e ++ ws)) ok h ?_ (low_fill gw low) ?_).mono ?_
    · show gr.at_ + (contents e ++ ws).length < B+32
      rw [List.length_append,len]; omega
    · intro last size t xs hf
      rw [show contents (lay e (contents e ++ ws)) = contents e ++ ws from rfl,List.append_assoc]
      exact onward_ last size t (ws ++ xs) hf
    · rintro _ ⟨_,rfl,rfl⟩; rfl
  | .raw off len stop' b,stop,B,s,e,ok,h,lt,low,onward_ => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨room,u,⟨t,ht,hu⟩,h⟩ := h
    let ws := bytesAt cd.data (value g cd e off) (value g cd e len)
    intro a own m eq he
    subst a
    obtain ⟨safe,near⟩ := rawRoom_ok gw he low lt room
    refine way.go rfl ht (putRaw_ok (z := (· = e)) v gw lw hu ?_ (by rintro _ rfl; omega) (by rintro _ rfl; exact near) ?_) e own m rfl he
    · rintro _ rfl
      exact safe
    refine (suffix_ok v gw lw way b _ _ _ (lay e (contents e ++ ws)) ok h ?_ (low_fill gw low) ?_).mono ?_
    · show gr.at_ + (contents e ++ ws).length < B+copyBound (bare g) fs len
      unfold ws
      rw [List.length_append,bytesAt_length]
      omega
    · intro last size t xs hf
      rw [show contents (lay e (contents e ++ ws)) = contents e ++ ws from rfl,List.append_assoc]
      exact onward_ last size t (ws ++ xs) hf
    · rintro _ ⟨_,rfl,rfl⟩; rfl
  | .bytes off len last' stop' b,stop,B,s,e,ok,h,lt,low,onward_ => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨⟨room,near⟩,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have near := low _ (mem_of near)
    let ws := bytesAt cd.data (value g cd e off) (value g cd e len) ++ Tx.padding (value g cd e len)
    refine way.go rfl ht (putBytes_ok v gw lw hu ?_ ?_ ?_)
    · rintro _ rfl; exact near
    · rintro _ rfl; omega
    refine (suffix_ok v gw lw way b _ _ _ (lay e (contents e ++ ws)) ok h ?_ (low_fill gw low) ?_).mono ?_
    · show gr.at_ + (contents e ++ ws).length < B+(2^160+32)
      unfold ws
      have pad : (Tx.padding (value g cd e len)).length = (32 - value g cd e len % 32) % 32 := List.length_replicate ..
      rw [List.length_append,List.length_append,bytesAt_length,pad]
      omega
    · intro last size t xs hf
      rw [show contents (lay e (contents e ++ ws)) = contents e ++ ws from rfl,List.append_assoc]
      exact onward_ last size t (ws ++ xs) hf
    · rintro _ ⟨_,rfl,rfl⟩; rfl
  | .read ..,_,_,_,_,h,_,_,_,_ | .look ..,_,_,_,_,h,_,_,_,_ | .said ..,_,_,_,_,h,_,_,_,_ | .require ..,_,_,_,_,h,_,_,_,_
  | .fork ..,_,_,_,_,h,_,_,_,_ | .write ..,_,_,_,_,h,_,_,_,_ | .peek ..,_,_,_,_,h,_,_,_,_ | .poke ..,_,_,_,_,h,_,_,_,_
  | .under ..,_,_,_,_,h,_,_,_,_ | .part ..,_,_,_,_,h,_,_,_,_
  | .reply ..,_,_,_,_,h,_,_,_,_ | .loop ..,_,_,_,_,h,_,_,_,_ | .next ..,_,_,_,_,h,_,_,_,_ | .leave ..,_,_,_,_,h,_,_,_,_
  | .built ..,_,_,_,_,h,_,_,_,_ | .take ..,_,_,_,_,h,_,_,_,_ | .clear ..,_,_,_,_,h,_,_,_,_ | .relay ..,_,_,_,_,h,_,_,_,_ => by cases h

private theorem store_open {gr stop z g w code cd ex s temp x y t k} (v : Valid g w)
    (h : store g w code s temp x y = some t) (next : Going g w gr stop code cd ex t z k) :
    Going g w gr stop code cd ex s z fun e own =>
      if cd.static then .halts else k e (update temp own (value g cd e x) (value g cd e y)) := by
  intro e own m hz he hm hh
  simp only [store,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  obtain ⟨pc,st,mem⟩ := m
  simp only at eq
  subst st
  have hpc : pc = s.pc := hm.1
  subst pc
  split
  · rename_i yes
    refine ⟨1,?_⟩
    cases temp <;> simp [storeOp] at dec <;> simp [segment,EVM.step,frame,dec,EVM.execute,yes]
  · rename_i no
    refine onward ?_ (next _ _ ⟨s.pc+1,rest,mem⟩ hz he ⟨rfl,hs,hm.2.2⟩ hh)
    cases temp <;> simp [storeOp] at dec <;> simp [EVM.step,frame,dec,EVM.execute,no,update]

theorem zeroCopy_ok {g w code cd h at_ pace body B t0 u0 fs s t z k suffix}
    {ex : Extra} {up : Stand} {gr : Regions} {stop : Stop}
    (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (size : ∀ n, suffix = some n → ex.image.length + ex.args.length = n)
    (turn : zeroTurn g h stop.top at_ pace body = true)
    (small : Nat.ble B (2^241) = true) (few_ : few (bare g) fs h.count = true)
    (calm : up.calm g [h.i] = true) (free : stop.calm g [h.i] = true)
    (copy : zeroCopy g w code suffix gr.lit stop h s = some t)
    (fit : ∀ e, z e → Inside g cd gr up fs stop B t0 u0 e)
    (next : Going g w gr {stop with top := at_} code cd ex t
      (fun e => (∃ a, z a ∧ e.word h.i = value g cd a h.count ∧
          (contents e).length = (contents a).length + 32 * value g cd a h.count) ∧
        ReachB h.ids z e ∧ Inside g cd gr up (filledFacts g h fs) {stop with top := at_}
        (B+32*atMost (bare g) fs h.count) t0 u0 e) k) :
    Going g w gr stop code cd ex s z (h.evalB (value g cd) (body.run (value g cd) cd ex) k) := by
  intro e own m hz he hm hh
  rw [zeroTurn_run turn]
  unfold zeroTurn at turn
  split at turn <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at turn
  obtain ⟨⟨⟨js,_,_,ix⟩,_⟩,pace⟩ := turn
  unfold zeroCopy at copy
  split at copy <;> try contradiction
  rename_i bytes off q d4
  dsimp only at copy
  split at copy <;> try contradiction
  rename_i ok
  cases copy
  obtain ⟨⟨d0,d1,d2,d3,d5,d6⟩,past,args,node,fr,tid⟩ := ok
  obtain ⟨r,eq,hs⟩ := pop v args he hm.2.1
  obtain ⟨pc,st,mem⟩ := m
  cases hm.1
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
  subst eq
  let n := value g cd e h.count
  let u := bindWord e h.i n
  let dst := value g cd e stop.top
  let mem' := EVM.write mem dst (32*n) fun _ => 0
  let bs := contents e ++ List.replicate (32*n) 0
  have lt : n < W := value_lt gw he cd _
  have bound : n < 2^160 := few_ok few_ (fit e hz).1 (value_lt gw he cd)
  have big : 2^242 < W := by decide
  have len : wshl 5 n = 32*n := by
    change n * 32 % W = 32*n
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  have hd : dst = gr.at_ + (contents e).length := hh.1.1
  have same : Same [h.i] e u := same_bind ..
  have old := held_same free same hh
  have limit : (ex.full code).length ≤ off := by
    rw [Extra.full,List.length_append,List.length_append,size _ rfl]
    exact past
  have low (a) (ha : a < dst) : mem' a = mem a := ite_eq_right (by omega)
  have live := gr.start
  have bu := bind_lt he h.i lt
  have val : value g cd u h.i = n := (Kernel.den_wvar _ _ _ _ _ (ctx_node v.given ix)).trans (bound_at ..)
  have nd : TagOk P cd.toCall Kernel.noLoops u w.low (.is (w.atN h.i)) n :=
    ⟨((Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)).trans (bound_at ..)).symm,lt⟩
  have ts := filled_state (w := w) (pc := q+2) (mem' := mem') (bs := (lay u bs).arr) lw tid
    (rebind fr n hs) (rebind_mem fr n hm.2.2) (fun a ha => low a (by omega))
  refine zeroSteps d0 d1 d2 d3 d4 d5 d6 limit len <|
    next (lay u bs) own ⟨q+2,n::r,mem'⟩ ⟨⟨e,hz,bound_at e h.i n,by
      change bs.length = _
      unfold bs
      rw [List.length_append,List.length_replicate]⟩,?_,?_⟩ bu ⟨rfl,⟨flat_ok lw rfl nd,ts.2.1⟩,stamp_ok _ ts.2.2⟩
      (held_on gw old ?_ ?_ fun a ha => low a (by omega))
  · rw [Head.ids,js]
    exact ⟨e,(lay u bs).arr,hz,same_refill same _⟩
  · refine inside_grown (f := fun a => contents a ++ List.replicate (32*n) 0)
      (z := (· = u)) gw (fun a ha => ?_) ?_ _ ⟨u,rfl,rfl⟩
    · subst a
      have prior := inside_same calm free (fit e hz) same
      exact ⟨filledFacts_ok (prior.1.note (by rw [val]; exact bound)) val,prior.2⟩
    intro a _
    rw [List.length_append,List.length_replicate]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 32 (atMost_ok _ (fit e hz).1 (value_lt gw he cd))) _
  · have room := (fit e hz).2.1
    have := Nat.le_of_ble_eq_true small
    rw [(paced_ok pace cd u).1,val,len,old.1.1]
    change (32*n + (gr.at_ + (contents e).length)) % W = gr.at_ + (contents e ++ _).length
    rw [List.length_append,List.length_replicate,Nat.mod_eq_of_lt (by omega)]
    omega
  · show bytesAt mem' gr.at_ (contents e ++ _).length = contents e ++ _
    rw [List.length_append,List.length_replicate,bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hh.2.1
      rw [low _ (by omega)]
    · refine zeros _ _ _ fun i hi => ?_
      exact ite_eq_left ⟨by omega,by omega⟩

private theorem Grow.run_ok {g w code o cd} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true) {base}
    (way : Way.Ok o g w base code cd) : ∀ (p : Grow) (ex : Extra) (_ : ∀ n, o.suffix = some n → ex.image.length + ex.args.length = n) fin (gr : Regions) up fs (stop : Stop) B t0 u0 s turn (z : Kernel.Env → Prop) out k, gr.lit = base →
    Grow.check g w code base o p fin up fs stop B s turn = true → (∀ e, z e → Inside g cd gr up fs stop B t0 u0 e) →
    Ends g w code cd ex.ret ex fin gr up t0 u0 turn p.still (ReachB p.binds z) out k →
    Going g w gr stop code cd ex s z (p.run (value g cd) cd ex out k)
  | .done size,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true,Bool.or_eq_true,Option.any_eq_true,Option.isNone_iff_eq_none] at h
    obtain ⟨none,h⟩ := h
    have last {t} (h : fin fs stop size t = true) := ends.last none ex.ret (fun _ => rfl) _ _ _ _ _ h fun e hz =>
      let ⟨low,_,_,fits,room⟩ := fit e hz; ⟨⟨low,fits,room⟩,reachB_self _ e hz⟩
    rcases h with ⟨t,ht,h⟩ | h
    · exact way.go hb ht (last h)
    · exact last h
  | .read q j p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨calm,u,⟨t,ht,hu⟩,h⟩ := h
    refine way.go hb ht (load_open v hb hu (fun e hz => (fit e hz).1)
      (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h (fun e hz => ?_)
        (ends.mono (fun e r => ?_) fun _ h => h)))
    · exact ⟨hz.2,(inside_reach calm (Bool.and_eq_true_iff.mp (of_cond hu).1).1 fit e hz.1).2⟩
    · exact reachB_reach (xs := [j]) (ys := p.binds) (by simp)
        (fun _ h => List.mem_cons_of_mem _ h) e (reachB_le (fun _ h => h) (fun _ h => h.1) e r)
  | .look q j p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨calm,u,⟨t,ht,hu⟩,h⟩ := h
    exact way.go hb ht (look_open v hu (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h (inside_reach calm (of_cond hu).1 fit)
      (ends.mono (reachB_reach (by simp [Grow.binds]) fun _ h => List.mem_cons_of_mem _ h) fun _ h => h)))
  | .said off j p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨calm,u,⟨t,ht,hu⟩,h⟩ := h
    exact way.go hb ht (say_open v hb hu (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h (inside_reach calm (of_cond hu).1 fit)
      (ends.mono (reachB_reach (by simp [Grow.binds]) fun _ h => List.mem_cons_of_mem _ h) fun _ h => h)))
  | .require i data p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,ht,⟨a,b⟩,hf,bad,h⟩ := h
    refine way.go hb ht (fork_open v hf ?_ ?_)
    · have run := run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h (inside_yes v fit)
        (ends.mono (reachB_le (fun _ h => h) fun e h => h.1) fun _ h => h)
      intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_right hz.2]
      exact run e own m hz he hm hh
    · intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_left hz.2]
      exact way.bad (z := fun e => z e ∧ value g cd e i = 0) bad e own m hz he hm
  | .fork i a b,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,ht,⟨x,y⟩,hf,ha,hb'⟩ := h

    refine way.go hb ht (fork_open v hf ?_ ?_)
    · have run := run_ok v gw lw way a ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb ha (inside_yes v fit)
        (ends.mono (reachB_le (fun _ h => List.mem_append_left _ h) fun e h => h.1) fun _ h t => h (Bool.and_eq_true_iff.mp t).1)
      intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_right hz.2]
      exact run e own m hz he hm hh
    · have run := run_ok v gw lw way b ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb hb' (inside_no v fit)
        (ends.mono (reachB_le (fun _ h => List.mem_append_right _ h) fun e h => h.1) fun _ h t => h (Bool.and_eq_true_iff.mp t).2)
      intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_left hz.2]
      exact run e own m hz he hm hh
  | .write temp x y p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,ht,hu⟩,h⟩ := h
    exact way.go hb ht (store_open v hu (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h fit ends))
  | .put x stop' p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨room,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    refine way.go hb ht (putWord_ok v gw lw (hb ▸ hu) (fun e hz => ?_)
      (fun e hz => by have := (fit e hz).2.1; omega) (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h
      (inside_grown (n := 32) gw fit fun e _ => by rw [List.length_append,bytesOf_length]; exact Nat.le_refl _)
      (ends.mono reachB_grown fun _ h => h)))
    have := (fit e hz).2.1
    have big : 2^241 + 32 < W := by decide
    omega
  | .under x stop' p,ex,tail,fin,gr,up,fs,⟨top,some l,.bytes n⟩,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨room,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have fits (e) (hz : z e) : gr.base 1 + (e.arr 1).length + n + u0 ≤ gr.keep := (fit e hz).2.2.2.2 rfl
    refine way.go hb ht (putUnder_ok v gw lw (hb ▸ hu) (fun e hz => by have := fits e hz; omega)
      (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h ?_ (ends.mono reachB_laid fun _ h => h)))
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨low,len,most,up,_⟩ := fit a ha
    refine ⟨low_fill gw low,len,most,fits_fill gw up,fun _ => ?_⟩
    have := fits a ha
    show gr.base 1 + (a.arr 1 ++ bytesOf 32 _).length + (n-32) + u0 ≤ gr.keep
    rw [List.length_append,bytesOf_length]; omega
  | .under _ _ _,_,_,_,_,_,_,⟨_,none,_⟩,_,_,_,_,_,_,_,_,_,h,_,_ => by cases h
  | .under _ _ _,_,_,_,_,_,_,⟨_,some _,.turns _ _⟩,_,_,_,_,_,_,_,_,_,h,_,_ => by cases h
  | .peek d i n a j p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨⟨calm,there⟩,u,⟨t,ht,hu⟩,h⟩ := h
    have still : stop.calm g [j] = true := by
      unfold peekAt at hu
      dsimp only at hu
      split at hu <;> try contradiction
      rename_i ok
      exact ok.1
    exact way.go hb ht (peek_ok (d := d) v hu (fun e hz he _ held => cell_ok v gw he hb there (fit e hz).1 (fit e hz).2.2.2.1 held)
      (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h (inside_reach calm still fit)
        (ends.mono (reachB_reach (by simp [Grow.binds]) fun _ h => List.mem_cons_of_mem _ h) fun _ h => h)))
  | .poke d i n a x p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨there,u,⟨t,ht,hu⟩,h⟩ := h
    refine way.go hb ht (poke_ok (d := d) v gw lw (hb ▸ hu) (fun e hz he _ held =>
      ⟨?_,cell_ok v gw he hb there (fit e hz).1 (fit e hz).2.2.2.1 held⟩)
      (fun e hz => by have := (fit e hz).2.1; omega)
      (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h ?_ (ends.mono reachB_laid fun _ h => h)))
    · cases d with
      | zero => exact .inl rfl
      | succ j =>
        obtain ⟨pair,hp,_⟩ := Option.any_eq_true _ _ |>.mp there
        exact .inr ((fit e hz).2.2.2.1.2 j pair hp).2.1
    · rintro _ ⟨e,hz,rfl⟩
      obtain ⟨low,len,most,fits,left⟩ := fit e hz
      have lens := length_setRegion e.arr d _ (splice_length _ (bytesOf 32 (value g cd e x)) (32 * value g cd e i))
      refine ⟨low_fill gw low,?_,most,fits_fill gw fits,fun is => ?_⟩
      · simp only [contents,refill,lens]; exact len
      · rw [size_fill gw]; simp only [refill,lens]; exact left is
  | .bytes off len last' stop' p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨⟨room,near⟩,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have near := fun e hz => (fit e hz).1 _ (mem_of near)
    refine way.go hb ht (putBytes_ok v gw lw (hb ▸ hu) near (fun e hz => by have := (fit e hz).2.1; omega)
      (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h (inside_grown (n := 2^160+32) gw fit fun e hz => ?_)
      (ends.mono reachB_grown fun _ h => h)))
    have near := near e hz
    have pad : (Tx.padding (value g cd e len)).length = (32 - value g cd e len % 32) % 32 := List.length_replicate ..
    rw [List.length_append,List.length_append,bytesAt_length,pad]
    omega
  | .raw off len stop' p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨room,u,⟨t,ht,hu⟩,h⟩ := h
    intro a own m ha he
    have sub : ∀ e, e = a → z e := fun _ eq => eq.symm ▸ ha
    have fit' := fun e h => fit e (sub e h)
    have lt : gr.at_ + (contents a).length < B := by
      have := (fit a ha).2.1
      omega
    obtain ⟨safe,near⟩ := rawRoom_ok gw he (fit a ha).1 lt room
    refine way.go hb ht (putRaw_ok (z := (· = a)) v gw lw (hb ▸ hu) ?_ (by rintro _ rfl; omega) (by rintro _ rfl; exact near)
      (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h
        (inside_grown (n := copyBound (bare g) fs len) gw fit' ?_)
        (ends.mono ?_ fun _ h => h))) a own m rfl he
    · rintro _ rfl
      exact safe
    · rintro _ rfl
      rw [List.length_append,bytesAt_length]
      omega
    · exact fun e h => reachB_le (fun _ h => h) sub e (reachB_grown e h)
  | .part n x y stop' p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨room,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have few : n ≤ 32 := by
      unfold putPart at hu
      dsimp only at hu
      split at hu <;> try contradiction
      rename_i ok
      exact Nat.le_of_lt ok.1.2
    refine way.go hb ht (putPart_ok v gw lw (hb ▸ hu) (fun e hz => ?_)
      (fun e hz => by have := (fit e hz).2.1; omega)
      (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h
      (inside_grown (n := 32) gw fit fun e _ => by rw [List.length_append,bytesOf_length]; exact Nat.add_le_add_left few _)
      (ends.mono reachB_grown fun _ h => h)))
    have := (fit e hz).2.1
    have big : 2^241 + 32 < W := by decide
    omega
  | .reply full len last' stop' p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨⟨room,near⟩,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have near := fun e hz => (fit e hz).1 _ (mem_of near)
    refine way.go hb ht (putReply_ok v gw lw (hb ▸ hu) near (fun e hz => by have := (fit e hz).2.1; omega)
      (run_ok v gw lw way p ex tail _ _ _ _ _ _ _ _ _ _ _ out k hb h (inside_grown (n := 2^160+32) gw (fun e h => fit e h.1) fun e hz => ?_)
      (ends.mono (fun e r => reachB_le (fun _ h => h) (fun _ h => h.1) e (reachB_grown e r)) fun _ h => h)))
    have near := near e hz.1
    have one : (replied (value g cd e len) ex.ret).length ≤ value g cd e len := by
      rw [replied,List.length_map,List.length_take]; exact Nat.min_le_left _ _
    have pad : (cond full (Tx.padding (value g cd e len)) []).length ≤ 32 := by
      cases full
      · exact Nat.zero_le _
      · exact Nat.le_trans (Nat.le_of_eq (List.length_replicate ..)) (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
    rw [List.length_append,Replied,List.length_append]
    omega
  | .loop h at_ pace body rest,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,c,fit,ends => by
    rw [Grow.check,Bool.or_eq_true] at c
    rcases c with c | c
    · obtain ⟨t,copy,restOk⟩ := Option.any_eq_true _ _ |>.mp c
      obtain ⟨pre,step⟩ := of_cond copy
      simp only [Bool.and_eq_true] at pre
      obtain ⟨⟨⟨⟨⟨_,zero⟩,small⟩,few_⟩,calm⟩,free⟩ := pre
      obtain ⟨u,hu,copy⟩ := Option.bind_eq_some_iff.mp step
      refine way.go hb hu (zeroCopy_ok v gw lw tail zero small few_ calm free (hb ▸ copy) fit (Going.mono (fun _ hz => hz.2) ?_))
      refine run_ok v gw lw way rest ex tail _ gr _ _ _ _ t0 u0 _ _ _ out k hb restOk (fun _ h => h.2)
        (ends.mono (fun e r => ?_) fun d hd q => hd (Bool.and_eq_true_iff.mp q).2)
      exact reachB_reachB (xs := h.ids) (ys := rest.binds) (fun _ h => List.mem_append_left _ h)
        (fun _ h => List.mem_append_right _ h) e (reachB_le (fun _ h => h) (fun _ h => h.1) e r)
    simp only [Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨room,few⟩,quiet⟩,calm⟩,⟨each,left⟩,split,t,ht,j,_,⟨⟨⟨ok,paces⟩,ts⟩,mem⟩,u,hu,⟨a,b⟩,hf,hbody,hrest⟩ := c
    let c := atMost (bare g) fs h.count
    have heads {e} (r : ReachB h.ids z e) : up.Fits g cd gr e ∧ Low g cd e (kept g h.ids fs) ∧ gr.at_ + t0 < up.most := by
      obtain ⟨a,bs,ha,s⟩ := r
      obtain ⟨low,_,most,fits,_⟩ := fit a ha
      exact ⟨fits_same calm s (fits_fill gw fits),kept_ok (low_fill gw low) s,most⟩
    have parts (e) : stop.room.size g cd e = value g cd e h.count * each + left := by
      revert split
      cases stop.room with
      | bytes n => rintro ⟨⟩; exact (Nat.zero_add _).symm
      | turns k c =>
        intro is
        obtain ⟨same,is⟩ := of_cond is
        cases is; cases Nat.eq_of_beq_eq_true same
        exact Nat.mul_comm ..
    -- The regions at the head of turn `m` of `n`, and after the loop.
    let I : Nat → Nat → (Nat → List Nat) → Prop := fun n m a =>
      n ≤ c ∧ gr.at_ + (a 0).length + (t0 + (c-m)*pace.room) < B + c*pace.room ∧
        (stop.low.isSome = true → gr.base 1 + (a 1).length + ((n-m)*each + (left + u0)) ≤ gr.keep)
    let J : (Nat → List Nat) → Prop := fun a =>
      gr.at_ + (a 0).length + t0 < B + c*pace.room + pace.room ∧
        (stop.low.isSome = true → gr.base 1 + (a 1).length + left + u0 ≤ gr.keep)
    have some_ : (stop.low.map h.heir).isSome = true → stop.low.isSome = true := by cases stop.low <;> exact id
    refine way.go hb ht (loop_open (R := fun d => body.still = true → d = ex.ret) (I := I) (J := J) v ok paces ⟨ts,mem,lw⟩ rfl
      (fun e hz he => (Bool.or_eq_true_iff.mp few).imp_right fun h => few_ok h (fit e hz).1 (value_lt gw he cd)) (fun e hz he => ?_) (fun n a i => ?_)
      (fun d z k ha hb' => way.go hb hu (loopFork_open v hf ha hb')) (fun d hd n m lt z' o' k' bnd off on => ?_)
      (fun d hd => ?_) fun _ => rfl)
    · obtain ⟨facts,len,_,_,low⟩ := fit e hz
      refine ⟨atMost_ok _ facts (value_lt gw he cd),?_,fun is => ?_⟩
      · change gr.at_ + (e.arr 0).length + t0 < B at len
        rw [Nat.sub_zero]; omega
      · have low := low is
        rw [parts] at low
        rw [Nat.sub_zero]; omega
    · obtain ⟨_,len,low⟩ := i
      refine ⟨by omega,fun is => ?_⟩
      have low := low is
      omega
    · have same : body.run (value g cd) cd ex o' k' = body.run (value g cd) cd {ex with ret := d} o' k' := by
        rcases Bool.or_eq_true_iff.mp quiet with q | q
        · rw [hd q]
        · exact (body.deaf_run _ _ _ _ _ _ (Bool.and_eq_true_iff.mp q).1).symm
      rw [same]
      have here : (n-m)*each = each + (n-(m+1))*each := by
        rw [show n-m = (n-(m+1))+1 by omega,Nat.succ_mul,Nat.add_comm]
      -- That the loop turns no more than `c` times is known where a turn starts.
      refine Going.of (fun e hz => (bnd e hz).2.1.1) fun le => ?_
      have there : (c-m)*pace.room = pace.room + (c-(m+1))*pace.room := by
        rw [show c-m = (c-(m+1))+1 by omega,Nat.succ_mul,Nat.add_comm]
      show Going g w gr ⟨at_,stop.low.map h.heir,.bytes each⟩ code cd _ _ _ _
      refine run_ok v gw lw way body {ex with ret := d} tail _ gr _ _ ⟨at_,stop.low.map h.heir,.bytes each⟩ _ (t0 + (c-m)*pace.room) ((n-(m+1))*each + (left + u0)) _ (some _) _ o' k' hb hbody
        (fun e hz => ?_) ⟨nofun,?_,?_⟩
      · obtain ⟨r,⟨_,len,low⟩,yes,le,lt⟩ := bnd e hz
        obtain ⟨fits,facts,_⟩ := heads r
        refine ⟨(tallied_ok facts le (value_lt gw lt cd)).test (test_le ok) yes,len,(by show gr.at_ + _ < B + c*pace.room; omega),fits,fun is => ?_⟩
        have low := low (some_ is)
        show gr.base 1 + (e.arr 1).length + each + _ ≤ gr.keep
        omega
      · rintro _ ⟨⟩ d' hd'
        refine (on d' fun q => (hd' q).trans (hd q)).mono fun e hz => ⟨hz.1,le,?_,fun is => ?_⟩
        · have := hz.2.1
          change gr.at_ + (e.arr 0).length + _ < B + c*pace.room + pace.room at this
          omega
        · exact hz.2.2 (by revert is; show stop.low.isSome = true → (stop.low.map h.heir).isSome = true; cases stop.low <;> exact id)
      · rintro _ ⟨⟩ free d' hd'
        refine (off free d' fun q => (hd' q).trans (hd q)).mono fun e hz => ⟨hz.1,?_,fun is => ?_⟩
        · have := hz.2.1
          change gr.at_ + (e.arr 0).length + _ < B + c*pace.room + pace.room at this
          omega
        · have := hz.2.2 (by revert is; show stop.low.isSome = true → (stop.low.map h.heir).isSome = true; cases stop.low <;> exact id)
          omega
    · have same : rest.run (value g cd) cd ex out k = rest.run (value g cd) cd {ex with ret := d} out k := by
        rcases Bool.or_eq_true_iff.mp quiet with q | q
        · rw [hd q]
        · exact (rest.deaf_run _ _ _ _ _ _ (Bool.and_eq_true_iff.mp q).2).symm
      rw [same]
      have up' := fun e (r : ReachB rest.binds (fun e => ReachB h.ids z e ∧ J e.arr ∧ value g cd e h.i ≤ value g cd e h.count ∧ Bounded e) e) =>
        reachB_reachB (xs := h.ids) (ys := rest.binds) (zs := h.ids ++ rest.binds) (z := z)
          (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e (reachB_le (fun _ h => h) (fun _ h => h.1) e r)
      refine run_ok v gw lw way rest {ex with ret := d} tail _ gr _ _ _ _ t0 u0 _ _ _ out k hb hrest (fun e hz => ?_)
        ((ends.on d).mono up' fun d' hd' q => (hd' (Bool.and_eq_true_iff.mp q).2).trans (hd (Bool.and_eq_true_iff.mp q).1))
      obtain ⟨fits,low,most⟩ := heads hz.1
      obtain ⟨_,⟨len,left⟩,le,lt⟩ := hz
      refine ⟨?_,len,most,fits,fun is => left (some_ is)⟩
      exact tallied_ok low le (value_lt gw lt cd)
  | .next js ys,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨q,rfl,room,t,ht,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    refine way.go hb ht (ends_open v h ((ends.back _ rfl ex.ret fun _ => rfl).mono fun e r => ?_))
    have same := (heirs_ok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).1
    obtain ⟨a,ha,s⟩ := r
    obtain ⟨_,len,_,_,left⟩ := fit a ha
    refine ⟨reachB_reach (xs := js) (ys := []) (fun _ h => h) (by simp) e (reachB_self _ e ⟨a,ha,s⟩),?_⟩
    obtain ⟨f,rfl,_⟩ := s
    refine ⟨Nat.lt_of_lt_of_le len room,fun is => ?_⟩
    have := left (same.trans is)
    show gr.base 1 + (a.arr 1).length + u0 ≤ gr.keep
    omega
  | .leave js ys,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨q,rfl,⟨free,room⟩,t,ht,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    refine way.go hb ht (ends_open v h ((ends.left _ rfl free ex.ret fun _ => rfl).mono fun e r => ?_))
    have same := (heirs_ok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).1
    obtain ⟨a,ha,s⟩ := r
    obtain ⟨_,len,_,_,left⟩ := fit a ha
    refine ⟨reachB_reach (xs := js) (ys := []) (fun _ h => h) (by simp) e (reachB_self _ e ⟨a,ha,s⟩),?_⟩
    obtain ⟨f,rfl,_⟩ := s
    refine ⟨Nat.lt_of_lt_of_le len room,fun is => ?_⟩
    have := left (same.trans is)
    show gr.base 1 + (a.arr 1).length + u0 ≤ gr.keep
    omega
  | .relay ok,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true] at h
    obtain ⟨t,ht,h⟩ := h
    exact way.go hb ht (relays_ok h).going
  | .clear stop' p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true] at h
    obtain ⟨⟨starts,ts⟩,h⟩ := h
    intro e own m hz he hm hh
    obtain ⟨low,_,most,fits,_⟩ := fit e hz
    refine run_ok v gw lw way p ex tail _ gr _ _ _ _ t0 u0 _ _ (Grown z fun _ => []) out k hb h ?_ (ends.mono reachB_grown fun _ h => h) (lay e []) own m
      ⟨e,hz,rfl⟩ he ⟨hm.1,flat_stack lw ts hm.2.1,remember_ok (fun t x f h => flat_ok lw f h) hm.2.2⟩
      ⟨⟨?_,fun l is => (fill_value gw cd e _ _).trans (hh.1.2 l is)⟩,rfl,hh.2.2⟩
    · rintro _ ⟨a,ha,rfl⟩
      obtain ⟨low,_,most,fits,left⟩ := fit a ha
      exact ⟨low_fill gw low,most,most,fits_fill gw fits,fun is => by rw [size_fill gw]; exact left is⟩
    · rw [fill_value gw]
      show _ = gr.at_ + 0
      unfold Stand.starts at starts
      have fits := fits.1
      unfold Stand.Top at fits
      split at starts <;> rename_i eq <;> simp only [eq] at fits
      · rw [isNum_ok v.given starts,← fits,hb]; rfl
      · rw [beyond_ok gw he starts,fits.1]
        have top := value_lt gw he cd stop.top
        rw [hh.1.1,fits.2] at top
        rw [fits.2]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) top)
  | .take f size o' p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true,Option.any_eq_true] at h
    obtain ⟨⟨calm,free⟩,t,ht,h⟩ := h
    refine way.go hb ht fun e own m hz he hm hh => ?_
    subst hb
    simp only [Grow.run]
    by_cases plain : f.span = (0,0)
    · simp only [beq_iff_eq,plain,ite_true,Bool.and_eq_true] at h
      obtain ⟨nil,h⟩ := h
      rw [plain,List.isEmpty_iff.mp nil]
      refine hand_ok (most := up.most) (z := (e = ·)) v gw lw (fun is => way.go is) h (by have := (fit e hz).2.2.1; omega) ?_ (fun d r hr st e' own' m' reach he' hm' lies => ?_) e own m rfl he hm hh
      · rintro _ rfl
        obtain ⟨low,_,_,fits,_⟩ := fit e hz
        exact ⟨fun i m => low i (mem_of m),fits.1⟩
      · obtain ⟨_,⟨rfl,_⟩,s⟩ := reach
        refine run_ok v gw lw way p {ex with ret := d} tail _ gr _ _ stop _ t0 u0 _ _ _ out k rfl hr (inside_reach calm free fit)
          ((ends.on d).mono (reachB_reach (fun _ h => List.mem_append_left _ h) fun _ h => List.mem_append_right _ h) fun d' hd' q =>
            (hd' (Bool.and_eq_true_iff.mp q).2).trans (st (Bool.and_eq_true_iff.mp q).1)) e' own' m' ⟨e,hz,s⟩ he' (hm' e'.arr) ⟨placed_same free s hh.1,lies⟩
    simp only [beq_iff_eq,plain,ite_false,Option.any_eq_true] at h
    obtain ⟨⟨end_,origin⟩,span,⟨last,u⟩,finish,h⟩ := h
    have fits := (fit e hz).2.2.2.1
    obtain ⟨_,_,base,_⟩ := range_ok fits hh span
    refine finish_ok v gw lw way fits span finish he hm hh ?_
    intro own m hm hh bs len bytes
    refine Out.check_ok v h (fun i m => (fit e hz).1 i (mem_of m)) he hm (fun off len' a n lies ho hn => ?_)
      fun d t hn st e' own' m' same he' hm' mem => ?_
    · cases origin with
      | none =>
        cases off <;> try contradiction
        cases ho
        change gr.lit = _ at base
        simp only [Front.sliceAt,atLit,base] at lies
        exact Lead.lies_ok v gw lies he hm len bytes hn
      | some pair =>
        obtain ⟨o,n'⟩ := pair
        simp only [Front.sliceAt,Bool.and_eq_true,decide_eq_true_eq] at lies
        obtain ⟨⟨⟨empty,first⟩,size⟩,args⟩ := lies
        change value g cd e o + 32*n' = _ at base
        obtain ⟨_,args,_⟩ := pop v args he (st := [a,n]) ⟨ho,hn,trivial⟩
        simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at args
        have top := value_lt gw he cd last
        have start : value g cd e f.off = gr.base (f.span.1 + f.span.2) := by
          rw [beyond_ok gw he first]
          exact (Nat.mod_eq_of_lt (show value g cd e o + 32*n' < W by omega)).trans base
        rw [args.1,args.2.1,gap_ok size (by omega) top,start,len,Nat.add_sub_cancel_left,bytes,empty]
        rfl
    · obtain ⟨u,hu,hr⟩ := Option.any_eq_true _ _ |>.mp hn
      obtain ⟨ts,hu⟩ := of_cond hu
      cases hu
      refine run_ok v gw lw way p {ex with ret := d} tail _ gr _ _ stop _ t0 u0 _ _ _ out k rfl hr (inside_reach calm free fit)
        ((ends.on d).mono (reachB_reach (fun _ h => List.mem_append_left _ h) fun _ h => List.mem_append_right _ h) fun d' hd' q =>
          (hd' (Bool.and_eq_true_iff.mp q).2).trans (st (Bool.and_eq_true_iff.mp q).1)) e' own' m' ⟨e,hz,same⟩ he'
          ⟨hm'.1,flat_stack lw ts hm'.2.1,remember_ok (fun t x f h => flat_ok lw f h) hm'.2.2⟩ ?_
      rw [mem]; exact held_same free same hh
  | .built start n none b f o' p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    by_cases across : f.across = true
    · simp only [Grow.check,across,ite_true,Bool.and_eq_true] at h
      obtain ⟨⟨⟨only,calm⟩,free⟩,h⟩ := h
      subst hb
      intro e own m hz he hm hh
      simp only [Grow.run,across,Option.isNone_none,Bool.true_and,ite_true]
      have here := fit e hz
      refine Grow.suffix_ok (ex := ex) (k := o'.eval (value g cd) cd ex (fun a => f.lead.bytes (value g cd a) ++ contents a)
        fun d a => p.run (value g cd) cd {ex with ret := d} out k (refill a e.arr)) v gw lw way b stop B s e only h
        (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) here.2.1) here.1 (fun last size t xs hf => ?_) e own m rfl he hm hh
      refine hand_ok (most := up.most) v gw lw (fun is => way.go is) hf (by have := here.2.2.1; omega) ?_ fun d r hr st a own' m' reach he' hm' lies => ?_
      · rintro _ rfl
        exact ⟨fun i m => low_fill gw here.1 i (mem_of m),(fits_fill gw here.2.2.2.1).1⟩
      obtain ⟨_,⟨rfl,_⟩,same⟩ := reach
      have back : Same o'.binds e (refill a e.arr) := same_refill same e.arr
      have arr : a.arr = (lay e (contents e ++ xs)).arr := same_arr same
      have trim := lies.trim (k := 0) (.inl rfl) (bs := contents e) (xs := xs) (by rw [arr]; rfl)
      have eq : setRegion a.arr 0 (contents e) = e.arr := by
        rw [arr]; funext i; cases i <;> rfl
      rw [eq] at trim
      refine run_ok v gw lw way p {ex with ret := d} tail _ gr _ _ stop _ t0 u0 _ _ _ out k rfl hr (inside_reach calm free fit)
        ((ends.on d).mono (reachB_reach (fun _ h => List.mem_append_left _ (List.mem_append_right _ h)) (fun _ h => List.mem_append_right _ h)) fun d' hd' q =>
          (hd' (Bool.and_eq_true_iff.mp q).2).trans (st (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp q).1).2))
        (refill a e.arr) own' m' ⟨e,hz,back⟩ he' (hm' e.arr) ⟨placed_same free back hh.1,trim⟩
    have plain : f.across = false := Bool.eq_false_iff.mpr across
    simp only [Grow.check,plain,Bool.false_eq_true,ite_false,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨room,few⟩,quiet⟩,calm⟩,free⟩,hstart⟩,ts⟩,h⟩ := h
    have few := Nat.le_of_ble_eq_true few
    have room := Nat.le_of_ble_eq_true room
    intro e own m hz he hm hh
    subst hb
    have here := fit e hz
    have ⟨low,len,_,_,_⟩ := here
    have big : 2^241 + 2^37 < W := by decide
    have end_ := hh.1.1
    let top := gr.suspend (value g cd e stop.top) n (by rw [end_]; exact Nat.le_add_right _ _) e.arr
    have inner : Inside g cd top (up.above stop.top n (B+32*n)) fs start (B+32*n) 0 0 (refill e (topped [] e.arr)) := by
      have : value g cd e stop.top + 32*n < B + 32*n := by rw [end_]; omega
      exact ⟨low_fill gw low,this,this,fits_fill gw (fits_above here.2.2.2.1 hh.2.2.1 _ _ _ end_ _),nofun⟩
    simp only [Grow.run,plain,Bool.and_false,Bool.false_eq_true,ite_false]
    refine run_ok v gw lw way b ex tail _ top (up.above stop.top n (B+32*n)) fs start (B+32*n) 0 0 _ none (· = refill e (topped [] e.arr)) _ _ rfl h
      (by rintro _ rfl; exact inner) ⟨fun _ d hd fs' stop' size t' z' hf le => ?_,nofun,nofun⟩ (refill e (topped [] e.arr)) own m rfl he
      ⟨hm.1,flat_stack lw ts hm.2.1,remember_ok (fun t x f h => flat_ok lw f h) hm.2.2⟩ ⟨⟨?_,nofun⟩,rfl,
        hh.2.2.1.push hh.2.1 (Nat.le_of_eq end_.symm) (fun _ _ _ eq => by cases eq; unfold Regions.Keeps; split <;> rfl),nofun⟩
    · rw [← Out.eval_ret _ cd ex d _ o' (fun d e2 => p.run (value g cd) cd {ex with ret := d} out k (refill e2 (unders e2))) _ (fun st => ?_) fun _ => rfl]
      · refine hand_ok (most := B+32*n) (gr := top) v gw lw (fun is => way.go is) hf (Nat.le_of_lt inner.2.2.1) (fun e1 h1 => ?_) fun d' r hr st e2 own' m' reach he' hm' lies => ?_
        · obtain ⟨⟨low,fits,_⟩,_⟩ := le e1 h1
          exact ⟨fun i m => low i (mem_of m),fits.1⟩
        · obtain ⟨e1,⟨h1,_⟩,s'⟩ := reach
          obtain ⟨⟨low1,_,_⟩,⟨_,bs,rfl,s1⟩⟩ := le e1 h1
          have whole : Same (b.binds ++ o'.binds) (refill e (unders e2)) (refill e2 (unders e2)) :=
            (same_refill s1 _).trans (same_refill s' _) (fun _ h => List.mem_append_left _ h) fun _ h => List.mem_append_right _ h
          obtain ⟨bytes,below,lens⟩ := Regions.Below.pop hh.2.2.1 lies.2.1
          have same0 : (unders e2 0).length = (contents e).length := lens 0 (Nat.zero_le _)
          have same1 (is : stop.low.isSome = true) : (unders e2 1).length = (e.arr 1).length := lens 1 (hh.2.2.2 is).1
          have at_ : Placed g cd gr stop (refill e (unders e2)) := by
            refine ⟨(fill_value gw cd e _ _).trans (hh.1.1.trans ?_),fun l hl => (fill_value gw cd e _ _).trans ((hh.1.2 _ hl).trans ?_)⟩
            · exact congrArg _ same0.symm
            · exact congrArg _ (same1 (by rw [hl]; rfl)).symm
          have before : Inside g cd gr up fs stop B t0 u0 (refill e (unders e2)) := by
            refine ⟨low_fill gw here.1,?_,here.2.2.1,fits_fill gw here.2.2.2.1,fun is => ?_⟩
            · change gr.at_ + (unders e2 0).length + t0 < B
              rw [same0]; exact here.2.1
            · rw [size_fill gw]
              change gr.base 1 + (unders e2 1).length + _ + _ ≤ _
              rw [same1 is]; exact here.2.2.2.2 is
          have inside := inside_same calm free before whole
          refine run_ok v gw lw way p {ex with ret := d'} tail _ gr _ _ stop _ t0 u0 _ _
            (fun e3 => ReachB (b.binds ++ o'.binds) z e3 ∧ Inside g cd gr up (kept g o'.binds fs') stop B t0 u0 e3) out k rfl hr (fun _ h => h.2)
            ((ends.on d').mono (fun e3 r => reachB_reachB (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e3
              (reachB_le (fun _ h => h) (fun _ h => h.1) e3 r)) fun d2 hd2 q => ?_)
            (refill e2 (unders e2)) own' m' ⟨⟨e,_,hz,whole⟩,low_fill gw (kept_ok low1 s'),inside.2⟩ he' (hm' _)
            ⟨placed_same free whole at_,bytes,below,hh.2.2.2⟩
          obtain ⟨q,q3⟩ := Bool.and_eq_true_iff.mp q
          obtain ⟨q1,q2⟩ := Bool.and_eq_true_iff.mp q
          exact ((hd2 q3).trans (st q2)).trans (hd q1)
      · funext e2
        simp only [st,Bool.not_true,Bool.or_false,Bool.or_eq_true] at quiet
        rcases quiet with q | q
        · rw [hd q]
        · rw [p.deaf_run _ _ _ _ _ _ q,p.deaf_run _ _ _ _ _ _ q]
    · rw [fill_value gw,beyond_ok gw he hstart]
      exact Nat.mod_eq_of_lt (show value g cd e stop.top + 32*n < W by rw [end_]; omega)
  | .built start n (some ⟨roof,each,count⟩) b f o' p,ex,tail,fin,gr,up,fs,stop,B,t0,u0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨room,few⟩,small⟩,alone⟩,near⟩,quiet⟩,calm⟩,hroof⟩,hstart⟩,ts⟩,h⟩ := h
    have few := Nat.le_of_ble_eq_true few
    have room := Nat.le_of_ble_eq_true room
    have small := Nat.le_of_ble_eq_true small
    intro e own m hz he hm hh
    subst hb
    have ⟨low,len,most,fits,_⟩ := fit e hz
    have near := few_ok near low (value_lt gw he cd)
    have big : 2^240 + 2^192 + 2^37 < W := by decide
    have end_ := hh.1.1
    have bound : each * value g cd e count ≤ each * 2^160 := Nat.mul_le_mul_left _ (Nat.le_of_lt near)
    have most_ : each * 2^160 ≤ 2^192 := Nat.le_trans (Nat.mul_le_mul_right _ small) (by decide)
    have hroof : value g cd e roof = gr.at_ + (contents e).length + each * value g cd e count := by
      rw [reserved_ok hroof,end_,show wmul each _ = each * value g cd e count from Nat.mod_eq_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    -- The region under the one on top starts where this one does and has room
    -- up to `roof`.
    let top := gr.push (value g cd e roof) n (by omega) (Regions.cons none fun k => gr.saved (k+1)) gr.edit
    let there : Stop := {top := start, low := some stop.top, room := .turns each count}
    have inner : Inside g cd top ⟨some (roof,n),B+each*2^160+32*n,[]⟩ fs there (B+each*2^160+32*n) 0 0 (refill e (topped [] e.arr)) := by
      have : value g cd e roof + 32*n < B + each*2^160 + 32*n := by omega
      refine ⟨low_fill gw low,this,this,⟨⟨fill_value gw cd e _ _,rfl⟩,by simp⟩,fun _ => ?_⟩
      show gr.at_ + (contents e).length + each * value g cd (refill e _) count + 0 ≤ value g cd e roof
      rw [fill_value gw]; omega
    simp only [Grow.run,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false]
    refine run_ok v gw lw way b ex tail _ top ⟨some (roof,n),B+each*2^160+32*n,[]⟩ fs there (B+each*2^160+32*n) 0 0 _ none (· = refill e (topped [] e.arr)) _ _ rfl h
      (by rintro _ rfl; exact inner) ⟨fun _ d hd fs' stop' size t' z' hf le => ?_,nofun,nofun⟩ (refill e (topped [] e.arr)) own m rfl he
      ⟨hm.1,flat_stack lw ts hm.2.1,remember_ok (fun t x f h => flat_ok lw f h) hm.2.2⟩
      ⟨⟨?_,fun l is => ?_⟩,rfl,?_,fun _ => ⟨Nat.zero_lt_succ _,?_⟩⟩
    · obtain ⟨l,is,hf⟩ := Option.any_eq_true _ _ |>.mp hf
      obtain ⟨past,hf⟩ := Bool.and_eq_true_iff.mp hf
      rw [← Out.eval_ret _ cd ex d _ o' (fun d e2 => p.run (value g cd) cd {ex with ret := d} out k (refill e2 (unders e2))) _ (fun st => ?_) fun _ => rfl]
      · refine hand_ok (most := B+each*2^160+32*n) (gr := top) v gw lw (fun is => way.go is) hf (Nat.le_of_lt inner.2.2.1) (fun e1 h1 => ?_) fun d' r hr st e2 own' m' reach he' hm' lies => ?_
        · obtain ⟨⟨low,fits,_⟩,_⟩ := le e1 h1
          exact ⟨fun i m => low i (mem_of m),fits.1⟩
        · obtain ⟨e1,⟨h1,at1⟩,s'⟩ := reach
          obtain ⟨⟨low1,_,_⟩,⟨_,bs,rfl,s1⟩⟩ := le e1 h1
          have whole : Same (b.binds ++ o'.binds) (refill e (unders e2)) (refill e2 (unders e2)) :=
            (same_refill s1 _).trans (same_refill s' _) (fun _ h => List.mem_append_left _ h) fun _ h => List.mem_append_right _ h
          have arr : e2.arr = e1.arr := by obtain ⟨_,rfl,_⟩ := s'; rfl
          have bytes := lies.read 1 (Nat.zero_lt_succ _)
          have left : gr.at_ + (e2.arr 1).length ≤ value g cd e roof := (lies.2.1 0 (Nat.zero_lt_succ _)).2.1
          have ends' : value g cd e2 l = gr.at_ + (e2.arr 1).length := by
            rw [steady past (Nat.lt_succ_self _) s',arr]; exact at1.2 l is
          refine run_ok v gw lw way p {ex with ret := d'} tail _ gr _ _ l _ t0 u0 _ _
            (fun e3 => ReachB (b.binds ++ o'.binds) z e3 ∧ Inside g cd gr up (kept g o'.binds fs') l (B+each*2^160) t0 u0 e3) out k rfl hr (fun _ h => h.2)
            ((ends.on d').mono (fun e3 r => reachB_reachB (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e3
              (reachB_le (fun _ h => h) (fun _ h => h.1) e3 r)) fun d2 hd2 q => ?_)
            (refill e2 (unders e2)) own' m'
            ⟨⟨e,_,hz,whole⟩,low_fill gw (kept_ok low1 s'),(show gr.at_ + (e2.arr 1).length + t0 < _ by omega),most,
              fits_same calm whole (fits_fill gw fits),nofun⟩ he' (hm' _)
            ⟨⟨(fill_value gw cd e2 _ _).trans ends',nofun⟩,bytes,fun k hk => lies.2.1 (k+1) (Nat.succ_lt_succ hk),nofun⟩
          · obtain ⟨q,q3⟩ := Bool.and_eq_true_iff.mp q
            obtain ⟨q1,q2⟩ := Bool.and_eq_true_iff.mp q
            exact ((hd2 q3).trans (st q2)).trans (hd q1)
      · funext e2
        simp only [st,Bool.not_true,Bool.or_false,Bool.or_eq_true] at quiet
        rcases quiet with q | q
        · rw [hd q]
        · rw [p.deaf_run _ _ _ _ _ _ q,p.deaf_run _ _ _ _ _ _ q]
    · rw [fill_value gw,beyond_ok gw he hstart]
      exact Nat.mod_eq_of_lt (show value g cd e roof + 32*n < W by omega)
    · cases is
      exact (fill_value gw cd e _ _).trans end_
    · change (gr.push _ _ _ _ _).Below (topped [] e.arr) _
      refine hh.2.2.1.push hh.2.1 ?_ ?_
      · change gr.at_ + (contents e).length ≤ _; omega
      · rintro (_|k) hk bs is
        · contradiction
        · exact (hh.2.2.1 k (Nat.lt_of_succ_lt_succ hk)).2.2 bs is
    · rfl

/-- An open first region needs a bound on its current contents.
    Inactive array depths may differ after an in-place update. -/
theorem Grow.check_ok {g w code base o fin cd} {ex : Extra} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (way : Way.Ok o g w base code cd) (p : Grow) (fs) (stop : Nat) (B s) (z : Kernel.Env → Prop) (k)
    (h : Grow.check g w code base o p fin ⟨none,B,[]⟩ fs stop B s none = true)
    (fit : ∀ e, z e → Low g cd e fs ∧ base + (contents e).length < B)
    (last : ∀ d, (p.still = true → d = ex.ret) → ∀ fs (stop : Stop) size t z', fin fs stop size t = true →
      (∀ e, z' e → (Low g cd e fs ∧ Roomy g cd (.first base) stop 0 e) ∧ ReachB p.binds z e) →
      Going g w (.first base) stop code cd {ex with ret := d} t z' k)
    (tail : ∀ n, o.suffix = some n → ex.image.length + ex.args.length = n := by intros; contradiction) :
    Going g w (.first base) stop code cd ex s z (p.eval (value g cd) cd ex k) :=
  p.run_ok v gw lw way ex tail fin (.first base) ⟨none,B,[]⟩ fs stop B 0 0 s none z _ k rfl h
    (fun e hz => ⟨(fit e hz).1,(fit e hz).2,Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (fit e hz).2,⟨rfl,by simp⟩,nofun⟩)
    ⟨fun _ d hd _ _ _ _ _ hf le => last d hd _ _ _ _ _ hf fun e hz => ⟨⟨(le e hz).1.1,(le e hz).1.2.2⟩,(le e hz).2⟩,nofun,nofun⟩

end Tarn.Tx.DAG

/-- info: 'Tarn.Tx.DAG.Grow.check_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.Grow.check_ok

/-- info: 'Tarn.Tx.DAG.Out.check_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.Out.check_ok

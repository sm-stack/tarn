/- Checked adapters for staging and restoring length-prefixed arrays. -/
import Adder.Proof.Relocate

namespace Adder.Kernel.WordCopy
variable {cd : Call} {c : Ctx} {g : List Node} {Q : Machine → Prop}

def saveStart (pc copy : Nat) : List Instr :=
  [.jumpdest, .push 64, .mstore, .push 96, .mstore, .push 96, .mload,
    .mload, .push 32, .mul, .push 32, .add, .dup 1, .push 96, .mload,
    .push 0, .mload, .push (pc+30), .push copy]

def saveEnd : List Instr :=
  [.jumpdest, .push 0, .mload, .add, .push 0, .mstore, .push 64, .mload]

def restoreStart (pc copy : Nat) : List Instr :=
  [.jumpdest, .push 64, .mstore, .push 96, .mstore, .push 352, .mload,
    .push 96, .mload, .mstore, .push 320, .mload, .mload, .push 32, .mul,
    .push 32, .add, .dup 1, .push 320, .mload, .push 352, .mload,
    .push (pc+42), .push copy]

def restoreEnd : List Instr :=
  [.jumpdest, .dup 1, .push 320, .mload, .add, .push 320, .mstore,
    .push 352, .mload, .add, .dup 1, .push 352, .mstore, .push 0, .mstore, .push 64, .mload]

def adapter (c : Ctx) (pc copy : Nat) (start finish : List Instr) (r j : Nat) : Bool :=
  c.dest pc && c.dest copy && c.dest (pc+r) &&
    decide (Rom.trace c start pc = some (pc+r-1)) &&
    decide (c.instr (pc+r-1) = some (.jump,1)) &&
    decide (Rom.trace c finish (pc+r) = some (pc+j)) &&
    decide (c.instr (pc+j) = some (.jump,1))

private theorem goto_dest (hc : CtxOk g c) (hq : Back cd c.code Q) {pc d : Nat} {s m}
    (i : c.instr pc = some (.jump,1)) (ok : c.dest d = true) (k : Q ⟨d,s,m⟩) :
    Q ⟨pc,d::s,m⟩ := by
  apply hq _ _ _ k
  simp only [step, instr_decode hc i, execI, dest_sound hc ok, ite_true]

def stash (m : Memory) (ret arg : Nat) := storeWord (storeWord m 64 ret) 96 arg

private theorem stash_other (m : Memory) (ret arg k : Nat) (ok : k < 64 ∨ 128 ≤ k) :
    stash m ret arg k = m k := by
  unfold stash
  rw [storeWord_out _ _ _ (by omega), storeWord_out _ _ _ (by omega)]

private theorem length_bytes (n src : Nat) (hs : src + 32*(n+1) < W) :
    (32 + (32*n)%W)%W = 32*(n+1) := by
  rw [Nat.mod_eq_of_lt (show 32*n < W by omega), Nat.mod_eq_of_lt (show 32+32*n < W by omega)]
  omega

section Steps
variable {is : List Instr} {s t : List Nat} {m m' : Memory} {o v : Nat} {code : List Nat}

private theorem dest (h : Rom.Block cd code is s m t m') :
    Rom.Block cd code (.jumpdest :: is) s m t m' := .cons (fun _ _ => rfl) h
private theorem push (h : Rom.Block cd code is (v::s) m t m') :
    Rom.Block cd code (.push v :: is) s m t m' := .cons (fun _ _ => rfl) h
private theorem load (h : Rom.Block cd code is (loadWord m o::s) m t m') :
    Rom.Block cd code (.mload :: is) (o::s) m t m' := .cons (fun _ _ => rfl) h
private theorem store (h : Rom.Block cd code is s (storeWord m o v) t m') :
    Rom.Block cd code (.mstore :: is) (o::v::s) m t m' := .cons (fun _ _ => rfl) h
private theorem add (h : Rom.Block cd code is ((o+v)%W::s) m t m') :
    Rom.Block cd code (.add :: is) (o::v::s) m t m' := .cons (fun _ _ => rfl) h
private theorem mul (h : Rom.Block cd code is ((o*v)%W::s) m t m') :
    Rom.Block cd code (.mul :: is) (o::v::s) m t m' := .cons (fun _ _ => rfl) h
private theorem dup (h : Rom.Block cd code is (v::v::s) m t m') :
    Rom.Block cd code (.dup 1 :: is) (v::s) m t m' := .cons (fun _ _ => rfl) h

local macro "steps" : tactic =>
  `(tactic| repeat first | apply dest | apply push | apply load | apply store | apply add | apply mul | apply dup)

private theorem save_begin (pc copy ret src dst n : Nat) (s : List Nat) (m : Memory)
    (hs : src + 32*(n+1) < W) (low : 544 ≤ src)
    (header : loadWord m src = n) (heap : loadWord m 0 = dst) :
    Rom.Block cd c.code (saveStart pc copy) (ret::src::s) m
      (copy::(pc+30)::dst::src::32*(n+1)::32*(n+1)::s) (stash m ret src) := by
  let a := stash m ret src
  have x : loadWord a 96 = src := by
    unfold a stash
    rw [loadWord_store_same, Nat.mod_eq_of_lt (by omega)]
  have y : loadWord a src = n :=
    (loadWord_congr (fun j _ => stash_other m ret src _ (by omega))).trans header
  have z : loadWord a 0 = dst :=
    (loadWord_congr (fun j hj => stash_other m ret src _ (by omega))).trans heap
  unfold saveStart
  steps
  unfold a stash at x y z
  simp only [x,y,z,length_bytes n src hs]
  exact .nil

def reset (m : Memory) (ret slot dst : Nat) := storeWord (stash m ret slot) slot dst

private theorem reset_other (m : Memory) (ret slot dst k : Nat)
    (ok : k < 64 ∨ 128 ≤ k) (away : k < slot ∨ slot + 32 ≤ k) :
    reset m ret slot dst k = m k := by
  unfold reset
  rw [storeWord_out _ _ _ away, stash_other _ _ _ _ ok]

private theorem restore_begin (pc copy ret slot src dst n : Nat) (s : List Nat) (m : Memory)
    (hs : src + 32*(n+1) < W) (low : 544 ≤ slot) (space : slot+32 ≤ dst)
    (down : dst ≤ src) (header : loadWord m src = n)
    (fromPtr : loadWord m 320 = src) (toPtr : loadWord m 352 = dst) :
    Rom.Block cd c.code (restoreStart pc copy) (ret::slot::s) m
      (copy::(pc+42)::dst::src::32*(n+1)::32*(n+1)::s) (reset m ret slot dst) := by
  let a := stash m ret slot
  let b := reset m ret slot dst
  have x : loadWord a 96 = slot := by
    unfold a stash
    rw [loadWord_store_same, Nat.mod_eq_of_lt (by omega)]
  have y : loadWord a 352 = dst :=
    (loadWord_congr (fun j _ => stash_other m ret slot _ (by omega))).trans toPtr
  have z : loadWord b 320 = src :=
    (loadWord_congr (fun j hj => reset_other m ret slot dst _ (by omega) (by omega))).trans fromPtr
  have w : loadWord b 352 = dst :=
    (loadWord_congr (fun j hj => reset_other m ret slot dst _ (by omega) (by omega))).trans toPtr
  have r : loadWord b src = n :=
    (loadWord_congr (fun j _ => reset_other m ret slot dst _ (by omega) (by omega))).trans header
  unfold restoreStart
  steps
  unfold b reset stash at z w r
  unfold a stash at x y
  simp only [x,y,z,w,r,length_bytes n src hs]
  exact .nil

def advance (m : Memory) (src dst : Nat) :=
  storeWord (storeWord (storeWord m 320 src) 352 dst) 0 dst

private theorem restore_end (src dst len ret : Nat) (s : List Nat) (m : Memory)
    (hs : src+len < W) (hd : dst+len < W)
    (a : loadWord m 320 = src) (b : loadWord m 352 = dst) (r : loadWord m 64 = ret) :
    Rom.Block cd c.code restoreEnd (len::s) m (ret::s) (advance m (src+len) (dst+len)) := by
  unfold restoreEnd
  steps
  have x : ∀ v, loadWord (storeWord m 320 v) 352 = dst := fun v =>
    (loadWord_store_other _ _ rfl rfl (by decide)).trans b
  have y : ∀ u v, loadWord (advance m u v) 64 = ret := by
    intro u v
    unfold advance
    rw [loadWord_store_other _ _ rfl rfl (by decide), loadWord_store_other _ _ rfl rfl (by decide),
        loadWord_store_other _ _ rfl rfl (by decide), r]
  unfold advance at y
  simp only [a,x,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hd,y]
  exact .nil

private theorem save_end (dst len ret : Nat) (s : List Nat) (m : Memory)
    (hd : dst+len < W) (a : loadWord m 0 = dst) (r : loadWord m 64 = ret) :
    Rom.Block cd c.code saveEnd (len::s) m (ret::s) (storeWord m 0 (dst+len)) := by
  unfold saveEnd
  steps
  have y : ∀ v, loadWord (storeWord m 0 v) 64 = ret := fun v =>
    (loadWord_store_other _ _ rfl rfl (by decide)).trans r
  simp only [a,y,Nat.mod_eq_of_lt hd]
  exact .nil

end Steps

def saveOk (c : Ctx) (pc copy : Nat) : Bool := adapter c pc copy (saveStart pc copy) saveEnd 30 39
def restoreOk (c : Ctx) (pc copy : Nat) : Bool :=
  adapter c pc copy (restoreStart pc copy) restoreEnd 42 68

private theorem stash_ret (m : Memory) (ret arg : Nat) (h : ret < W) :
    loadWord (stash m ret arg) 64 = ret := by
  unfold stash
  rw [loadWord_store_other _ _ rfl rfl (by decide), loadWord_store_same, Nat.mod_eq_of_lt h]

/-- Staging preserves the original arrays, including any aliases. -/
theorem save_call (hc : CtxOk g c) (hq : Back cd c.code Q) {pc ret copy floor : Nat}
    (ok : saveOk c pc copy = true) (copyOk : routine c copy = true)
    (hr : c.dest ret = true) (hrw : ret < W)
    (n src dst : Nat) (s : List Nat) (m : Memory)
    (low : 544 ≤ floor) (hs : floor ≤ src) (up : src + 32*(n+1) ≤ dst)
    (hd : dst + 32*(n+1) < W) (header : loadWord m src = n) (heap : loadWord m 0 = dst)
    (k : ∀ t, Transfer floor m t src dst n → loadWord t 0 = dst+32*(n+1) →
      (∀ i, 128 ≤ i → i < 448 → t i = m i) → Q ⟨ret,s,t⟩) :
    Q ⟨pc,ret::src::s,m⟩ := by
  simp only [saveOk, adapter, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,d⟩,back⟩,start⟩,j⟩,finish⟩,endJump⟩ := ok
  refine (save_begin pc copy ret src dst n s m (by omega) (by omega) header heap).back
    hc hq start (goto_dest hc hq j d ?_)
  refine call hc hq copyOk back n src dst _ _ (by omega) hd (by omega) (.inr up) ?_
  intro t words frame
  have early : ∀ i, i < 448 → t i = stash m ret src i :=
    fun i hi => frame i (.inl hi) (.inl (by omega))
  have r := (loadWord_congr (o := 64) (fun j hj => early _ (by omega))).trans (stash_ret m ret src hrw)
  have a : loadWord t 0 = dst := (loadWord_congr (fun j hj =>
    (early _ (by omega)).trans (stash_other m ret src _ (by omega)))).trans heap
  refine (save_end dst _ ret s t hd a r).back hc hq finish (goto_dest hc hq endJump hr ?_)
  refine k _ ⟨?_, ?_⟩ (by rw [loadWord_store_same, Nat.mod_eq_of_lt hd]) ?_
  · rw [unchanged _ dst (m := t) (fun i hi _ => storeWord_out _ _ _ (by omega)), words]
    exact unchanged _ _ (fun i hi _ => stash_other _ _ _ _ (by omega))
  · intro i hi ho
    rw [storeWord_out _ _ _ (by omega), frame i (.inr (by omega)) ho, stash_other _ _ _ _ (by omega)]
  · intro i hi hl
    rw [storeWord_out _ _ _ (by omega), early _ hl, stash_other _ _ _ _ (by omega)]

/-- Restore updates the caller's chosen pointer slot and both cursors.
    All other pointer slots survive, as does the heap outside the destination. -/
theorem restore_call (hc : CtxOk g c) (hq : Back cd c.code Q) {pc ret copy floor : Nat}
    (ok : restoreOk c pc copy = true) (copyOk : routine c copy = true)
    (hr : c.dest ret = true) (hrw : ret < W)
    (n src dst slot : Nat) (s : List Nat) (m : Memory)
    (low : 544 ≤ slot) (space : slot+32 ≤ floor) (hd : floor ≤ dst)
    (down : dst ≤ src) (hs : src + 32*(n+1) < W) (header : loadWord m src = n)
    (fromPtr : loadWord m 320 = src) (toPtr : loadWord m 352 = dst)
    (k : ∀ t, Transfer floor m t src dst n → loadWord t 0 = dst+32*(n+1) →
      loadWord t 320 = src+32*(n+1) → loadWord t 352 = dst+32*(n+1) → loadWord t slot = dst →
      (∀ i, 544 ≤ i → i < floor → (i < slot ∨ slot+32 ≤ i) → t i = m i) → Q ⟨ret,s,t⟩) :
    Q ⟨pc,ret::slot::s,m⟩ := by
  simp only [restoreOk, adapter, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,d⟩,back⟩,start⟩,j⟩,finish⟩,endJump⟩ := ok
  have fit : dst + 32*(n+1) < W := by omega
  refine (restore_begin pc copy ret slot src dst n s m hs low (by omega) down header fromPtr toPtr).back
    hc hq start (goto_dest hc hq j d ?_)
  refine call hc hq copyOk back n src dst _ _ hs fit (by omega) (.inl down) ?_
  intro t words frame
  have early : ∀ i, i < 448 → t i = stash m ret slot i := by
    intro i hi
    rw [frame i (.inl hi) (.inl (by omega)), reset, storeWord_out _ _ _ (by omega)]
  have r := (loadWord_congr (o := 64) (fun j hj => early _ (by omega))).trans (stash_ret m ret slot hrw)
  have a : loadWord t 320 = src := (loadWord_congr (fun j hj =>
    (early _ (by omega)).trans (stash_other m ret slot _ (by omega)))).trans fromPtr
  have b : loadWord t 352 = dst := (loadWord_congr (fun j hj =>
    (early _ (by omega)).trans (stash_other m ret slot _ (by omega)))).trans toPtr
  refine (restore_end src dst _ ret s t hs fit a b r).back hc hq finish (goto_dest hc hq endJump hr ?_)
  have later : ∀ i, 544 ≤ i → advance t (src+32*(n+1)) (dst+32*(n+1)) i = t i := by
    intro i hi
    unfold advance
    rw [storeWord_out _ _ _ (by omega), storeWord_out _ _ _ (by omega), storeWord_out _ _ _ (by omega)]
  refine k _ ⟨?_, ?_⟩ ?_ ?_ ?_ ?_ ?_
  · rw [unchanged _ dst (m := t) (fun i hi _ => later _ (by omega)), words]
    exact unchanged _ _ (fun i hi _ => reset_other _ _ _ _ _ (by omega) (by omega))
  · intro i hi ho
    rw [later i (by omega), frame i (.inr (by omega)) ho, reset_other _ _ _ _ _ (by omega) (by omega)]
  · rw [advance, loadWord_store_same, Nat.mod_eq_of_lt fit]
  · rw [advance, loadWord_store_other _ _ rfl rfl (by decide), loadWord_store_other _ _ rfl rfl (by decide),
        loadWord_store_same, Nat.mod_eq_of_lt hs]
  · rw [advance, loadWord_store_other _ _ rfl rfl (by decide), loadWord_store_same, Nat.mod_eq_of_lt fit]
  · rw [loadWord_congr (g := reset m ret slot dst) (fun j hj =>
      (later _ (by omega)).trans (frame _ (.inr (by omega)) (.inl (by omega)))),
      reset, loadWord_store_same, Nat.mod_eq_of_lt (by omega)]
  · intro i hi hl ho
    rw [later i hi, frame i (.inr hi) (.inl (by omega)), reset_other _ _ _ _ _ (by omega) ho]

end Adder.Kernel.WordCopy

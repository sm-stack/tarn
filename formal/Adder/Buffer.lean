/- A countdown buffer reserves a row of the remaining length, writes
   a word computed from the previous row and slides the header and
   payload together. The instruction schedule is a parameter. Each
   straight segment must reduce on arbitrary stack and memory inputs. -/
import Adder.Columns
import Adder.Reserve
namespace Adder.Kernel.WordCopy.Buffer

def walk (code : List Nat) (cd : Call) : Nat → Machine → Option Machine
  | 0, m => some m
  | k+1, m => match Adder.step cd code m with
    | .next t => walk code cd k t
    | _ => none

theorem back {code : List Nat} {cd : Call} {out : Outcome} (k : Nat) {m : Machine} (t : Machine)
    (h : walk code cd k m = some t) (ht : Reaches cd code t out) :
    Reaches cd code m out := by
  induction k generalizing m with
  | zero => cases Option.some.inj h; exact ht
  | succ k ih =>
    rw [walk] at h
    split at h
    next e => exact back_reaches cd code out _ _ e (ih h)
    next => contradiction

def answer (cd : Call) (a : List Nat) : Outcome :=
  .returns [a.length % W, cd.chain.hash (((a.drop 0).take (a.length % W)).flatMap
    (fun e => (wordBytes e).drop (32-32)) ++ []) % W]

structure Schedule where
  head : Nat
  turn : Nat
  exit : Nat
  alloc : Nat
  write : Nat
  copy : Nat
  ret : Nat
  writes : Nat
  shuffle : Nat
  finish : Nat
  floor : Nat
  spill : Nat
  limit : Nat

variable {c : Ctx} {q : Schedule} {f : Nat → Nat}
structure Trace (c : Ctx) (q : Schedule) (f : Nat → Nat) : Prop where
  checked : CtxOk [] c
  short : c.code.length < W
  fits : 32 ≤ q.spill ∧ q.spill+32 ≤ q.floor ∧ q.floor < 2^32 ∧ q.limit < 2^32
  reserveOk : Rom.trace c reserveCode q.alloc = some q.write
  moveOk : Snapshot.check c q.copy = true
  lastSteps : ∀ (cd : Call) (m : Memory) (n p l : Nat),
      walk c.code cd q.finish ⟨q.exit,[0,n,p,l,p+32*l,q.floor],m⟩ =
      some ⟨q.ret,[0,64],storeWord (storeWord m 0 l) 32 (cd.chain.hash (bytesAt m p (l*32%W)) % W)⟩
  doneStep : ∀ (cd : Call) (m : Memory), Adder.step cd c.code ⟨q.ret,[0,64],m⟩ =
      .done (.returns [loadWord m 0,loadWord m 32])
  writeSteps : ∀ (cd : Call) (m : Memory) (n p l h r : Nat),
      walk c.code cd q.writes ⟨q.write,[h+32,r,r,n,p,l,32*r,q.floor],m⟩ =
      let u := storeWord m q.spill r
      let b := if 0 < r then 1 else 0
      let v := f (loadWord u (((if 0 < l then 1 else 0)*((0+p)%W))%W))
      some (Machine.mk q.copy [((32*r)+32)%W, (h+32+W-32)%W,q.floor,n,h+32,r,32*r,q.floor]
        (storeWord u ((b*((h+32+0)%W))%W) ((b*v)%W)))
  beginRow : ∀ (cd : Call) (m : Memory) (n r p l : Nat),
      walk c.code cd 3 ⟨q.turn,[r+1,n,p,l,p+32*l,q.floor],m⟩ =
      some ⟨q.turn+3,[n,r+1,r+1,n,p,l,p+32*l,q.floor],m⟩
  subtract : ∀ (cd : Call) (m : Memory) (n r : Nat) (s : List Nat),
      walk c.code cd 1 ⟨q.turn+3,n::r::s,m⟩ = some ⟨q.turn+4,((n+W-r)%W)::s,m⟩
  subtractAgain : ∀ (cd : Call) (m : Memory) (n i r : Nat) (s : List Nat),
      walk c.code cd 2 ⟨q.turn+4,i::r::n::s,m⟩ = some ⟨q.turn+6,((n+W-i)%W)::r::n::s,m⟩
  sizeRow : ∀ (cd : Call) (m : Memory) (n r p l h : Nat),
      walk c.code cd 5 ⟨q.turn+6,[r,r,n,p,l,h,q.floor],m⟩ = some ⟨q.alloc,[r,h,r,r,n,p,l,(r*32)%W,q.floor],m⟩

  endRow : ∀ (cd : Call) (m : Memory) (n r h : Nat),
      walk c.code cd q.shuffle ⟨q.copy+41,[q.floor,n,h+32,r,32*r,q.floor],m⟩ =
      some ⟨q.head,[(loadWord m q.spill+(W-1))%W,n,(q.floor+32),r,((q.floor+32)+32*r)%W,q.floor],m⟩
  bounded : ∀ x, f x < W

theorem finish (t : Trace c q f) (cd : Call) (m : Memory) (n p l : Nat) (a : List Nat)
    (hr : readWords m p l = a) (hl : a.length = l) (small : l ≤ q.limit) :
    Reaches cd c.code ⟨q.exit,[0,n,p,l,p+32*l,q.floor],m⟩ (answer cd a) := by
  have big : 2^128 < W := by decide
  have fits := t.fits
  let v := cd.chain.hash (bytesAt m p (l*32%W)) % W
  refine back q.finish ⟨q.ret,[0,64],storeWord (storeWord m 0 l) 32 v⟩ (t.lastSteps cd m n p l) (reaches_done ?_)
  rw [t.doneStep]
  change Adder.Step.done (.returns [loadWord (storeWord (storeWord m 0 l) 32 v) 0,
    loadWord (storeWord (storeWord m 0 l) 32 v) 32]) = _
  rw [loadWord_store_other _ _ (by decide) (by decide) (by decide),loadWord_store_same,loadWord_store_same]
  simp only [answer,hl,Nat.mod_eq_of_lt (show l < W by omega),List.drop_zero,List.append_nil,
    v,Nat.mod_mod,Nat.mul_comm l 32,Nat.mod_eq_of_lt (show 32*l < W by omega),bytesAt_words,hr,
    show 32-32 = 0 by decide,flatMap_wordBytes,show a.take l = a by rw [← hl,List.take_length]]

theorem walkRow (t : Trace c q f) (cd : Call) (m : Memory) (n p l h r : Nat) (pos : 0 < r)
    (small : h ≤ 2^40) (hp : p ≤ (q.floor+32)) (hr : r ≤ q.limit) :
    walk c.code cd q.writes ⟨q.write,[h+32,r,r,n,p,l,32*r,q.floor],m⟩ =
      some ⟨q.copy,[32*(r+1),h,q.floor,n,h+32,r,32*r,q.floor],
        storeWord (storeWord m q.spill r) (h+32)
          (f (loadWord (storeWord m q.spill r) (if 0 < l then p else 0)))⟩ := by
  have big : 2^128 < W := by decide
  have fits := t.fits
  rw [t.writeSteps]
  have he : (h+32+W-32)%W = h := by rw [show h+32+W-32=h+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  simp only [if_pos pos,Nat.one_mul,Nat.add_zero,Nat.zero_add,he,
    Nat.mod_eq_of_lt (show h+32 < W by omega), Nat.mod_eq_of_lt (show p < W by omega),
    Nat.mod_eq_of_lt (show 32*r+32 < W by omega), Nat.mul_add,Nat.mul_one]
  split <;> simp [Nat.mod_eq_of_lt (show p < W by omega), Nat.mod_eq_of_lt (t.bounded _)]

def sub (n r : Nat) := (n + W - r) % W
theorem restore (n r : Nat) (le : r ≤ n) (small : n < 2^32) : sub n (sub n r) = r := by
  have big : 2^64 < W := by decide
  unfold sub
  rw [show n+W-r=n-r+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (show n-r < W by omega),
    show n+W-(n-r)=r+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem stepRow (t : Trace c q f) (cd : Call) (m : Memory) (n r p l : Nat) (a : List Nat)
    (hr : readWords m p l = a) (hl : l ≤ q.limit) (hp : q.floor ≤ p) (hp' : p ≤ (q.floor+32))
    (hz : loadWord m 0 = 0) (le : r+1 ≤ n) (small : n ≤ q.limit)
    (tail : ∀ k, 2*W ≤ k → m k = 0) (out : Outcome)
    (cont : ∀ h dst u, q.floor ≤ h → h + 32*(r+1+1) < W →
      (∀ k, 2*W ≤ k → dst k = 0) → Transfer 0 dst u h q.floor (r+1) →
      loadWord u 0 = 0 → readWords dst h (r+1+1) = (r+1)::f (nth a 0)::List.replicate r 0 →
      Reaches cd c.code ⟨q.head,[r,n,q.floor+32,r+1,q.floor+32+32*(r+1),q.floor],u⟩ out) :
    Reaches cd c.code ⟨q.turn,[r+1,n,p,l,p+32*l,q.floor],m⟩ out := by
  have big : 2^128 < W := by decide
  have fits := t.fits
  let h := p+32*l
  have low : q.floor ≤ h := by unfold h; omega
  have high : h ≤ 2^40 := by unfold h; omega
  have room : h + 32*(r+1+1) < W := by omega
  refine back 3 _ (t.beginRow cd m n r p l) ?_
  refine back 1 _ (t.subtract cd m n (r+1) [r+1,n,p,l,h,q.floor]) ?_
  have step2 := t.subtractAgain cd m n ((n+W-(r+1))%W) (r+1) [p,l,h,q.floor]
  have subeq : (n+W-((n+W-(r+1))%W))%W = r+1 := restore n (r+1) le (by omega)
  rw [subeq] at step2
  refine back 2 _ step2 ?_
  have step3 := t.sizeRow cd m n (r+1) p l h
  rw [Nat.mul_comm (r+1) 32,Nat.mod_eq_of_lt (by omega)] at step3
  refine back 5 _ step3 ?_
  have hq := back_reaches cd c.code out
  refine (reserveBlock c.code m [r+1,r+1,n,p,l,32*(r+1),q.floor] h (r+1) room).back t.checked hq
    (pc := q.alloc) (pc' := q.write) t.reserveOk ?_
  let z := reserve c.code m h (r+1)
  let u := storeWord z q.spill (r+1)
  have keep : ∀ k, k+32 ≤ h → (k = 0 ∨ q.floor ≤ k) → loadWord u k = loadWord m k := by
    intro k hk hk'
    apply loadWord_congr
    intro i hi
    exact (storeWord_out _ _ _ (by omega)).trans (reserveOutside _ _ _ _ _ (by omega))
  have read : loadWord u (if 0 < l then p else 0) = nth a 0 := by
    subst a
    cases l with
    | zero => exact (keep 0 (by omega) (.inl rfl)).trans hz
    | succ l => exact keep p (by unfold h; omega) (.inr hp)
  have write := walkRow t cd z n p l h (r+1) (by omega) high hp' (by omega)
  rw [show loadWord (storeWord z q.spill (r+1)) (if 0 < l then p else 0) = nth a 0 from read] at write
  refine back q.writes _ write ?_
  let v := f (nth a 0)
  let dst := storeWord u (h+32) v
  refine transferInline t.checked hq (pc := q.copy) (floor := 0) t.moveOk
    (r+1) h q.floor [n,h+32,r+1,32*(r+1),q.floor] dst room (by omega) (.inl low) ?_
  intro u2 move
  have before : ∀ k, k+32 ≤ q.floor → loadWord u2 k = loadWord u k := by
    intro k hk
    apply loadWord_congr
    intro i hi
    exact (move.frame _ (by omega) (.inl (by omega))).trans (storeWord_out _ _ _ (by omega))
  have last := t.endRow cd u2 n (r+1) h
  have cnt : loadWord u2 q.spill = r+1 := by
    rw [before _ (by omega)]
    unfold u
    rw [loadWord_store_same,Nat.mod_eq_of_lt (by omega)]
  rw [cnt,show r+1+(W-1)=r+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (show r < W by omega),
    Nat.mod_eq_of_lt (by omega)] at last
  refine back q.shuffle _ last ?_
  have fresh : ∀ k, 2*W ≤ k → dst k = 0 := by
    intro k hk
    unfold dst u z
    rw [storeWord_out _ _ _ (by omega),storeWord_out _ _ _ (by omega),reserveOutside _ _ _ _ _ (by omega),tail k hk]
  refine cont h dst u2 low room fresh move
    ((before 0 (by omega)).trans ((keep 0 (by omega) (.inl rfl)).trans hz)) ?_
  have blank := reserveHolds c.code m h (r+1) t.short room
  simp only [WordCopy.Holds,List.length_cons,List.length_replicate,readWords,List.cons.injEq,List.replicate_succ] at blank
  rw [readWords,readWords]
  have header : loadWord dst h = r+1 := by
    refine Eq.trans ?_ blank.1.1
    apply loadWord_congr
    intro i hi
    exact (storeWord_out _ _ _ (by omega)).trans (storeWord_out _ _ _ (by omega))
  unfold dst
  unfold dst at header
  rw [header,loadWord_store_same,Nat.mod_eq_of_lt (show v < W from t.bounded _)]
  congr 2
  refine (unchanged r (h+32+32) (m := z) ?_).trans ?_
  · intro k kl kh
    rw [storeWord_out _ _ _ (by omega)]
    exact storeWord_out _ _ _ (by omega)
  · exact blank.1.2.2


end Adder.Kernel.WordCopy.Buffer

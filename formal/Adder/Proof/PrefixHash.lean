/- A prefix hash clamps the count to the live length. Its intermediate
   comparison and byte count are private to this block. -/
import Adder.Proof.Rom

namespace Adder.Kernel.PrefixHash
open Rom
variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}

def program : List Instr :=
  [.dup 2,.dup 2,.lt,.swap 1,.dup 3,.sub,.mul,.swap 1,.sub,.push 5,.shl,.swap 1,.keccak]

private theorem clamp (n l : Nat) (h : 32*l < W) :
    ((l+W-(((l+W-n)%W * (if n < l then 1 else 0))%W))%W * 2^5)%W = 32*min n l := by
  split
  · rw [Nat.mul_one,Nat.mod_mod,show l+W-n=l-n+W by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show l-n < W by omega),show l+W-(l-n)=n+W by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (show n < W by omega),
      Nat.mod_eq_of_lt (show n*2^5 < W by omega)]
    omega
  · rw [Nat.mul_zero,Nat.zero_mod,Nat.sub_zero,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show l < W by omega),Nat.mod_eq_of_lt (show l*2^5 < W by omega)]
    omega

theorem block (cd : Call) (code : List Nat) (n l d : Nat) (s : List Nat) (m : Nat → Nat)
    (h : 32*l < W) :
    Block cd code program (n::l::d::s) m (cd.chain.hash (bytesAt m d (32*min n l)) % W :: s) m := by
  let f := if n < l then 1 else 0
  let x := (l+W-n)%W
  let y := x*f%W
  let z := (l+W-y)%W
  exact .cons (t := l::n::l::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := n::l::n::l::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := f::n::l::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := n::f::l::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := l::n::f::l::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := x::f::l::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := y::l::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := l::y::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := z::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := 5::z::d::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := 32*min n l::d::s) (n := m) (fun _ _ => by
      simp only [execI,ite_eq_left (show 5 < 256 by decide),z,y,x,f,clamp n l h]) <|
    .cons (t := d::32*min n l::s) (n := m) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil

private theorem takeNth (a : List Nat) (n i : Nat) (h : i < (a.take n).length) :
    nth (a.take n) i = nth a i := by
  induction a generalizing n i with
  | nil => simp at h
  | cons a as ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      cases i with
      | zero => rfl
      | succ i => exact ih n i (Nat.lt_of_succ_lt_succ h)

def check (μ : Nat) (c : Ctx) (r a start count j lo : Nat) (s u : CState) : Bool :=
  match s.tags with
  | n :: l :: p :: ts => decide (c.node r = some (.hashOf [.arr a start count 32]) ∧
    a < r ∧ start < r ∧ count < r ∧ isNum c start 0 = true ∧
    exactIs μ c n count = true ∧ lenIs μ c l a = true ∧ baseOf s.mem p = some j ∧
    regionAt j s.mem 0 = some (lo,.arr a) ∧ trace c program s.pc = some u.pc ∧
    u.tags = .is r :: ts ∧ u.mem = s.mem)
  | _ => false

theorem run_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {r a start count j lo s u} (h : check μ c r a start count j lo s u = true)
    {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  obtain ⟨⟨hp,hs,hw⟩,hr⟩ := hm
  rcases m with ⟨pc,st,mem⟩
  dsimp only at hp hs hw hr
  subst pc
  unfold check at h
  split at h
  · rename_i tn tl tp ts e
    rw [e] at hs
    rcases st with _|⟨n,_|⟨l,_|⟨p,st⟩⟩⟩ <;> simp only [Rel, and_false] at hs
    obtain ⟨hn,hl,hp,hs⟩ := hs
    obtain ⟨node,ha,hst,hcnt,hzero,cn,cl,cp,reg,tr,ut,um⟩ := of_decide_eq_true h
    obtain ⟨en,_⟩ := exactIs_sound hc hn cn
    obtain ⟨el,_⟩ := lenIs_sound hc hl cl
    have ep := baseOf_sound hr hp cp
    obtain ⟨w,hw0,hw1,_⟩ := regionAt_mem _ _ 0 _ _ reg
    have fit := (hr.fit w _ _ hw0 hw1).fitsW
    obtain ⟨cap,entries⟩ := hr.holds _ _ _ reg a rfl
    rw [← cap, ← el] at fit
    apply (block cd c.code n l p st mem (by omega)).back hc hq tr
    apply k
    rw [AState,StateOk,ut,um]
    refine ⟨⟨rfl,⟨⟨?_,Nat.mod_lt _ (by decide)⟩,hs⟩,hw⟩,hr⟩
    let xs := aden μ cd L env g a
    have got := readWords_eq mem (xs.take n) (env.base j) (fun i hi => by
      rw [takeNth xs n i hi]
      rw [List.length_take] at hi
      apply entries
      change xs.length = env.cap j at cap
      omega)
    rw [List.length_take] at got
    rw [den_hashArr μ cd L env g (ctx_node hc node) ha hst hcnt,isNum_sound hc hzero,
      List.drop_zero,flatMap_wordBytes,ep,el,bytesAt_words,← en,got]
  · cases h

end Adder.Kernel.PrefixHash

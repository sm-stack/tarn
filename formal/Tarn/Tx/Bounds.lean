/- The least and the most that a word can be, from the operations that make it
   and the tests on the way. The count of a loop that writes a list has to be
   small, and is often made from a length that is: `(n + 2) / 3` or
   `2^(256 - clz (2 * n))`.

   Every operand has bounds of its own, so what two words have to do with each
   other is lost: nothing here says that `n - n / 4` is no more than `n`. A sum,
   a product or a shift that may wrap can be any word, and so can a difference
   that may go below zero. A test counts for the two words that it compares,
   and what it says of one follows from what is known of the other without a
   look at how that is made. -/
import Tarn.Tx.Narrow

namespace Tarn.Tx.DAG
open Kernel

/-- From `lo` to `hi`, with both. -/
structure Bounds where
  lo : Nat
  hi : Nat

namespace Bounds

def Has (s : Bounds) (v : Nat) : Prop := s.lo ≤ v ∧ v ≤ s.hi

/-- Any word. -/
def any : Bounds := ⟨0,W-1⟩

def least (a b : Nat) : Nat := cond (Nat.ble a b) a b
def most (a b : Nat) : Nat := cond (Nat.ble a b) b a

/-- What an operation of one word gives. More zeros lead a smaller word. -/
def one : Op → Bounds → Bounds
  | .clz,a => ⟨clzW (least a.hi (W-1)),clzW a.lo⟩
  | .iszero,_ => ⟨0,1⟩
  | _,_ => any

/-- What an operation of two words gives, the first on top of the stack. The
    amount of a shift comes first. -/
def two : Op → Bounds → Bounds → Bounds
  | .add,a,b => cond (Nat.blt (a.hi+b.hi) W) ⟨a.lo+b.lo,a.hi+b.hi⟩ any
  | .mul,a,b => cond (Nat.blt (a.hi*b.hi) W) ⟨a.lo*b.lo,a.hi*b.hi⟩ any
  | .sub,a,b => cond (Nat.ble b.hi a.lo) ⟨a.lo-b.hi,a.hi-b.lo⟩ any
  | .div,a,b => cond (Nat.beq b.lo 0) ⟨0,a.hi⟩ ⟨a.lo/b.hi,a.hi/b.lo⟩
  | .mod,a,b => cond (Nat.blt a.hi b.lo) a ⟨0,least a.hi (b.hi-1)⟩
  | .and,a,b => ⟨0,least a.hi b.hi⟩
  | .shr,s,a => ⟨cond (Nat.blt s.hi 256) (a.lo/2^s.hi) 0,a.hi/2^least s.lo 256⟩
  | .shl,s,a => cond (Nat.blt s.hi 256 && Nat.blt (a.hi*2^s.hi) W) ⟨a.lo*2^s.lo,a.hi*2^s.hi⟩ any
  | .lt,_,_ | .eq,_,_ => ⟨0,1⟩
  | _,_,_ => any

theorem Has.any {v} (h : v < W) : any.Has v := ⟨Nat.zero_le _,Nat.le_sub_one_of_lt h⟩

theorem le_least {v a b : Nat} (ha : v ≤ a) (hb : v ≤ b) : v ≤ least a b := by
  unfold least; cases Nat.ble a b <;> assumption

theorem most_le {v a b : Nat} (ha : a ≤ v) (hb : b ≤ v) : most a b ≤ v := by
  unfold most; cases Nat.ble a b <;> assumption

theorem least_left (a b : Nat) : least a b ≤ a := by
  unfold least; cases h : Nat.ble a b
  · refine Nat.le_of_not_le fun (le : a ≤ b) => ?_
    rw [Nat.ble_eq_true_of_le le] at h; cases h
  · exact Nat.le_refl _

theorem least_right (a b : Nat) : least a b ≤ b := by
  unfold least; cases h : Nat.ble a b
  · exact Nat.le_refl _
  · exact Nat.le_of_ble_eq_true h

/-- Of two words the larger has no more zeros at its head. -/
private theorem clz_anti {a b : Nat} (h : a ≤ b) (lt : b < W) : clzW b ≤ clzW a := by
  unfold clzW
  rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h lt)]
  dsimp only
  by_cases za : a = 0
  · rw [ite_eq_left za]; split <;> omega
  have zb : b ≠ 0 := by omega
  rw [ite_eq_right za,ite_eq_right zb]
  have := (Nat.le_log2 zb).mpr (Nat.le_trans (Nat.log2_self_le za) h)
  omega

theorem one_ok {o a x} (h : a.Has x) (vx : x < W) (lt : o.eval [x] < W) : (one o a).Has (o.eval [x]) := by
  unfold one
  split
  · exact ⟨clz_anti (le_least h.2 (Nat.le_sub_one_of_lt vx)) (Nat.lt_of_le_of_lt (least_right ..) (by decide)),clz_anti h.1 vx⟩
  · refine ⟨Nat.zero_le _,?_⟩
    show (if x = 0 then 1 else 0) ≤ 1
    split <;> decide
  · exact .any lt

theorem two_ok {o a b x y} (hx : a.Has x) (hy : b.Has y) (vx : x < W) (lt : o.eval [x,y] < W) :
    (two o a b).Has (o.eval [x,y]) := by
  obtain ⟨xl,xh⟩ := hx
  obtain ⟨yl,yh⟩ := hy
  unfold two
  split
  · cases ok : Nat.blt (a.hi+b.hi) W
    · exact .any lt
    have ok := Nat.blt_eq.mp ok
    show _ ≤ (x+y) % W ∧ (x+y) % W ≤ _
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨Nat.add_le_add xl yl,Nat.add_le_add xh yh⟩
  · cases ok : Nat.blt (a.hi*b.hi) W
    · exact .any lt
    have le := Nat.mul_le_mul xh yh
    show _ ≤ (x*y) % W ∧ (x*y) % W ≤ _
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le (Nat.blt_eq.mp ok))]
    exact ⟨Nat.mul_le_mul xl yl,le⟩
  · cases ok : Nat.ble b.hi a.lo
    · exact .any lt
    have ok := Nat.le_of_ble_eq_true ok
    show a.lo-b.hi ≤ (x+W-y) % W ∧ (x+W-y) % W ≤ a.hi-b.lo
    rw [show x+W-y = x-y+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega,by omega⟩
  · show _ ≤ (if y = 0 then 0 else x/y) ∧ (if y = 0 then 0 else x/y) ≤ _
    have down : x/y ≤ x := Nat.div_le_self ..
    cases z : Nat.beq b.lo 0
    · have pos : 0 < b.lo := Nat.pos_of_ne_zero fun e => by rw [e] at z; cases z
      rw [ite_eq_right (by omega)]
      exact ⟨Nat.div_le_div xl yh (by omega),Nat.div_le_div xh yl (by omega)⟩
    · refine ⟨Nat.zero_le _,?_⟩
      show _ ≤ a.hi
      split <;> omega
  · show _ ≤ (if y = 0 then 0 else x%y) ∧ (if y = 0 then 0 else x%y) ≤ _
    cases ok : Nat.blt a.hi b.lo
    · refine ⟨Nat.zero_le _,le_least ?_ ?_⟩ <;> split
      · exact Nat.zero_le _
      · exact Nat.le_trans (Nat.mod_le ..) xh
      · exact Nat.zero_le _
      · have := Nat.mod_lt x (Nat.pos_of_ne_zero ‹_›); omega
    · have ok := Nat.blt_eq.mp ok
      rw [ite_eq_right (by omega),Nat.mod_eq_of_lt (by omega)]
      exact ⟨xl,xh⟩
  · exact ⟨Nat.zero_le _,le_least (Nat.le_trans Nat.and_le_left xh) (Nat.le_trans Nat.and_le_right yh)⟩
  · show _ ≤ (if x < 256 then y/2^x else 0) ∧ (if x < 256 then y/2^x else 0) ≤ _
    constructor
    · cases ok : Nat.blt a.hi 256
      · exact Nat.zero_le _
      · rw [ite_eq_left (Nat.lt_of_le_of_lt xh (Nat.blt_eq.mp ok))]
        exact Nat.div_le_div yl (Nat.pow_le_pow_right (by decide) xh) (Nat.ne_of_gt (Nat.two_pow_pos _))
    · split
      · refine Nat.div_le_div yh (Nat.pow_le_pow_right (by decide) (Nat.le_trans (least_left ..) xl)) (Nat.ne_of_gt (Nat.two_pow_pos _))
      · exact Nat.zero_le _
  · cases ok : Nat.blt a.hi 256 && Nat.blt (b.hi*2^a.hi) W
    · exact .any lt
    obtain ⟨small,fits⟩ := Bool.and_eq_true_iff.mp ok
    have le := Nat.mul_le_mul yh (Nat.pow_le_pow_right (n := 2) (by decide) xh)
    show _ ≤ (if x < 256 then (y*2^x) % W else 0) ∧ (if x < 256 then (y*2^x) % W else 0) ≤ _
    rw [ite_eq_left (Nat.lt_of_le_of_lt xh (Nat.blt_eq.mp small)),Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le (Nat.blt_eq.mp fits))]
    exact ⟨Nat.mul_le_mul yl (Nat.pow_le_pow_right (by decide) xl),le⟩
  · refine ⟨Nat.zero_le _,?_⟩
    show (if x < y then 1 else 0) ≤ 1
    split <;> decide
  · refine ⟨Nat.zero_le _,?_⟩
    show (if x = y then 1 else 0) ≤ 1
    split <;> decide
  · exact .any lt

/-- Word `n` with `a + d ≤ b` known, where `of` says what is known of the
    other of the two. -/
def ordered (of : Nat → Bounds) (n a b d : Nat) (s : Bounds) : Bounds :=
  let s := cond (Nat.beq a n) ⟨s.lo,least s.hi ((of b).hi-d)⟩ s
  cond (Nat.beq b n) ⟨most s.lo ((of a).lo+d),s.hi⟩ s

theorem ordered_ok {of : Nat → Bounds} {v : Nat → Nat} (all : ∀ i, (of i).Has (v i)) {n a b d s} (h : v a + d ≤ v b)
    (is : s.Has (v n)) : (ordered of n a b d s).Has (v n) := by
  have ha := (all a).1
  have hb := (all b).2
  unfold ordered
  have first : (cond (Nat.beq a n) ⟨s.lo,least s.hi ((of b).hi-d)⟩ s : Bounds).Has (v n) := by
    cases eq : Nat.beq a n
    · exact is
    cases Nat.eq_of_beq_eq_true eq
    exact ⟨is.1,le_least is.2 (by omega)⟩
  revert first
  generalize (cond (Nat.beq a n) _ s : Bounds) = s
  intro is
  cases eq : Nat.beq b n
  · exact is
  cases Nat.eq_of_beq_eq_true eq
  exact ⟨most_le is.1 (by omega),is.2⟩

end Bounds

/-- What test `t`, which came out true, says of word `n`. -/
def Bounds.under (of : Nat → Bounds) (c : Ctx) (n : Nat) (s : Bounds) (t : Nat) : Bounds :=
  match c.node t with
  | some (.op .lt [p,q]) => cond (Nat.blt p t && Nat.blt q t) (s.ordered of n p q 1) s
  | some (.op .iszero [y]) => match c.node y with
    | some (.op .lt [p,q]) => cond (Nat.blt y t && Nat.blt p y && Nat.blt q y) (s.ordered of n q p 0) s
    | _ => s
  | _ => s

/-- The node alone, and that a word of the facts is below 2^160. -/
def plain (c : Ctx) (fs : List Nat) (n : Nat) : Bounds :=
  match c.node n with
  | some (.num m) => ⟨m,m⟩
  | _ => cond (elem n fs) ⟨0,2^160-1⟩ .any

/-- The same with the tests of the word against another. -/
def near (c : Ctx) (fs : List Nat) (n : Nat) : Bounds := fs.foldl (Bounds.under (plain c fs) c n) (plain c fs n)

/-- What is known of word `n`: from its tests and from the words that it is made
    of, no deeper than the first argument says. -/
def bounds (c : Ctx) (fs : List Nat) : Nat → Nat → Bounds
  | 0,n => near c fs n
  | k+1,n =>
    let s := near c fs n
    let made := match c.node n with
      | some (.op o [x]) => cond (Nat.blt x n) (Bounds.one o (bounds c fs k x)) .any
      | some (.op o [x,y]) => cond (Nat.blt x n && Nat.blt y n) (Bounds.two o (bounds c fs k x) (bounds c fs k y)) .any
      | _ => .any
    -- A test against a word whose own tests bound it.
    fs.foldl (Bounds.under (near c fs) c n) ⟨Bounds.most s.lo made.lo,Bounds.least s.hi made.hi⟩

section
variable {g : Nodes} {cd : TxCall} {e : Kernel.Env} {fs : List Nat}

private theorem under_ok {of : Nat → Bounds} (all : ∀ i, (of i).Has (value g cd e i)) (l : Low g cd e fs) {n s t} (mem : t ∈ fs)
    (is : s.Has (value g cd e n)) : (Bounds.under of (bare g) n s t).Has (value g cd e n) := by
  have hc := bare_ok g
  have true_ := l.tests t mem
  unfold Bounds.under
  split
  · rename_i p q nd
    cases ok : Nat.blt p t && Nat.blt q t
    · exact is
    simp only [Bool.and_eq_true,Nat.blt_eq] at ok
    have den : value g cd e t = if value g cd e p < value g cd e q then 1 else 0 :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨ok.1,ok.2,trivial⟩ : allBelow _ [_,_])
    have ne := true_ (by unfold isTest; rw [nd])
    rw [den] at ne
    exact Bounds.ordered_ok all (Decidable.byContradiction fun no => ne (ite_eq_right no)) is
  · rename_i y nd
    split
    · rename_i p q ny
      cases ok : Nat.blt y t && Nat.blt p y && Nat.blt q y
      · exact is
      simp only [Bool.and_eq_true,Nat.blt_eq] at ok
      have den : value g cd e t = if value g cd e y = 0 then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨ok.1.1,trivial⟩ : allBelow _ [_])
      have den' : value g cd e y = if value g cd e p < value g cd e q then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc ny) (⟨ok.1.2,ok.2,trivial⟩ : allBelow _ [_,_])
      have ne := true_ (by unfold isTest; rw [nd])
      rw [den,den'] at ne
      refine Bounds.ordered_ok all (Nat.le_of_not_lt fun lt => ne ?_) is
      rw [Nat.add_zero] at lt
      rw [ite_eq_left lt]; rfl
    · exact is
  · exact is

private theorem unders_ok {of : Nat → Bounds} (all : ∀ i, (of i).Has (value g cd e i)) (l : Low g cd e fs) {n} :
    ∀ (ts : List Nat) (s : Bounds), (∀ t ∈ ts, t ∈ fs) → s.Has (value g cd e n) →
      (ts.foldl (Bounds.under of (bare g) n) s).Has (value g cd e n)
  | [],_,_,h => h
  | t::ts,_,sub,h => unders_ok all l ts _ (fun t h => sub t (List.mem_cons_of_mem _ h)) (under_ok all l (sub t (List.mem_cons_self ..)) h)

private theorem mem_facts {x : Nat} : ∀ {xs : List Nat}, elem x xs = true → x ∈ xs
  | [],h => by cases h
  | y::ys,h => by
    unfold elem at h
    split at h
    · subst x; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_facts h)

variable (l : Low g cd e fs) (lt : ∀ i, value g cd e i < W)
include l lt

private theorem plain_ok (n) : (plain (bare g) fs n).Has (value g cd e n) := by
  unfold plain
  split
  · rename_i m nd
    have eq : value g cd e n = m := Kernel.den_num _ _ _ _ _ (ctx_node (bare_ok g) nd)
    exact ⟨Nat.le_of_eq eq.symm,Nat.le_of_eq eq⟩
  · cases is : elem n fs
    · exact .any (lt n)
    · exact ⟨Nat.zero_le _,Nat.le_sub_one_of_lt (l.small _ (mem_facts is))⟩

private theorem near_ok (n) : (near (bare g) fs n).Has (value g cd e n) :=
  unders_ok (plain_ok l lt) l fs _ (fun _ h => h) (plain_ok l lt n)

theorem bounds_ok : ∀ k n, (bounds (bare g) fs k n).Has (value g cd e n)
  | 0,n => near_ok l lt n
  | k+1,n => by
    have hc := bare_ok g
    unfold bounds
    refine unders_ok (near_ok l lt) l fs _ (fun _ h => h) ?_
    have made : ∀ {s : Bounds}, s.Has (value g cd e n) →
        (⟨Bounds.most (near (bare g) fs n).lo s.lo,Bounds.least (near (bare g) fs n).hi s.hi⟩ : Bounds).Has (value g cd e n) := fun h =>
      ⟨Bounds.most_le (near_ok l lt n).1 h.1,Bounds.le_least (near_ok l lt n).2 h.2⟩
    refine made ?_
    split
    · rename_i o x nd
      cases ok : Nat.blt x n
      · exact .any (lt n)
      have den : value g cd e n = o.eval [value g cd e x] :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨Nat.blt_eq.mp ok,trivial⟩ : allBelow _ [_])
      have small := lt n
      rw [den] at small ⊢
      exact Bounds.one_ok (bounds_ok k x) (lt x) small
    · rename_i o x y nd
      cases ok : Nat.blt x n && Nat.blt y n
      · exact .any (lt n)
      simp only [Bool.and_eq_true,Nat.blt_eq] at ok
      have den : value g cd e n = o.eval [value g cd e x,value g cd e y] :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨ok.1,ok.2,trivial⟩ : allBelow _ [_,_])
      have small := lt n
      rw [den] at small ⊢
      exact Bounds.two_ok (bounds_ok k x) (bounds_ok k y) (lt x) small
    · exact .any (lt n)

end
end Tarn.Tx.DAG

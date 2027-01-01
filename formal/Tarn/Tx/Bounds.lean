/- The least and the most that a word can be, from the operations that make it
   and the tests on the way. The count of a loop that writes a list has to be
   small, and is often made from a length that is: `(n + 2) / 3` or
   `2^(256 - clz (2 * n))`.

   Every operand has bounds of its own, so what two words have to do with each
   other is lost: nothing here says that `n - n / 4` is no more than `n`. A sum,
   a product or a shift that may wrap can be any word, and so can a difference
   that may go below zero.

   The tests on the way order the words that they compare. A word is no more than
   any word that a chain of tests leads up to, and no less than any that one
   leads down to, and each of those has what follows from how it is made. -/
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
  | .xor,a,b | .or,a,b => ⟨0,2 ^ ((max a.hi b.hi).log2 + 1) - 1⟩
  | .shr,s,a => ⟨cond (Nat.blt s.hi 256) (a.lo/2^s.hi) 0,a.hi/2^least s.lo 256⟩
  | .shl,s,a => cond (Nat.blt s.hi 256 && Nat.blt (a.hi*2^s.hi) W) ⟨a.lo*2^least s.lo 256,a.hi*2^s.hi⟩ any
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
  · have cap := Nat.lt_log2_self (n := max a.hi b.hi)
    exact ⟨Nat.zero_le _,Nat.le_sub_one_of_lt (Nat.xor_lt_two_pow
      (Nat.lt_of_le_of_lt (Nat.le_trans xh (Nat.le_max_left ..)) cap)
      (Nat.lt_of_le_of_lt (Nat.le_trans yh (Nat.le_max_right ..)) cap))⟩
  · have cap := Nat.lt_log2_self (n := max a.hi b.hi)
    exact ⟨Nat.zero_le _,Nat.le_sub_one_of_lt (Nat.or_lt_two_pow
      (Nat.lt_of_le_of_lt (Nat.le_trans xh (Nat.le_max_left ..)) cap)
      (Nat.lt_of_le_of_lt (Nat.le_trans yh (Nat.le_max_right ..)) cap))⟩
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
    exact ⟨Nat.mul_le_mul yl (Nat.pow_le_pow_right (by decide) (Nat.le_trans (least_left ..) xl)),le⟩
  · refine ⟨Nat.zero_le _,?_⟩
    show (if x < y then 1 else 0) ≤ 1
    split <;> decide
  · refine ⟨Nat.zero_le _,?_⟩
    show (if x = y then 1 else 0) ≤ 1
    split <;> decide
  · exact .any lt

/-! ### Chains of tests -/

/-- Words `a` and `b` and a number `d`, where a test says that `a + d ≤ b`. -/
abbrev Tie := Nat × Nat × Nat

/-- What test `t`, which came out true, says of two words. -/
def tie (c : Ctx) (t : Nat) : Option Tie :=
  match c.node t with
  | some (.op .lt [p,q]) => cond (Nat.blt p t && Nat.blt q t) (some (p,q,1)) none
  | some (.op .iszero [y]) => match c.node y with
    | some (.op .lt [p,q]) => cond (Nat.blt y t && Nat.blt p y && Nat.blt q y) (some (q,p,0)) none
    | _ => none
  | _ => none

def ties (c : Ctx) : List Nat → List Tie
  | [] => []
  | t::ts => match tie c t with
    | some x => x :: ties c ts
    | none => ties c ts

/-- How far word `w` is away, in a list of words that are reached. -/
def gap (w : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (v,d)::r => cond (Nat.beq v w) (some d) (gap w r)

/-- Word `w` is reached, `d` away or more. No word is in the list twice. -/
def widen (w d : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(w,d)]
  | (v,b)::r => cond (Nat.beq v w) ((v,most b d)::r) ((v,b) :: widen w d r)

/-- One tie further, up or down. -/
def climb (up : Bool) (ws : List (Nat × Nat)) (x : Tie) : List (Nat × Nat) :=
  match gap (cond up x.1 x.2.1) ws with
  | some d => widen (cond up x.2.1 x.1) (d+x.2.2) ws
  | none => ws

def reached (ws : List (Nat × Nat)) : Nat := ws.foldl (fun n x => n+x.2+1) 0

/-- All ties again and again until no word is new or further away. A chain that
    takes no tie twice is done after as many rounds as there are ties, so there
    are no more: tests that go around in a circle cannot all hold. -/
def reach (up : Bool) (ts : List Tie) : List Tie → List (Nat × Nat) → List (Nat × Nat)
  | [],ws => ws
  | _::left,ws =>
    let next := ts.foldl (climb up) ws
    cond (Nat.beq (reached next) (reached ws)) ws (reach up ts left next)

/-- What `of` says of word `n`, of the words below it and of those above it. -/
def within (of : Nat → Bounds) (n : Nat) (down up : List (Nat × Nat)) : Bounds :=
  let s := of n
  ⟨down.foldl (fun l x => cond (Nat.beq x.1 n) l (most l ((of x.1).lo+x.2))) s.lo,
   up.foldl (fun h x => cond (Nat.beq x.1 n) h (least h ((of x.1).hi-x.2))) s.hi⟩

/-! ### Each word once

A test can compare a word with one that is made from it, as `x ≤ x + y` does. The
ways from a word over tests and operands then go around, and there are more of
them with each step. So what is known is worked out for all words of a depth
together, and is in a list that has each word once. -/

abbrev Table := List (Nat × Bounds)

/-- What the table says of word `n`, or `of` where it has no such word. -/
def look (of : Nat → Bounds) (n : Nat) : Table → Bounds
  | [] => of n
  | (w,b)::r => cond (Nat.beq w n) b (look of n r)

/-- `seen` with the words of the first list that it does not have. -/
def add : List Nat → List Nat → List Nat
  | [],seen => seen
  | w::r,seen => add r (cond (elem w seen) seen (w::seen))

section
variable {v : Nat → Nat}

private def Tied (v : Nat → Nat) (x : Tie) : Prop := v x.1 + x.2.2 ≤ v x.2.1

/-- Each word of the list is that far from word `n`, up or down. -/
private def Far (v : Nat → Nat) (n : Nat) (up : Bool) (ws : List (Nat × Nat)) : Prop :=
  ∀ x ∈ ws, cond up (v n + x.2 ≤ v x.1) (v x.1 + x.2 ≤ v n)

private theorem gap_mem {w d} : ∀ {ws : List (Nat × Nat)}, gap w ws = some d → (w,d) ∈ ws
  | [],h => by cases h
  | (u,b)::r,h => by
    unfold gap at h
    cases eq : Nat.beq u w <;> rw [eq] at h
    · exact List.mem_cons_of_mem _ (gap_mem h)
    · cases h; cases Nat.eq_of_beq_eq_true eq; exact List.mem_cons_self ..

private theorem widen_ok {n up w d} (h : cond up (v n + d ≤ v w) (v w + d ≤ v n)) :
    ∀ {ws : List (Nat × Nat)}, Far v n up ws → Far v n up (widen w d ws)
  | [],_ => fun x m => by cases List.mem_singleton.mp m; exact h
  | (u,b)::r,far => by
    have first := far _ (List.mem_cons_self ..)
    have rest : Far v n up r := fun x m => far x (List.mem_cons_of_mem _ m)
    unfold widen
    cases eq : Nat.beq u w
    · intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact first
      · exact widen_ok h rest x m
    · cases Nat.eq_of_beq_eq_true eq
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · unfold most
        cases Nat.ble b d
        · exact first
        · exact h
      · exact rest x m

private theorem climb_ok {n up ws x} (far : Far v n up ws) (h : Tied v x) : Far v n up (climb up ws x) := by
  obtain ⟨a,b,e⟩ := x
  have h : v a + e ≤ v b := h
  unfold climb
  split
  · rename_i d eq
    have at_ := far _ (gap_mem eq)
    refine widen_ok ?_ far
    cases up
    · have at_ : v b + d ≤ v n := at_
      show v a + (d+e) ≤ v n
      omega
    · have at_ : v n + d ≤ v a := at_
      show v n + (d+e) ≤ v b
      omega
  · exact far

private theorem climbs_ok {n up} : ∀ {ts : List Tie} {ws}, (∀ x ∈ ts, Tied v x) → Far v n up ws → Far v n up (ts.foldl (climb up) ws)
  | [],_,_,far => far
  | _::ts,_,all,far => climbs_ok (ts := ts) (fun x m => all x (List.mem_cons_of_mem _ m)) (climb_ok far (all _ (List.mem_cons_self ..)))

private theorem reach_ok {n up ts} (all : ∀ x ∈ ts, Tied v x) : ∀ {left : List Tie} {ws}, Far v n up ws → Far v n up (reach up ts left ws)
  | [],_,far => far
  | _::_,ws,far => by
    unfold reach
    dsimp only
    cases Nat.beq (reached (ts.foldl (climb up) ws)) (reached ws)
    · exact reach_ok all (climbs_ok all far)
    · exact far

theorem within_ok {of : Nat → Bounds} (is : ∀ i, (of i).Has (v i)) {ts n} (all : ∀ x ∈ ts, v x.1 + x.2.2 ≤ v x.2.1) :
    (within of n (reach false ts ts [(n,0)]) (reach true ts ts [(n,0)])).Has (v n) := by
  have start (up) : Far v n up [(n,0)] := fun x m => by cases List.mem_singleton.mp m; cases up <;> exact Nat.le_refl _
  have low : ∀ (ws : List (Nat × Nat)) l, Far v n false ws → l ≤ v n →
      ws.foldl (fun l x => cond (Nat.beq x.1 n) l (most l ((of x.1).lo+x.2))) l ≤ v n := by
    intro ws
    induction ws with
    | nil => exact fun _ _ h => h
    | cons x r ih =>
      refine fun l far h => ih _ (fun y m => far y (List.mem_cons_of_mem _ m)) ?_
      have at_ : v x.1 + x.2 ≤ v n := far x (List.mem_cons_self ..)
      show cond (Nat.beq x.1 n) l _ ≤ v n
      cases Nat.beq x.1 n
      · exact most_le h (Nat.le_trans (Nat.add_le_add_right (is x.1).1 _) at_)
      · exact h
  have high : ∀ (ws : List (Nat × Nat)) h, Far v n true ws → v n ≤ h →
      v n ≤ ws.foldl (fun h x => cond (Nat.beq x.1 n) h (least h ((of x.1).hi-x.2))) h := by
    intro ws
    induction ws with
    | nil => exact fun _ _ h => h
    | cons x r ih =>
      refine fun m far h => ih _ (fun y m => far y (List.mem_cons_of_mem _ m)) ?_
      have at_ : v n + x.2 ≤ v x.1 := far x (List.mem_cons_self ..)
      have most := (is x.1).2
      show v n ≤ cond (Nat.beq x.1 n) m _
      cases Nat.beq x.1 n
      · exact le_least h (by omega)
      · exact h
  exact ⟨low _ _ (reach_ok all (start _)) (is n).1,high _ _ (reach_ok all (start _)) (is n).2⟩

theorem look_ok {of : Nat → Bounds} (is : ∀ i, (of i).Has (v i)) (n) : ∀ {t : Table}, (∀ x ∈ t, x.2.Has (v x.1)) → (look of n t).Has (v n)
  | [],_ => is n
  | (w,b)::r,all => by
    unfold look
    cases eq : Nat.beq w n
    · exact look_ok is n fun x m => all x (List.mem_cons_of_mem _ m)
    · cases Nat.eq_of_beq_eq_true eq
      exact all _ (List.mem_cons_self ..)

end
end Bounds

/-- The node alone, and that a word of the facts is below 2^160. -/
def plain (c : Ctx) (fs : List Nat) (n : Nat) : Bounds :=
  match c.node n with
  | some (.num m) => ⟨m,m⟩
  | _ => cond (elem n fs) ⟨0,2^160-1⟩ .any

/-- A masked choice of strides: subtract the large stride only when the
    index has reached it. Otherwise the smaller stride must fit even at
    the low end of the interval. -/
def Bounds.stride (c : Ctx) (x y lo : Nat) : Bool :=
  match c.node y with
  | some (.op .xor [b,m]) =>
    match c.node b,c.node m with
    | some (.num base),some (.op .mul [t,d]) =>
      match c.node t,c.node d with
      | some (.op .lt [i,j]),some (.num delta) =>
        decide (b < y ∧ m < y ∧ t < m ∧ d < m ∧ i < t ∧ j < t ∧ i = x ∧
          c.node j = some (.num base) ∧ delta < W ∧ base ^^^ delta ≤ lo)
      | _,_ => false
    | _,_ => false
  | _ => false

def Bounds.binaryAt (c : Ctx) (o : Op) (x y : Nat) (a b : Bounds) : Bounds :=
  cond (o == .sub && stride c x y a.lo) ⟨0,a.hi⟩ (two o a b)

/-- A choice between two words stays in the interval containing both.
    For a minimum, either upper bound suffices even if the other word
    is a loop result with no known bound. -/
def Bounds.select (c : Ctx) (t x y : Nat) (a b : Bounds) : Bounds :=
  -- A known selector need not import an unknown bound from a dead read.
  match c.node t with
  | some (.num k) => if k = 0 then b else a
  | _ => ⟨min a.lo b.lo, if x < t ∧ y < t ∧ c.node t = some (.op .lt [x,y]) then min a.hi b.hi else max a.hi b.hi⟩

/-- The same with how the node is made, where `of` is of its operands. -/
def Bounds.own (c : Ctx) (fs : List Nat) (of : Nat → Bounds) (n : Nat) : Bounds :=
  let s := plain c fs n
  let made := match c.node n with
    | some (.ite t x y) =>
      cond (Nat.blt t n && Nat.blt x n && Nat.blt y n) (Bounds.select c t x y (of x) (of y)) .any
    | some (.op o [x]) => cond (Nat.blt x n) (Bounds.one o (of x)) .any
    | some (.op o [x,y]) => cond (Nat.blt x n && Nat.blt y n) (Bounds.binaryAt c o x y (of x) (of y)) .any
    | _ => .any
  ⟨Bounds.most s.lo made.lo,Bounds.least s.hi made.hi⟩

def Bounds.operands (c : Ctx) (n : Nat) : List Nat :=
  match c.node n with
  | some (.op _ [x]) => [x]
  | some (.op _ [x,y]) | some (.ite _ x y) => [x,y]
  | _ => []

/-- What is known of the words `ws`: from the words that they are made of, no
    deeper than the number says, and from those that tests lead to. -/
def Bounds.table (c : Ctx) (fs : List Nat) (ts : List Bounds.Tie) : Nat → List Nat → Bounds.Table
  | 0,ws => ws.map fun n => (n,within (plain c fs) n (reach false ts ts [(n,0)]) (reach true ts ts [(n,0)]))
  | k+1,ws =>
    let rows := ws.map fun n => (n,reach false ts ts [(n,0)],reach true ts ts [(n,0)])
    let all := rows.foldl (fun s x => add (x.2.1.map (·.1)) (add (x.2.2.map (·.1)) s)) []
    let below := table c fs ts k (all.foldl (fun s n => add (operands c n) s) [])
    let made := all.map fun n => (n,own c fs (look (plain c fs) · below) n)
    rows.map fun x => (x.1,within (look (plain c fs) · made) x.1 x.2.1 x.2.2)

/-- What is known of word `n`, by a table of that depth. -/
def bounds (c : Ctx) (fs : List Nat) (k n : Nat) : Bounds :=
  Bounds.look (plain c fs) n (Bounds.table c fs (Bounds.ties c fs) k [n])

section
variable {g : Nodes} {cd : TxCall} {e : Kernel.Env} {fs : List Nat}

private theorem tie_ok (l : Low g cd e fs) {t x} (mem : t ∈ fs) (h : Bounds.tie (bare g) t = some x) :
    value g cd e x.1 + x.2.2 ≤ value g cd e x.2.1 := by
  have hc := bare_ok g
  have true_ := l.tests t mem
  unfold Bounds.tie at h
  split at h
  · rename_i p q nd
    cases ok : Nat.blt p t && Nat.blt q t <;> rw [ok] at h
    · cases h
    cases h
    simp only [Bool.and_eq_true,Nat.blt_eq] at ok
    have den : value g cd e t = if value g cd e p < value g cd e q then 1 else 0 :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨ok.1,ok.2,trivial⟩ : allBelow _ [_,_])
    have ne := true_ (by unfold isTest; rw [nd])
    rw [den] at ne
    exact Decidable.byContradiction fun no => ne (ite_eq_right no)
  · rename_i y nd
    split at h
    · rename_i p q ny
      cases ok : Nat.blt y t && Nat.blt p y && Nat.blt q y <;> rw [ok] at h
      · cases h
      cases h
      simp only [Bool.and_eq_true,Nat.blt_eq] at ok
      have den : value g cd e t = if value g cd e y = 0 then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨ok.1.1,trivial⟩ : allBelow _ [_])
      have den' : value g cd e y = if value g cd e p < value g cd e q then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc ny) (⟨ok.1.2,ok.2,trivial⟩ : allBelow _ [_,_])
      have ne := true_ (by unfold isTest; rw [nd])
      rw [den,den'] at ne
      refine Nat.le_of_not_lt fun lt => ne ?_
      rw [Nat.add_zero] at lt
      rw [ite_eq_left lt]; rfl
    · cases h
  · cases h

private theorem ties_ok (l : Low g cd e fs) : ∀ {ts : List Nat}, (∀ t ∈ ts, t ∈ fs) →
    ∀ x ∈ Bounds.ties (bare g) ts, value g cd e x.1 + x.2.2 ≤ value g cd e x.2.1
  | [],_,_,m => by cases m
  | t::ts,sub,x,m => by
    have rest := ties_ok l (ts := ts) fun t h => sub t (List.mem_cons_of_mem _ h)
    unfold Bounds.ties at m
    split at m
    · rename_i eq
      rcases List.mem_cons.mp m with rfl | m
      · exact tie_ok l (sub t (List.mem_cons_self ..)) eq
      · exact rest x m
    · exact rest x m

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

omit l lt in
private theorem stride_ok {x y lo} (low : lo ≤ value g cd e x)
    (h : Bounds.stride (bare g) x y lo = true) : value g cd e y ≤ value g cd e x := by
  have hc := bare_ok g
  unfold Bounds.stride at h
  split at h <;> try contradiction
  rename_i b m hy
  split at h <;> try contradiction
  rename_i base t d hb hm
  split at h <;> try contradiction
  rename_i i j delta ht hd
  obtain ⟨by',my,tm,dm,it,jt,rfl,hj,small,ok⟩ := of_decide_eq_true h
  have eq : value g cd e y = value g cd e b ^^^ value g cd e m :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc hy) (⟨by',my,trivial⟩ : allBelow _ [_,_])
  have mul : value g cd e m = (value g cd e t * value g cd e d) % W :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc hm) (⟨tm,dm,trivial⟩ : allBelow _ [_,_])
  have cmp : value g cd e t = if value g cd e i < value g cd e j then 1 else 0 :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc ht) (⟨it,jt,trivial⟩ : allBelow _ [_,_])
  have num : ∀ {k n}, (bare g).node k = some (.num n) → value g cd e k = n :=
    fun h => Kernel.den_num _ _ _ _ _ (ctx_node hc h)
  rw [eq,mul,cmp,num hb,num hd,num hj]
  split
  · rw [Nat.one_mul,Nat.mod_eq_of_lt small]
    exact Nat.le_trans ok low
  · simp only [Nat.zero_mul,Nat.zero_mod,Nat.xor_zero]
    omega

private theorem own_ok {of : Nat → Bounds} (all : ∀ i, (of i).Has (value g cd e i)) (n) : (Bounds.own (bare g) fs of n).Has (value g cd e n) := by
  have hc := bare_ok g
  have made : ∀ {s : Bounds}, s.Has (value g cd e n) →
      (⟨Bounds.most (plain (bare g) fs n).lo s.lo,Bounds.least (plain (bare g) fs n).hi s.hi⟩ : Bounds).Has (value g cd e n) := fun h =>
    ⟨Bounds.most_le (plain_ok l lt n).1 h.1,Bounds.le_least (plain_ok l lt n).2 h.2⟩
  unfold Bounds.own
  refine made ?_
  split
  · rename_i t x y nd
    cases ok : Nat.blt t n && Nat.blt x n && Nat.blt y n
    · exact .any (lt n)
    simp only [Bool.and_eq_true,Nat.blt_eq] at ok
    have den : value g cd e n = if value g cd e t = 0 then value g cd e y else value g cd e x :=
      Kernel.den_ite P cd.toCall Kernel.noLoops e g (ctx_node hc nd) ok.1.1 ok.1.2 ok.2
    obtain ⟨xl,xh⟩ := all x
    obtain ⟨yl,yh⟩ := all y
    simp only [Bool.cond_true,Bounds.select,den]
    split
    · rename_i k eq
      have test : value g cd e t = k := Kernel.den_num _ _ _ _ _ (ctx_node hc eq)
      rw [test]
      split
      · exact all y
      · exact all x
    simp only [Bounds.Has]
    have lowX := Nat.le_trans (Nat.min_le_left _ (of y).lo) xl
    have lowY := Nat.le_trans (Nat.min_le_right (of x).lo _) yl
    rcases Decidable.em (x < t ∧ y < t ∧ (bare g).node t = some (.op .lt [x,y])) with cap | cap
    · have test : value g cd e t = if value g cd e x < value g cd e y then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc cap.2.2)
          (⟨cap.1,cap.2.1,trivial⟩ : allBelow _ [_,_])
      rw [ite_eq_left cap,test]
      split
      · rename_i h
        exact ⟨lowX,Nat.le_min.mpr ⟨xh,Nat.le_trans (Nat.le_of_lt h) yh⟩⟩
      · rename_i h
        exact ⟨lowY,Nat.le_min.mpr ⟨Nat.le_trans (Nat.le_of_not_lt h) xh,yh⟩⟩
    · rw [ite_eq_right cap]
      split
      · exact ⟨lowY,Nat.le_trans yh (Nat.le_max_right ..)⟩
      · exact ⟨lowX,Nat.le_trans xh (Nat.le_max_left ..)⟩
  · rename_i o x nd
    cases ok : Nat.blt x n
    · exact .any (lt n)
    have den : value g cd e n = o.eval [value g cd e x] :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨Nat.blt_eq.mp ok,trivial⟩ : allBelow _ [_])
    have small := lt n
    rw [den] at small ⊢
    exact Bounds.one_ok (all x) (lt x) small
  · rename_i o x y nd
    cases ok : Nat.blt x n && Nat.blt y n
    · exact .any (lt n)
    simp only [Bool.and_eq_true,Nat.blt_eq] at ok
    have den : value g cd e n = o.eval [value g cd e x,value g cd e y] :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨ok.1,ok.2,trivial⟩ : allBelow _ [_,_])
    have small := lt n
    rw [den] at small ⊢
    unfold Bounds.binaryAt
    cases h : o == .sub && Bounds.stride (bare g) x y (of x).lo
    · exact Bounds.two_ok (all x) (all y) (lt x) small
    obtain ⟨op,safe⟩ := Bool.and_eq_true_iff.mp h
    have := stride_ok (all x).1 safe
    cases eq_of_beq op
    let a := value g cd e x
    let b := value g cd e y
    have hx : a < W := lt x
    have le : b ≤ a := this
    show 0 ≤ (a+W-b) % W ∧ (a+W-b) % W ≤ (of x).hi
    rw [show a+W-b = a-b+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    exact ⟨Nat.zero_le _,Nat.le_trans (Nat.sub_le ..) (all x).2⟩
  · exact .any (lt n)

private theorem table_ok : ∀ k ws, ∀ x ∈ Bounds.table (bare g) fs (Bounds.ties (bare g) fs) k ws, x.2.Has (value g cd e x.1)
  | 0,ws => fun x m => by
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp m
    exact Bounds.within_ok (plain_ok l lt) (ties_ok l fun _ h => h)
  | k+1,ws => fun x m => by
    unfold Bounds.table at m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp my
    refine Bounds.within_ok (fun i => Bounds.look_ok (plain_ok l lt) i fun x m => ?_) (ties_ok l fun _ h => h)
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp m
    exact own_ok l lt (fun i => Bounds.look_ok (plain_ok l lt) i (table_ok k _)) n

theorem bounds_ok (k n) : (bounds (bare g) fs k n).Has (value g cd e n) :=
  Bounds.look_ok (plain_ok l lt) n (table_ok l lt k [n])

/-- A lower bound on the distance from x to y, either along tests or from
    disjoint intervals. Keep the relation even for overlapping intervals. -/
def ordered (c : Ctx) (fs : List Nat) (x y d : Nat) : Bool :=
  let ts := Bounds.ties c fs
  (Bounds.gap y (Bounds.reach true ts ts [(x,0)])).any (Nat.ble d) ||
    Nat.ble ((bounds c fs 10 x).hi + d) (bounds c fs 8 y).lo

theorem ordered_ok {x y d} (h : ordered (bare g) fs x y d = true) :
    value g cd e x + d ≤ value g cd e y := by
  unfold ordered at h
  dsimp only at h
  rcases Bool.or_eq_true_iff.mp h with path | ranges
  · rw [Option.any_eq_true] at path
    obtain ⟨m,hm,le⟩ := path
    have start : Bounds.Far (value g cd e) x true [(x,0)] := by
      intro z hz
      cases List.mem_singleton.mp hz
      exact Nat.le_refl _
    have reached := Bounds.reach_ok (ties_ok l fun _ h => h) (left := Bounds.ties (bare g) fs) start
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true le) _) (reached _ (Bounds.gap_mem hm))
  · exact Nat.le_trans (Nat.add_le_add_right (bounds_ok l lt 10 x).2 _)
      (Nat.le_trans (Nat.le_of_ble_eq_true ranges) (bounds_ok l lt 8 y).1)

/-- An index such as place - gap*k. Both the subtraction and the comparison
    need evidence. A wrapping subtraction gives no bound. -/
def belowBySub (c : Ctx) (fs : List Nat) (i n : Nat) : Bool :=
  match c.node i with
  | some (.op .sub [x,y]) =>
    Nat.blt x i && Nat.blt y i && ordered c fs y x 0 &&
      (ordered c fs x n 1 || (ordered c fs x n 0 && Nat.blt 0 (bounds c fs 8 y).lo))
  | _ => false

theorem belowBySub_ok {i n} (h : belowBySub (bare g) fs i n = true) :
    value g cd e i < value g cd e n := by
  unfold belowBySub at h
  split at h
  · rename_i x y nd
    simp only [Bool.and_eq_true,Nat.blt_eq,Bool.or_eq_true] at h
    obtain ⟨⟨⟨hx,hy⟩,le⟩,last⟩ := h
    have diff : value g cd e i = (value g cd e x + W - value g cd e y) % W :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) nd) (⟨hx,hy,trivial⟩ : allBelow _ [_,_])
    have safe := ordered_ok l lt le
    have small := lt x
    rw [diff,show value g cd e x + W - value g cd e y = value g cd e x - value g cd e y + W by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rcases last with up | ⟨up,pos⟩
    · have := ordered_ok l lt up
      omega
    · have := ordered_ok l lt up
      have := (bounds_ok l lt 8 y).1
      omega
  · cases h

/-- A remainder is strictly below its own positive divisor even when the
    divisor is a loop result with a wide interval. -/
def belowMod (c : Ctx) (fs : List Nat) (i n : Nat) : Bool :=
  match c.node i with
  | some (.op .mod [x,y]) =>
    decide (x < i ∧ y < i ∧ y = n ∧ 0 < (bounds c fs 1 n).lo)
  | _ => false

theorem belowMod_ok {i n} (h : belowMod (bare g) fs i n = true) :
    value g cd e i < value g cd e n := by
  unfold belowMod at h
  split at h <;> try contradiction
  rename_i x y node
  obtain ⟨a,b,rfl,pos⟩ := of_decide_eq_true h
  have hy := Nat.lt_of_lt_of_le pos (bounds_ok l lt 1 y).1
  have den : value g cd e i = wmod (value g cd e x) (value g cd e y) :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) node) (⟨a,b,trivial⟩ : allBelow _ [_,_])
  rw [den,wmod,ite_eq_right (Nat.ne_of_gt hy)]
  exact Nat.mod_lt _ hy

/-- A reverse traversal of the first m elements. The loop guard proves
    that both subtractions are exact, even when the count can be zero. -/
private def directReverse (c : Ctx) (fs : List Nat) (i n : Nat) : Bool :=
  match c.node i with
  | some (.op .sub [last,k]) =>
    match c.node last with
    | some (.op .sub [m,one]) =>
      decide (last < i ∧ k < i ∧ m < last ∧ one < last ∧ c.node one = some (.num 1)) &&
        ordered c fs k m 1 && ordered c fs m n 0
    | _ => false
  | _ => false

private theorem directReverse_ok {i n} (h : directReverse (bare g) fs i n = true) :
    value g cd e i < value g cd e n := by
  unfold directReverse at h
  split at h <;> try contradiction
  rename_i last k nd
  split at h <;> try contradiction
  rename_i m one end_
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b,c,d,num⟩,step⟩,limit⟩ := h
  have one_eq : value g cd e one = 1 := Kernel.den_num _ _ _ _ _ (ctx_node (bare_ok g) num)
  have end_eq : value g cd e last = (value g cd e m + W - value g cd e one) % W :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) end_) (⟨c,d,trivial⟩ : allBelow _ [_,_])
  have sub : value g cd e i = (value g cd e last + W - value g cd e k) % W :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) nd) (⟨a,b,trivial⟩ : allBelow _ [_,_])
  have := ordered_ok l lt step
  have := ordered_ok l lt limit
  have := lt m
  rw [one_eq,show value g cd e m + W - 1 = value g cd e m - 1 + W by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at end_eq
  rw [sub,show value g cd e last + W - value g cd e k = value g cd e last - value g cd e k + W by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  omega

/-- Retain the guard on a reversed index through a short address
    calculation, such as an offset plus a stride times the index. -/
private def reverseBounds (c : Ctx) (fs : List Nat) : Nat → Nat → Bounds
  | 0,i => bounds c fs 0 i
  | k+1,i =>
    match c.node i with
    | some (.op .sub [last,_]) =>
      match c.node last with
      | some (.op .sub [m,_]) =>
        if directReverse c fs i m then ⟨0,(bounds c fs 10 m).hi - 1⟩
        else bounds c fs 0 i
      | _ => bounds c fs 0 i
    | some (.op ..) => Bounds.own c fs (reverseBounds c fs k) i
    | _ => bounds c fs 0 i

private theorem reverseBounds_ok : ∀ k i,
    (reverseBounds (bare g) fs k i).Has (value g cd e i)
  | 0,i => bounds_ok l lt 0 i
  | k+1,i => by
    rw [reverseBounds]
    split
    · split
      · split
        · rename_i h
          exact ⟨Nat.zero_le _, Nat.le_sub_one_of_lt
            (Nat.lt_of_lt_of_le (directReverse_ok l lt h) (bounds_ok l lt 10 _).2)⟩
        · exact bounds_ok l lt 0 i
      · exact bounds_ok l lt 0 i
    · exact own_ok l lt (reverseBounds_ok k) i
    · exact bounds_ok l lt 0 i

def belowReverse (c : Ctx) (fs : List Nat) (i n : Nat) : Bool :=
  directReverse c fs i n || Nat.blt (reverseBounds c fs 4 i).hi (bounds c fs 0 n).lo

theorem belowReverse_ok {i n} (h : belowReverse (bare g) fs i n = true) :
    value g cd e i < value g cd e n := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact directReverse_ok l lt h
  · exact Nat.lt_of_le_of_lt (reverseBounds_ok l lt 4 i).2
      (Nat.lt_of_lt_of_le (Nat.blt_eq.mp h) (bounds_ok l lt 0 n).1)

/-- Recompute an expression with one short loop index fixed. A shift and
    its inverse in the same address then use the same shift amount. -/
private def atIndex (c : Ctx) (fs : List Nat) (x v : Nat) : Nat → Nat → Bounds
  | 0,i => bounds c fs 0 i
  | k+1,i =>
    if i == x then ⟨v,v⟩ else
    match c.node i with
    | some (.op ..) | some (.ite ..) => Bounds.own c fs (atIndex c fs x v k) i
    | _ => bounds c fs 0 i

private theorem atIndex_ok (x : Nat) : ∀ k i,
    (atIndex (bare g) fs x (value g cd e x) k i).Has (value g cd e i)
  | 0,i => bounds_ok l lt 0 i
  | k+1,i => by
    rw [atIndex]
    split
    · rename_i h
      cases beq_iff_eq.mp h
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    split
    · exact own_ok l lt (atIndex_ok x k) i
    · exact own_ok l lt (atIndex_ok x k) i
    · exact bounds_ok l lt 0 i

/-- Try the short trip counts on the current path only when the ordinary
    interval loses a dependency. Never enumerate a calldata-sized range. -/
def belowByCases (c : Ctx) (fs : List Nat) (i n : Nat) : Bool :=
  let limit := (bounds c fs 0 n).lo
  (Bounds.ties c fs).any fun t =>
    let x := t.1
    let hi := (bounds c fs 0 x).hi
    Nat.blt hi 8 && (List.range (hi+1)).all fun v => Nat.blt (atIndex c fs x v 12 i).hi limit

theorem belowByCases_ok {i n} (h : belowByCases (bare g) fs i n = true) :
    value g cd e i < value g cd e n := by
  obtain ⟨t,_,ok⟩ := List.any_eq_true.mp h
  have mem := List.mem_range.mpr (Nat.lt_succ_of_le (bounds_ok l lt 0 t.1).2)
  have hi := Nat.blt_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem)
  exact Nat.lt_of_le_of_lt (atIndex_ok l lt t.1 12 i).2 (Nat.lt_of_lt_of_le hi (bounds_ok l lt 0 n).1)


end
end Tarn.Tx.DAG

import Tarn.Tx.Reader.Base

namespace Tarn.Read
open Tx

theorem flag_word (n : Nat) : boolWord (decide (n = 1)) = weq n 1 := by
  by_cases h : n = 1 <;> simp [boolWord, weq, h]

theorem flag_nat (n : Nat) : (decide (n = 1)).toNat = weq n 1 := by
  by_cases h : n = 1 <;> simp [weq, h]

theorem not_flag (n : Nat) :
    (!decide (n = 1)) = decide (weq n 1 = 0) := by
  by_cases h : n = 1 <;> simp [weq, h]

theorem throw_bind {α β : Type} (e : List Nat) (k : α → Tx β) : ((throw e : Tx α) >>= k) = throw e := rfl
theorem view_throw {α : Type} (e : List Nat) : (throw e : View α).toTx = throw e := rfl
theorem zero_word : (0 : U256).val = 0 := rfl
theorem zero_addr : (0 : Address).val = 0 := rfl
/-- What a constant field of zero leaves of the test that it fits. -/
theorem zero_fits {β : Type} (n : Nat) (d : List Nat) (k : Unit → Tx β) :
    (Core.req (decide (0 ≤ n)) d >>= k) = k () := by
  rw [decide_eq_true (Nat.zero_le n)]
  simp [Core.req]
/-- `CallBytes` of no bytes, `⟨0,0⟩`: no test of the length and no copy. -/
theorem no_bytes {β : Type} (off : Nat) (k : List Nat → Tx β) : (Link.copied off 0 >>= k) = k [] := by
  have none (d) : bytesAt d off 0 = [] := by simp [bytesAt]
  rw [Link.copied,decide_eq_true (by decide : 0 < 2^64)]; funext cd s; simp only [none,Core.req]; rfl
theorem no_tail : Arg.ofBytes [] = .tail (wordsBytes [0]) := rfl

theorem addr_word (n : Nat) : (Address.ofWord n).val = wand n (2^160-1) := rfl
theorem small_word (x : Nat) : (Fp.ofWord x : Fp 256).val = wmod x 256 := rfl

private theorem masked (n : Nat) : wand n (2^256-1) < 2^256 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
/-- What `Word256.ofNat` keeps, as a number with its bound, which every place
    for a word takes. -/
theorem hash_word {d : Domain} (n : Nat) : (Word256.ofNat n : Word256 d) = ⟨wand n (2^256-1),masked n⟩ :=
  (Word256.eqVal _ _).mpr (Tarn.and_low 256 n).symm
theorem field_word (s m : Nat) (w : U256) : (U256.field s m w).val = wand (wshr s w.val) m := rfl
theorem of_word (s m w : Nat) : fieldOf s m w = wand (wshr s w) m := rfl
theorem with_word (s k w v : Nat) : withField s k w v = wor (wand w k) (wshl s v) := rfl

theorem shr_small (s x : Nat) (h : x < W) : wshr s x < W := by
  unfold wshr
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) h
  · decide

theorem byte_small (s x : Nat) : wbyte s x < W := by
  unfold wbyte
  split
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  · decide

/-- Keep a decision intact through simplification, until it can be grouped
    with other results of the same test. -/
def decision (c x y : Nat) := Tarn.choose c x y

/-- A table stays live across word selections. Keep the two operands in
    the same region without introducing a control-flow join. -/
theorem maskDecision (c x y : Nat) (hx : x < W) (hy : y < W) :
    decision c x y = wxor x (wmul (wiszero c) (wxor x y)) := by
  have lt : x ^^^ y < W := Nat.xor_lt_two_pow hx hy
  by_cases eq : c = 0
  · simp only [decision,Tarn.choose,eq,wxor,wmul,wiszero,ite_true,Nat.one_mul]
    change y = x ^^^ ((x ^^^ y) % W)
    rw [Nat.mod_eq_of_lt lt,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · simp [decision,Tarn.choose,eq,wxor,wmul,wiszero]

theorem chooseBound (c x y : Nat) (hx : x < W) (hy : y < W) : decision c x y < W := by
  unfold decision Tarn.choose
  split <;> assumption

theorem andBound (x y : Nat) (hy : y < W) : wand x y < W := Nat.lt_of_le_of_lt Nat.and_le_right hy
theorem orBound (x y : Nat) (hx : x < W) (hy : y < W) : wor x y < W := Nat.or_lt_two_pow hx hy

/-- Only the smaller operand has to fit when the comparison selects it.
    Calldata lengths are plain naturals until the ABI checks run. -/
theorem min_right (x y : Nat) (hy : y < W) :
    min x y = wxor y (wmul (wlt x y) (wxor x y)) := by
  by_cases h : x < y
  · have small : x ^^^ y < W := Nat.xor_lt_two_pow (Nat.lt_trans h hy) hy
    rw [Nat.min_eq_left (Nat.le_of_lt h)]
    show x = y ^^^ ((if x < y then 1 else 0) * (x ^^^ y)) % W
    rw [ite_eq_left h,Nat.one_mul,Nat.mod_eq_of_lt small,Nat.xor_comm x,← Nat.xor_assoc,
      Nat.xor_self,Nat.zero_xor]
  · simp [Nat.min_eq_right (Nat.le_of_not_lt h),wxor,wmul,wlt,h]

theorem min_left (x y : Nat) (hx : x < W) :
    min x y = wxor x (wmul (wlt y x) (wxor y x)) :=
  (Nat.min_comm x y).trans (min_right y x hx)

/-- Keep the calldata word bound when a selection uses a raw read. -/
theorem boundedRead (α : Type) (off : Nat) (k : Nat → Tx α) :
    (Core.callWord off >>= k) = (argument off >>= fun x => k x.val) := by
  unfold Core.callWord
  rfl

theorem chooseZero (c x y : Nat) :
    Tarn.choose c x y = if c = 0 then y else x := rfl

theorem chooseIf (p : Prop) [Decidable p] (x y : Nat) :
    (if p then x else y) = decision (boolWord (decide p)) x y := by
  by_cases h : p <;> simp [h,decision,Tarn.choose,boolWord]

/- A flag of a condition with each `if p then a else b` in it as a test of a
    word, and why. None where it has none. A flag that is stored or returned
    is a word already, by `Link.flag_ite`. -/
theorem chooseBool (p : Prop) [Decidable p] (a b : Bool) :
    (if p then a else b) = decide (decision (boolWord (decide p)) (boolWord a) (boolWord b) ≠ 0) := by
  by_cases h : p <;> cases a <;> cases b <;> simp [h,boolWord,decision,Tarn.choose]

theorem retest {α : Type} {p : Prop} (i j : Decidable p) (a b : α) :
    @_root_.ite α p i a b = @_root_.ite α p j a b := by
  cases i <;> cases j <;> first | rfl | contradiction

/-- A square fits exactly when the high half of the operand is zero. -/
theorem square (x : U256) :
    (Surface.Checked.mul x x : Tx U256) = Link.named (Link.product x x) >>= fun y =>
      if wshr 128 x.val = 0 then pure y else Link.abort 0x4e487b71 [0x11] := by
  show _ = if wshr 128 x.val = 0 then pure (Link.product x x) else _
  rw [Surface.Checked.mul_eq,wshr,ite_eq_left (show 128 < 256 by decide)]
  have width : 2^128 * 2^128 = 2^256 := by decide
  by_cases small : x.val < 2^128
  · have fits : x.val * x.val < 2^256 := by
      rw [← width]
      exact Nat.mul_lt_mul_of_lt_of_lt small small
    rw [dite_eq_left fits,Nat.div_eq_of_lt small,ite_eq_left rfl]
    congr 2
    exact (Nat.mod_eq_of_lt fits).symm
  · have le := Nat.le_of_not_gt small
    have wrap := Nat.mul_le_mul le le
    rw [width] at wrap
    have nz : x.val / 2^128 ≠ 0 := fun h => small ((Nat.div_eq_zero_iff.mp h).resolve_left (by decide))
    rw [dite_eq_right (Nat.not_lt.mpr wrap),ite_eq_right nz,Link.panic_eq]

theorem sumGuard (a b : U256) (k : U256 → Link.Entry) :
    (Surface.Checked.add a b >>= k) =
      if ¬wadd a.val b.val < a.val then k ⟨wadd a.val b.val,Link.add_lt _ _⟩
      else Link.abort 0x4e487b71 [0x11] := by
  change ((if wadd a.val b.val < a.val then throw (Surface.panicPayload 0x11) else
    pure (Surface.Checked.Operand.pack (wadd a.val b.val))) >>= k) = _
  rw [Link.packAdd,← Link.panic_eq]
  by_cases h : wadd a.val b.val < a.val <;> simp only [h, ite_true, ite_false, not_false_eq_true, not_true_eq_false] <;> rfl

theorem diffGuard (a b : U256) (k : U256 → Link.Entry) :
    (Surface.Checked.sub a b >>= k) =
      if ¬a.val < b.val then k ⟨wsub a.val b.val,Link.sub_lt _ _⟩
      else Link.abort 0x4e487b71 [0x11] := by
  change ((if a.val < b.val then throw (Surface.panicPayload 0x11) else
    pure (Surface.Checked.Operand.pack (wsub a.val b.val))) >>= k) = _
  rw [Link.packSub,← Link.panic_eq]
  by_cases h : a.val < b.val <;> simp only [h, ite_true, ite_false, not_false_eq_true, not_true_eq_false] <;> rfl

theorem sameFailure (p q : Prop) [Decidable p] [Decidable q] (go : Link.Entry) (sel : Nat) (xs : List Nat) :
    (if p then (if q then go else Link.abort sel xs) else Link.abort sel xs) =
      (if p ∧ q then go else Link.abort sel xs) := by
  by_cases hp : p <;> simp [hp]

theorem useNamed (x : U256) (k : U256 → Link.Entry) : (Link.named x >>= k) = k x := rfl

theorem choice_small (p : Prop) [Decidable p] (x y : Nat)
    (a : x < W) (b : y < W) : (if p then x else y) < W := by split <;> assumption

open Tarn.Surface.StdDo in
theorem readNats (xs : Array Nat) (i : Nat) :
    (liftM (xs[i] : May Nat) : Tx Nat) =
      Core.req (decide (i < xs.size)) (Surface.panicPayload 0x32) >>= fun _ =>
        pure (Surface.StdDo.uncheckedRead xs i) := by
  simp only [getElem,Core.req,uncheckedRead]
  by_cases h : i < xs.size
  · simp only [h,dite_eq_left,decide_true,getElem!_pos]; rfl
  · simp only [h,decide_false]; rfl

theorem writeNats (xs : Array Nat) (i v : Nat) :
    (liftM (Surface.MemArray.set xs i v) : Tx (Array Nat)) =
      Core.req (decide (i < xs.size)) (Surface.panicPayload 0x32) >>= fun _ =>
        pure (xs.set! i v) := by
  unfold Surface.MemArray.set Surface.Checked.set Core.req
  split <;> simp only [*,decide_true,decide_false] <;> rfl

theorem natSize (xs : Array U256) : (Link.asNats xs).size = xs.size :=
  Array.size_map

theorem underMask (x y : Nat) (f : Nat → Nat) (z : Nat)
    (zero : f 0 = z) (one : f 1 = z) : f (weq x y) = z := by
  unfold weq
  split <;> assumption

theorem mulZero (x : Nat) : wmul 0 x = 0 := by simp [wmul]
theorem xorZero (x : Nat) : wxor x 0 = x := Nat.xor_zero _
theorem zeroXor (x : Nat) : wxor 0 x = x := Nat.zero_xor _

theorem chooseWord (c x y : Nat) (hx : x < W) (hy : y < W) :
    (⟨decision c x y,chooseBound c x y hx hy⟩ : U256) =
      if c = 0 then ⟨y,hy⟩ else ⟨x,hx⟩ := by
  unfold decision Tarn.choose
  split <;> rfl

theorem chooseMore {σ : Type} {c : Nat} {w a b : U256} {ws xs ys : σ}
    (h : w = if c = 0 then a else b) (hs : ws = if c = 0 then xs else ys) :
    (w,ws) = if c = 0 then (a,xs) else (b,ys) := by
  rw [h,hs]
  split <;> rfl

theorem chooseTogether {σ : Type} {c : Nat} {w a b : σ}
    (h : w = if c = 0 then a else b) (k : σ → Link.Entry) :
    k w = Link.joined k (fun j => if c = 0 then j a else j b) := by
  rw [h]
  unfold Link.joined
  split <;> rfl

/-! ### Words that a `let` names

simp writes the value of a `let` out at each use, and a chain of them doubles
what is written at each step. So `let x := v; b` becomes `kept v >>= fun x => b`
before it comes to that. Once `b` is simplified, with the helpers in it opened,
`kept` is `Link.named` if `b` has `x` twice, and is filled in if not. So each
operation of the source is written once, and what is read grows with its
length. A name is no node of the graph and costs no gas. It puts what it names
in front of what follows, and the optimizer takes the words of a frame where
they are first read (`FGraph::first_use` in `src/graph.rs`).

An `Address` and a `Bool` are written out as before. As words that are bound,
one would be masked again and the other compared with 0. -/

/-- A word that a `let` of the source names, in any kind of action. -/
def kept {m : Type → Type} [Monad m] (x : U256) : m U256 := pure x

theorem kept_view (x : U256) : (kept x : View U256).toTx = kept x := rfl
theorem kept_query (x : U256) : (kept x : Query U256).toTx = kept x := rfl
theorem kept_may (x : U256) : (liftM (kept x : May U256) : Tx U256) = kept x := rfl
theorem kept_pure (x : U256) : (liftM (kept x : Surface.Pure U256) : View U256) = kept x := rfl

-- Without these the kernel would unfold all that follows to compare it.
theorem kept_tx {β : Type} (x : U256) (k : U256 → Tx β) : k x = (kept x >>= k) := rfl
theorem kept_in_view {β : Type} (x : U256) (k : U256 → View β) : k x = (kept x >>= k) := rfl
theorem kept_in_query {β : Type} (x : U256) (k : U256 → Query β) : k x = (kept x >>= k) := rfl
theorem kept_in_may {β : Type} (x : U256) (k : U256 → May β) : k x = (kept x >>= k) := rfl
theorem kept_in_pure {β : Type} (x : U256) (k : U256 → Surface.Pure β) : k x = (kept x >>= k) := rfl
theorem kept_named {β : Type} {x y : U256} (is : x = y) (k : U256 → Tx β) : (kept x >>= k) = Link.named y >>= k := by
  subst is; rfl
theorem pure_named {α β : Type} {v : α} {x : U256} (get : U256 → α) (same : get x = v) (k : α → Tx β) :
    (pure v >>= k) = Link.named x >>= fun w => k (get w) := by subst same; rfl

private theorem same_bound {x : U256} {n : Nat} (is : x.val = n) : n < 2^256 := is ▸ x.bound
theorem same_uint {x : U256} {n : Nat} (is : x.val = n) : x = ⟨n,same_bound is⟩ := by subst is; rfl

end Tarn.Read

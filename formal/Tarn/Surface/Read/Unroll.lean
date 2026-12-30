/- Take the turns of a `for` several at a time, for `tarn.unroll` in a `Pure`
   function. The count stays a number of the call: its groups run first and
   then the turns that remain. A loop with a `break`, a loop around another
   loop and a loop of a written count stay as they are. -/
import Tarn.Surface.Read.StdDo
import Tarn.Surface.PlainProps
import Tarn.Proof.Lower

namespace Tarn.Read.Unroll
open Surface Prelude

variable {α σ : Type}

/-- A turn with no `break`, from what it does to the state. -/
def whole (g : Nat → σ → Pure σ) (i : Nat) (s : σ) : Pure (Core.LoopStep σ) :=
  Core.seq (g i s) (fun t => Core.ret (.cont t))

/-- `k` turns from the index `i` on. -/
def turns (g : Nat → σ → Pure σ) : Nat → Nat → σ → Pure σ
  | 0, _, s => Core.ret s
  | k+1, i, s => Core.seq (g i s) (turns g k (i+1))

/-- `k + 1` turns as the body of a loop, the last as the source has it. The
    turn `j` of the group has the index `at_ j`. -/
def group (g : Nat → σ → Pure σ) (step : Nat → σ → Pure (Core.LoopStep σ)) (at_ : Nat → Nat) :
    Nat → Nat → σ → Pure (Core.LoopStep σ)
  | 0, j, s => step (at_ j) s
  | k+1, j, s => Core.seq (g (at_ j) s) (group g step at_ k (j+1))

theorem group_whole (g : Nat → σ → Pure σ) (i : Nat) : ∀ k j s,
    group g (whole g) (i + ·) k j s = Core.seq (turns g (k+1) (i+j) s) (fun t => Core.ret (.cont t))
  | 0, j, s => by
    rw [group, turns, whole, StdDo.assoc]
    exact congrArg (Core.seq (g (i+j) s)) (funext fun t => by rw [turns, StdDo.seqRet])
  | k+1, j, s => by
    rw [group, turns, StdDo.assoc]
    exact congrArg (Core.seq (g (i+j) s)) (funext fun t => group_whole g i k (j+1) t)

theorem turns_add (g : Nat → σ → Pure σ) (b : Nat) : ∀ a i s,
    turns g (a+b) i s = Core.seq (turns g a i s) (turns g b (i+a))
  | 0, i, s => by rw [turns, StdDo.seqRet, Nat.zero_add, Nat.add_zero]
  | a+1, i, s => by
    rw [Nat.succ_add, turns, turns, StdDo.assoc]
    refine congrArg (Core.seq (g i s)) (funext fun t => ?_)
    rw [turns_add g b a (i+1) t, Nat.add_assoc, Nat.add_comm 1 a]

theorem turns_mul (g : Nat → σ → Pure σ) (k : Nat) : ∀ m i s,
    turns (fun q => turns g k (k*q)) m i s = turns g (k*m) (k*i) s
  | 0, _, _ => rfl
  | m+1, i, s => by
    rw [turns, Nat.mul_succ k m, Nat.add_comm (k*m) k, turns_add g (k*m) k]
    refine congrArg (Core.seq _) (funext fun t => ?_)
    rw [turns_mul g k m (i+1) t, Nat.mul_succ]

private theorem loop_from (g : Nat → σ → Pure σ) (b n : Nat) (cd : Call) : ∀ r, r ≤ n → ∀ s,
    loopExc (fun r s => Except.bind (whole (fun i => g (b+i)) (n - min r n) s cd) (fun
      | .cont t => .ok (.yield t)
      | .brk t => .ok (.done t))) r s = turns g r (b + (n-r)) s cd
  | 0, _, s => by rw [turns, Ap.coreRet, loopExc]
  | r+1, h, s => by
    have next : b + (n - (r+1)) + 1 = b + (n - r) := by omega
    rw [loopExc, turns, Ap.coreSeq, whole, Ap.coreSeq, Nat.min_eq_left h, next]
    cases g (b + (n - (r+1))) s cd with
    | error => rfl
    | ok t =>
      simp only [Except.bind, Ap.coreRet]
      exact loop_from g b n cd r (Nat.le_of_succ_le h) t

theorem loop_turns (g : Nat → σ → Pure σ) (b n : Nat) (s : σ) :
    Core.forLoop n s (whole fun i => g (b+i)) = turns g n b s := by
  funext cd
  rw [Ap.coreLoop]
  refine (loop_from g b n cd n (Nat.le_refl _) s).trans ?_
  rw [Nat.sub_self, Nat.add_zero]

/-- A loop is its groups of `2 ^ e` turns and then the turns that remain. -/
theorem grouped (e : Nat) (he : e < 256) (n : Nat) (init : σ) (g : Nat → σ → Pure σ)
    (step : Nat → σ → Pure (Core.LoopStep σ)) (same : ∀ i s, whole g i s = step i s) :
    Core.seq (Core.forLoop (wshr e n) init fun q => group g step (2^e * q + ·) (2^e - 1) 0)
        (fun s => Core.forLoop (wand n (2^e - 1)) s fun i => step (2^e * wshr e n + i)) =
      Core.forLoop n init step := by
  have hq : wshr e n = n / 2^e := by simp [wshr, he]
  have hr : wand n (2^e - 1) = n % 2^e := and_low e n
  have hs : step = whole g := funext fun i => funext fun s => (same i s).symm
  have hk : 2^e - 1 + 1 = 2^e := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have hg : (fun q => group g (whole g) (2^e * q + ·) (2^e - 1) 0) =
      whole (fun i => (fun q => turns g (2^e) (2^e * q)) (0+i)) := by
    funext q s
    rw [group_whole, hk, whole, Nat.zero_add, Nat.add_zero]
  have plain := loop_turns g 0 n init
  simp only [Nat.zero_add] at plain
  rw [hs, hq, hr, hg, loop_turns (fun q => turns g (2^e) (2^e * q)), turns_mul, plain]
  refine Eq.trans (congrArg (Core.seq _) (funext fun s => loop_turns g (2^e * (n / 2^e)) _ s)) ?_
  have split := turns_add g (n % 2^e) (2^e * (n / 2^e)) 0 init
  rw [Nat.zero_add, Nat.div_add_mod] at split
  rw [Nat.mul_zero, split]

private theorem turns_same (f g : Nat → σ → May (ForInStep σ)) (limit : Nat)
    (same : ∀ r, 0 < r → r ≤ limit → ∀ s, f r s = g r s) :
    ∀ n, n ≤ limit → ∀ s, loopExc f n s = loopExc g n s
  | 0, _, _ => rfl
  | n+1, h, s => by
    rw [loopExc, loopExc, same _ (Nat.succ_pos _) h]
    cases g (n+1) s with
    | error => rfl
    | ok step =>
      cases step with
      | done => rfl
      | yield t => exact turns_same f g limit same n (Nat.le_of_succ_le h) t

theorem loop_word (n : Nat) (init : σ) (step : Nat → σ → Pure (Core.LoopStep σ)) (small : n ≤ 2^256) :
    Core.forLoop n init (fun i => step (i % 2^256)) = Core.forLoop n init step := by
  funext cd
  rw [Ap.coreLoop, Ap.coreLoop]
  refine turns_same _ _ n (fun r pos h s => ?_) n (Nat.le_refl _) init
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem group_index (g : Nat → σ → Pure σ) (step : Nat → σ → Pure (Core.LoopStep σ))
    (f at_ : Nat → Nat) : ∀ k j s,
    group (fun i => g (f i)) (fun i => step (f i)) at_ k j s = group g step (fun j => f (at_ j)) k j s
  | 0, _, _ => rfl
  | k+1, j, s => congrArg (Core.seq (g (f (at_ j)) s)) (funext fun t => group_index g step f at_ k (j+1) t)

/-- The index of the turn `j` of the group `q`, in words. -/
def wordAt (k q : Nat) : Nat → Nat
  | 0 => wmul k q
  | j+1 => wadd (wmul k q) (j+1)

/-- `grouped` with the index of a turn in word operations, for a count that
    is a word: the reader knows no bound of the number of groups. -/
theorem groupedWord (e : Nat) (he : e < 256) (n m : Nat) (hn : n ≤ m) (hm : m ≤ 2^256) (init : σ)
    (g : Nat → σ → Pure σ) (step : Nat → σ → Pure (Core.LoopStep σ)) (same : ∀ i s, whole g i s = step i s) :
    Core.seq (Core.forLoop (wshr e n) init fun q => group g step (wordAt (2^e) q) (2^e - 1) 0)
        (fun s => Core.forLoop (wand n (2^e - 1)) s fun i => step (wadd (wmul (2^e) (wshr e n)) i)) =
      Core.forLoop n init step := by
  have word (q j : Nat) : wadd (wmul (2^e) q) j = (2^e * q + j) % 2^256 := by
    rw [wadd, wmul, Nat.mod_add_mod]
  have at_ (q : Nat) : wordAt (2^e) q = fun j => (2^e * q + j) % 2^256 := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact word q (j+1)
  have h := grouped e he n init (fun i => g (i % 2^256)) (fun i => step (i % 2^256)) fun i s => same _ s
  rw [loop_word n init step (Nat.le_trans hn hm)] at h
  simp only [word, at_]
  rw [← h]
  refine congrArg (fun f => Core.seq (Core.forLoop (wshr e n) init f) _) (funext fun q => funext fun s => ?_)
  exact (group_index g step (· % 2^256) (2^e * q + ·) _ 0 s).symm

theorem branchSeq {β : Type} (p : Prop) [Decidable p] (x y : Pure α) (k : α → Pure β)
    (x' y' : Pure β) (hx : Core.seq x k = x') (hy : Core.seq y k = y') :
    Core.seq (Core.branch p x y) k = Core.branch p x' y' := by
  subst hx hy
  unfold Core.branch
  split <;> rfl

theorem tail_word (cd : Call) (slot : Nat) (cap : Nat → Nat) (s : Nat × Nat)
    (h : abiTail cd slot cap = .ok s) : s.2 ≤ 2^256 := by
  simp only [abiTail] at h
  split at h
  · cases h
  · cases h
    exact Nat.le_of_lt (Nat.mod_lt _ (by decide))

/-- What follows a decoded array or byte string may take its length as a word. -/
theorem tail_same {β : Type} (cd : Call) (slot : Nat) (cap : Nat → Nat) (f g : Nat × Nat → May β)
    (same : ∀ s : Nat × Nat, s.2 ≤ 2^256 → f s = g s) :
    Except.bind (abiTail cd slot cap) f = Except.bind (abiTail cd slot cap) g := by
  cases h : abiTail cd slot cap with
  | error => rfl
  | ok s => exact same s (tail_word cd slot cap s h)

open Lean Meta

/-- An operation of `Core` in `Pure`. -/
private def core (op : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst op) (#[mkConst ``Surface.Pure, mkConst ``instMonadTarnPure] ++ args)

/-- The turn `e` as a function of the state alone, `e'`, with a proof that
    `Core.seq e' k` is `e`, where `k` goes on to the next turn. None where the
    turn can break or is of another form. -/
private partial def strip (σ k e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := e.consumeMData.headBeta
  let a := e.getAppArgs
  let step := mkApp (mkConst ``Core.LoopStep) σ
  let whole (e' : Expr) := core ``Core.seq #[σ, step, e', k]
  if let .letE n t v b _ := e then
    return ← withLetDecl n t v fun x => do
      let some (b', pr) ← strip σ k (b.instantiate1 x) | return none
      let e' ← mkLetFVars #[x] b'
      return some (e', ← mkExpectedTypeHint (← mkLetFVars #[x] pr) (← mkEq (whole e') e))
  if e.isAppOfArity ``Core.ret 4 then
    let s := a[3]!.consumeMData
    unless s.isAppOfArity ``Core.LoopStep.cont 2 do return none
    return some (core ``Core.ret #[σ, s.appArg!], mkAppN (mkConst ``StdDo.seqRet) #[σ, step, s.appArg!, k])
  if e.isAppOfArity ``Core.fail 4 then
    return some (core ``Core.fail #[σ, a[3]!], mkAppN (mkConst ``StdDo.seqFail) #[σ, step, a[3]!, k])
  if e.isAppOfArity ``Core.seq 6 then
    return ← withLocalDeclD `a a[2]! fun x => do
      let some (b, pr) ← strip σ k (mkApp a[5]! x) | return none
      let f ← mkLambdaFVars #[x] b
      let e' := core ``Core.seq #[a[2]!, σ, a[4]!, f]
      let assoc := mkAppN (mkConst ``StdDo.assoc) #[a[2]!, σ, step, a[4]!, f, k]
      let inner ← mkCongrArg e.appFn! (← mkFunExt (← mkLambdaFVars #[x] pr))
      return some (e', ← mkExpectedTypeHint (← mkEqTrans assoc inner) (← mkEq (whole e') e))
  if e.isAppOfArity ``Core.branch 6 then
    let some (x, hx) ← strip σ k a[4]! | return none
    let some (y, hy) ← strip σ k a[5]! | return none
    let pr := mkAppN (mkConst ``branchSeq) #[σ, step, a[2]!, a[3]!, x, y, k, a[4]!, a[5]!, hx, hy]
    return some (mkAppN (mkConst ``Core.branch) #[mkConst ``Surface.Pure, σ, a[2]!, a[3]!, x, y], pr)
  return none

/-- A bound of the count `n`, itself at most 2^256, with the proofs. Of the
    pairs in `lens` the second word is at most 2^256, which the proof beside
    each says. -/
private def word? (lens : List (Expr × Expr)) (n : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let top := mkNatLit (2^256)
  let small (m : Expr) := do mkDecideProof (← mkLe m top)
  if let some (m, limit, below) ← bound n then
    unless m ≤ 2^256 do return none
    return some (limit, below, ← small limit)
  if let (``Prod.snd, #[_, _, s]) := n.getAppFnArgs then
    if let some (_, below) := lens.find? (·.1 == s) then return some (top, below, ← small top)
  unless n.isAppOfArity ``Call.word 2 do return none
  let below := mkApp2 (mkConst ``Call.word_lt) (n.getArg! 0) (n.getArg! 1)
  return some (top, ← mkAppM ``Nat.le_of_lt #[← mkExpectedTypeHint below (← mkLt n top)], ← small top)

/-- The groups of the loop `x`, with a proof that they are `x`. -/
private def loop? (e : Nat) (lens : List (Expr × Expr)) (x : Expr) : MetaM (Option (Expr × Expr)) := do
  unless x.isAppOfArity ``Core.forLoop 6 && (x.getArg! 0).isConstOf ``Surface.Pure do return none
  let #[_, _, σ, n, init, step] := x.getAppArgs | return none
  unless n.hasFVar && !step.getUsedConstants.contains ``Core.forLoop do return none
  let nat := mkConst ``Nat
  let next := mkApp (mkConst ``Core.LoopStep) σ
  let k ← withLocalDeclD `t σ fun t => do
    mkLambdaFVars #[t] (core ``Core.ret #[next, mkApp2 (mkConst ``Core.LoopStep.cont) σ t])
  withLocalDeclD `i nat fun i => withLocalDeclD `s σ fun s => do
    let some (turn, same) ← strip σ k (mkApp2 step i s) | return none
    let g ← mkLambdaFVars #[i, s] turn
    let small ← mkDecideProof (← mkLt (mkRawNatLit e) (mkNatLit 256))
    let size := mkNatLit (2^e)
    -- An index in a word needs a bound of the count.
    let reads := (turn.find? (· == i)).isSome
    let some (sum, product, proof) ← (do
        let args := #[init, g, step, ← mkLambdaFVars #[i, s] same]
        if !reads then
          return some (mkNatAdd, mkNatMul, mkAppN (mkConst ``grouped) (#[σ, mkRawNatLit e, small, n] ++ args))
        let some (limit, below, word) ← word? lens n | return none
        return some (mkApp2 (mkConst ``wadd), mkApp2 (mkConst ``wmul),
          mkAppN (mkConst ``groupedWord) (#[σ, mkRawNatLit e, small, n, limit, below, word] ++ args)))
      | return none
    -- The turns of a group are written out, the last in the form of the source.
    let first := product size i
    let body ← (List.range (2^e - 1)).foldrM (init := mkApp2 step (sum first (mkNatLit (2^e - 1))) s)
      fun j rest => do
        let at_ := if j == 0 then first else sum first (mkNatLit j)
        return core ``Core.seq #[σ, next, (mkApp2 g at_ s).headBeta, ← mkLambdaFVars #[s] rest.headBeta]
    let groups := mkApp2 (mkConst ``wshr) (mkRawNatLit e) n
    let left := mkApp2 (mkConst ``wand) n (mkRawNatLit (2^e - 1))
    let last ← withLocalDeclD `t σ fun t => do
      mkLambdaFVars #[i, t] (mkApp2 step (sum (product size groups) i) t).headBeta
    let value := core ``Core.seq #[σ, σ, core ``Core.forLoop #[σ, groups, init, ← mkLambdaFVars #[i, s] body.headBeta],
      ← mkLambdaFVars #[s] (core ``Core.forLoop #[σ, left, s, last])]
    return some (value, ← mkExpectedTypeHint proof (← mkEq value x))

/-- `value` with each loop that `loop?` takes in groups of `2 ^ e` turns, a
    proof that it is `value`, and how many loops there are. -/
private partial def loops (e : Nat) (lens : List (Expr × Expr)) (value : Expr) : MetaM (Expr × Expr × Nat) := do
  let count ← IO.mkRef 0
  -- The length of an array of the call, for the loops after its decoding.
  let pre : Simp.Simproc := fun x => do
    let (``Except.bind, #[_, _, β, tail, f]) := x.getAppFnArgs | return .continue
    unless tail.isAppOf ``abiUintArray || tail.isAppOf ``abiBytes do return .continue
    let some tail ← delta? tail | return .continue
    let (``abiTail, #[cd, slot, cap]) := tail.headBeta.getAppFnArgs | return .continue
    let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
    withLocalDeclD `s pair fun s => do
      let len := mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``Nat) (mkConst ``Nat) s
      withLocalDeclD `h (← mkLe len (mkNatLit (2^256))) fun h => do
        let (rest, same, n) ← loops e ((s, h) :: lens) (f.beta #[s])
        if n == 0 then return .continue
        count.modify (· + n)
        let g ← mkLambdaFVars #[s] rest
        let proof := mkAppN (mkConst ``tail_same) #[β, cd, slot, cap, f, g, ← mkLambdaFVars #[s, h] (← mkEqSymm same)]
        let y := mkApp x.appFn! g
        return .done { expr := y, proof? := some (← mkExpectedTypeHint proof (← mkEq x y)) }
  let post : Simp.Simproc := fun x => do
    let some (y, pr) ← loop? e lens x | return .continue
    count.modify (· + 1)
    return .done { expr := y, proof? := some (← mkEqSymm pr) }
  -- One pass: the loops of the result are not taken again.
  let ctx ← Simp.mkContext (config := {
    singlePass := true, zeta := false, beta := false, iota := false, proj := false,
    implicitDefEqProofs := false, maxSteps := 500000 })
  let (r, _) ← Simp.main value ctx (methods := { pre := pre, post := post })
  return (r.expr, ← mkEqSymm (← r.getProof), ← count.get)

/-- `value` and the `proof` about it after `loops`. Both are as they were for
    `e = 0`, a turn at a time, and where `value` has no such loop. -/
def taken (e : Nat) (value proof : Expr) : MetaM (Expr × Expr × Nat) := do
  if e == 0 then return (value, proof, 0)
  let (groups, same, n) ← loops e [] value
  if n == 0 then return (value, proof, 0)
  return (groups, ← mkEqTrans same proof, n)

/-- The error for a contract without a loop that the option takes. -/
def noLoop (k : Nat) : MessageData :=
  m!"tarn.unroll finds no loop to take {k} turns at a time. Such a loop has a count that depends on the call, no `break` and no loop inside. If its turn reads the index, the count also has to be a word in sight: the length of an array, an argument or a mask such as `Tarn.wand n 255`."

end Tarn.Read.Unroll

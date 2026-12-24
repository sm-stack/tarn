/-
Tests of `Facts.lean` and of the bounds of `ArrLoop.lean`: a code written
by hand whose loop writes and reads an entry of its array with no test of
the index, held to the kernel it computes, and what the rules refuse of
it. No optimizer wrote the code and no upper check follows.

The kernel: `n` zeros, `n` the call's first word, asked below 2^32; `n`
turns, turn `i` setting entry `i` to `i` and adding the entry to a sum;
`n` turns more that add entry `i` to a second sum, which is returned.
A loop's bounds are that the turns left are at most `n` and that `n` is
at most the array's length; the index is `n` less the turns left. That
`n` is at most the length of the array the first loop leaves is known
after it by a bound of the first loop about a value fixed around it.

Then two rules alone, each with what it refuses: the lower bound of a
sum (`addDown`) on the first body's sum, and what a test of an ISZERO
tells of the node under it (`flip_known`) on three nodes.

Not tested here: bounds into a function and back (`enter_bounds`,
`back_bounds`) and a region read again on a path (`aread_regions`).
-/
import Tarn.Gen.Gen
import Tarn.Proof.PrefixMul
import Tarn.Proof.ArrLoop
import Tarn.Proof.Rom

namespace Tarn.Kernel.FactsTest

noncomputable section

abbrev μ : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

instance : Modulus μ := ⟨by decide, by decide⟩

def nodes : List Node := [
  Node.word 0,
  Node.num 0x100000000,
  Node.op .lt [0, 1],
  Node.num 0,
  Node.anew 0 3,
  Node.loop 0 0 [0, 3] [4] (.word 1),
  Node.loop 0 0 [0, 3] [4] (.arr 0),
  Node.loop 1 0 [0, 3] [6] (.word 1),
  Node.loop 1 0 [0, 3] [6] (.arr 0)]

/-- `n`, the sum, the turns left, the array; the index, the store, the
    read and the sum. -/
def body : List Node := [
  Node.wvar 0,
  Node.wvar 1,
  Node.wvar 2,
  Node.avar 0,
  Node.op .sub [0, 2],
  Node.aset 3 4 4,
  Node.aget 5 4,
  Node.op .add [1, 6]]

def theBody : Body := ⟨body, [0, 7], [5], [], none⟩

/-- `n`, the sum, the turns left, the array; the index, the read and the
    sum. -/
def body2 : List Node := [
  Node.wvar 0,
  Node.wvar 1,
  Node.wvar 2,
  Node.avar 0,
  Node.op .sub [0, 2],
  Node.aget 3 4,
  Node.op .add [1, 5]]

def theBody2 : Body := ⟨body2, [0, 6], [3], [], none⟩

def bodies : List Body := [theBody, theBody2]

/-- The requirement; the loop's state laid on the stack (turns left, `n`,
    the sum, the length, the region's start); from 27 the turn, which
    stores and loads at the start plus 32 times the index; at 80 the
    loop's test; from 85 the second loop's state, its turn from 95, which
    loads, its test at 143; from 148 the return. -/
def bytes : List Nat := [
  0x5f, 0x35, 0x64, 0x01, 0x00, 0x00, 0x00, 0x00, 0x81, 0x10, 0x61, 0x00, 0x11, 0x57, 0x5f, 0x5f, 0xfd,
  0x5b, 0x60, 0x80, 0x90, 0x5f, 0x81, 0x80, 0x60, 0x50, 0x56,
  0x5b, 0x80, 0x82, 0x03, 0x80, 0x60, 0x05, 0x1b, 0x86, 0x01, 0x81, 0x81, 0x52, 0x51, 0x84, 0x01,
  0x93, 0x50, 0x50, 0x7f,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0x01,
  0x5b, 0x80, 0x60, 0x1b, 0x57,
  0x50, 0x50, 0x50, 0x5f, 0x5f, 0x35, 0x80, 0x60, 0x8f, 0x56,
  0x5b, 0x80, 0x82, 0x03, 0x60, 0x05, 0x1b, 0x85, 0x01, 0x51, 0x83, 0x01, 0x92, 0x50, 0x7f,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0x01,
  0x5b, 0x80, 0x60, 0x5f, 0x57,
  0x91, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]

abbrev ctx : Ctx := ⟨Gen.ofList nodes, 9, (Gen.tableOf bytes).1, bytes.length, bytes, [7]⟩

abbrev inside : Ctx := ⟨Gen.ofList body, 8, (Gen.tableOf bytes).1, bytes.length, bytes, []⟩

abbrev inside2 : Ctx := ⟨Gen.ofList body2, 7, (Gen.tableOf bytes).1, bytes.length, bytes, []⟩

theorem ctx_ok : CtxOk nodes ctx := ⟨by decide +kernel, by decide +kernel⟩
theorem inside_ok : CtxOk body inside := ⟨by decide +kernel, ctx_ok.table⟩
theorem inside2_ok : CtxOk body2 inside2 := ⟨by decide +kernel, ctx_ok.table⟩

theorem bodyAt0 : bodyAt bodies 0 = some theBody := rfl
theorem bodyAt1 : bodyAt bodies 1 = some theBody2 := rfl

abbrev sem (cd : Call) : Loops := loopsOf μ cd bodies

@[irreducible] def capOf0 (cd : Call) : Nat := den μ cd (sem cd) noEnv nodes 0

/-- The one region: as many words as the array is made with, from 128. -/
abbrev env (cd : Call) : Env := laid 128 fun r => nth [capOf0 cd] r

theorem cap0 (cd : Call) : (env cd).cap 0 = den μ cd (sem cd) (env cd) nodes 0 := by
  rw [den_laid]
  show capOf0 cd = _
  unfold capOf0
  rfl

abbrev reqs : List Req := [.nonzero 2 [] []]

abbrev goal (cd : Call) : Outcome := outcomeOf μ cd (sem cd) (env cd) nodes ctx.outs reqs

def zeroAt : Seg := Seg.word 0 (.lit 0)
def holds (a : Nat) : Seg := ⟨.region 0 128, 0, .arr a, 0⟩

def s0 : CState := ⟨0, [], []⟩
def s1 : CState := ⟨0, [], [zeroAt]⟩
def asked : CState := ⟨13, [.lit 0x11, .is 2, .word 0], [zeroAt]⟩
def passed : CState := ⟨17, [.word 0], [zeroAt]⟩
def failed : CState := ⟨14, [.word 0], [zeroAt]⟩
def made : CState := ⟨17, [.word 0], [holds 4, zeroAt]⟩
def before : CState := ⟨80, [.word 0, .word 0, .lit 0, .word 0, .lit 0x80], [holds 4, zeroAt]⟩
def head : CState := ⟨80, [.exact 2, .is 0, .is 1, .len 3, .addr 0], [holds 3, zeroAt]⟩
def taken : CState := ⟨27, [.pos 2, .is 0, .is 1, .len 3, .addr 0], [holds 3, zeroAt]⟩
def exit : CState := ⟨85, [.lit 0, .is 0, .is 1, .len 3, .addr 0], [holds 3, zeroAt]⟩
def back : CState := ⟨80, [.pred 2, .is 0, .is 7, .len 3, .addr 0], [holds 5, holds 3, zeroAt]⟩
def after : CState := ⟨85, [.lit 0, .any, .is 5, .len 6, .addr 0], [holds 6, zeroAt]⟩
def before2 : CState := ⟨143, [.word 0, .word 0, .lit 0, .len 6, .addr 0], [holds 6, zeroAt]⟩
def head2 : CState := ⟨143, [.exact 2, .is 0, .is 1, .len 3, .addr 0], [holds 3, zeroAt]⟩
def taken2 : CState := ⟨95, [.pos 2, .is 0, .is 1, .len 3, .addr 0], [holds 3, zeroAt]⟩
def exit2 : CState := ⟨148, [.lit 0, .is 0, .is 1, .len 3, .addr 0], [holds 3, zeroAt]⟩
def back2 : CState := ⟨143, [.pred 2, .is 0, .is 6, .len 3, .addr 0], [holds 3, zeroAt]⟩
def after2 : CState := ⟨148, [.lit 0, .any, .is 7, .len 8, .addr 0], [holds 8, zeroAt]⟩

/-- The turn's witness: the index, the index shifted, the array stored
    and the word stored, the read, the sum. -/
def wit : List Nat := [4, 4, 5, 4, 6, 7]

/-- The second turn's: the index, the index shifted, the read, the sum. -/
def wit2 : List Nat := [4, 4, 5, 6]

/-- A loop's bounds: the turns left at most `n`, `n` at most the array's
    length. -/
def inv2 : List Bound := [.le (.one (.node 2)) (.one (.node 0)), .le (.one (.node 0)) (.one (.len 3))]

/-- The first loop's: those, and the `n` of the view around it at most
    the array's length. -/
def inv : List Bound := inv2 ++ [.le (.one (.ghost 0)) (.one (.len 3))]

/-- What is known after the first loop: `n` at most the length of the
    array it leaves. -/
def outs : List Bound := [.le (.one (.node 0)) (.one (.len 6))]

/-- In a turn: the turns left are at least 1, and the index with them
    is at most `n`. -/
def whys : List Why := [.turns 2, .subUp 4 [(0, 1)]]

theorem zero : zeroOk s0 s1 = true := by decide +kernel
theorem segA : asegOk μ ctx 6 s1 asked [2] = true := by decide +kernel
theorem forkA : aforkValOk μ ctx 0 asked 2 passed failed [] = true := by decide +kernel
theorem revert : arevertOk μ ctx 2 failed [] [] = true := by decide +kernel
theorem newx : nodeAt nodes 2 = some (.op .lt [0, 1]) := by decide +kernel
theorem newc : nodeAt nodes 1 = some (.num 0x100000000) := by decide +kernel
theorem new : newOk ctx 0 128 4 0 passed made = true := by decide +kernel
theorem segB : asegOk μ ctx 8 made before [] = true := by decide +kernel
theorem entry : aentryOk μ ctx inside [0, 3] [4] 2 0 before head = true := by decide +kernel
theorem entryB : entryOwes ctx [] none [] [.made 4 false] inside [0, 3] [4] 2 (some 0) [.node 0] inv
    [[], [(0, 1)], [(0, 1)]] = true := by decide +kernel
theorem fork : aforkOk μ inside 3 head 2 taken exit [] = true := by decide +kernel
theorem turn : fsegOk μ inside [(4, 3)] 20 taken back wit = true := by decide +kernel
theorem given : withinOk inside [] (some 2) inv whys [(4, 3)] [[(4, 1), (3, 1), (1, 1)]] = true := by
  decide +kernel
theorem round : roundOwes inside [] [0, 7] [5] 2 inv [.long 3 5] inv
    [[(0, 1)], [(1, 1), (3, 1)], [(2, 1), (3, 1)]] = true := by decide +kernel
theorem step : astepOk μ inside [0, 7] [5] 2 head back = true := by decide +kernel
theorem exitk : aexitOk ctx inside 0 0 [0, 3] [4] 2 before exit after = true := by decide +kernel
theorem exitB : exitOwes ctx inside 0 0 [0, 3] [4] 2 [.node 0] inv [] outs
    [.le (.one (.ghost 0)) (.one (.len 3))] [[(2, 1)]] = true := by decide +kernel
theorem segC : asegOk μ ctx 9 after before2 [] = true := by decide +kernel
theorem entry2 : aentryOk μ ctx inside2 [0, 3] [6] 2 0 before2 head2 = true := by decide +kernel
theorem entryB2 : entryOwes ctx [] none outs [] inside2 [0, 3] [6] 2 (some 0) [] inv2 [[], [(0, 1)]] = true := by
  decide +kernel
theorem fork2 : aforkOk μ inside2 3 head2 2 taken2 exit2 [] = true := by decide +kernel
theorem turn2 : fsegOk μ inside2 [(4, 3)] 15 taken2 back2 wit2 = true := by decide +kernel
theorem given2 : withinOk inside2 [] (some 2) inv2 whys [(4, 3)] [[(3, 1), (2, 1), (1, 1)]] = true := by
  decide +kernel
theorem round2 : roundOwes inside2 [] [0, 6] [3] 2 inv2 [] inv2 [[(0, 1)], [(1, 1)]] = true := by decide +kernel
theorem step2 : astepOk μ inside2 [0, 6] [3] 2 head2 back2 = true := by decide +kernel
theorem exitk2 : aexitOk ctx inside2 1 0 [0, 3] [6] 2 before2 exit2 after2 = true := by decide +kernel
theorem last : alastOk μ ctx 6 after2 [] = true := by decide +kernel

/-- On every call the code does what the kernel says: no index is tested
    in a turn, and the turns are the kernel's, whatever number the call's
    first word is. -/
theorem run (cd : Call) : Runs cd ctx.code (goal cd) := by
  show Reaches cd ctx.code ⟨0, [], fun _ => 0⟩ (goal cd)
  have h0 := zero_ok zero (astart_ok μ cd (sem cd) (env cd) nodes)
  exact (
  aseg_to ctx_ok (back_reaches cd ctx.code (goal cd)) segA h0 fun _ hA =>
  aforkVal_to ctx_ok (back_reaches cd ctx.code (goal cd)) forkA hA
  (fun cA _ hT =>
    have hN := new_ok ctx_ok new rfl (fun _ => rfl) (cap0 cd) (lt_bound newx (by decide) newc (by decide) cA) hT;
    aseg_to ctx_ok (back_reaches cd ctx.code (goal cd)) segB hN fun _ hB =>
    floop_leaves (Lb := loopsBelow μ cd bodies 0) (B := theBody) (X := fun _ => True) inside_ok
      (back_reaches cd ctx.code (goal cd)) (reqs := []) rfl rfl fork
      (fun r σ _ ht hI go _ _ =>
        fseg_to inside_ok (back_reaches cd ctx.code (goal cd)) turn
          (within_sound inside_ok given known_nil (aenv_turns _ _ σ r) hI) ht fun _ hk =>
        go _ Held.nil rfl hk (round_sound inside_ok round known_nil hI))
      step _ _ _ (aentry_transfer ctx_ok inside_ok entry hB)
      (entry_bounds (ρ := fun _ => 0) ctx_ok inside_ok entryB known_nil (fun _ h => by cases h) bounds_nil _)
      (fun _ _ _ d x xI =>
        have a := aexit_at ctx_ok inside_ok ((turnedOf_at μ cd bodyAt0 _ _).trans d) exitk hB x;
        have aI := exit_bounds ctx_ok inside_ok ((turnedOf_at μ cd bodyAt0 _ _).trans d) exitB xI;
        aseg_to ctx_ok (back_reaches cd ctx.code (goal cd)) segC a fun _ hC =>
        floop_leaves (Lb := loopsBelow μ cd bodies 1) (B := theBody2) (X := fun _ => True) inside2_ok
          (back_reaches cd ctx.code (goal cd)) (reqs := []) rfl rfl fork2
          (fun r σ _ ht hI go _ _ =>
            fseg_to inside2_ok (back_reaches cd ctx.code (goal cd)) turn2
              (within_sound inside2_ok given2 known_nil (aenv_turns _ _ σ r) hI) ht fun _ hk =>
            go _ Held.nil rfl hk (round_sound inside2_ok round2 known_nil hI))
          step2 _ _ _ (aentry_transfer ctx_ok inside2_ok entry2 hC)
          (entry_bounds (ρ := fun _ => 0) ctx_ok inside2_ok entryB2 known_nil (fun _ h => by cases h) aI _)
          (fun _ _ _ d2 x2 _ =>
            have a2 := aexit_at ctx_ok inside2_ok ((turnedOf_at μ cd bodyAt1 _ _).trans d2) exitk2 hC x2;
            alast_asked ctx_ok last a2 (Asked.cons cA Asked.nil))
          (fun _ _ => trivial))
      (fun _ _ => trivial))
  (fun fA _ hF => revert_in (outcomeOf_refused (Refused.here fA)) (arevert_sound ctx_ok revert hF)))

/-- info: 'Tarn.Kernel.FactsTest.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run

/-! ### Refused -/

/-- The turn with nothing given: the store has no test and no bound. -/
example : fsegOk μ inside [] 20 taken back wit = false := by decide +kernel

/-- The turn given its index inside another array than the region's. -/
example : fsegOk μ inside [(4, 9)] 20 taken back wit = false := by decide +kernel

/-- The turn by the rules before: `asegOk` has no access with no test. -/
example : asegOk μ inside 20 taken back wit = false := by decide +kernel

/-- The index owed without the counter's bound: that the turns left are
    at least 1 is what puts the index below `n`. -/
example : withinOk inside [] (some 2) inv [.subUp 4 [(0, 1)]] [(4, 3)] [[(3, 1), (1, 1)]] = false := by
  decide +kernel

/-- The counter's bound outside a turn: no counter is said to be there. -/
example : withinOk inside [] none inv whys [(4, 3)] [[(4, 1), (3, 1), (1, 1)]] = false := by decide +kernel

/-- The turns left given as an index: they reach `n`, the length. -/
example : withinOk inside [] (some 2) inv whys [(2, 3)] [[(0, 1), (1, 1)]] = false := by decide +kernel

/-- A difference whose second is not known at most its first. -/
example : withinOk inside [] (some 2) inv [.turns 2, .subUp 4 []] [(4, 3)] [[(4, 1), (3, 1), (1, 1)]] = false := by
  decide +kernel

/-- The second loop entered with nothing known after the first: that
    `n` is at most the length of the array the first leaves is owed. -/
example : entryOwes ctx [] none [] [] inside2 [0, 3] [6] 2 (some 0) [] inv2 [[], []] = false := by decide +kernel
example : entryOwes ctx [] none [] [.made 6 false] inside2 [0, 3] [6] 2 (some 0) [] inv2 [[], [(0, 1)]] = false := by
  decide +kernel

/-- Said after the first loop of the array it started from where the
    bound is of the one it leaves, and of another node than `n`. -/
example : exitOwes ctx inside 0 0 [0, 3] [4] 2 [.node 0] inv []
    [.le (.one (.node 0)) (.one (.len 8))] [.le (.one (.ghost 0)) (.one (.len 3))] [[(2, 1)]] = false := by
  decide +kernel
example : exitOwes ctx inside 0 0 [0, 3] [4] 2 [.node 0] inv []
    [.le (.one (.node 3)) (.one (.len 6))] [.le (.one (.ghost 0)) (.one (.len 3))] [[(2, 1)]] = false := by
  decide +kernel

/-- Said after it by a bound the loop does not have where it ends. -/
example : exitOwes ctx inside 0 0 [0, 3] [4] 2 [.node 0] inv []
    [.le ⟨[(.node 0, 1)], 1⟩ (.one (.len 6))] [.le ⟨[(.ghost 0, 1)], 1⟩ (.one (.len 3))] [[(2, 1)]] = false := by
  decide +kernel

/-- A turn that makes the array another: the bound on its length is not
    owed a turn later without the two being as long. -/
example : roundOwes inside [] [0, 7] [5] 2 inv [] inv [[(0, 1)], [(1, 1)], [(2, 1)]] = false := by decide +kernel

/-- A bound a turn breaks: the sum at most 0 holds where the loop is
    entered and not a turn later. -/
def sumZero : List Bound := [.le (.one (.node 1)) (.num 0)]

example : entryOwes ctx [] none [] [.num 3 true] inside [0, 3] [4] 2 (some 0) [] sumZero [[(0, 1)]] = true := by
  decide +kernel
example : roundOwes inside [] [0, 7] [5] 2 sumZero [.addUp 7] sumZero [[(0, 1), (1, 1)]] = false := by
  decide +kernel

/-- A bound that does not hold where the loop is entered: the turns left
    below `n`. -/
example : entryOwes ctx [] none [] [] inside [0, 3] [4] 2 (some 0) []
    [.le ⟨[(.node 2, 1)], 1⟩ (.one (.node 0))] [[]] = false := by decide +kernel

/-- The array said as long as `n` where it was made with another node. -/
example : entryOwes ctx [] none [] [.made 4 false] inside [3, 3] [4] 2 (some 0) [.node 0] inv
    [[], [(0, 1)], [(0, 1)]] = false := by decide +kernel

/-! A sum from below (`addDown`): node 7 of the body is the sum so far
and the entry, and is at least the two added where they are a word. -/

def sumWord : List Bound := [.le ⟨[(.node 1, 1), (.node 6, 1)], 1⟩ (.num W)]

example : (owes inside [] none sumWord [.addDown 7 [(0, 1)]]).isSome = true := by decide +kernel

/-- With the bound it gives, the sum is below `W` less the entry's bound:
    what a reader of it is owed. -/
example : (match owes inside [] none sumWord [.addDown 7 [(0, 1)]] with
    | some known => follows known [(1, 1)] ⟨[(.node 1, 1)], 0⟩ (.one (.node 7))
    | none => false) = true := by decide +kernel

/-- Nothing says the two added are a word: the sum may have wrapped. -/
example : (owes inside [] none sumWord [.addDown 7 []]).isSome = false := by decide +kernel

/-- They are said at most `W`, not below it: the sum may be 0. -/
example : (owes inside [] none [.le ⟨[(.node 1, 1), (.node 6, 1)], 0⟩ (.num W)] [.addDown 7 [(0, 1)]]).isSome = false := by
  decide +kernel

/-- Said of a node that is no sum: the difference, node 4. -/
example : (owes inside [] none sumWord [.addDown 4 [(0, 1)]]).isSome = false := by decide +kernel

/-! An unresolved join on a leave path may only select the same slot. -/
abbrev joins : Ctx :=
  ⟨Gen.ofList [.num 0, .num 1, .ite 0 1 1, .ite 0 2 1, .ite 0 2 0], 5, .nil, 0, [], []⟩

example : isUnder μ joins [] 5 (.is 1) 3 = true := by decide +kernel
example : isUnder μ joins [] 5 (.is 1) 4 = false := by decide +kernel

/-! A test of an ISZERO tells of the node under it (`flip_known`). -/

def flipNodes : List Node := [Node.word 0, Node.op .iszero [0], Node.op .iszero [1]]

abbrev flips : Ctx := ⟨Gen.ofList flipNodes, 3, (Gen.tableOf bytes).1, bytes.length, bytes, []⟩

theorem flips_ok : CtxOk flipNodes flips := ⟨by decide +kernel, ctx_ok.table⟩

theorem flip1 : flipOk flips 1 0 = true := by decide +kernel

/-- A path that found the ISZERO zero knows the word is not. -/
example (cd : Call) (L : Loops) (e : Env) (h : Chosen (den μ cd L e flipNodes 1) false) :
    Chosen (den μ cd L e flipNodes 0) true := flip_known flips_ok flip1 h rfl

/-- Of another node than the one it is the ISZERO of, of a node that is
    no ISZERO, and of the ISZERO of the ISZERO. -/
example : flipOk flips 1 1 = false := by decide +kernel
example : flipOk flips 0 0 = false := by decide +kernel
example : flipOk flips 2 0 = false := by decide +kernel

end

/-! A loop testing 0 < j, setting j to zero when it runs. -/

def guardNodes : List Node :=
  [.wvar 0, .num 0, .op .lt [1, 0], .op .iszero [2], .avar 0, .avar 1]

abbrev guardCtx : Ctx := ⟨Gen.ofList guardNodes, 6, (Gen.tableOf bytes).1, bytes.length, bytes, []⟩

abbrev eqCtx : Ctx := { guardCtx with
  graph := Gen.ofList [.wvar 0, .wvar 1, .op .eq [0, 1], .op .iszero [2]], nodes := 4 }
def ordered : List Bound := [.le (.one (.node 0)) (.one (.node 1))]
example : headGuardOk eqCtx ordered 2 0 1 3 false [2,3] = true := by decide +kernel
example : headGuardOk eqCtx [] 2 0 1 3 false [2,3] = false := by decide +kernel
example : headGuardOk eqCtx ordered 2 0 1 2 false [2,2] = false := by decide +kernel
example : (derive eqCtx [] none [.sign 2 false] (.strict 0 [])).isNone := by decide +kernel
example : (derive eqCtx [] none (.sign 2 false :: ordered) (.strict 0 [(1,1)])).isSome := by decide +kernel
example : (derive eqCtx [] none [.sign 2 false] (.same 0 true)).isNone := by decide +kernel
example : (derive eqCtx [] none [] (.fixed 0 true)).isNone := by decide +kernel
example : (derive eqCtx [] none [] (.size 0)).isNone := by decide +kernel

example : guardOk guardCtx 2 1 0 = true := by decide +kernel
example : guardOk guardCtx 2 0 1 = false := by decide +kernel
example : guardOk guardCtx 3 1 0 = false := by decide +kernel

/-- Enough turns for the initial j, then an unrelated count. -/
example : gapEntry ctx [] none [] [] guardCtx [0] [] 1 0 1 0 [] = true := by decide +kernel
example : gapEntry ctx [] none [] [] guardCtx [0] [] 1 3 1 0 [] = false := by decide +kernel

/-- The comparison pays for progress on the taken side. It cannot
    pay for a turn that leaves j unchanged, or on the other side. -/
example : gapStep guardCtx [(2, true)] [1] [] 1 [] [.known 2 6, .below 0] 1 0 [(1, 1)] = true := by decide +kernel
example : gapStep guardCtx [(2, true)] [0] [] 1 [] [.known 2 6, .below 0] 1 0 [(1, 1)] = false := by decide +kernel
example : gapStep guardCtx [(2, false)] [1] [] 1 [] [.known 2 6, .below 0] 1 0 [(1, 1)] = false := by decide +kernel

/-- On fallthrough every component is still its input and the turn stops. -/
example : firstExitOk guardCtx 2 6 [0] [4] (some 3) = true := by decide +kernel
example : firstExitOk guardCtx 2 6 [1] [4] (some 3) = false := by decide +kernel
example : firstExitOk guardCtx 2 6 [0] [5] (some 3) = false := by decide +kernel
example : firstExitOk guardCtx 2 6 [0] [4] (some 2) = false := by decide +kernel

def tableNodes : List Node :=
  [.alit [6,7,8,9], .word 4, .num 3, .op .and [1,2], .op .and [2,1], .num 1,
   .op .or [1,2], .alit [6,7,8]]

abbrev tableCtx : Ctx := ⟨Gen.ofList tableNodes, 8, .nil, 0, [], []⟩

def masked (x m a : Nat) :=
  withinOk tableCtx [] none [] [.mask x m, .literal a] [(x,a)] [[(0,1),(1,1)]]

example : masked 3 2 0 = true := by decide +kernel
example : masked 4 2 0 = true := by decide +kernel
example : masked 3 5 0 = false := by decide +kernel -- not an operand
example : masked 3 1 0 = false := by decide +kernel -- not a literal
example : masked 6 2 0 = false := by decide +kernel -- OR
example : masked 3 2 7 = false := by decide +kernel -- one entry short
example : masked 3 2 2 = false := by decide +kernel -- not a table

private def shiftCtx : Ctx := ⟨Gen.ofList [.num 4, .word 4, .op .shl [0,1],
  .op .shl [1,0], .num 60, .op .shl [4,1]], 6, .nil, 0, [], []⟩
example : derive shiftCtx [] none [] (.shlUp 2) =
    some (.le (.one (.node 2)) ⟨[(.node 1,16)],0⟩) := by decide +kernel
example : derive shiftCtx [] none [] (.shlUp 3) = none := by decide +kernel
example : derive shiftCtx [] none [] (.shlUp 5) = none := by decide +kernel

example : derive shiftCtx [] none [.le (.one (.node 1)) (.num 2)] (.shlBound 3 2 [(0,1)]) =
    some (.le (.one (.node 3)) ⟨[(.node 0,4)],0⟩) := by decide +kernel
example : derive shiftCtx [] none [.le (.one (.node 1)) (.num 3)] (.shlBound 3 2 [(0,1)]) =
    none := by decide +kernel
example : derive shiftCtx [] none [] (.shlBound 3 2 []) = none := by decide +kernel

private def alignCtx : Ctx := ⟨Gen.ofList [.word 0, .word 4, .num 1, .op .shl [1,2],
  .op .shr [1,0], .op .shl [1,4], .op .shl [2,4]], 7, .nil, 0, [], []⟩
private def limits (x s : Nat) : List Bound :=
  [.le (.one (.node 0)) (.num x), .le (.one (.node 1)) (.num s), .le (.num 1) (.one (.node 1))]

example : derive alignCtx [] none [] (.shrShlLe 5 1 4 0) =
    some (.le (.one (.node 5)) (.one (.node 0))) := by decide +kernel
example : derive alignCtx [] none [] (.shrShlLe 6 1 4 0) = none := by decide +kernel
private def aligned (x s : Nat) :=
  derive alignCtx [] none (limits x s) (.alignedStepUp 5 1 4 0 3 2 7 [(1,1)] [(0,1)])
example : aligned 127 7 = some (.le ⟨[(.node 5,1),(.node 3,1)],0⟩ (.num 128)) := by decide +kernel
example : aligned 128 7 = none := by decide +kernel
example : aligned 127 8 = none := by decide +kernel
example : derive alignCtx [] none (limits 255 7) (.shrBound 4 1 0 7 [(2,1)] [(0,1)]) =
    some (.le (.one (.node 4)) (.num 127)) := by decide +kernel
example : derive alignCtx [] none (limits 255 7) (.shrBound 4 1 0 7 [] [(0,1)]) =
    none := by decide +kernel

abbrev productCtx : Ctx := ⟨Gen.ofList [.num 4, .word 4, .op .mul [0,1],
  .op .mul [1,0], .op .mul [0,4]], 5, .nil, 0, [], []⟩

example : derive productCtx [] none [.le (.one (.node 1)) (.num 32)] (.mulDown 2 [(0,4)]) =
    some (.le ⟨[(.node 1,4)],0⟩ (.one (.node 2))) := by decide +kernel
example : derive productCtx [] none [] (.mulDown 2 []) = none := by decide +kernel
example : derive productCtx [] none [.le (.one (.node 1)) (.num (2^254))]
    (.mulDown 2 [(0,4)]) = none := by decide +kernel
example : derive productCtx [] none [] (.mulDown 3 []) = none := by decide +kernel
example : derive productCtx [] none [] (.mulDown 4 []) = none := by decide +kernel

abbrev rightProductCtx : Ctx := ⟨Gen.ofList [.word 4, .num 3, .op .mul [0,1],
  .op .mul [1,0], .op .mul [4,1]], 5, .nil, 0, [], []⟩

example : derive rightProductCtx [] none [] (.mulRight 2) =
    some (.le (.one (.node 2)) ⟨[(.node 0, 3)], 0⟩) := by decide +kernel
example : derive rightProductCtx [] none [] (.mulRight 3) = none := by decide +kernel
example : derive rightProductCtx [] none [] (.mulRight 4) = none := by decide +kernel

abbrev variableCtx : Ctx := ⟨Gen.ofList [.word 4, .word 36, .op .and [0,1],
  .op .div [0,1], .op .sdiv [0,1], .op .and [0,6], .op .div [6,1]], 7, .nil, 0, [], []⟩

example : derive variableCtx [] none [] (.maskVar 2 0) =
    some (.le (.one (.node 2)) (.one (.node 0))) := by decide +kernel
example : derive variableCtx [] none [] (.maskVar 2 1) =
    some (.le (.one (.node 2)) (.one (.node 1))) := by decide +kernel
example : derive variableCtx [] none [] (.maskVar 2 2) = none := by decide +kernel
example : derive variableCtx [] none [] (.maskVar 3 0) = none := by decide +kernel
example : derive variableCtx [] none [] (.maskVar 5 0) = none := by decide +kernel
example : derive variableCtx [] none [] (.divUp 3) =
    some (.le (.one (.node 3)) (.one (.node 0))) := by decide +kernel
example : derive variableCtx [] none [] (.divUp 4) = none := by decide +kernel
example : derive variableCtx [] none [] (.divUp 6) = none := by decide +kernel

abbrev emptyCtx : Ctx := ⟨Gen.ofList [.alit [], .word 4], 2, .nil, 0, [], []⟩

example : Simplify.matchesNode emptyCtx none 2 (.aget 0 1) (.num 0) = true := by decide +kernel
example : Simplify.matchesNode emptyCtx none 2 (.aget 0 1) (.num 1) = false := by decide +kernel
example : Simplify.matchesNode tableCtx none 2 (.aget 0 1) (.num 0) = false := by decide +kernel

/-- A full word needs no SHR. Missing low bytes must all be zero. -/
example : Rom.trim 32 = [] := by decide +kernel
example : Rom.imageOk [0, 128] ⟨1,5,1⟩ [2^255] = true := by decide +kernel
example : Rom.imageOk [0, 128] ⟨1,5,1⟩ [2^255 + 1] = false := by decide +kernel
example : Rom.imageOk [0, 128] ⟨0,5,1⟩ [2^255] = false := by decide +kernel
example : Rom.imageOk [] ⟨W-1,0,2⟩ [0,0] = false := by decide +kernel

-- The reduced size is always a word. The converse requires a strict
-- bound on the original length, attached to the correct array.
abbrev sizes : Ctx := ⟨Gen.ofList [.avar 0, .avar 1, .alen 0], 3, .nil, 0, [], []⟩
def fitsSize (a k : Nat) : Bound := .le ⟨[(.len a, 1)], k⟩ (.num W)
example : (derive sizes [] none [] (.sizeWord 2)).isSome := by decide +kernel
example : (derive sizes [] none [] (.sizeWord 1)).isNone := by decide +kernel
example : (derive sizes [] none [fitsSize 0 1] (.sizeDown 2 [(0,1)])).isSome := by decide +kernel
example : (derive sizes [] none [fitsSize 0 0] (.sizeDown 2 [(0,1)])).isNone := by decide +kernel
example : (derive sizes [] none [fitsSize 1 1] (.sizeDown 2 [(0,1)])).isNone := by decide +kernel
example : (derive sizes [] none [] (.sizeDown 2 [])).isNone := by decide +kernel

-- The size is tested to be 39. With the same reasons the array has 39
-- entries, and no sum of up to two of each fact shows a fortieth.
abbrev tested : Ctx := ⟨Gen.ofList [.avar 0, .alen 0, .num 39, .op .eq [2, 1]], 4, .nil, 0, [], []⟩
def testedLen (whys : List Why) (uses : List (Nat × Nat)) (k : Nat) : Bool :=
  owesLe tested [(3, true)] none [.sign 3 true] whys uses (.num k) (.one (.len 0))
def testedWhys : List Why := [.num 2 false, .size 1, .sizeWord 1, .same 0 true]
example : testedLen testedWhys [(1,1), (2,1), (4,1)] 39 = true := by decide +kernel
example : testedLen testedWhys [(1,1), (2,1), (4,1)] 40 = false := by decide +kernel
example : ((List.range 81).any fun i => testedLen testedWhys
    [(1, i % 3), (2, i / 3 % 3), (3, i / 9 % 3), (4, i / 27)] 40) = false := by decide +kernel
-- Nor does the test say it from its other side, or of a size it is not of.
example : testedLen [.num 2 false, .size 1, .sizeWord 1, .same 0 false] [(1,1), (2,1), (4,1)] 39 = false := by
  decide +kernel
example : testedLen [.num 2 false, .size 2, .sizeWord 1, .same 0 true] [(1,1), (2,1), (4,1)] 39 = false := by
  decide +kernel
#print axioms derive_sound

-- Only the predecessor of this counter can serve as its descending index.
abbrev reverseScan : Ctx :=
  ⟨Gen.ofList [.wvar 7, .num 1, .op .sub [0,1], .num 2, .op .sub [0,3],
    .op .sub [1,0], .op .add [0,1], .op .sub [8,1], .wvar 7], 9, .nil, 0, [], []⟩

example : exactIs μ reverseScan (.pred 7) 2 = true := by decide +kernel
example : exactIs μ reverseScan (.pred 6) 2 = false := by decide +kernel
example : exactIs μ reverseScan (.pred 7) 4 = false := by decide +kernel
example : exactIs μ reverseScan (.pred 7) 5 = false := by decide +kernel
example : exactIs μ reverseScan (.pred 7) 6 = false := by decide +kernel
example : exactIs μ reverseScan (.pred 7) 7 = false := by decide +kernel
#print axioms exactIs_sound

-- The equivalent scaled selector uses the same operand and an earlier bit.
abbrev scaled : Ctx :=
  ⟨Gen.ofList [.word 0, .num 12, .op .shr [1,0], .num 15, .op .and [2,3],
    .num 8, .op .shr [5,0], .word 32, .op .shr [5,7], .num 13, .op .shr [9,0],
    .num 256, .op .shr [11,0], .op .and [2,11], .op .shr [5,15], .word 64],
    16, .nil, 0, [], []⟩
example : wayStride scaled 4 6 240 = some 4 := by decide +kernel
example : wayStride scaled 4 6 224 = none := by decide +kernel
example : wayStride scaled 4 8 240 = none := by decide +kernel
example : wayStride scaled 4 10 15 = none := by decide +kernel
example : wayStride scaled 4 12 15 = none := by decide +kernel
example : wayStride scaled 13 6 4096 = none := by decide +kernel
example : wayStride scaled 4 14 240 = none := by decide +kernel
example : (cway μ scaled .and 1 ⟨0,[.lit 240,.is 6],[]⟩ [4]).isSome := by decide +kernel
example : (cway μ scaled .and 1 ⟨0,[.is 6,.lit 240],[]⟩ [4]).isNone := by decide +kernel
example : (cway μ scaled .and 1 ⟨0,[.lit 240,.is 6],[]⟩ [2]).isNone := by decide +kernel
#print axioms cway_next

-- Admit the fused product only for a slice entirely above its cross term.
open PrefixMul in
def taggedSlice (s t m n : Nat) : Bool :=
  let env := ((Trie.nil : Trie E).put 1 0 (.op2 .or (.num 0) (.op2 .and (.arg 0) (.num m)))).put 2 1
    (.op2 .or (.num t) (.op2 .shl (.num s) (.var 0)))
  match part env true (.var 1) (1,n) with
  | .op2 .mul .. => true
  | _ => false

example : taggedSlice 160 (2^224) 255 11 := by decide +kernel
example : taggedSlice 159 (2^224) 255 11 = false := by decide +kernel
example : taggedSlice 193 (2^224) 255 11 = false := by decide +kernel
example : taggedSlice 160 (2^224+1) 255 11 = false := by decide +kernel
example : taggedSlice 160 (2^256) 255 11 = false := by decide +kernel
example : taggedSlice 160 (2^224) (2^32) 11 = false := by decide +kernel
example : taggedSlice 160 (2^224) 255 12 = false := by decide +kernel
#print axioms PrefixMul.run_den

end Tarn.Kernel.FactsTest

/-
Tests of `Region.lean`: a code written by hand that keeps an array in a
region of memory, held to the kernel it computes by the rules for
regions, and the codes those rules refuse; one copies the call's data
into its region at once. No optimizer wrote them and
no upper check follows: what is tested is that the rules join into a
theorem about a call, not that any code the optimizer writes passes.
-/
import Adder.Gen.Gen
import Adder.Proof.ArrLoop

namespace Adder.Kernel.RegionTest


noncomputable section

abbrev μ : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

instance : Modulus μ := ⟨by decide, by decide⟩

/-- Four zeros; entry `cd 0` set to `cd 32`; entry `cd 64` read. -/
def nodes : List Node := [
  Node.num 4,
  Node.num 0,
  Node.anew 0 1,
  Node.word 0,
  Node.word 32,
  Node.aset 2 3 4,
  Node.word 64,
  Node.aget 5 6]

/-- The write and the read, each at the region's start plus 32 times its
    index, times the test that the index is below 4. -/
def bytes : List Nat := [
  0x60, 0x04, 0x5f, 0x35, 0x10, 0x80, 0x60, 0x20, 0x35, 0x02, 0x90,
  0x5f, 0x35, 0x60, 0x05, 0x1b, 0x60, 0x80, 0x01, 0x02, 0x52,
  0x60, 0x04, 0x60, 0x40, 0x35, 0x10,
  0x60, 0x40, 0x35, 0x60, 0x05, 0x1b, 0x60, 0x80, 0x01, 0x02, 0x51,
  0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]

def ctxOf (code : List Nat) : Ctx :=
  ⟨Gen.ofList nodes, 8, (Gen.tableOf code).1, code.length, code, [7]⟩

abbrev ctx : Ctx := ctxOf bytes

theorem ctx_ok : CtxOk nodes ctx := ⟨by decide +kernel, by decide +kernel⟩

def s0 : CState := ⟨0, [], []⟩
def s1 : CState := ⟨0, [], [Seg.word 0 (.lit 0)]⟩
def s2 : CState := ⟨0, [], [⟨.region 0 128, 0, .arr 2, 0⟩, Seg.word 0 (.lit 0)]⟩

def wit : List Nat := [3, 2, 4, 3, 5, 6, 5, 6, 7]

theorem zero : zeroOk s0 s1 = true := by decide +kernel
theorem new : newOk ctx 0 128 2 0 s1 s2 = true := by decide +kernel
theorem last : alastOk μ ctx 40 s2 wit = true := by decide +kernel

/-- The regions: one, of four words, from offset 128 on. -/
abbrev env : Env := laid 128 fun _ => 4

/-- On every call the code returns entry `cd 64` of four zeros with entry
    `cd 0` set to `cd 32`. -/
theorem run (cd : Call) :
    Returns cd bytes [nth (setAt (List.replicate 4 0) (cd 0) (cd 32)) (cd 64)] := by
  have h0 := astart_ok μ cd noLoops env nodes
  have h1 := zero_ok zero h0
  have hcap : env.cap 0 = den μ cd noLoops env nodes 0 := (den_num μ cd noLoops env nodes (r := 0) rfl).symm
  have h2 := new_ok ctx_ok new rfl (fun _ => rfl) hcap (by rw [← hcap]; decide) h1
  have h := alast_sound ctx_ok last h2
  have e : den μ cd noLoops env nodes 7 = nth (setAt (List.replicate 4 0) (cd 0) (cd 32)) (cd 64) := by
    rw [den_aget μ cd noLoops env nodes (r := 7) rfl (by decide) (by decide),
      aden_aset μ cd noLoops env nodes (r := 5) rfl (by decide) (by decide) (by decide),
      aden_anew μ cd noLoops env nodes (r := 2) rfl (by decide) (by decide),
      den_num μ cd noLoops env nodes (r := 0) rfl, den_num μ cd noLoops env nodes (r := 1) rfl,
      den_word μ cd noLoops env nodes (r := 3) rfl, den_word μ cd noLoops env nodes (r := 4) rfl,
      den_word μ cd noLoops env nodes (r := 6) rfl]
  have e' : ctx.outs.map (den μ cd noLoops env nodes) =
      [nth (setAt (List.replicate 4 0) (cd 0) (cd 32)) (cd 64)] := by
    show [den μ cd noLoops env nodes 7] = _
    rw [e]
  rw [e'] at h
  exact h

/-! ### Refused

Each code is the one above but for one thing, and the check stops at the
instruction named: `refusedAt` holds only where every step before it
passed. -/

/-- The check refuses the instruction at `pc`, and none before it. -/
def refusedAt (c : Ctx) (pc : Nat) : Nat → CState → List Nat → Bool
  | 0, _, _ => false
  | n + 1, s, w =>
    match astep μ c s w with
    | .next s' w' => refusedAt c pc n s' w'
    | .done => false
    | .fail => Nat.beq s.pc pc

/-- A read at an address no test multiplies: the MLOAD. -/
def bare : List Nat := [
  0x60, 0x04, 0x5f, 0x35, 0x10, 0x80, 0x60, 0x20, 0x35, 0x02, 0x90,
  0x5f, 0x35, 0x60, 0x05, 0x1b, 0x60, 0x80, 0x01, 0x02, 0x52,
  0x60, 0x40, 0x35, 0x60, 0x05, 0x1b, 0x60, 0x80, 0x01, 0x51,
  0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]

theorem bare_ok : CtxOk nodes (ctxOf bare) := ⟨by decide +kernel, by decide +kernel⟩
theorem bare_refused : refusedAt (ctxOf bare) 30 40 s2 [3, 2, 4, 3, 5, 6, 7] = true := by decide +kernel

/-- A write of a word no test multiplies, at an address one does: where
    the index is past the end it would write the word at offset 0. The
    MSTORE. -/
def loud : List Nat := [
  0x60, 0x04, 0x5f, 0x35, 0x10, 0x60, 0x20, 0x35, 0x90,
  0x5f, 0x35, 0x60, 0x05, 0x1b, 0x60, 0x80, 0x01, 0x02, 0x52,
  0x5f, 0x5f, 0xf3]

theorem loud_ok : CtxOk nodes (ctxOf loud) := ⟨by decide +kernel, by decide +kernel⟩
theorem loud_refused : refusedAt (ctxOf loud) 18 40 s2 [3, 2, 3, 5] = true := by decide +kernel

/-- An index tested against 5 where the array has 4 entries: the LT. -/
def long : List Nat := [0x60, 0x05, 0x5f, 0x35, 0x10, 0x5f, 0x5f, 0xf3]

theorem long_ok : CtxOk nodes (ctxOf long) := ⟨by decide +kernel, by decide +kernel⟩
theorem long_refused : refusedAt (ctxOf long) 4 40 s2 [3, 2] = true := by decide +kernel

/-- An entry's address from offset 160, where no region starts: the ADD. -/
def astray : List Nat := [
  0x60, 0x04, 0x5f, 0x35, 0x10, 0x80, 0x60, 0x20, 0x35, 0x02, 0x90,
  0x5f, 0x35, 0x60, 0x05, 0x1b, 0x60, 0xa0, 0x01, 0x02, 0x52,
  0x5f, 0x5f, 0xf3]

theorem astray_ok : CtxOk nodes (ctxOf astray) := ⟨by decide +kernel, by decide +kernel⟩
theorem astray_refused : refusedAt (ctxOf astray) 18 40 s2 [3, 2, 4, 3] = true := by decide +kernel

/-- The address of one index times the test of another: the MUL. -/
def crossed : List Nat := [
  0x60, 0x04, 0x5f, 0x35, 0x10,
  0x60, 0x40, 0x35, 0x60, 0x05, 0x1b, 0x60, 0x80, 0x01, 0x02, 0x51,
  0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]

theorem crossed_ok : CtxOk nodes (ctxOf crossed) := ⟨by decide +kernel, by decide +kernel⟩
theorem crossed_refused : refusedAt (ctxOf crossed) 14 40 s2 [3, 2, 6, 7] = true := by decide +kernel

/-- A region is not new below offset 32, where word 0 lies; nor is region
    1 where no region 0 is; nor does memory written to hold 0 at 0. -/
example : newOk ctx 0 0 2 0 s1 ⟨0, [], [⟨.region 0 0, 0, .arr 2, 0⟩, Seg.word 0 (.lit 0)]⟩ = false := by
  decide +kernel
example : newOk ctx 1 128 2 0 s1 ⟨0, [], [⟨.region 1 128, 0, .arr 2, 0⟩, Seg.word 0 (.lit 0)]⟩ = false := by
  decide +kernel
example : zeroOk ⟨0, [], [Seg.word 0 (.is 3)]⟩ s1 = false := by decide +kernel

/-! ### A loop that keeps an array

Four zeros; as many turns as `cd 0` says, each setting the entry the
turns left name to `cd 32`; entry `cd 64` read after. -/

def fillNodes : List Node := [
  Node.num 4,
  Node.num 0,
  Node.anew 0 1,
  Node.word 0,
  Node.word 32,
  Node.loop 0 3 [4] [2] (.arr 0),
  Node.loop 0 3 [4] [2] (.word 0),
  Node.word 64,
  Node.aget 5 7]

def fillBody : List Node := [Node.wvar 0, Node.avar 0, Node.wvar 1, Node.aset 1 2 0]

def fillBodies : List Body := [⟨fillBody, [0], [3], [], none⟩]

/-- The array's length, the turns left and the word are on the stack; the
    loop's test is after its body. -/
def fillBytes : List Nat := [
  0x60, 0x04, 0x5f, 0x35, 0x60, 0x20, 0x35, 0x60, 0x3f, 0x56,
  0x5b, 0x82, 0x82, 0x10, 0x80, 0x82, 0x02, 0x90,
  0x83, 0x60, 0x05, 0x1b, 0x60, 0x80, 0x01, 0x02, 0x52,
  0x90, 0x7f,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0x01, 0x90,
  0x5b, 0x81, 0x60, 0x0a, 0x57,
  0x50, 0x50,
  0x60, 0x40, 0x35, 0x10,
  0x60, 0x40, 0x35, 0x60, 0x05, 0x1b, 0x60, 0x80, 0x01, 0x02, 0x51,
  0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]

abbrev fill : Ctx :=
  ⟨Gen.ofList fillNodes, 9, (Gen.tableOf fillBytes).1, fillBytes.length, fillBytes, [8]⟩

abbrev fillIn : Ctx :=
  ⟨Gen.ofList fillBody, 4, (Gen.tableOf fillBytes).1, fillBytes.length, fillBytes, []⟩

theorem fill_ok : CtxOk fillNodes fill := ⟨by decide +kernel, by decide +kernel⟩
theorem fillIn_ok : CtxOk fillBody fillIn := ⟨by decide +kernel, fill_ok.table⟩

def zeroAt : Seg := Seg.word 0 (.lit 0)
def holds (a : Nat) : Seg := ⟨.region 0 128, 0, .arr a, 0⟩

def f1 : CState := ⟨0, [], [zeroAt]⟩
def f2 : CState := ⟨0, [], [holds 2, zeroAt]⟩
def before : CState := ⟨63, [.word 32, .word 0, .lit 4], [holds 2, zeroAt]⟩
def head : CState := ⟨63, [.is 0, .exact 1, .len 1], [holds 1, zeroAt]⟩
def taken : CState := ⟨10, [.is 0, .pos 1, .len 1], [holds 1, zeroAt]⟩
def exit : CState := ⟨68, [.is 0, .lit 0, .len 1], [holds 1, zeroAt]⟩
def back : CState := ⟨63, [.is 0, .pred 1, .len 1], [holds 3, holds 1, zeroAt]⟩
def after : CState := ⟨68, [.is 6, .lit 0, .len 5], [holds 5, zeroAt]⟩

theorem fzero : zeroOk s0 f1 = true := by decide +kernel
theorem fnew : newOk fill 0 128 2 0 f1 f2 = true := by decide +kernel
theorem fseg : asegOk μ fill 7 f2 before [] = true := by decide +kernel
theorem fentry : aentryOk μ fill fillIn [4] [2] 1 3 before head = true := by decide +kernel
theorem ffork : aforkOk μ fillIn 3 head 1 taken exit [] = true := by decide +kernel
theorem fturn : asegOk μ fillIn 19 taken back [2, 1, 0, 2, 3] = true := by decide +kernel
theorem fstep : astepOk μ fillIn [0] [3] 1 head back = true := by decide +kernel
theorem fexit : aexitOk fill fillIn 0 3 [4] [2] 1 before exit after = true := by decide +kernel
theorem flast : alastOk μ fill 30 after [7, 5, 7, 8] = true := by decide +kernel

theorem fillAt : bodyAt fillBodies 0 = some ⟨fillBody, [0], [3], [], none⟩ := rfl

/-- On every call the code returns what the kernel says: the loop's
    turns are the kernel's (`turns`), whatever number `cd 0` is. -/
theorem fillRun (cd : Call) :
    Returns cd fillBytes [den μ cd (loopsOf μ cd fillBodies) noEnv fillNodes 8] := by
  let L := loopsOf μ cd fillBodies
  let out : Outcome := .returns (fill.outs.map (den μ cd L env fillNodes))
  have hcap : env.cap 0 = den μ cd L env fillNodes 0 := (den_num μ cd L env fillNodes (r := 0) rfl).symm
  have h2 := new_ok fill_ok fnew rfl (fun _ => rfl) hcap (by rw [← hcap]; decide)
    (zero_ok fzero (astart_ok μ cd L env fillNodes))
  have h : Reaches cd fill.code ⟨0, [], fun _ => 0⟩ out :=
    aseg_to fill_ok (back_reaches cd fill.code out) fseg h2 fun _ hb =>
    aloop_leaves (Lb := loopsBelow μ cd fillBodies 0) (B := ⟨fillBody, [0], [3], [], none⟩)
      (X := fun _ => True) fillIn_ok (back_reaches cd fill.code out) (reqs := []) rfl rfl ffork
      (fun r σ _ ht go _ _ =>
        aseg_to fillIn_ok (back_reaches cd fill.code out) fturn ht fun m' hk => go m' Held.nil rfl hk)
      fstep (den μ cd L env fillNodes 3) _ _ (aentry_transfer fill_ok fillIn_ok fentry hb)
      (fun σ' r' m' hd hm' =>
        alast_sound fill_ok flast
          (aexit_at fill_ok fillIn_ok ((turnedOf_at μ cd fillAt _ _).trans hd) fexit hb hm'))
      (fun _ _ => trivial)
  have e : fill.outs.map (den μ cd L env fillNodes) = [den μ cd L noEnv fillNodes 8] :=
    outs_laid μ cd L 128 (fun _ => 4) fillNodes [8]
  show Reaches cd fillBytes ⟨0, [], fun _ => 0⟩ (.returns [den μ cd L noEnv fillNodes 8])
  rw [← e]
  exact h

/-- A turn that leaves the region holding the array it was given, and
    says the turn set an entry: the step is refused. -/
example : astepOk μ fillIn [0] [3] 1 head ⟨63, [.is 0, .pred 1, .len 1], [holds 1, zeroAt]⟩ = false := by
  decide +kernel

/-- A head that takes the turns left as they were, not one less. -/
example : astepOk μ fillIn [0] [3] 1 head ⟨63, [.is 0, .pos 1, .len 1], [holds 3, holds 1, zeroAt]⟩ = false := by
  decide +kernel

/-- A loop entered with the array's length said to be the count's word. -/
example : aentryOk μ fill fillIn [4] [2] 1 3 ⟨63, [.word 32, .word 0, .word 0], [holds 2, zeroAt]⟩ head = false := by
  decide +kernel

/-- A state after the loop that says the region holds the array the loop
    started from. -/
example : aexitOk fill fillIn 0 3 [4] [2] 1 before exit ⟨68, [.is 6, .lit 0, .len 5], [holds 2, zeroAt]⟩ = false := by
  decide +kernel

/-! ### An array copied from the call's data at once

As many entries as `cd 4` is zero or not, one or none: the words of the
call's data from 68 on; entry `cd 0` read. -/

def copyNodes : List Node := [
  Node.word 4,
  Node.op .iszero [0],
  Node.num 0,
  Node.anew 1 2,
  Node.num 68,
  Node.acopy 3 4,
  Node.word 0,
  Node.aget 5 6,
  Node.aget 3 6]

/-- The length, 32 times it, the offset 68, the region's start, one
    CALLDATACOPY; then the read as above, tested against the length. -/
def copyBytes : List Nat := [
  0x60, 0x04, 0x35, 0x15, 0x80, 0x60, 0x05, 0x1b, 0x60, 0x44, 0x60, 0x80, 0x37,
  0x5f, 0x35, 0x10,
  0x5f, 0x35, 0x60, 0x05, 0x1b, 0x60, 0x80, 0x01, 0x02, 0x51,
  0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]

def copyOf (code : List Nat) : Ctx :=
  ⟨Gen.ofList copyNodes, 9, (Gen.tableOf code).1, code.length, code, [7]⟩

abbrev cctx : Ctx := copyOf copyBytes

theorem cctx_ok : CtxOk copyNodes cctx := ⟨by decide +kernel, by decide +kernel⟩

def c2 : CState := ⟨0, [], [⟨.region 0 128, 0, .arr 3, 0⟩, Seg.word 0 (.lit 0)]⟩

theorem cnew : newOk cctx 0 128 3 1 s1 c2 = true := by decide +kernel
theorem clast : alastOk μ cctx 40 c2 [1, 1, 5, 6, 5, 6, 7] = true := by decide +kernel

/-- The regions: one, of as many words as the array has entries. -/
abbrev cenv (cd : Call) : Env := laid 128 fun _ => if cd 4 = 0 then 1 else 0

theorem ccap (cd : Call) : (cenv cd).cap 0 = den μ cd noLoops (cenv cd) copyNodes 1 := by
  rw [den_op μ cd noLoops (cenv cd) copyNodes (r := 1) rfl ⟨by decide, trivial⟩]
  show _ = Op.iszero.eval [den μ cd noLoops (cenv cd) copyNodes 0]
  rw [den_word μ cd noLoops (cenv cd) copyNodes (r := 0) rfl]
  rfl

/-- On every call the code returns what the kernel says: the entry of
    the words copied. -/
theorem copyRun (cd : Call) : Returns cd copyBytes [den μ cd noLoops noEnv copyNodes 7] := by
  have h1 := zero_ok zero (astart_ok μ cd noLoops (cenv cd) copyNodes)
  have hlt : den μ cd noLoops (cenv cd) copyNodes 1 < 2 ^ 32 := by
    rw [← ccap cd]
    show (if cd 4 = 0 then 1 else 0) < 2 ^ 32
    split <;> decide
  have h2 := new_ok cctx_ok cnew rfl (fun _ => rfl) (ccap cd) hlt h1
  have h := alast_sound cctx_ok clast h2
  have e : cctx.outs.map (den μ cd noLoops (cenv cd) copyNodes) = [den μ cd noLoops noEnv copyNodes 7] :=
    outs_laid μ cd noLoops 128 (fun _ => if cd 4 = 0 then 1 else 0) copyNodes [7]
  rw [e] at h
  exact h

/-- The check refuses the instruction at `pc`, and none before it. -/
def crefusedAt (c : Ctx) (pc : Nat) (w : List Nat) : Bool := refusedAt c pc 40 c2 w

/-- A copy from offset 100, 32 past where the node says: the CALLDATACOPY. -/
def late : List Nat := (copyBytes.set 9 0x64)

theorem late_ok : CtxOk copyNodes (copyOf late) := ⟨by decide +kernel, by decide +kernel⟩
theorem late_refused : crefusedAt (copyOf late) 12 [1, 1, 5] = true := by decide +kernel

/-- A copy of 32 times `cd 4` bytes, which is not the array's length:
    the CALLDATACOPY. -/
def wide : List Nat := [
  0x60, 0x04, 0x35, 0x15, 0x60, 0x04, 0x35, 0x60, 0x05, 0x1b, 0x60, 0x44, 0x60, 0x80, 0x37,
  0x5f, 0x5f, 0xf3]

theorem wide_ok : CtxOk copyNodes (copyOf wide) := ⟨by decide +kernel, by decide +kernel⟩
theorem wide_refused : crefusedAt (copyOf wide) 14 [1, 0, 5] = true := by decide +kernel

/-- A copy to offset 160, where no region starts: the CALLDATACOPY. -/
def aside : List Nat := (copyBytes.set 11 0xa0)

theorem aside_ok : CtxOk copyNodes (copyOf aside) := ⟨by decide +kernel, by decide +kernel⟩
theorem aside_refused : crefusedAt (copyOf aside) 12 [1, 1, 5] = true := by decide +kernel

/-- After the copy, a read said to be of the array of zeros the region
    held before it: the MLOAD. -/
theorem stale_refused : crefusedAt cctx 25 [1, 1, 5, 6, 5, 6, 8] = true := by decide +kernel

/-! The same code with its shift told as a size: 32 times the node array
3 was made as long as is the size of array 3, with no loop between, and
the copy takes a size of an array as long as the region's. -/

theorem clastSized : alastOk μ cctx 40 c2 [1, 3, 5, 6, 5, 6, 7] = true := by decide +kernel

theorem copyRunSized (cd : Call) : Returns cd copyBytes [den μ cd noLoops noEnv copyNodes 7] := by
  have h1 := zero_ok zero (astart_ok μ cd noLoops (cenv cd) copyNodes)
  have hlt : den μ cd noLoops (cenv cd) copyNodes 1 < 2 ^ 32 := by
    rw [← ccap cd]
    show (if cd 4 = 0 then 1 else 0) < 2 ^ 32
    split <;> decide
  have h2 := new_ok cctx_ok cnew rfl (fun _ => rfl) (ccap cd) hlt h1
  have h := alast_sound cctx_ok clastSized h2
  have e : cctx.outs.map (den μ cd noLoops (cenv cd) copyNodes) = [den μ cd noLoops noEnv copyNodes 7] :=
    outs_laid μ cd noLoops 128 (fun _ => if cd 4 = 0 then 1 else 0) copyNodes [7]
  rw [e] at h
  exact h

/-- The shift said to be the size of a node that is no array: the SHL. -/
theorem unsized_refused : crefusedAt cctx 7 [1, 6] = true := by decide +kernel

/-- 32 times `cd 4`, which array 3 was not made as long as, said to be
    its size: the SHL. -/
theorem missized_refused : crefusedAt (copyOf wide) 9 [1, 3] = true := by decide +kernel

/-- info: 'Adder.Kernel.RegionTest.copyRunSized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms copyRunSized

/-- info: 'Adder.Kernel.RegionTest.copyRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms copyRun

/-- info: 'Adder.Kernel.RegionTest.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run

/-- info: 'Adder.Kernel.RegionTest.fillRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fillRun

-- The second store reuses an entry computed before the first store.
-- Its witness must still update the current version of the array.
private def storePair (version region : Nat) (bounds : List (Nat × Nat)) : Bool :=
  let c := Gen.bare [.num 2,.num 0,.anew 0 1,.num 1,.word 4,.aset 2 1 4,.aset version 3 4]
  let start : CState := ⟨0,[.entry 0 1,.is 4,.entry region 3,.is 4],[holds 2]⟩
  match farr μ c bounds .mstore 1 start [5,4,6,4] with
  | some (s,w) => (farr μ c bounds .mstore 2 s w).isSome
  | none => false

example : storePair 5 0 [(1,2),(3,2)] = true := by decide +kernel
example : storePair 2 0 [(1,2),(3,2)] = false := by decide +kernel
example : storePair 5 1 [(1,2),(3,2)] = false := by decide +kernel
example : storePair 5 0 [(1,2)] = false := by decide +kernel

def direct (base x : Nat) (tag : Tag) :=
  litEntryOk (Gen.bare [.num 3, .word 4]) 1 base x ⟨4,[.lit 352],[]⟩ ⟨4,[tag],[]⟩

example : direct 256 0 (.entry 1 0) = true := by decide +kernel
example : direct 224 0 (.entry 1 0) = false := by decide +kernel
example : direct 256 1 (.entry 1 1) = false := by decide +kernel
example : direct 256 0 (.entry 0 0) = false := by decide +kernel
example : direct 256 0 (.entry 1 1) = false := by decide +kernel

/-- A two-word region can take exactly 64 bytes. Rounding the byte
    count down or checking only its alignment would accept a wrong copy. -/
def fixed : Ctx := Gen.bare [.num 2, .num 0, .anew 0 1, .num 4, .acopy 2 3]

def fixedAt (n : Nat) : CState :=
  ⟨0, [.addr 0, .lit 4, .lit n], [⟨.region 0 128, 0, .arr 2, 0⟩, Seg.word 0 (.lit 0)]⟩

example : (carr μ fixed .cdcopy 1 (fixedAt 64) [4]).isSome = true := by decide +kernel
example : (carr μ fixed .cdcopy 1 (fixedAt 63) [4]).isSome = false := by decide +kernel
example : (carr μ fixed .cdcopy 1 (fixedAt 65) [4]).isSome = false := by decide +kernel
example : (carr μ fixed .cdcopy 1 (fixedAt 96) [4]).isSome = false := by decide +kernel

end

-- A local scalar call leaves the caller's hidden word below its argument.
private def scalarEntry (args : List Nat) (tags : List Tag) :=
  aenterOk μ (Gen.bare [.word 0, .word 32]) (Gen.bare [.wvar 0]) args []
    ⟨7, [.lit 9, .is 0, .lit 128], []⟩ ⟨7, tags, []⟩

example : scalarEntry [0] [.lit 9, .is 0, .kept 2] = true := by decide +kernel
example : scalarEntry [1] [.lit 9, .is 0, .kept 2] = false := by decide +kernel
example : scalarEntry [0] [.lit 9, .is 0] = false := by decide +kernel
example : scalarEntry [0] [.lit 9, .is 0, .kept 1] = false := by decide +kernel

private def modOperands (args : List Nat) :=
  let c := Gen.bare [.word 0, .word 32, .word 64, .op .mulmod [0,1,2]]
  (cword μ c .mulmod 1 ⟨0, args.map Tag.is, []⟩ [3]).isSome

example : modOperands [1,0,2] = true := by decide +kernel
example : modOperands [2,1,0] = false := by decide +kernel
example : modOperands [0,0,2] = false := by decide +kernel

private def deepSwap (depth : Nat) : Bool :=
  match cexec μ fixed (.swap depth) 1 ⟨0, (List.range 12).reverse.map Tag.lit, []⟩ [] with
  | .next t _ => t.tags == ([0,10,9,8,7,6,5,4,3,2,1,11].map Tag.lit)
  | _ => false

example : deepSwap 11 = true := by decide +kernel
example : deepSwap 10 = false := by decide +kernel
example : deepSwap 12 = false := by decide +kernel

-- A newer write clips the run even when it starts strictly inside a cut.
private def firstWord := Seg.word 0 (.is 0)
private def cutOk (w : Seg) (n : Nat := 32) :=
  checkBytes μ fixed none [w, firstWord] 0 0 0 n

example : cutOk ⟨.lit 10, 7, .is 0, 10⟩ = true := by decide +kernel
example : cutOk ⟨.lit 10, 7, .is 0, 9⟩ = false := by decide +kernel
example : cutOk ⟨.when 1 1 16, 1, .is 0, 16⟩ = false := by decide +kernel
example : cutOk ⟨.past 0 0 16, 1, .is 0, 16⟩ = false := by decide +kernel
example : cutOk ⟨.gone 16, 1, .is 0, 16⟩ 16 = true := by decide +kernel
example : cutOk ⟨.gone 16, 1, .is 0, 16⟩ 17 = false := by decide +kernel
example : compact 1 [firstWord, Seg.word 1 (.is 1), ⟨.lit 4, 28, .is 2, 0⟩, firstWord] =
    [firstWord, Seg.word 1 (.is 1)] := by decide +kernel
example : writesIn [(32,32)] [] ⟨0,[],[firstWord]⟩ ⟨1,[],[Seg.word 0 (.is 2)]⟩ = false := by decide +kernel

end Adder.Kernel.RegionTest

/-- info: 'Adder.Kernel.floop_layout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.floop_layout

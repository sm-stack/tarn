import Adder.Prelude
import Adder.Surface.PreludeSpans

namespace Adder.PreludeTest

example : wclz 0 = 256 := by decide +kernel
example : wclz 1 = 255 := by decide +kernel
example : wclz (2^255) = 0 := by decide +kernel
example : wclz (W-1) = 0 := by decide +kernel
example : wclz W = 256 := by decide +kernel
example : wclz (W+2) = 254 := by decide +kernel

-- Keccak domain padding shares a byte at 135 and adds a block at 136.
#guard ABI.keccak256 (List.replicate 135 0) ==
  0x29e3704feeca7fb9ba229f0fa04d9b36449cf3ad6e1d85d9cfff3a10df9abc3e
#guard ABI.keccak256 (List.replicate 136 0) ==
  0x3a5912a7c5faa06ee4fe906253e339467a9ce87d533c65be3c15cb231cdb25f9
#guard (ABI.route "add(uint256 a, uint256 b)(uint256)").toOption == some (0x771602f7, 2, #[])
#guard (ABI.route "f(uint256[2],bytes,bytes32[])").toOption.map Prod.snd == some (4, #[2,3])

-- The actual word flags emitted by require!, starting with no bound.
example : (learnB (.eq (.op2 .lt (.var 0) (.num 8)) (.num 0)) .nil 1).get 0 =
    some 7 := by decide +kernel
example : (learnB (.eq (.op1 .iszero (.op2 .lt (.num 8) (.var 0))) (.num 0)) .nil 1).get 0 =
    some 8 := by decide +kernel
example : (learnB (.eq (.op2 .lt (.var 0) (.num 8)) (.num 1)) .nil 1).get 0 =
    none := by decide +kernel
example : hi2 .or (some W) (some 1) = none := rfl
example : hi2 .xor none (some 1) = none := rfl
example : hi2 .mod none (some 7) = some 7 := rfl
example : hi2 .byte none none = some 255 := rfl
example : hi2 .slt none none = some 1 := rfl
example : hi1 .not = some (W - 1) := rfl

-- Only one of two word results fits. Neither a call nor a join may
-- transfer that fact to its sibling, or from only one branch.
private def pairBody (first : E) : Ap := .ret [.w first, .w (.num W)]
private def allocate (i : Nat) : Ap :=
  .arr 2 (.anew (.var i) (.num 0)) (.ret [.w (.num 0)])
private def viaCall (i : Nat) := Ap.checked [([], pairBody (.num 2))]
  (.call 0 [] [false, false] 0 (allocate i))
private def viaJoin (other : Nat) (i : Nat) := Ap.checked []
  (.join (.lt (.arg 0) (.num 1)) (pairBody (.num 2)) (pairBody (.num other))
    [false, false] 0 (allocate i))
example : viaCall 0 = true := by decide +kernel
example : viaCall 1 = false := by decide +kernel
example : viaJoin 3 0 = true := by decide +kernel
example : viaJoin 3 1 = false := by decide +kernel
example : viaJoin W 0 = false := by decide +kernel

-- A loop with a requirement is legal at the top, but not under a join.
private def checkingLoop : Ap :=
  .loop (.num 2) [false] [.w (.num 0)] [] false []
    (.req false (.eq (.var 0) (.num 1)) [] [] (.ret [.w (.num 0), .w (.var 0)]))
    0 (.ret [.w (.var 0)])
private def branchedLoop : Ap :=
  .join (.lt (.arg 0) (.num 1)) checkingLoop (.ret [.w (.num 0)])
    [false] 0 (.ret [.w (.var 0)])
#guard Ap.checked [] checkingLoop
#guard !(Ap.checked [] branchedLoop)
#guard (Read.explainApFailure [] branchedLoop).contains "still has a guarded failure after scheduling"

open Adder.Prelude

error! BadLength()
example : BadLength = 0x5aed9cff := rfl
example (a : List Nat) (i : Nat) (h : LT.lt i a.length) : a[i] = a[i]'h := rfl
example (a : ByteArray) (i : Nat) (h : LT.lt i a.size) : a[i] = a[i]'h := rfl
example (a : Array Nat) (i : Nat) : a[i] = a[i]! := rfl
example (i : Nat) : (zeros 3)[i] = (zeros 3)[i]! := rfl

def update (cd : Call) : May (List Word) := kernel_do
  let n := arg0 cd
  require! n < 4096
  let mut a := zeros n
  a[0] := 3
  return [a.size]

plain_kernel update

def operators (x y : Word) : List Word :=
  [x != y, x <= y, x > y, x >= y, x / y, x % y,
   if x != y then 1 else 0, if x <= y then 1 else 0,
   if x > y then 1 else 0, if x >= y then 1 else 0]

plain_kernel operators

example : operators 5 2 = [1,0,1,1,2,1,1,0,1,1] := by decide +kernel
example : operators 0 0 = [0,1,0,1,0,0,0,1,0,1] := by decide +kernel

def decode (cd : Call) : May (List Word) := kernel_do
  let (off, n) ← abiBytes cd 0
  require! n <= 256
  return [keccakBytes cd (calldataSlice cd off n)]

def routed (cd : Call) : May (List Word) :=
  dispatchMay! cd [
    ("digest(bytes,bytes32)(bytes32)", decode cd),
    ("add(uint256,uint256)(uint256)", (do return [arg0 cd + arg1 cd]))]

plain_kernel routed

/-- info: 'Adder.PreludeTest.routed.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms routed.outcome

def flags (x y : U256) : List Word :=
  [x + y * x - 1, x < y, x == y, x &&& y, x ||| y, x ^^^ y, x <<< 1, y >>> 2]

plain_kernel flags

example : flags 2 5 = [11, 1, 0, 0, 7, 7, 4, 1] := by decide +kernel
example : (0 - 1) = Nat.sub (2 ^ 256) 1 := by decide +kernel

def scan (cd : Call) : May (List Word) := kernel_do
  require! matchSelector cd 0x11223344 2
  let n := arg0 cd
  if n ≥ 8 then throw []
  let mut a := Array.replicate n 0
  for i in [0:n] do
    let x := arg1 cd
    a := a.set! i (x * 2 + (x &&& 1))
  return [a[0]!]

plain_kernel scan

def digest (cd : Call) : May (List Word) := kernel_do
  return [keccakBytes cd (calldataSlice cd 4 (arg0 cd &&& 31))]

plain_kernel digest

def router (cd : Call) : Outcome :=
  dispatch! cd [
    (0x771602f7, 2, [arg0 cd + arg1 cd]),
    (0xc8a4ac9c, 2, [arg0 cd * arg1 cd])]

plain_kernel router

-- Single routes retain the original matchSelector term, including its
-- head check. The zero-arity first arm still needs four selector bytes.
example (cd : Call) : dispatch! cd [(1, 0, [7])] =
    ensure (matchSelector cd 1 0) (.returns [7]) := rfl
example (cd : Call) : (dispatchMay! cd [(1, 0, pure [7])] : May (List Nat)) =
    (if matchSelector cd 1 0 ≠ 0 then pure [7] else throw []) := rfl

private def twoRoutes (cd : Call) : May (List Nat) :=
  dispatchMay! cd [(1, 0, pure [7]), (2, 1, throw [8])]

example (cd : Call) : twoRoutes cd =
    (if matchSelector cd 1 0 ≠ 0 then pure [7]
     else if matchSelector cd 2 1 ≠ 0 then throw [8] else throw []) := by
  by_cases a : cd 0 >>> 224 = 1 <;> by_cases b : cd 0 >>> 224 = 2 <;>
    by_cases v : callValue cd = 0 <;> by_cases s : LT.lt (dataSize cd) 4 <;>
    by_cases t : LT.lt (dataSize cd) 36 <;>
    first | omega | simp [twoRoutes, matchSelector, Prelude.selector, weq, wiszero, wlt, wand, a, b, v, s, t]

example (cd : Call) (h : callValue cd ≠ 0 ∨ LT.lt (dataSize cd) 4) :
    twoRoutes cd = .error [] := by
  rcases h with v | s
  · simp [twoRoutes, wiszero, v, wand]
    rfl
  · simp [twoRoutes, wiszero, wlt, wand, s]
    rfl

def testEarly (cd : Call) : May (List Word) := kernel_do
  let n := arg0 cd
  if n == 0 then return [7]
  return [n + 2]

plain_kernel testEarly

def testFill (cd : Call) : May (List Word) := kernel_do
  let n := arg0 cd
  require! n < 8
  let a := Array.fill n 5
  if n == 0 then return [7]
  return [a[1]!]

plain_kernel testFill

/-- info: 'Adder.PreludeTest.scan.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scan.outcome

structure Pair where
  x : Word
  y : Nat

def checkedPair (p : Pair) : May Pair := kernel_do
  require! p.x < 10
  return {p with x := p.x + p.y}

plain_kernel checkedPair

@[plain_fn] def small (x : Word) : May Word := kernel_do
  require! x < 5
  return x

def withRecord (cd : Call) : May (List Word) := kernel_do
  let mut s : Pair := ⟨0, 1⟩
  for i in [1:arg0 cd] do
    let x ← small i
    s := { x := s.x + x, y := s.y + 1 }
  return [s.x, s.y]

def withTuple (cd : Call) : May (List Word) := kernel_do
  let mut s := (0, 1)
  for i in [1:arg0 cd] do
    let x ← small i
    s := (s.1 + x, s.2 + 1)
  return [s.1, s.2]

plain_kernel withRecord
plain_kernel withTuple

-- No record allocation or projection survives in the compiled program.
example : withRecord.raw = withTuple.raw := rfl

/-- info: 'Adder.PreludeTest.withRecord.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms withRecord.outcome

end Adder.PreludeTest

-- Importing the Prelude alone must preserve Nat subtraction.
example : (0 : Nat) - 1 = 0 := rfl
example : (true && !false || false) = true := rfl

namespace Adder.PreludeTest
section
open Adder.Prelude

example (b : Bool) : (if !b then 1 else 0) = (if b then 0 else 1) := by cases b <;> rfl
example (b : Bool) : (b && !b) = false := by cases b <;> rfl
example (x : Word) : (0 && x : Word) = 0 := rfl
example (x : Word) : (7 || x : Word) = 1 := rfl

def logicalFlags (x y : Word) : List Word :=
  [!x, x && y, x || y, if x && !y then 42 else 7, x < 3 && y <= 9 || x == 8]

plain_kernel logicalFlags

example : logicalFlags 0 0 = [1,0,0,7,1] := by decide +kernel
example : logicalFlags 0 11 = [1,0,1,7,0] := by decide +kernel
example : logicalFlags 8 0 = [0,0,1,42,1] := by decide +kernel
example : logicalFlags 2 4 = [0,1,1,7,1] := by decide +kernel

def checkedFlags (x y : Word) : May (List Word) := kernel_do
  requireErr! (x < 8 && y <= 8), 0xdeadbeef
  require! x || y
  return [HMul.hMul x y]

plain_kernel checkedFlags

def packed (cd : Call) : May (List Word) := kernel_do
  let (a,b,c,d,e) ← readExact! cd 4 [u32, u32, u64, u128, bytes32]
  return [a,b,c,d,e]

def manual (cd : Call) : May (List Word) := kernel_do
  if dataSize cd ≠ 68 then throw []
  return [cd 4 >>> 224, cd 8 >>> 224, cd 12 >>> 192, cd 20 >>> 128, cd 36]

plain_kernel packed
plain_kernel manual

example : packed.body = manual.body := rfl

theorem packed_wrong_length (cd : Call) (h : dataSize cd ≠ 68) : packed cd = .error [] := by
  unfold packed
  rw [Cursor.requireEnd_revert _ _ h]
  rfl

def variableLayout (cd : Call) : May (List Word) := kernel_do
  let pos := Cursor.afterSelector
  let (n,pos) ← Cursor.u32 cd pos
  let ((off,len),pos) ← Cursor.takeBytes cd pos n 32
  let (w,pos) ← Cursor.readWord cd pos
  let ((base,k),pos) ← Cursor.takeWords cd pos w 4
  Cursor.requireEnd cd pos
  return [off,len,base,k]

plain_kernel variableLayout

def sequential (cd : Call) : May (List Word) := kernel_do
  let pos ← Cursor.skip cd 0 4
  let (a,pos) ← Cursor.u64 cd pos
  let (b,pos) ← Cursor.u128 cd pos
  let (c,pos) ← Cursor.bytes32 cd pos
  let (d,pos) ← Cursor.u256 cd pos
  let room ← Cursor.remaining cd pos
  Cursor.requireEnd cd pos
  return [a,b,c,d,room]

plain_kernel sequential

private def blank (size : Word) : Call := ⟨fun _ => 0, size, 0, {hash := fun _ => 0}⟩

example : Cursor.remaining (blank 3) 4 = .error [] := rfl
example : Cursor.remaining (blank 7) 4 = .ok 3 := rfl
example : Cursor.skip (blank 7) 4 (W - 1) = .error [] := rfl
example : Cursor.takeBytes (blank 10) 4 6 6 = .ok ((4,6),10) := rfl
example : Cursor.takeBytes (blank 10) 4 6 5 = .error [] := rfl
example : Cursor.takeWords (blank 68) 4 2 2 = .ok ((4,2),68) := rfl
example : Cursor.takeWords (blank 67) 4 2 2 = .error [] := rfl
example : Cursor.takeWords (blank 68) 4 2 1 = .error [] := rfl
example : Cursor.takeWords (blank 4) 4 (2^251) (2^251) = .error [] := rfl

end

example : checkedFlags 7 8 = .ok [56] := rfl
example : checkedFlags 0 0 = .error [] := rfl
example : checkedFlags 8 8 = .error [222,173,190,239] := rfl
example : checkedFlags 1 9 = .error [222,173,190,239] := rfl
example : packed (blank 67) = .error [] := rfl
example : packed (blank 69) = .error [] := rfl
set_option maxRecDepth 4096 in
example : variableLayout (blank 40) = .ok [8,0,40,0] := rfl
set_option maxRecDepth 4096 in
example : variableLayout (blank 41) = .error [] := rfl
example : sequential (blank 92) = .ok [0,0,0,0,0] := rfl
example : sequential (blank 91) = .error [] := rfl

open Lean in
run_cmd do
  for n in [``Cursor.requireEnd_iff, ``Cursor.requireEnd_revert, ``packed_wrong_length,
            ``logicalFlags.denote, ``checkedFlags.outcome, ``packed.outcome, ``manual.outcome,
            ``variableLayout.outcome, ``sequential.outcome] do
    for dep in ← collectAxioms n do
      unless dep == ``propext || dep == ``Quot.sound do throwError "{n} depends on {dep}"

section
open Adder.Prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def readBytes (cd : Call) : May (List Word) := kernel_do
  let (start, len) ← abiBytes cd 0
  let bs : BytesSlice := ⟨start, len⟩
  return [bs.keccak cd, bs.byteAt cd 0, bs.wordAt cd 1]
plain_kernel readBytes

def predicates (cd : Call) (n : Word) : List Word :=
  let xs : ArraySlice := ⟨36,n⟩
  [xs.get cd 2, xs.all cd (fun x => x < 10), xs.any cd (fun x => x == 2)]
plain_kernel predicates

def widths (cd : Call) : May (List Word) := kernel_do
  let x : PackedSlice := ⟨.u16,0⟩
  let y : PackedSlice := ⟨.u32,1⟩
  let result ← PackedBuf.init .u32 2 (fun i => Fp.add 65537 (x.get cd i) (y.get cd i))
  return returnWords! 2 result
plain_kernel widths

def shortZip (seed : Word) : May (List Word) := kernel_do
  let a := Array.tabulate 5 (fun i => seed + i)
  let b := Array.tabulate 3 (fun i => seed * i)
  return returnWords! 3 (Array.zipWith (fun x y => x + y) a b)
plain_kernel shortZip

def selected (a b : Word) : Word := if b < a then b else a
def direct (a b : Word) : Word := choose (b < a) b a
def ordered (cd : Call) (a b : Word) : Word :=
  if b < a then keccak cd [b,a] else keccak cd [a,b]
def orderedInputs (cd : Call) (a b : Word) : Word :=
  keccak cd [if b < a then b else a, if b < a then a else b]
def byHand (cd : Call) (a b : Word) : Word :=
  let flag : Word := b < a
  keccak cd [choose flag b a, choose flag a b]

plain_kernel selected
plain_kernel direct
plain_kernel ordered
plain_kernel orderedInputs
plain_kernel byHand

example : selected.expr = direct.expr := rfl
example : ordered.expr = byHand.expr := rfl
example : shortZip 2 = .ok [2,5,8] := by
  simp only [shortZip, Core.rangePure]
  rfl
example : predicates (blank 0) 0 = [0,1,0] := rfl
example : predicates (blank 0) 2 = [0,1,0] := rfl
example : Array.all #[2,4] (fun x => x) = 1 := by
  simp only [Core.rangePure]
  rfl
example : Array.any #[0,2] (fun x => x) = 1 := by
  simp only [Core.rangePure]
  rfl
example : returnWords! 0 (zeros 0) = [] := rfl
example : Fp.mul 7 3 5 = 1 := rfl
example : Fp.madd 7 3 5 2 = 3 := rfl

end

end Adder.PreludeTest

open scoped Adder.Surface.Unchecked

namespace SurfaceTest
set_option maxRecDepth 8192
open Adder.Surface
def flags (x y : U256) : May Bool := kernel_do
  let valid : Bool := x < y && y >= 1 && x != 0
  if !valid || x == y then throw []
  return valid && (x <= y || x > 3)
plain_kernel flags
def shifts (x : U256) : May U256 := kernel_do
  return ((x + 1) <<< 3) >>> (2 : Nat)
plain_kernel shifts
def literal [CallCtx] (seed : U256) : May U256 := kernel_do
  let mut n := seed
  for i in [0:821] do
    n := n + byteAt i
  return n
plain_kernel literal
def hashes [CallCtx] (x : U256) : May Bytes32 := kernel_do
  return keccakWords [wordAt 4, x, calldataSize]
plain_kernel hashes
#guard literal.kernel.bodies.length == 1
def addresses (a b : Address) : May Bool := kernel_do
  let c := ((a + 1) * 2 - b) / 3 % 4
  return c <= b && (a != 0 || !(b >= c))
plain_kernel addresses
error! Denied(uint256 index, bytes32 got)
def denial (x : U256) (h : Bytes32) : May U256 := kernel_do
  if x == 1 then revert! Denied x h
  return x
plain_kernel denial
error! EmptyInput()
def emptyGuard (x : U256) : May U256 := kernel_do
  require! x > 0, EmptyInput
  return x
plain_kernel emptyGuard
def literal512 [CallCtx] (seed : U256) : May U256 := kernel_do
  let mut n := seed
  for i in [0:512] do
    n := n + byteAt i
  return n
plain_kernel literal512
#guard literal512.kernel.bodies.length == 1

def unconditional (x : U256) (h : Bytes32) : May U256 := kernel_do
  revert! Denied x h
plain_kernel unconditional
def slices [CallCtx] (i : Nat) : May Bytes32 := kernel_do
  let x : BytesSlice := ⟨i, 32⟩
  let y ← x.slice 1 2
  return keccakWord (y.wordAt 0 + y.byteAt 0 + callValue)
plain_kernel slices
end SurfaceTest

namespace ContextFrames
open Adder.Surface
open scoped Adder.Surface.WordOps
set_option adder.scalarFrames true

structure Span where
  start : Nat
  stop : Nat

@[plain_fn] def checkedSpan [CallCtx] (pos : Nat) : May Span := kernel_do
  let stop := pos + (byteAt pos).val
  require! pos < stop && stop <= calldataSize.val
  return ⟨pos, stop⟩

def sum [CallCtx] : May (List Nat) := kernel_do
  let span ← checkedSpan 0
  let mut total := 0
  for i in [0:64] do
    let pos := span.start + i
    total := total + (if pos < span.stop then (byteAt pos).val else 0)
  return [total]

plain_kernel sum
#guard sum.fns.length == 1
end ContextFrames

namespace PackedTest
open Adder.Surface

def arithmetic (x y z : U256) : May U256 := kernel_do
  return bitNot (mulmod x y z) + clz x
plain_kernel arithmetic
example : mulmod (5 : U256) 4 0 = 0 := by decide +kernel
example : (bitNot (0 : U256)).val = 2^256 - 1 := by decide +kernel

open scoped Adder.Surface.WordOps

def packed [CallCtx] (x : Nat) : May (List Nat) := kernel_do
  let words := Id.run kernel_do
    let mut xs : Array Nat := #[]
    for i in [0:3] do
      xs := xs.push (x + i)
    return xs
  return [keccakPrefixArray [(x,1,5),(7,31,1)] words 0 18]
plain_kernel packed
example [CallCtx] (x : Nat) : packed x =
    .ok [keccakPacked [(x,1,5),(7,31,1),(x+0,0,18),(x+1,0,18),(x+2,0,18)]] := by
  unfold packed Id.run
  simp only [Adder.Core.rangePure, Adder.Read.idBind, Adder.Read.pureId]
  rfl

def slices [CallCtx] (x : Nat) : May (List Nat) := kernel_do
  let mut a := Array.replicate 4 0
  for i in [0:4] do
    a := a.set! i (x+i)
  return [keccakPrefixRange [(x,0,32)] a 1 2 14 18, keccakPrefixSlice x ⟨4,x &&& 63⟩]
plain_kernel slices

def chain [CallCtx] (x : Nat) : Nat :=
  foldRange 0 (15 - (x &&& 15)) x fun i h => keccakPacked [(i,31,1),(h,0,18)]

def endpoint [CallCtx] (x : Nat) : May (List Nat) := kernel_do
  return [chain x]
plain_kernel endpoint
#guard endpoint.kernel.bodies.length == 0

def validation [CallCtx] : May (List Nat) := kernel_do
  for i in [0:4] do
    require! loadWord (i*32) != 0
  let mut a := Array.replicate 4 0
  for i in [0:4] do
    let n := loadWord (i*32)
    require! n < 16
    a := a.set! i n
  return [a[0]!]
plain_kernel validation
#guard validation.kernel.bodies.length == 2
end PackedTest


namespace SurfaceExamples
open Adder.Surface

def arithmetic (x y : U256) : View U256 := adder_do
  require! x < y && x <= 255 && x != 0
  let z := ((x + 1 - y) * 3 / 2) % 11
  return (((z <<< 1) >>> 1) &&& 15) ||| (y ^^^ 42)

plain_kernel arithmetic

def mixed (x : Bytes32) (a : Address) : View Bytes32 := adder_do
  require! a != 0 && x == 0
  let parts := mapRange 2 fun _ => x.high18
  keccak (a, x, Bytes8.zero, Bytes7.ofU32 3, parts)

plain_kernel mixed

def count : View (List Nat) := adder_do
  let xs ← View.mapRange 4 fun i => View.byteAt i
  let mut n := 0
  for i in [0:4] do
    require! xs[i]! < 128
    n := Adder.wadd n xs[i]!
  return [n]

plain_kernel count

#guard foldRange 2 5 1 (fun i n => n+i) == 10
#guard mapRange 3 (fun i => i*i) == #[0,1,4]

def lookup : View (List Nat) := adder_do
  let x ← View.byteAt 1
  let a := mapRange 4 fun i => Adder.wadd i x
  return [a[2]!, foldRange 0 4 0 fun i s => Adder.wadd s i]
plain_kernel lookup

def hashSlice : View Bytes32 := adder_do
  let s : BytesSlice := ⟨4,22⟩
  let a ← s.readBytes18 0
  let b ← s.readBytes4 18
  keccak (a,b,(7 : _root_.UInt8))
plain_kernel hashSlice
example (cd : Call) : (View.fail [42] : View Nat) cd = .error [42] := rfl

example (a : Address) (x : Bytes32) (step : Nat) :
    KeccakPart.parts (a, x, x.high18, Bytes8.zero, Bytes7.ofU32 2,
      Adder.Surface.UInt8.ofNat step, #[x.high18, x.high18]) =
    [(a.val,12,20), (x.val,0,32), (x.val,0,18), (0,0,8), (Adder.wshl 224 2,0,7),
      (step,31,1), (x.val,0,18), (x.val,0,18)] := rfl

end SurfaceExamples

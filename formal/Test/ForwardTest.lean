import Tarn.Prelude


namespace Tarn.ForwardTest
open Tarn.Surface
open Tarn.Surface.Pure

/-- error: tarn_do requires a Pure return type; low-level May/Id kernels use kernel_do -/
#guard_msgs in
def noMay : May Nat := tarn_do
  return 0

/-- error: tarn_leaf is reserved for the Tarn library -/
#guard_msgs in
@[tarn_leaf] def opaqueHelper (n : Nat) := Nat.succ n

/-- error: tarn_do requires a Pure return type; low-level May/Id kernels use kernel_do -/
#guard_msgs in
def noId : Id Nat := tarn_do return 0

/-- error: tarn_do requires a Pure return type; low-level May/Id kernels use kernel_do -/
#guard_msgs in
def noExcept : Except (List Nat) Nat := tarn_do return 0

/-- error: kernel_do requires a May, Id or Except return type -/
#guard_msgs in
def noUncheckedView : Pure Nat := kernel_do
  return 0

/-- error: tarn_do: non-linear array alias, use indexing or update the original array -/
#guard_msgs in
def parameterAlias (a : Array Nat) : Pure Nat := tarn_do
  let mut buf := a
  buf[0] := 1
  return ← a[0]

/--
@ +3:11...12
error: tarn_do: non-linear array alias, use indexing or update the original array
-/
#guard_msgs (positions := true) in
def alias : Pure Nat := tarn_do
  let mut a := Array.replicate 3 (0 : Nat)
  let b := a
  a[0] := 1
  return ← b[0]

/-- error: Variable `n` cannot be mutated. Only variables declared using `let mut` can be mutated.
      If you did not intend to mutate but define `n`, consider using `let n` instead -/
#guard_msgs in
def immutable (n : Nat) : Pure Nat := tarn_do
  let n := n
  n := 1
  return n

/-- error: Tarn: unbounded loops are unsupported, use a bounded for loop -/
#guard_msgs in
def noWhile (n : Nat) : Pure Nat := tarn_do
  while n > 0 do
    break
  return n

/-- error: Tarn: try is unsupported, reverts must propagate -/
#guard_msgs in
def noTry (n : Nat) : Pure Nat := tarn_do
  try
    return n
  catch _ =>
    return 0

/-- error: tarn_do: return inside a loop is unsupported, use break -/
#guard_msgs in
def noReturn (n : Nat) : Pure Nat := tarn_do
  for i in [0:n] do
    return i
  return 0

/-- error: tarn_do: unsupported pure helper 'Nat.succ' -/
#guard_msgs in
def noHelper (n : Nat) : Pure Nat := tarn_do
  return Nat.succ n

def sum (n : Nat) := List.foldl Nat.add n [1, 2]
def outer (n : Nat) := wadd (sum n) 1

/-- error: tarn_do: 'Tarn.ForwardTest.outer' → 'Tarn.ForwardTest.sum' uses unsupported pure helper 'List.foldl' -/
#guard_msgs in
def noFold (n : Nat) : Pure Nat := tarn_do
  return outer n

opaque hidden (n : Nat) : Nat := n

def throughOpaque (n : Nat) := hidden n

/-- error: tarn_do: 'Tarn.ForwardTest.throughOpaque' uses unsupported pure helper 'Tarn.ForwardTest.hidden' -/
#guard_msgs in
def noOpaque (n : Nat) : Pure Nat := tarn_do
  return throughOpaque n

partial def partialHelper (n : Nat) : Nat := partialHelper n

/-- error: tarn_do: unsupported pure helper 'Tarn.ForwardTest.partialHelper' -/
#guard_msgs in
def noPartial (n : Nat) : Pure Nat := tarn_do
  return partialHelper n

noncomputable def byRecursor (n : Nat) := Nat.rec (motive := fun _ => Nat) 0 (fun _ x => x) n

/-- error: tarn_do: 'Tarn.ForwardTest.byRecursor' uses unsupported pure helper 'Nat.rec' -/
#guard_msgs in
def noRecursor (n : Nat) : Pure Nat := tarn_do
  return byRecursor n

abbrev badConstant : Nat := Nat.succ 0

/-- error: tarn_do: 'Tarn.ForwardTest.badConstant' uses unsupported pure helper 'Nat.succ' -/
#guard_msgs in
def noAbbrevBypass : Pure Nat := tarn_do
  return badConstant

structure Payload where
  value : Nat

def badRecord (n : Nat) : Payload := ⟨Nat.succ n⟩

/-- error: tarn_do: 'Tarn.ForwardTest.badRecord' uses unsupported pure helper 'Nat.succ' -/
#guard_msgs in
def noRecordBypass (n : Nat) : Pure Nat := tarn_do
  return (badRecord n).value

def shared (n : Nat) := wadd n 1
def left (n : Nat) := wmul (shared n) 2
def right (n : Nat) := shared n

-- Only a cache hit can check the second path with two units of fuel.
#guard_msgs in
run_meta do
  let env ← Lean.getEnv
  let (_, seen) ← (Forward.checkHelper env ``left [] 64).run {}
  unless seen.contains ``shared do throwError "missing shared helper"
  (Forward.checkHelper env ``right [] 2).run' seen

def diamond (n : Nat) : Pure Nat := tarn_do
  return wadd (left n) (right n)
plain_kernel diamond

def shadow (n : Nat) : Pure Nat := tarn_do
  let mut z := 0
  for i in [0:n] do
    z := i
    let mut inner := 10
    inner := Tarn.wadd inner 1
  return z

def word (x : Surface.Word) : Pure Surface.Word := tarn_do
  let v ← x + 1
  return v

def math (x : Nat) : Pure Nat := tarn_do
  let n ← x + 1
  return n + 1

def wrap (x : U256) : Pure U256 := tarn_do
  let n ← unchecked do return x + 1
  return n

def lazyAnd (x : Bool) : Pure Bool := tarn_do
  if x then revert! (panicPayload 17) else return false

def lazyOr (x : Bool) : Pure Bool := tarn_do
  if x then return true else revert! (panicPayload 17)

def lazyIf (x : Bool) : Pure Nat := tarn_do
  if x then revert! (panicPayload 17) else return 3

def checkedIf (x : U256) : Pure U256 := tarn_do
  let y ← if x == 0 then x + 1 else x / (← Tarn.Core.fail [7])
  return y

def checkA (x : Nat) : Pure Nat := tarn_do
  require! x == 1, [10]
  return 11

def checkB (x : Nat) : Pure Nat := tarn_do
  require! x == 2, [20]
  return 22

def discardChoice (strict : Bool) (x : Nat) : Pure Nat := tarn_do
  let _ ← if strict then checkA x else checkB x
  return 7

def bindChoice (cond : Bool) (x : Nat) : Pure Nat := tarn_do
  let y ← if cond then checkA x else checkB x
  return y

-- Exercise the reader and its generated outcome proofs as well.
def discardEntry (flag x : Nat) : Pure Nat := tarn_do
  let _ ← if flag == 1 then checkA x else checkB x
  return 7
plain_kernel discardEntry

def bindEntry (flag x : Nat) : Pure Nat := tarn_do
  let y ← if flag == 1 then checkA x else checkB x
  return y
plain_kernel bindEntry

def mixedChoice (cond : Bool) (x : U256) : Pure U256 := tarn_do
  let y ← if cond then pure x else x + 1
  return y

def literalChoice (cond : Bool) (x : U256) : Pure U256 := tarn_do
  let y ← if cond then x + 1 else pure (0 : U256)
  return y

def mayChoice (cond : Bool) (m : May Nat) : Pure Nat := tarn_do
  let _ ← if cond then m else checkA 1
  return 7

def indexedAction (xs : Array (Pure Nat)) : Pure Nat := tarn_do
  let action ← xs[0]
  let _ ← action
  return 7

def typedAction (x : Nat) : Pure Nat := tarn_do
  let _ ← (checkA x : Pure Nat)
  return x

/-- error: tarn_do: only a 'let some' binding supports a fallback after | -/
#guard_msgs in
def tupleFallback (p : Pure (Nat × Nat)) : Pure Nat := tarn_do
  let (a, b) ← p | revert! [1]
  return a

/-- error: tarn_do: only a 'let some' binding supports a fallback after | -/
#guard_msgs in
def constructorFallback (p : Pure (Nat × Nat)) : Pure Nat := tarn_do
  let ⟨a, b⟩ ← p | revert! [2]
  return b

def mid (n : Nat) : Pure Nat := tarn_do
  let mut a := 0
  for i in [0:n] do
    if i == 3 then break
    a := Tarn.wadd a 1
  return a

def ordered (x y z : U256) : Pure U256 := tarn_do
  let a ← (x * y) / z
  return a

def signed (x y : IntN 8) : Pure (IntN 8) := tarn_do
  let z ← x + y
  return z

def breaksLocal (n : Nat) : Pure Nat := tarn_do
  let mut sum := 0
  for i in [0:n] do
    let mut weight := 0
    if i == 2 then
      break
    else
      weight := 1
    sum := Tarn.wadd sum weight
  return sum

def checkedNeg (x : IntN 8) : Pure (IntN 8) := tarn_do
  let neg ← Checked.Arithmetic.sub 0 x
  return neg

def uncheckedAdd (x y : U256) : Pure U256 := tarn_do
  unchecked do
    let z := x + y
    return z

def uncheckedNeg (x : IntN 8) : Pure (IntN 8) := tarn_do
  unchecked do
    let neg := -x
    return neg

def returnNeg (x : IntN 8) : Pure (IntN 8) := tarn_do
  return ← Checked.Arithmetic.sub 0 x

plain_kernel mid
plain_kernel breaksLocal

-- Check both boundaries. Normalization must leave the loop and the
-- mid-turn continuation intact, and the emitted program must loop.
open Lean Elab Command in
run_cmd do
  let .defnInfo d ← getConstInfo ``mid.asWords.lowered | throwError "missing normalized entry"
  let ops := d.value.getUsedConstants
  unless ops.contains ``Core.forLoop && ops.contains ``Core.branch &&
      ![``ForIn.forIn, ``Bind.bind, ``loopExc, ``loopId].any ops.contains do
    throwError "normalization lost direct Core control flow"

example : (match mid.raw with | .loop .. => true | _ => false) = true := by decide +kernel
end Tarn.ForwardTest

namespace Tarn.ForwardTest
open Tarn.Surface
example (cd : Call) : discardChoice true 2 cd = .error [10] := by
  with_unfolding_all rfl
example (cd : Call) : discardChoice false 1 cd = .error [20] := by
  with_unfolding_all rfl
example (cd : Call) : discardChoice true 1 cd = .ok 7 := by
  with_unfolding_all rfl
example (cd : Call) : bindChoice true 1 cd = .ok 11 := by
  with_unfolding_all rfl
example (cd : Call) : bindChoice false 2 cd = .ok 22 := by
  with_unfolding_all rfl
example (cd : Call) : bindChoice false 1 cd = .error [20] := by
  with_unfolding_all rfl
example (cd : Call) : mixedChoice true U256.max cd = .ok U256.max := by
  with_unfolding_all rfl
example (cd : Call) : literalChoice false U256.max cd = .ok 0 := by
  with_unfolding_all rfl
example (cd : Call) : mayChoice true (.error [30]) cd = .error [30] := by
  with_unfolding_all rfl
example (cd : Call) : indexedAction #[checkA 2] cd = .error [10] := by
  with_unfolding_all rfl
example (cd : Call) : typedAction 2 cd = .error [10] := by
  with_unfolding_all rfl
example (cd : Call) : uncheckedAdd U256.max 1 cd = .ok 0 := by
  with_unfolding_all rfl
private def min8 : IntN 8 := IntN.ofWord 128
example (cd : Call) : uncheckedNeg min8 cd = .ok min8 := by
  with_unfolding_all rfl
example (cd : Call) : returnNeg min8 cd = .error (panicPayload 0x11) := by
  with_unfolding_all rfl
example (cd : Call) : checkedNeg min8 cd = .error (panicPayload 0x11) := by
  with_unfolding_all rfl
example (cd : Call) : breaksLocal 8 cd = .ok 2 := by
  with_unfolding_all rfl
example (cd : Call) : shadow 4 cd = .ok 3 := by
  with_unfolding_all rfl
example (cd : Call) : word ⟨2^256 - 1, by decide⟩ cd = .ok 0 := by
  with_unfolding_all rfl
example (cd : Call) : math W cd = .ok (W + 2) := by with_unfolding_all rfl
example (cd : Call) : wrap U256.max cd = .ok 0 := by with_unfolding_all rfl
example (cd : Call) : lazyAnd false cd = .ok false := by with_unfolding_all rfl
example (cd : Call) : lazyOr true cd = .ok true := by with_unfolding_all rfl
example (cd : Call) : lazyIf false cd = .ok 3 := by with_unfolding_all rfl
example (cd : Call) : checkedIf 0 cd = .ok 1 := by
  with_unfolding_all rfl
example (cd : Call) : ordered U256.max 2 0 cd = .error (panicPayload 17) := by
  with_unfolding_all rfl
example (cd : Call) : signed 127 1 cd = .error (panicPayload 17) := by with_unfolding_all rfl
example (cd : Call) : mid 8 cd = .ok 3 := by
  with_unfolding_all rfl
end Tarn.ForwardTest

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option tarn.scalarFrames true
namespace CoreFeatures
open Tarn.Surface
structure Pair where
  x : Nat
  y : Nat
  deriving Inhabited

buffer! Scratch [pad : 1, lane : 4]
table! roots : Array Nat := #[3, 5, 7, 9]
packedLayout! Header [version : u8 == 1, n : u16, slice data : n max 256] exact

@[internal] def pair (i : Nat) : Nat × Nat := (i, Tarn.wadd i 1)
@[internal] def build (n : Nat) : Pure (Array Nat) := tarn_do
  let mut buf := Scratch.zeros
  let mut acc := (n, n)
  for i in [0:4] do
    for j in [0:3] do
      if j == n then
        buf[Scratch.lane i] := Tarn.wadd acc.1 n
        acc := (Tarn.wadd i j, Tarn.wadd acc.1 i)
      else
        buf[Scratch.lane i] := j
        acc := (Tarn.wadd n i, Tarn.wadd acc.2 j)
  return buf
def frameEntry (n : Nat) : Pure Nat := tarn_do
  let a ← build n
  let (x,y) := pair n
  return Tarn.wadd (← a[x]) y
plain_kernel frameEntry

def tableEntry (n : Nat) : Pure Nat := tarn_do
  let v ← Tarn.Core.tableGet roots n
  return v + 1
plain_kernel tableEntry
-- roots_lt certifies the strict bound 10. The array guard still runs first.
example : (match tableEntry.raw with
  | .arr _ _ (.word _ _ (.req true _ _ _ (.word _ (.aget ..)
      (.word _ (.of (.op2 .mod _ (.num 10))) _)))) => true
  | _ => false) = true := by decide +kernel

def packedEntry : Pure Nat := tarn_do
  let h ← Header.read
  let digest ← Tarn.Core.hashData h.data h.n
  return digest
plain_kernel packedEntry

def nested (n : Nat) : Pure Nat := tarn_do
  let mut p : Pair := Pair.mk n n
  for i in [0:n] do
    for j in [0:n] do
      if j == n then
        p := Pair.mk (Tarn.wadd j n) (Tarn.wadd i n)
      else
        if i == 2 then break
        p := Pair.mk (Tarn.wadd i j) (Tarn.wadd j n)
      if j == 3 then break
  return p.x
plain_kernel nested

def Missing : List Nat := [22]
@[internal] def lookup (n : Nat) : Pure (Option Pair) := tarn_do
  if n == 0 then return none
  else return some (Pair.mk n n)
def optEntry (n : Nat) : Pure Nat := tarn_do
  let some found ← lookup n | revert! Missing
  return found.x
plain_kernel optEntry

def hashes (n : Nat) : Pure Nat := tarn_do
  let mut a := Array.replicate 6 (0 : Nat)
  a[0] := n
  let h ← Tarn.Core.hashArray a 0 6 32
  let h2 ← Tarn.Core.hashPacked [(h,0,32), (n,16,16)]
  let some m ← Tarn.Core.preArray .modexp a 0 6 1 | revert! Missing
  let some d ← Tarn.Core.preData .sha256 4 32 0 | revert! Missing
  let some e ← Tarn.Core.precompile .ecRecover (List.flatMap Tarn.wordBytes [h, n, m, d]) | revert! Missing
  let some f ← Tarn.Core.preArray .bn254Add a 0 4 2 | revert! Missing
  return Tarn.wadd (Tarn.wadd e f) h2
plain_kernel hashes

example : frameEntry.rawFns.length = 2 := by decide +kernel
example : optEntry.rawFns.length = 1 := by decide +kernel
example (cd : Tarn.Call) : optEntry 0 cd = .error Missing := by
  with_unfolding_all rfl
example (cd : Tarn.Call) : optEntry 4 cd = .ok 4 := by
  with_unfolding_all rfl

def optional (n : Nat) : Pure Nat := tarn_do
  let some found ← lookup n | return 0
  return found.y
plain_kernel optional

def prefixEntry (n : Nat) : Pure Nat := tarn_do
  let mut a := Array.replicate 2 (0 : Nat)
  a[0] := n
  let h ← Tarn.Core.hashPrefix n 4 8
  let some d ← Tarn.Core.prePrefix .sha256 a 33 1 | revert! Missing
  return Tarn.wadd h d
plain_kernel prefixEntry

@[internal] def lanes (a : Array Nat) (n : Nat) : Pure (Nat × Nat) := tarn_do
  let x ← a[n]
  return (x, Tarn.wadd x 1)

def useLanes (n : Nat) : Pure Nat := tarn_do
  let a ← build n
  let (x, y) ← lanes a n
  return Tarn.wadd x y
plain_kernel useLanes
example : useLanes.rawFns.length = 2 := by decide +kernel

example (cd : Tarn.Call) : tableEntry 2 cd = .ok 8 := by
  with_unfolding_all rfl
example (cd : Tarn.Call) : tableEntry 4 cd = .error (panicPayload 0x32) := by
  with_unfolding_all rfl

def tailBreak (n : Nat) : Pure Nat := tarn_do
  let mut x := 0
  for i in [0:n] do
    if i == 3 then
      break
    else
      x := Tarn.wadd x 2
  return x
plain_kernel tailBreak
example (cd : Tarn.Call) : tailBreak 6 cd = .ok 6 := by
  with_unfolding_all rfl


@[internal] def freshArray (n : Nat) : Array Nat := Array.replicate 4 n
def useArray (n : Nat) : Pure Nat := tarn_do
  let a := freshArray n
  return ← a[n]
plain_kernel useArray
example : useArray.rawFns.length = 1 := by decide +kernel

-- Keep the calldata read inside the successful branch.
open scoped Tarn.Surface.WordOps in
def guardedWord (x : Nat) : Pure Nat := tarn_do
  if x == 0 then revert! (stringPayload "bad input")
  require! (← Pure.calldataLength) >= 4, stringPayload "bad input"
  return Tarn.wmulmod (x + 1) 3 17
plain_kernel guardedWord

example (cd : Tarn.Call) : guardedWord 0 cd = .error (stringPayload "bad input") := by
  with_unfolding_all rfl

open scoped Tarn.Surface.WordOps in
def wrappedWord (x : Nat) : Pure Nat := tarn_do
  return if x == 0 then 0 else x + 1
plain_kernel wrappedWord
example (cd : Tarn.Call) : wrappedWord (Tarn.W - 1) cd = .ok 0 := by
  with_unfolding_all rfl

def folded (x : Nat) : Pure Nat :=
  tarn_do return foldRange 1 4 x fun i acc => Tarn.wadd acc i
plain_kernel folded
example (cd : Tarn.Call) : folded 2 cd = .ok 8 := by
  simp only [folded.stdCore, Tarn.Ap.coreRet, Tarn.Read.foldRange_core]
  congr 1

-- The result of a retained frame is unpacked into slots before the next
-- loop. The second loop returns an option whose success arm can revert.
@[internal] def countPair (n : Nat) : Pure Pair := tarn_do
  let mut x := 0
  for _ in [0:n] do
    x := Tarn.wadd x 1
  require! x == n, Missing
  return Pair.mk x n

def lastPair (n : Nat) : Pure (Option Pair) := tarn_do
  let p ← countPair n
  let mut result : Option Pair := none
  for i in [0:4] do
    let byte ← Pure.byteAt i
    if byte == p.x then
      result := some (Pair.mk i p.y)
      break
  return result

def useLast (n : Nat) : Pure Nat := tarn_do
  let some p ← lastPair n | revert! Missing
  require! p.x < p.y, Missing
  return p.y
plain_kernel useLast

-- Closed frames keep individual reads shared. The context itself must
-- reduce so that the pure fold receives the same call as the entry.
def contextFold (n : Nat) : Pure Nat :=
  tarn_do
    let cd ← Pure.context
    let x ← Pure.loadWord n
    return foldRange 0 2 x fun i acc => Tarn.wadd acc (cd i)
plain_kernel contextFold

-- A literal is evaluated left to right and shared by every read in a tail call.
def both (a : Array Nat) : Pure Nat := tarn_do
  return Tarn.wadd (← a[0]) (← a[1])

def literal (n : Nat) : Pure Nat := tarn_do
  both #[← Pure.loadWord n, ← Pure.loadWord (Tarn.wadd n 32)]
plain_kernel literal

def scratchPair (n : Nat) : Pure (Array Nat × Nat) := tarn_do
  let mut a := Array.replicate 3 (0 : Nat)
  let mut total := 0
  for i in [1:3] do
    if i == n then
      a[i] := 7
    else
      a[i] := 2
    total := Tarn.wadd total (← a[i])
  return (a, total)

structure ScratchResult where
  words : Array Nat
  total : Nat

def scratchRecord (n : Nat) : Pure ScratchResult := tarn_do
  let (a, total) ← scratchPair n
  return ⟨a, total⟩

def scratchEntry (n : Nat) : Pure Nat := tarn_do
  let ⟨a, total⟩ ← scratchRecord n
  return Tarn.wadd (← a[n]) total
plain_kernel scratchEntry

example (cd : Tarn.Call) : scratchEntry 1 cd = .ok 16 := by
  with_unfolding_all rfl
example (cd : Tarn.Call) : scratchEntry 3 cd = .error (panicPayload 0x32) := by
  with_unfolding_all rfl

def update (a : Array Nat) : Pure (Array Nat) := tarn_do
  let mut buf := a
  unchecked do
    for i in [0:buf.size] do
      buf[i] := Tarn.wadd buf[i] 1
    return buf

def updated (n : Nat) : Pure Nat := tarn_do
  let a ← update #[n, 7]
  return ← a[0]
plain_kernel updated

def scopedBreak (n : Nat) : Pure Nat := tarn_do
  let mut total := 0
  for i in [0:5] do
    unchecked do
      if i == n then break
      total := Tarn.wadd total i
    total := Tarn.wadd total 10
  return total
plain_kernel scopedBreak

example (cd : Tarn.Call) : scopedBreak 2 cd = .ok 21 := by
  with_unfolding_all rfl

def writeAt (i : Nat) : Pure Nat := tarn_do
  let mut xs := #[0, 1]
  xs[i] := 9
  return ← xs[0]
plain_kernel writeAt

example (cd : Tarn.Call) : writeAt 2 cd = .error (panicPayload 0x32) := by
  with_unfolding_all rfl

def bounded (x : U256) : Pure U256 := tarn_do
  return (⟨x.val, by exact x.bound⟩ : U256)

-- A closed table lookup after a pure frame must preserve the fallible
-- frame and the identity continuation for its two result slots.
@[internal] def checkedPair (a b : Nat) : Pure (Nat × Nat) := tarn_do
  require! a < b
  return (a, b)

def closedPair (x : Nat) : Pure (Nat × Nat) := tarn_do
  let (a, b) := pair x
  checkedPair a b

plain_kernel closedPair

-- Both frames must stay visible when a Pure body is just a tail call.
@[internal] def tailPair (x : Nat) : Pure (Nat × Nat) := tarn_do
  checkedPair x 5

def viaTail (x : Nat) : Pure (Nat × Nat) := tarn_do
  let (a, b) ← tailPair x
  if a < b then return (a, b)
  else return (b, a)

plain_kernel viaTail

example : viaTail.fns.length = 2 := by decide +kernel

-- A guarded action must never run on the pure path, in either orientation.
def guardedPair (x : Nat) : Pure (Nat × Nat) := tarn_do
  if x < 5 then
    checkedPair x 5
  else
    return (x, Tarn.wadd x 1)

plain_kernel guardedPair

def flippedPair (x : Nat) : Pure (Nat × Nat) := tarn_do
  if 4 < x then
    return (x, Tarn.wadd x 1)
  else
    checkedPair x 5

open Lean Elab Command in
run_cmd do
  for name in [``guardedPair, ``flippedPair] do
    let d ← getConstInfo (← Tarn.Read.StdDo.equation name)
    let ops := d.type.appArg!.getUsedConstants
    unless ops.contains ``Tarn.Core.branch && !ops.contains ``Tarn.Core.forLoop do
      throwError "a conditional tail call must elaborate to Core.branch"

example (cd : Tarn.Call) : flippedPair 5 cd = .ok (5, 6) := by
  with_unfolding_all rfl

def tailLoop (x : Nat) : Pure Nat :=
  tarn_do
    let mut acc := 0
    for i in [0:x] do acc := Tarn.wadd acc i
    return acc
plain_kernel tailLoop

end CoreFeatures

namespace CoreAbi
open Tarn.Surface

-- A pure Pure read precedes the loop, and the ABI encodes its Boolean result.
@[external] def containsByte (xs : BytesSlice) : Pure Bool := tarn_do
  let endPos ← Pure.calldataLength
  require! Tarn.wadd xs.off xs.len <= endPos
  let mut found := 0
  for i in [0:xs.len] do
    let b ← Pure.byteAt (Tarn.wadd xs.off i)
    found := Tarn.wor found (Tarn.weq b 1)
  return found == 1

-- A leading tuple initializer must leave the first loop visible to
-- the ABI reader. Word equality should retain its direct encoding.
@[external] def sameWord (x y : Bytes32) (n : U256) : Pure Bool := tarn_do
  let mut state := (x, 0)
  for _ in [0:n.val] do
    state := (y, Tarn.wadd state.2 1)
  return state.1 == x

run_cmd do discard <| Tarn.Prelude.exportContract `CoreAbi.router
plain_kernel router.entry

end CoreAbi

namespace ForwardArgs
open Tarn.Surface

def square (n : Nat) :=
  let (x, y) := (n, n)
  mulmod x y 17

@[internal] def write (a : Array Nat) (value : Nat) : Pure (Array Nat) := tarn_do
  let mut a := a
  a[0] := square value
  return a

buffer! Work [slot : 1]

def named (n : Nat) : Pure Nat := tarn_do
  let value := n
  let a ← write (value := value) (a := Work.zeros)
  let _ ← write (a := a) (value := (← a[n]))
  return value

plain_kernel named

example (cd : Tarn.Call) : named 1 cd = .error (panicPayload 50) := by
  with_unfolding_all rfl
end ForwardArgs

namespace ForwardEndian
open Tarn.Surface

def decode : Pure (List Nat) := tarn_do
  return [← ByteSwap.le32 0, ← ByteSwap.le64 4, ← ByteSwap.le128 12]

plain_kernel decode

end ForwardEndian

namespace CapturedBounds
open Tarn

-- A conditional lowered to a zero-or-one-turn loop can return a captured
-- word unchanged. Only a capture with a known bound can preserve the mask.
private def turn : Ap := .ret [.w (.num 0), .w (.var 1)]

example : fitLoop [false] [.w (.num 0)] turn .nil [.arg 4] = [true] := by decide +kernel
example : fitLoop [false] [.w (.num 0)] turn .nil [.var 0] = [] := by decide +kernel

end CapturedBounds

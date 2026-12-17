import Adder.Prelude


namespace Adder.ForwardTest
open Adder.Surface
open Adder.Surface.View

/-- error: adder_do requires a View return type; low-level May/Id kernels use kernel_do -/
#guard_msgs in
def noMay : May Nat := adder_do
  return 0

/-- error: adder_leaf is reserved for the Adder library -/
#guard_msgs in
@[adder_leaf] def opaqueHelper (n : Nat) := Nat.succ n

/-- error: adder_do requires a View return type; low-level May/Id kernels use kernel_do -/
#guard_msgs in
def noId : Id Nat := adder_do return 0

/-- error: adder_do requires a View return type; low-level May/Id kernels use kernel_do -/
#guard_msgs in
def noExcept : Except (List Nat) Nat := adder_do return 0

/-- error: kernel_do requires a May, Id or Except return type -/
#guard_msgs in
def noUncheckedView : View Nat := kernel_do
  return 0

/-- error: adder_do: non-linear array alias, use indexing or update the original array -/
#guard_msgs in
def parameterAlias (a : Array Nat) : View Nat := adder_do
  let mut buf := a
  buf[0] := 1
  return a[0]

/--
@ +3:11...12
error: adder_do: non-linear array alias, use indexing or update the original array
-/
#guard_msgs (positions := true) in
def alias : View Nat := adder_do
  let mut a := Array.replicate 3 (0 : Nat)
  let b := a
  a[0] := 1
  return b[0]

/-- error: adder_do: cannot assign to immutable variable 'n' -/
#guard_msgs in
def immutable (n : Nat) : View Nat := adder_do
  let n := n
  n := 1
  return n

/-- error: adder_do: unsupported statement 'while' -/
#guard_msgs in
def noWhile (n : Nat) : View Nat := adder_do
  while n > 0 do
    break
  return n

/-- error: adder_do: unsupported statement 'try' -/
#guard_msgs in
def noTry (n : Nat) : View Nat := adder_do
  try
    return n
  catch _ =>
    return 0

/-- error: adder_do: return inside a loop is unsupported, use break -/
#guard_msgs in
def noReturn (n : Nat) : View Nat := adder_do
  for i in [0:n] do
    return i
  return 0

/-- error: adder_do: unsupported pure helper 'Nat.succ', mark arithmetic definitions @[pure] -/
#guard_msgs in
def noHelper (n : Nat) : View Nat := adder_do
  return Nat.succ n

def shadow (n : Nat) : View Nat := adder_do
  let mut z := 0
  for i in [0:n] do
    z := i
    let mut z := 10
    z := Adder.wadd z 1
  return z

def word (x : Surface.Word) : View Surface.Word := adder_do
  let v ← x + 1
  return v

def math (x : Nat) : View Nat := adder_do
  let n ← x + 1
  return n + 1

def wrap (x : U256) : View U256 := adder_do
  let n ← unchecked do return x + 1
  return n

def lazyAnd (x : Bool) : View Bool := adder_do
  return x && (← Adder.Core.fail (panicPayload 17))

def lazyOr (x : Bool) : View Bool := adder_do
  return x || (← Adder.Core.fail (panicPayload 17))

def lazyIf (x : Bool) : View Nat := adder_do
  return if x then (← Adder.Core.fail (panicPayload 17)) else 3

def checkedIf (x : U256) : View U256 := adder_do
  let y ← if x == 0 then x + 1 else x / (← Adder.Core.fail [7])
  return y

def checkA (x : Nat) : View Nat := adder_do
  require! x == 1, [10]
  return 11

def checkB (x : Nat) : View Nat := adder_do
  require! x == 2, [20]
  return 22

def discardChoice (strict : Bool) (x : Nat) : View Nat := adder_do
  let _ ← if strict then checkA x else checkB x
  return 7

def bindChoice (cond : Bool) (x : Nat) : View Nat := adder_do
  let y ← if cond then checkA x else checkB x
  return y

-- Exercise the reader and its generated outcome proofs as well.
def discardEntry (flag x : Nat) : View Nat := adder_do
  let _ ← if flag == 1 then checkA x else checkB x
  return 7
plain_kernel discardEntry

def bindEntry (flag x : Nat) : View Nat := adder_do
  let y ← if flag == 1 then checkA x else checkB x
  return y
plain_kernel bindEntry

def mixedChoice (cond : Bool) (x : U256) : View U256 := adder_do
  let y ← if cond then x else x + 1
  return y

def literalChoice (cond : Bool) (x : U256) : View U256 := adder_do
  let y ← if cond then x + 1 else 0
  return y

def mayChoice (cond : Bool) (m : May Nat) : View Nat := adder_do
  let _ ← if cond then m else checkA 1
  return 7

def indexedAction (xs : Array (View Nat)) : View Nat := adder_do
  let _ ← xs[0]
  return 7

def typedAction (x : Nat) : View Nat := adder_do
  let _ ← (checkA x : View Nat)
  return x

/-- error: adder_do: only a 'let some' binding supports a fallback after | -/
#guard_msgs in
def tupleFallback (p : View (Nat × Nat)) : View Nat := adder_do
  let (a, b) ← p | revert! [1]
  return a

/-- error: adder_do: only a 'let some' binding supports a fallback after | -/
#guard_msgs in
def constructorFallback (p : View (Nat × Nat)) : View Nat := adder_do
  let ⟨a, b⟩ ← p | revert! [2]
  return b

def mid (n : Nat) : View Nat := adder_do
  let mut a := 0
  for i in [0:n] do
    if i == 3 then break
    a := Adder.wadd a 1
  return a

def ordered (x y z : U256) : View U256 := adder_do
  let a ← (x * y) / z
  return a

def signed (x y : IntN 8) : View (IntN 8) := adder_do
  let z ← x + y
  return z

def breaksLocal (n : Nat) : View Nat := adder_do
  let mut sum := 0
  for i in [0:n] do
    let mut weight := 0
    if i == 2 then
      break
    else
      weight := 1
    sum := Adder.wadd sum weight
  return sum

def checkedNeg (x : IntN 8) : View (IntN 8) := adder_do
  let neg ← -x
  return neg

def uncheckedAdd (x y : U256) : View U256 := adder_do
  unchecked do
    let z ← x + y
    return z

def uncheckedNeg (x : IntN 8) : View (IntN 8) := adder_do
  unchecked do
    let neg ← -x
    return neg

def returnNeg (x : IntN 8) : View (IntN 8) := adder_do
  return -x

plain_kernel mid
plain_kernel breaksLocal

-- Check both boundaries. Normalization must leave the loop and the
-- mid-turn continuation intact, and the emitted program must loop.
open Lean Elab Command in
run_cmd do
  let .defnInfo d ← getConstInfo ``mid.asWords.lowered | throwError "missing normalized entry"
  let ops := d.value.getUsedConstants
  unless ops.contains ``Core.forLoop && ops.contains ``Core.seqStep &&
      ![``ForIn.forIn, ``Bind.bind, ``loopExc, ``loopId].any ops.contains do
    throwError "normalization lost direct Core control flow"

example : (match mid.raw with | .loop .. => true | _ => false) = true := by decide +kernel
end Adder.ForwardTest

namespace Adder.ForwardTest
open Adder.Surface
example (cd : Call) : discardChoice true 2 cd = .error [10] := by
  unfold discardChoice checkA Core.seq Core.req Core.branch
  rfl
example (cd : Call) : discardChoice false 1 cd = .error [20] := by
  unfold discardChoice checkB Core.seq Core.req Core.branch
  rfl
example (cd : Call) : discardChoice true 1 cd = .ok 7 := by
  unfold discardChoice checkA Core.seq Core.req Core.ret Core.branch
  rfl
example (cd : Call) : bindChoice true 1 cd = .ok 11 := by
  unfold bindChoice checkA Core.seq Core.req Core.ret Core.branch
  rfl
example (cd : Call) : bindChoice false 2 cd = .ok 22 := by
  unfold bindChoice checkB Core.seq Core.req Core.ret Core.branch
  rfl
example (cd : Call) : bindChoice false 1 cd = .error [20] := by
  unfold bindChoice checkB Core.seq Core.req Core.branch
  rfl
example (cd : Call) : mixedChoice true U256.max cd = .ok U256.max := by
  unfold mixedChoice Core.seq Core.ret Core.branch
  rfl
example (cd : Call) : literalChoice false U256.max cd = .ok 0 := by
  unfold literalChoice Core.seq Core.ret Core.branch
  rfl
example (cd : Call) : mayChoice true (.error [30]) cd = .error [30] := by
  unfold mayChoice Core.seq Core.call Core.branch
  rfl
example (cd : Call) : indexedAction #[checkA 2] cd = .error [10] := by
  unfold indexedAction checkA Core.seq Core.arrGet Core.req
  rfl
example (cd : Call) : typedAction 2 cd = .error [10] := by
  unfold typedAction checkA Core.seq Core.req
  rfl
example (cd : Call) : uncheckedAdd U256.max 1 cd = .ok 0 := by
  unfold uncheckedAdd Core.seq Core.ret
  rfl
private def min8 : IntN 8 := IntN.ofWord 128
example (cd : Call) : uncheckedNeg min8 cd = .ok min8 := by
  unfold uncheckedNeg Core.seq Core.ret
  rfl
example (cd : Call) : returnNeg min8 cd = .error (panicPayload 0x11) := by
  unfold returnNeg Core.seq Core.call
  rfl
example (cd : Call) : checkedNeg min8 cd = .error (panicPayload 0x11) := by
  unfold checkedNeg Core.seq Core.call
  rfl
example (cd : Call) : breaksLocal 8 cd = .ok 2 := by
  unfold breaksLocal Core.seq Core.forLoop Core.seqStep Core.ret Core.branch
  rfl
example (cd : Call) : shadow 4 cd = .ok 3 := by
  simp only [shadow, Ap.coreSeq, Ap.coreLoop, Ap.coreRet]
  rfl
example (cd : Call) : word ⟨2^256 - 1, by decide⟩ cd = .ok 0 := by
  unfold word Core.seq Core.ret Core.call
  rfl
example (cd : Call) : math W cd = .ok (W + 2) := by unfold math Core.seq Core.ret Core.call; rfl
example (cd : Call) : wrap U256.max cd = .ok 0 := by unfold wrap Core.seq Core.ret; rfl
example (cd : Call) : lazyAnd false cd = .ok false := by unfold lazyAnd Core.seq Core.branch Core.ret; rfl
example (cd : Call) : lazyOr true cd = .ok true := by unfold lazyOr Core.seq Core.branch Core.ret; rfl
example (cd : Call) : lazyIf false cd = .ok 3 := by unfold lazyIf Core.seq Core.branch Core.ret; rfl
example (cd : Call) : checkedIf 0 cd = .ok 1 := by
  unfold checkedIf Core.seq Core.branch Core.ret Core.call
  rfl
example (cd : Call) : ordered U256.max 2 0 cd = .error (panicPayload 17) := by
  unfold ordered Core.seq Core.call; rfl
example (cd : Call) : signed 127 1 cd = .error (panicPayload 17) := by unfold signed Core.seq Core.call; rfl
example (cd : Call) : mid 8 cd = .ok 3 := by
  simp only [mid, Ap.coreSeq, Ap.coreLoop, Ap.coreRet, Ap.coreSeqStep, Ap.coreBranch]
  rfl
end Adder.ForwardTest

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option adder.scalarFrames true
namespace CoreFeatures
open Adder.Surface
structure Pair where
  x : Nat
  y : Nat
  deriving Inhabited

buffer! Scratch [pad : 1, lane : 4]
table! roots : Array Nat := #[3, 5, 7, 9]
packedLayout! Header [version : u8 == 1, n : u16, slice data : n max 256] exact

@[internal] def pair (i : Nat) : Nat × Nat := (i, Adder.wadd i 1)
@[internal] def build (n : Nat) : View (Array Nat) := adder_do
  let mut buf := Scratch.zeros
  let mut acc := (n, n)
  for i in [0:4] do
    for j in [0:3] do
      if j == n then
        buf[Scratch.lane i] := Adder.wadd acc.1 n
        acc := (Adder.wadd i j, Adder.wadd acc.1 i)
      else
        buf[Scratch.lane i] := j
        acc := (Adder.wadd n i, Adder.wadd acc.2 j)
  return buf
def frameEntry (n : Nat) : View Nat := adder_do
  let a ← build n
  let (x,y) := pair n
  return Adder.wadd a[x] y
plain_kernel frameEntry

def tableEntry (n : Nat) : View Nat := adder_do
  let v := roots[n]!
  return v + 1
plain_kernel tableEntry
-- roots_lt certifies the strict bound 10. The array guard still runs first.
example : (match tableEntry.raw with
  | .arr _ _ (.word _ _ (.req true _ _ _ (.word _ (.aget ..)
      (.word _ (.of (.op2 .mod _ (.num 10))) _)))) => true
  | _ => false) = true := by decide +kernel

def packedEntry : View Nat := adder_do
  let h ← Header.read
  let digest ← Adder.Core.hashData h.data h.n
  return digest
plain_kernel packedEntry

def nested (n : Nat) : View Nat := adder_do
  let mut p : Pair := Pair.mk n n
  for i in [0:n] do
    for j in [0:n] do
      if j == n then
        p := Pair.mk (Adder.wadd j n) (Adder.wadd i n)
      else
        if i == 2 then break
        p := Pair.mk (Adder.wadd i j) (Adder.wadd j n)
      if j == 3 then break
  return p.x
plain_kernel nested

def Missing : List Nat := [22]
@[internal] def lookup (n : Nat) : View (Option Pair) := adder_do
  if n == 0 then return none
  else return some (Pair.mk n n)
def optEntry (n : Nat) : View Nat := adder_do
  let some found ← lookup n | revert! Missing
  return found.x
plain_kernel optEntry

def hashes (n : Nat) : View Nat := adder_do
  let mut a := Array.replicate 6 (0 : Nat)
  a[0] := n
  let h ← Adder.Core.hashArray a 0 6 32
  let h2 ← Adder.Core.hashPacked [(h,0,32), (n,16,16)]
  let some m ← Adder.Core.preArray .modexp a 0 6 1 | revert! Missing
  let some d ← Adder.Core.preData .sha256 4 32 0 | revert! Missing
  let some e ← Adder.Core.precompile .ecRecover (List.flatMap Adder.wordBytes [h, n, m, d]) | revert! Missing
  let some f ← Adder.Core.preArray .bn254Add a 0 4 2 | revert! Missing
  return Adder.wadd (Adder.wadd e f) h2
plain_kernel hashes

example : frameEntry.rawFns.length = 2 := by decide +kernel
example : optEntry.rawFns.length = 1 := by decide +kernel
example (cd : Adder.Call) : optEntry 0 cd = .error Missing := by
  unfold optEntry lookup Adder.Core.seq Adder.Core.expect Adder.Core.branch Adder.Core.ret
  rfl
example (cd : Adder.Call) : optEntry 4 cd = .ok 4 := by
  unfold optEntry lookup Adder.Core.seq Adder.Core.expect Adder.Core.branch Adder.Core.ret
  rfl

def optional (n : Nat) : View Nat := adder_do
  let some found ← lookup n | return 0
  return found.y
plain_kernel optional

def prefixEntry (n : Nat) : View Nat := adder_do
  let mut a := Array.replicate 2 (0 : Nat)
  a[0] := n
  let h ← Adder.Core.hashPrefix n 4 8
  let some d ← Adder.Core.prePrefix .sha256 a 33 1 | revert! Missing
  return Adder.wadd h d
plain_kernel prefixEntry

@[internal] def lanes (a : Array Nat) (n : Nat) : View (Nat × Nat) := adder_do
  let x := a[n]
  return (x, Adder.wadd x 1)

def useLanes (n : Nat) : View Nat := adder_do
  let a ← build n
  let (x, y) ← lanes a n
  return Adder.wadd x y
plain_kernel useLanes
example : useLanes.rawFns.length = 2 := by decide +kernel

example (cd : Adder.Call) : tableEntry 2 cd = .ok 8 := by
  unfold tableEntry Adder.Core.seq Adder.Core.ret Adder.Core.tableGet
  rfl
example (cd : Adder.Call) : tableEntry 4 cd = .error (panicPayload 0x32) := by
  unfold tableEntry Adder.Core.seq Adder.Core.ret Adder.Core.tableGet
  rfl

def tailBreak (n : Nat) : View Nat := adder_do
  let mut x := 0
  for i in [0:n] do
    if i == 3 then
      break
    else
      x := Adder.wadd x 2
  return x
plain_kernel tailBreak
example (cd : Adder.Call) : tailBreak 6 cd = .ok 6 := by
  unfold tailBreak Adder.Core.seq Adder.Core.ret Adder.Core.branch Adder.Core.forLoop
  rfl


@[internal] def freshArray (n : Nat) : Array Nat := Array.replicate 4 n
def useArray (n : Nat) : View Nat := adder_do
  let a := freshArray n
  return a[n]
plain_kernel useArray
example : useArray.rawFns.length = 1 := by decide +kernel

-- WordOps remains wrapping inside a pure expression. A nested action on
-- the right of && must be short-circuited and its comparison coerced to Bool.
open scoped Adder.Surface.WordOps in
def guardedWord (x : Nat) : View Nat := adder_do
  require! !(x == 0) && (← View.calldataLength) >= 4, stringPayload "bad input"
  return Adder.wmulmod (x + 1) 3 17
plain_kernel guardedWord

example (cd : Adder.Call) : guardedWord 0 cd = .error (stringPayload "bad input") := by
  unfold guardedWord Adder.Core.seq Adder.Core.req Adder.Core.branch Adder.Core.ret
  rfl

open scoped Adder.Surface.WordOps in
def wrappedWord (x : Nat) : View Nat := adder_do
  return if x == 0 then 0 else x + 1
plain_kernel wrappedWord
example (cd : Adder.Call) : wrappedWord (Adder.W - 1) cd = .ok 0 := by
  unfold wrappedWord Adder.Core.ret
  rfl

def folded (x : Nat) : View Nat :=
  adder_do return foldRange 1 4 x fun i acc => Adder.wadd acc i
plain_kernel folded
example (cd : Adder.Call) : folded 2 cd = .ok 8 := by
  rw [folded, Adder.Ap.coreRet, Adder.Read.foldRange_core]
  congr 1

-- The result of a retained frame is unpacked into slots before the next
-- loop. The second loop returns an option whose success arm can revert.
@[internal] def countPair (n : Nat) : View Pair := adder_do
  let mut x := 0
  for _ in [0:n] do
    x := Adder.wadd x 1
  require! x == n, Missing
  return Pair.mk x n

def lastPair (n : Nat) : View (Option Pair) := adder_do
  let p ← countPair n
  let mut result : Option Pair := none
  for i in [0:4] do
    let byte ← View.byteAt i
    if byte == p.x then
      result := some (Pair.mk i p.y)
      break
  return result

def useLast (n : Nat) : View Nat := adder_do
  let some p ← lastPair n | revert! Missing
  require! p.x < p.y, Missing
  return p.y
plain_kernel useLast

-- Closed frames keep individual reads shared. The context itself must
-- reduce so that the pure fold receives the same call as the entry.
def contextFold (n : Nat) : View Nat :=
  adder_do
    let cd ← View.context
    let x ← View.loadWord n
    return foldRange 0 2 x fun i acc => Adder.wadd acc (cd i)
plain_kernel contextFold

-- A literal is evaluated left to right and shared by every read in a tail call.
def both (a : Array Nat) : View Nat := adder_do
  return Adder.wadd a[0] a[1]

def literal (n : Nat) : View Nat := adder_do
  both #[← View.loadWord n, ← View.loadWord (Adder.wadd n 32)]
plain_kernel literal

def scratchPair (n : Nat) : View (Array Nat × Nat) := adder_do
  let mut a := Array.replicate 3 (0 : Nat)
  let mut total := 0
  for i in [1:3] do
    if i == n then
      a[i] := 7
    else
      a[i] := 2
    total := Adder.wadd total a[i]
  return (a, total)

structure ScratchResult where
  words : Array Nat
  total : Nat

def scratchRecord (n : Nat) : View ScratchResult := adder_do
  let (a, total) ← scratchPair n
  return ⟨a, total⟩

def scratchEntry (n : Nat) : View Nat := adder_do
  let ⟨a, total⟩ ← scratchRecord n
  return Adder.wadd a[n] total
plain_kernel scratchEntry

example (cd : Adder.Call) : scratchEntry 1 cd = .ok 16 := by
  unfold scratchEntry scratchRecord scratchPair Adder.Core.seq Adder.Core.ret Adder.Core.arrNew
    Adder.Core.forLoop Adder.Core.branch Adder.Core.arrSet Adder.Core.arrGet
  rfl
example (cd : Adder.Call) : scratchEntry 3 cd = .error (panicPayload 0x32) := by
  unfold scratchEntry scratchRecord scratchPair Adder.Core.seq Adder.Core.ret Adder.Core.arrNew
    Adder.Core.forLoop Adder.Core.branch Adder.Core.arrSet Adder.Core.arrGet
  rfl

def update (a : Array Nat) : View (Array Nat) := adder_do
  let mut buf := a
  unchecked do
    for i in [0:buf.size] do
      buf[i] := Adder.wadd buf[i] 1
    return buf

def updated (n : Nat) : View Nat := adder_do
  let a ← update #[n, 7]
  return a[0]
plain_kernel updated

def scopedBreak (n : Nat) : View Nat := adder_do
  let mut total := 0
  for i in [0:5] do
    unchecked do
      if i == n then break
      total := Adder.wadd total i
    total := Adder.wadd total 10
  return total
plain_kernel scopedBreak

example (cd : Adder.Call) : scopedBreak 2 cd = .ok 21 := by
  unfold scopedBreak Adder.Core.seq Adder.Core.ret Adder.Core.branch Adder.Core.seqStep
    Adder.Core.forLoop
  rfl

def writeAt (i : Nat) : View Nat := adder_do
  let mut xs := #[0, 1]
  xs[i] := 9
  return xs[0]
plain_kernel writeAt

example (cd : Adder.Call) : writeAt 2 cd = .error (panicPayload 0x32) := by
  unfold writeAt Adder.Core.seq Adder.Core.arrNew Adder.Core.ret Adder.Core.arrSet Adder.Core.arrGet
  rfl

def bounded (x : U256) : View U256 := adder_do
  return (⟨x.val, by exact x.bound⟩ : U256)

-- A closed table lookup after a pure frame must preserve the fallible
-- frame and the identity continuation for its two result slots.
@[internal] def checkedPair (a b : Nat) : View (Nat × Nat) := adder_do
  require! a < b
  return (a, b)

def closedPair (x : Nat) : View (Nat × Nat) := adder_do
  let (a, b) := pair x
  checkedPair a b

plain_kernel closedPair

-- Both frames must stay visible when a View body is just a tail call.
@[internal] def tailPair (x : Nat) : View (Nat × Nat) := adder_do
  checkedPair x 5

def viaTail (x : Nat) : View (Nat × Nat) := adder_do
  let (a, b) ← tailPair x
  if a < b then return (a, b)
  else return (b, a)

plain_kernel viaTail

example : viaTail.fns.length = 2 := by decide +kernel

-- A guarded action must never run on the pure path, in either orientation.
def guardedPair (x : Nat) : View (Nat × Nat) := adder_do
  if x < 5 then
    checkedPair x 5
  else
    return (x, Adder.wadd x 1)

plain_kernel guardedPair

def flippedPair (x : Nat) : View (Nat × Nat) := adder_do
  if 4 < x then
    return (x, Adder.wadd x 1)
  else
    checkedPair x 5

open Lean Elab Command in
run_cmd do
  for name in [``guardedPair, ``flippedPair] do
    let .defnInfo d ← getConstInfo name | throwError "missing conditional"
    let ops := d.value.getUsedConstants
    unless ops.contains ``Adder.Core.branch && !ops.contains ``Adder.Core.forLoop do
      throwError "a conditional tail call must elaborate to Core.branch"

example (cd : Adder.Call) : flippedPair 5 cd = .ok (5, 6) := by
  unfold flippedPair Adder.Core.branch Adder.Core.ret
  rfl

def tailLoop (x : Nat) : View Nat :=
  adder_do
    let mut acc := 0
    for i in [0:x] do acc := Adder.wadd acc i
    return acc
plain_kernel tailLoop

end CoreFeatures

namespace CoreAbi
open Adder.Surface

-- A pure View read precedes the loop, and the ABI encodes its Boolean result.
@[external] def containsByte (xs : BytesSlice) : View Bool := adder_do
  let endPos ← View.calldataLength
  require! Adder.wadd xs.off xs.len <= endPos
  let mut found := 0
  for i in [0:xs.len] do
    let b ← View.byteAt (Adder.wadd xs.off i)
    found := Adder.wor found (Adder.weq b 1)
  return found == 1

-- A leading tuple initializer must leave the first loop visible to
-- the ABI reader. Word equality should retain its direct encoding.
@[external] def sameWord (x y : Bytes32) (n : U256) : View Bool := adder_do
  let mut state := (x, 0)
  for _ in [0:n.val] do
    state := (y, Adder.wadd state.2 1)
  return state.1 == x

run_cmd do discard <| Adder.Prelude.exportContract `CoreAbi.router
plain_kernel router.entry

end CoreAbi

namespace ForwardArgs
open Adder.Surface

@[pure] def square (n : Nat) :=
  let (x, y) := (n, n)
  mulmod x y 17

@[internal] def write (a : Array Nat) (value : Nat) : View (Array Nat) := adder_do
  let mut a := a
  a[0] := square value
  return a

buffer! Work [slot : 1]

def named (n : Nat) : View Nat := adder_do
  let value := n
  let a ← write (value := value) (a := Work.zeros)
  let _ ← write (a := a) (value := a[n])
  return value

plain_kernel named

example (cd : Adder.Call) : named 1 cd = .error (panicPayload 50) := by
  unfold named write Adder.Core.arrNew Adder.Core.seq Adder.Core.ret Adder.Core.arrGet Adder.Core.arrSet
  rfl
end ForwardArgs

namespace ForwardEndian
open Adder.Surface

def decode : View (List Nat) := adder_do
  return [← ByteSwap.le32 0, ← ByteSwap.le64 4, ← ByteSwap.le128 12]

plain_kernel decode

end ForwardEndian

namespace CapturedBounds
open Adder

-- A conditional lowered to a zero-or-one-turn loop can return a captured
-- word unchanged. Only a capture with a known bound can preserve the mask.
private def turn : Ap := .ret [.w (.num 0), .w (.var 1)]

example : fitLoop [false] [.w (.num 0)] turn .nil [.arg 4] = [true] := by decide +kernel
example : fitLoop [false] [.w (.num 0)] turn .nil [.var 0] = [] := by decide +kernel

end CapturedBounds

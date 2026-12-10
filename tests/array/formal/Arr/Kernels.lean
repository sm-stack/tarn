/-
Four functions that keep arrays, each written twice: as a person would in
Lean (`sortUnique`, `layer`, `batchInv`, `runMax`), and by hand as a kernel of
`Kernel.lean`'s language. The optimizer lays the kernels out, and the
theorems of `Statements.lean` are about the kernels.

`sortUnique` is an insertion sort with its duplicates dropped, its inner
loop a function; `layer` hashes the words of an array two by two into a
new one; `batchInv` inverts every word of the call modulo `P` with one
power, a function; `runMax` raises each word to the largest before it and
stops at the first zero. Each takes one `uint256[]` or `bytes32[]` as
Solidity lays it out.

The four are written as the lower check can follow them: an array a
loop takes is read after the loop as what the loop left, a hash of all
of an array counts its entries with `alen`, and no node is written
twice. Two are written once more as a reader of the function would
write them, which keeps to none of that (`sortReadKernel`,
`maxReadKernel`): the copy the optimizer lowers is then another kernel
than the one stated, and the upper check holds the two together.

What this file does not do: prove a function is its kernel. Each pair is
compared on sample calls; that proof is a reader's, when there is one.
-/
import Adder.Kernel
import Adder.Plain

namespace Arr
open Adder hiding Node Body Compiled
open Adder.Kernel (Node Body Compiled Req Part Out)

/-! ### As a person would write them

`at_` is where the array's length lies in the call's data, and its words
follow. -/

/-- Sorted, each word kept once: how many, and their hash. -/
def sortUnique (at_ : Nat) (cd : Call) : List Nat := Id.run do
  let n := cd at_
  let mut raw := Array.replicate n 0
  for i in [0:n] do
    raw := raw.set! i (cd (wadd (at_ + 32) (wmul 32 i)))
  for i in [1:n] do
    let key := raw[i]!
    let mut j := i
    for _ in [0:i] do
      if ¬(j > 0 ∧ raw[j - 1]! > key) then break
      raw := raw.set! j raw[j - 1]!
      j := j - 1
    raw := raw.set! j key
  let mut nUnique := 0
  for i in [0:n] do
    if i = 0 ∨ raw[i]! ≠ raw[i - 1]! then
      nUnique := nUnique + 1
  let mut pos := Array.replicate nUnique 0
  let mut u := 0
  for i in [0:n] do
    if i = 0 ∨ raw[i]! ≠ raw[i - 1]! then
      pos := pos.set! u raw[i]!
      u := u + 1
  return [nUnique, keccakBytes cd (pos.toList.flatMap (lowBytes 32))]

/-- The hash of each two words, and the hash of those: how many, and it. -/
def layer (at_ : Nat) (cd : Call) : List Nat := Id.run do
  let n := cd at_
  let mut hs := Array.replicate n 0
  for i in [0:n] do
    hs := hs.set! i (cd (wadd (at_ + 32) (wmul 32 i)))
  let m := n / 2
  let mut out := Array.replicate m 0
  for i in [0:m] do
    out := out.set! i (keccak cd [hs[2 * i]!, hs[2 * i + 1]!])
  return [m, keccakBytes cd (out.toList.flatMap (lowBytes 32))]

/-- `x` to the power `e` modulo `P`, by the bits of `e`. -/
def powP (x e : Nat) : Nat := Id.run do
  let mut b := x
  let mut acc := 1
  let mut e := e
  for _ in [0:254] do
    if e % 2 = 1 then acc := wmulmod acc b P
    b := wmulmod b b P
    e := e / 2
  return acc

/-- The inverse modulo `P` of each word, by one power: the hash of them. -/
def batchInv (at_ : Nat) (cd : Call) : List Nat := Id.run do
  let n := cd at_
  let x (i : Nat) : Nat := cd (wadd (at_ + 32) (wmul 32 i))
  let mut pre := Array.replicate n 0
  let mut acc := 1
  for i in [0:n] do
    pre := pre.set! i acc
    acc := wmulmod acc (x i) P
  let mut inv := powP acc (P - 2)
  for k in [0:n] do
    let i := n - 1 - k
    pre := pre.set! i (wmulmod inv pre[i]! P)
    inv := wmulmod inv (x i) P
  return [keccakBytes cd (pre.toList.flatMap (lowBytes 32))]

/-- The largest word so far in the place of each word below it, up to
    the first zero: how many words before it, the largest, and the hash
    of them all. -/
def runMax (at_ : Nat) (cd : Call) : List Nat := Id.run do
  let n := cd at_
  let mut a := Array.replicate n 0
  for i in [0:n] do
    a := a.set! i (cd (wadd (at_ + 32) (wmul 32 i)))
  let mut best := 0
  let mut seen := 0
  for i in [0:n] do
    if a[i]! = 0 then break
    if a[i]! < best then a := a.set! i best else best := a[i]!
    seen := seen + 1
  return [seen, best, keccakBytes cd (a.toList.flatMap (lowBytes 32))]

/-! ### As kernels, by hand -/

abbrev Build := StateM (Array Node)

def emit (n : Node) : Build Nat := modifyGet fun a => (a.size, a.push n)
def op (o : Op) (args : List Nat) : Build Nat := emit (.op o args)
def num (c : Nat) : Build Nat := emit (.num c)
def wv (j : Nat) : Build Nat := emit (.wvar j)
def ite (c x y : Nat) : Build Nat := emit (.ite c x y)
def nodesOf {α : Type} (b : Build α) : α × List Node := let r := b.run #[]; (r.1, r.2.toList)

/-- A body from a builder that gives its `next`, `anext` and `stop`. -/
def body (b : Build (List Nat × List Nat × Option Nat)) : Body :=
  let r := nodesOf b
  { nodes := r.2, next := r.1.1, anext := r.1.2.1, requires := [], stop := r.1.2.2 }

/-- An array filled from the call's data. Words: n, base. Array: a. -/
def fillBody : Body := body do
  let n ← wv 0; let base ← wv 1; let r ← wv 2
  let a ← emit (.avar 0)
  let i ← op .sub [n, r]
  let v ← emit (.read (← op .add [base, ← op .mul [← num 32, i]]))
  return ([n, base], [← emit (.aset a i v)], none)

/-- The sort's inner turn: an entry above the key moves up, and the turn
    that finds none is the last. Words: j, key. Array: raw. -/
def shiftBody : Body := body do
  let j ← wv 0; let key ← wv 1
  let raw ← emit (.avar 0)
  let jm ← op .sub [j, ← num 1]
  let below ← emit (.aget raw jm)
  let cond ← op .and [← op .lt [← num 0, j], ← op .lt [key, below]]
  let moved ← emit (.aset raw j below)
  return ([← ite cond jm j, key], [← emit (.aite cond moved raw)], some (← op .iszero [cond]))

/-- The sort's inner loop, a function. Words: i, key. Array: raw. -/
def shiftFn : Body := body do
  let i ← wv 0; let key ← wv 1
  let raw ← emit (.avar 0)
  let j ← emit (.loop 1 i [i, key] [raw] (.word 0))
  let shifted ← emit (.loop 1 i [i, key] [raw] (.arr 0))
  return ([j], [shifted], none)

/-- The sort's outer turn. Words: n. Array: raw. -/
def sortBody : Body := body do
  let n ← wv 0; let r ← wv 1
  let raw ← emit (.avar 0)
  let i ← op .sub [n, r]
  let key ← emit (.aget raw i)
  let j ← emit (.call 2 [i, key] [raw] (.word 0))
  let shifted ← emit (.call 2 [i, key] [raw] (.arr 0))
  return ([n], [← emit (.aset shifted j key)], none)

/-- Whether entry `i` of a sorted array is the first of its value, and the entry. -/
def isNew (raw i : Nat) : Build (Nat × Nat) := do
  let here ← emit (.aget raw i)
  let before ← emit (.aget raw (← op .sub [i, ← num 1]))
  return (← op .or [← op .iszero [i], ← op .iszero [← op .eq [here, before]]], here)

/-- Words: n, nUnique. Array: raw. -/
def countBody : Body := body do
  let n ← wv 0; let nUnique ← wv 1; let r ← wv 2
  let raw ← emit (.avar 0)
  let (fresh, _) ← isNew raw (← op .sub [n, r])
  return ([n, ← op .add [nUnique, fresh]], [raw], none)

/-- Words: n, u. Arrays: raw, pos. -/
def keepBody : Body := body do
  let n ← wv 0; let u ← wv 1; let r ← wv 2
  let raw ← emit (.avar 0); let pos ← emit (.avar 1)
  let (fresh, here) ← isNew raw (← op .sub [n, r])
  let kept ← emit (.aset pos u here)
  return ([n, ← op .add [u, fresh]], [raw, ← emit (.aite fresh kept pos)], none)

/-- The most entries an array may have: its length is required below it. -/
def most : Nat := 2 ^ 32

def sortKernel (at_ : Nat) : Compiled :=
  let r := nodesOf do
    let n ← emit (.word at_); let z0 ← num 0
    let cap ← num most
    let ok ← op .lt [n, cap]
    let raw0 ← emit (.anew n z0)
    let raw ← emit (.loop 0 n [n, ← num (at_ + 32)] [raw0] (.arr 0))
    let count ← ite n (← op .sub [n, ← num 1]) z0
    let sorted ← emit (.loop 3 count [n] [raw] (.arr 0))
    let nUnique ← emit (.loop 4 n [n, z0] [sorted] (.word 1))
    let counted ← emit (.loop 4 n [n, z0] [sorted] (.arr 0))
    let ok2 ← op .lt [nUnique, cap]
    let pos0 ← emit (.anew nUnique z0)
    let pos ← emit (.loop 5 n [n, z0] [counted, pos0] (.arr 1))
    let h ← emit (.hashOf [.arr pos z0 (← emit (.alen pos)) 32])
    return ([nUnique, h], [ok, ok2])
  { nodes := r.2, outs := r.1.1, bodies := [fillBody, shiftBody, shiftFn, sortBody, countBody, keepBody],
    requires := r.1.2.map fun x => .nonzero x [] [] }

/-- Words: m. Arrays: hs, out. -/
def pairBody : Body := body do
  let m ← wv 0; let r ← wv 1
  let hs ← emit (.avar 0); let out ← emit (.avar 1)
  let i ← op .sub [m, r]
  let i2 ← op .add [i, i]
  let left ← emit (.aget hs i2)
  let right ← emit (.aget hs (← op .add [i2, ← num 1]))
  return ([m], [hs, ← emit (.aset out i (← emit (.keccak [left, right])))], none)

def layerKernel (at_ : Nat) : Compiled :=
  let r := nodesOf do
    let n ← emit (.word at_); let z0 ← num 0
    let cap ← num most
    let ok ← op .lt [n, cap]
    let hs0 ← emit (.anew n z0)
    let hs ← emit (.loop 0 n [n, ← num (at_ + 32)] [hs0] (.arr 0))
    let m ← op .shr [← num 1, n]
    let ok2 ← op .lt [m, cap]
    let out0 ← emit (.anew m z0)
    let out ← emit (.loop 1 m [m] [hs, out0] (.arr 1))
    let h ← emit (.hashOf [.arr out z0 (← emit (.alen out)) 32])
    return ([m, h], [ok, ok2])
  { nodes := r.2, outs := r.1.1, bodies := [fillBody, pairBody], requires := r.1.2.map fun x => .nonzero x [] [] }

/-- The products of the words before each. Words: n, base, acc. Array: pre. -/
def prefixBody : Body := body do
  let n ← wv 0; let base ← wv 1; let acc ← wv 2; let r ← wv 3
  let pre ← emit (.avar 0)
  let i ← op .sub [n, r]
  let x ← emit (.read (← op .add [base, ← op .mul [← num 32, i]]))
  return ([n, base, ← op .mulmod [acc, x, ← num P]], [← emit (.aset pre i acc)], none)

/-- A turn of the power. Words: b, acc, e. Array: pre, which the turn
    leaves: the lower check forgets an array a loop does not take. -/
def powBody : Body := body do
  let b ← wv 0; let acc ← wv 1; let e ← wv 2
  let pre ← emit (.avar 0)
  let p ← num P
  let bit ← op .and [e, ← num 1]
  let acc' ← ite bit (← op .mulmod [acc, b, p]) acc
  return ([← op .mulmod [b, b, p], acc', ← op .shr [← num 1, e]], [pre], none)

/-- The power, a function. Words: x. Array: pre, as `powBody` has it. -/
def powFn : Body := body do
  let x ← wv 0
  let pre ← emit (.avar 0)
  let st := [x, ← num 1, ← num (P - 2)]
  let turns ← num 254
  let acc ← emit (.loop 1 turns st [pre] (.word 1))
  let kept ← emit (.loop 1 turns st [pre] (.arr 0))
  return ([acc], [kept], none)

/-- From the last word to the first. Words: base, inv. Array: pre. -/
def backBody : Body := body do
  let base ← wv 0; let inv ← wv 1; let r ← wv 2
  let pre ← emit (.avar 0)
  let i ← op .sub [r, ← num 1]
  let p ← num P
  let x ← emit (.read (← op .add [base, ← op .mul [← num 32, i]]))
  let out ← op .mulmod [inv, ← emit (.aget pre i), p]
  return ([base, ← op .mulmod [inv, x, p]], [← emit (.aset pre i out)], none)

def batchKernel (at_ : Nat) : Compiled :=
  let r := nodesOf do
    let n ← emit (.word at_); let z0 ← num 0
    let ok ← op .lt [n, ← num most]
    let pre0 ← emit (.anew n z0)
    let base ← num (at_ + 32)
    let one ← num 1
    let total ← emit (.loop 0 n [n, base, one] [pre0] (.word 2))
    let pre ← emit (.loop 0 n [n, base, one] [pre0] (.arr 0))
    let inv ← emit (.call 2 [total] [pre] (.word 0))
    let kept ← emit (.call 2 [total] [pre] (.arr 0))
    let out ← emit (.loop 3 n [base, inv] [kept] (.arr 0))
    let h ← emit (.hashOf [.arr out z0 (← emit (.alen out)) 32])
    return ([h], [ok])
  { nodes := r.2, outs := r.1.1, bodies := [prefixBody, powBody, powFn, backBody],
    requires := r.1.2.map fun x => .nonzero x [] [] }

/-- A turn of the largest so far: a word below it is raised to it, and
    the turn that finds a zero is the last. Words: n, best, seen.
    Array: a. -/
def maxBody : Body := body do
  let n ← wv 0; let best ← wv 1; let seen ← wv 2; let r ← wv 3
  let a ← emit (.avar 0)
  let i ← op .sub [n, r]
  let x ← emit (.aget a i)
  let some_ ← op .lt [← num 0, x]
  let low ← op .and [some_, ← op .lt [x, best]]
  let raised ← emit (.aset a i best)
  return ([n, ← ite (← op .lt [best, x]) x best, ← ite some_ (← op .add [seen, ← num 1]) seen],
    [← emit (.aite low raised a)],
    some (← op .iszero [some_]))

def maxKernel (at_ : Nat) : Compiled :=
  let r := nodesOf do
    let n ← emit (.word at_); let z0 ← num 0
    let ok ← op .lt [n, ← num most]
    let a0 ← emit (.anew n z0)
    let a ← emit (.loop 0 n [n, ← num (at_ + 32)] [a0] (.arr 0))
    let st := [n, z0, z0]
    let best ← emit (.loop 1 n st [a] (.word 1))
    let seen ← emit (.loop 1 n st [a] (.word 2))
    let out ← emit (.loop 1 n st [a] (.arr 0))
    let h ← emit (.hashOf [.arr out z0 (← emit (.alen out)) 32])
    return ([seen, best, h], [ok])
  { nodes := r.2, outs := r.1.1, bodies := [fillBody, maxBody], requires := r.1.2.map fun x => .nonzero x [] [] }

/-! ### As a reader would write them

A node for each time the function names an entry, each assignment under
a `break` a choice on its test, and an array named after a loop that
only reads it as it was named before. -/

/-- `keepBody`, with `raw[i]!` a node each time it is written. -/
def keepReadBody : Body := body do
  let n ← wv 0; let u ← wv 1; let r ← wv 2
  let raw ← emit (.avar 0); let pos ← emit (.avar 1)
  let i ← op .sub [n, r]
  let (fresh, _) ← isNew raw i
  let kept ← emit (.aset pos u (← emit (.aget raw i)))
  return ([n, ← op .add [u, fresh]], [raw, ← emit (.aite fresh kept pos)], none)

/-- `sortKernel`, the sorted array read by the one name after the loop
    that counts: that loop hands back no array here. -/
def sortReadKernel (at_ : Nat) : Compiled :=
  let r := nodesOf do
    let n ← emit (.word at_); let z0 ← num 0
    let cap ← num most
    let ok ← op .lt [n, cap]
    let raw0 ← emit (.anew n z0)
    let raw ← emit (.loop 0 n [n, ← num (at_ + 32)] [raw0] (.arr 0))
    let count ← ite n (← op .sub [n, ← num 1]) z0
    let sorted ← emit (.loop 3 count [n] [raw] (.arr 0))
    let nUnique ← emit (.loop 4 n [n, ← num 0] [sorted] (.word 1))
    let ok2 ← op .lt [nUnique, cap]
    let pos0 ← emit (.anew nUnique z0)
    let pos ← emit (.loop 5 n [n, ← num 0] [sorted, pos0] (.arr 1))
    let h ← emit (.hashOf [.arr pos z0 (← emit (.alen pos)) 32])
    return ([nUnique, h], [ok, ok2])
  { nodes := r.2, outs := r.1.1, bodies := [fillBody, shiftBody, shiftFn, sortBody, countBody, keepReadBody],
    requires := r.1.2.map fun x => .nonzero x [] [] }

/-- `maxBody` from `runMax` line by line: `a[i]!` three times, the
    `break` a test every assignment after it is under, the array too,
    and `n` carried. Words: best, seen, n. Array: a. -/
def maxReadBody : Body := body do
  let best ← wv 0; let seen ← wv 1; let n ← wv 2; let r ← wv 3
  let a ← emit (.avar 0)
  let i ← op .sub [n, r]
  let brk ← op .iszero [← emit (.aget a i)]
  let low ← op .lt [← emit (.aget a i), best]
  let raised ← emit (.aset a i best)
  let best' ← ite low best (← emit (.aget a i))
  let a' ← emit (.aite low raised a)
  let seen' ← op .add [seen, ← num 1]
  let stop ← ite brk (← num 1) (← num 0)
  return ([← ite brk best best', ← ite brk seen seen', n], [← emit (.aite brk a a')], some stop)

def maxReadKernel (at_ : Nat) : Compiled :=
  let r := nodesOf do
    let n ← emit (.word at_); let z0 ← num 0
    let ok ← op .lt [n, ← num most]
    let a0 ← emit (.anew n z0)
    let a ← emit (.loop 0 n [n, ← num (at_ + 32)] [a0] (.arr 0))
    let st := [z0, ← num 0, n]
    let best ← emit (.loop 1 n st [a] (.word 0))
    let seen ← emit (.loop 1 n st [a] (.word 1))
    let out ← emit (.loop 1 n st [a] (.arr 0))
    let h ← emit (.hashOf [.arr out z0 (← emit (.alen out)) 32])
    return ([seen, best, h], [ok])
  { nodes := r.2, outs := r.1.1, bodies := [fillBody, maxReadBody], requires := r.1.2.map fun x => .nonzero x [] [] }

/-- The kernels laid out: the array is the call's one argument, after a
    selector and the offset Solidity puts before it. -/
def sortUniqueK : Compiled := sortKernel 36
def layerK : Compiled := layerKernel 36
def batchInvK : Compiled := batchKernel 36
def runMaxK : Compiled := maxKernel 36
def sortReadK : Compiled := sortReadKernel 36
def runMaxReadK : Compiled := maxReadKernel 36

/-! ### The two, on sample calls -/

/-- A call whose data is these words, on a chain whose hash is some function. -/
def callOf (words : List Nat) : Call where
  data o := ((words.flatMap wordBytes).getD o 0)
  size := 32 * words.length
  value := 0
  chain := ⟨fun bytes => beNat bytes 7 * 1000003 + bytes.length⟩

def agree (k : Compiled) (f : Call → List Nat) (calls : List (List Nat)) : Bool :=
  calls.all fun ws =>
    match k.outcome (callOf ws) with
    | .returns out => out == f (callOf ws)
    | .reverts _ => false

def sortCalls : List (List Nat) :=
  [[0], [1, 9], [2, 9, 9], [2, 9, 3], [5, 4, 1, 3, 1, 4], [7, 7, 6, 5, 4, 3, 2, 1], [6, 2, 2, 2, 2, 2, 2],
   [8, 0, 5, 0, 5, 1, 2 ^ 256 - 1, 1, 0], [3, 1, 2, 3]]

def layerCalls : List (List Nat) :=
  [[0], [1, 9], [2, 9, 3], [3, 1, 2, 3], [4, 2 ^ 255, 7, 7, 2 ^ 256 - 1], [7, 7, 6, 5, 4, 3, 2, 1]]

def batchCalls : List (List Nat) :=
  [[0], [1, 9], [1, 1], [2, 9, 3], [3, 1, 2, 3], [3, 5, 0, 7], [4, P - 1, P, P + 2, 2 ^ 256 - 1]]

#guard agree (sortKernel 0) (sortUnique 0) sortCalls
#guard agree (layerKernel 0) (layer 0) layerCalls
#guard agree (batchKernel 0) (batchInv 0) batchCalls

def maxCalls : List (List Nat) :=
  [[0], [1, 9], [1, 0], [2, 9, 3], [3, 1, 2, 3], [5, 4, 9, 3, 0, 12], [4, 2 ^ 256 - 1, 7, 7, 2 ^ 255], [3, 5, 5, 0]]

#guard agree (maxKernel 0) (runMax 0) maxCalls
#guard agree (sortReadKernel 0) (sortUnique 0) sortCalls
#guard agree (maxReadKernel 0) (runMax 0) maxCalls

end Arr

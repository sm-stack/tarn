/-
Six functions that keep arrays, written as a person would in Lean, and
the kernel the reader makes of each (`plain_kernel`): `sortUnique.kernel`
with the theorem `sortUnique.outcome`, that the kernel's outcome on a call
is the function's, and so for `layer`, `batchInv`, `runMax`, `packRuns` and `window`.

`sortUnique` is an insertion sort with its duplicates dropped, its inner
loop a function; `layer` hashes the words of an array two by two into a
new one; `batchInv` inverts every word of the call modulo `P` with one
power, a function; `runMax` raises each word to the largest before it and
stops at the first zero. `packRuns` records runs of one or two equal
samples in place. `window` takes four words. The others take one `uint256[]` or `bytes32[]` as
Solidity lays it out: the offset of the array, which the functions do not
read, then at 36 its length `n`, and its words from 68.

An array is Lean's `Array Nat`, read with `a[i]!` and written with
`a.set! i v`: an entry past the end reads 0, and a write there does
nothing. The arithmetic is on words (`wadd`, `wsub`, `wmul`), but for the
`i` of a `for`, which is the loop's own.

What this file does not do: say what the code is. That is
`Statements.lean`.
-/
import Adder.Surface.Read

namespace Arr
open Adder

/-- An entry above `key` moves up one place, from `i` down, until one is
    not above it: the array, and the place left for `key`. -/
@[plain_fn] def shift (raw : Array Nat) (i key : Nat) : May (Array Nat × Nat) := kernel_do
  let mut raw := raw
  let mut j := i
  for _ in [0:i] do
    if ¬(j > 0 ∧ raw[wsub j 1]! > key) then break
    raw := raw.set! j raw[wsub j 1]!
    j := wsub j 1
  return (raw, j)

/-- Sorted, each word kept once: how many, and their hash. The first turn
    of the sort moves nothing. -/
def sortUnique (cd : Call) (_ n : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw []
  let mut raw := Array.replicate n 0
  for i in [0:n] do
    raw := raw.set! i (cd (wadd 68 (wmul 32 i)))
  for i in [0:n] do
    let key := raw[i]!
    let (shifted, j) ← shift raw i key
    raw := shifted.set! j key
  let mut nUnique := 0
  for i in [0:n] do
    if i = 0 ∨ raw[i]! ≠ raw[wsub i 1]! then
      nUnique := wadd nUnique 1
  if nUnique ≥ 2 ^ 32 then throw []
  let mut pos := Array.replicate nUnique 0
  let mut u := 0
  for i in [0:n] do
    if i = 0 ∨ raw[i]! ≠ raw[wsub i 1]! then
      pos := pos.set! u raw[i]!
      u := wadd u 1
  return [nUnique, keccakBytes cd (arrBytes pos 0 pos.size 32)]

/-- The hash of each two words, and the hash of those: how many, and it. -/
def layer (cd : Call) (_ n : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw []
  let mut hs := Array.replicate n 0
  for i in [0:n] do
    hs := hs.set! i (cd (wadd 68 (wmul 32 i)))
  let m := wshr 1 n
  if m ≥ 2 ^ 32 then throw []
  let mut out := Array.replicate m 0
  for i in [0:m] do
    out := out.set! i (keccak cd [hs[wmul 2 i]!, hs[wadd (wmul 2 i) 1]!])
  return [m, keccakBytes cd (arrBytes out 0 out.size 32)]

/-- `x` to the power `e` modulo `P`, by the 254 low bits of `e`. -/
@[plain_fn] def powP (x e : Nat) : May Nat := kernel_do
  let mut b := x
  let mut acc := 1
  let mut e := e
  for _ in [0:254] do
    if wand e 1 = 1 then acc := wmulmod acc b P
    b := wmulmod b b P
    e := wshr 1 e
  return acc

/-- The inverse modulo `P` of each word, by one power: the hash of them. -/
def batchInv (cd : Call) (_ n : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw []
  let mut pre := Array.replicate n 0
  let mut acc := 1
  for i in [0:n] do
    pre := pre.set! i acc
    acc := wmulmod acc (cd (wadd 68 (wmul 32 i))) P
  let mut inv ← powP acc (P - 2)
  for k in [0:n] do
    let i := wsub (wsub n 1) k
    pre := pre.set! i (wmulmod inv pre[i]! P)
    inv := wmulmod inv (cd (wadd 68 (wmul 32 i))) P
  return [keccakBytes cd (arrBytes pre 0 pre.size 32)]

/-- The largest word so far in the place of each word below it, up to
    the first zero: how many words before it, the largest, and the hash
    of them all. -/
def runMax (cd : Call) (_ n : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw []
  let mut a := Array.replicate n 0
  for i in [0:n] do
    a := a.set! i (cd (wadd 68 (wmul 32 i)))
  let mut best := 0
  let mut seen := 0
  for i in [0:n] do
    if a[i]! = 0 then break
    if a[i]! < best then a := a.set! i best else best := a[i]!
    seen := wadd seen 1
  return [seen, best, keccakBytes cd (arrBytes a 0 a.size 32)]

/-- Pack equal neighbours together, recording each run's width and digest.
    A zero sample is valid only in a pair. Hash both buffers, including
    the unused tail, so a stray write there changes the result too. -/
def packRuns (cd : Call) (_ n : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw []
  let mut samples := Array.replicate n 0
  for i in [0:n] do
    samples := samples.set! i (cd (wadd 68 (wmul 32 i)))
  let mut widths := Array.replicate n 0
  let mut used := 0
  let mut i := 0
  for _ in [0:n] do
    if i ≥ n then break
    let x := samples[i]!
    let mut digest := 0
    let mut width := 0
    if wadd i 1 < n ∧ samples[wadd i 1]! = x then
      digest := keccak cd [x, x]
      width := 2
      i := wadd i 2
    else
      if x = 0 then throw [0xf6, 0xaf, 0xcb, 0xed]
      digest := keccak cd [x]
      width := 1
      i := wadd i 1
    samples := samples.set! used digest
    widths := widths.set! used width
    used := wadd used 1
  return [used, keccakBytes cd (arrBytes samples 0 samples.size 32), keccakBytes cd (arrBytes widths 0 widths.size 32)]

/-- A fixed frame of four samples. Return its hash, the packed 16-bit
    endpoints and a checksum of the upper lane and the second sample. -/
def window (cd : Call) : May (List Nat) := kernel_do
  let mut samples := Array.replicate 4 0
  for i in [0:4] do
    samples := samples.set! i (cd (wadd 4 (wmul 32 i)))
  let packed := wor (wand samples[0]! 65535) (wshl 16 (wand samples[3]! 65535))
  let upper := wand (wshr 16 packed) 65535
  let checksum := waddmod (wmod upper 257) samples[1]! 257
  return [keccakBytes cd (arrBytes samples 0 samples.size 32), packed, checksum]

plain_kernel window
-- Exercise conditional stores directly in the region checker.
set_option adder.directJoins true in
plain_kernel sortUnique
plain_kernel layer
plain_kernel batchInv
plain_kernel runMax
plain_kernel packRuns

end Arr

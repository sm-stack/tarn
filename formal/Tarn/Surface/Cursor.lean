/- Packed big-endian calldata. Positions and lengths are byte counts unless
   explicitly described as word counts. No parser state survives expansion. -/
import Tarn.Surface.PreludeSpec
import Lean

namespace Tarn.Cursor

/-- Initial byte position after a four-byte selector. -/
@[pure] def afterSelector : Nat := 4

end Tarn.Cursor

namespace Tarn.Prelude

scoped notation "Cursor.afterSelector" => Tarn.Cursor.afterSelector

-- Expand the checks at the use site so each bind is visible to plain_kernel.
scoped macro "Cursor.remaining" : term => `(fun (cd : Call) (pos : Nat) => (do
  let size := dataSize cd
  if size < pos then throw []
  return wsub size pos : May Nat))

/-- Check before adding, so no successful advance wraps. -/
scoped macro "Cursor.skip" : term => `(fun (cd : Call) (pos len : Nat) => (do
  let room ← Cursor.remaining cd pos
  if room < len then throw []
  return wadd pos len : May Nat))

-- A branchless layout may use a view for a hash even on an unselected
-- path. Give invalid views zero length there. Check capacity in elements
-- before scaling an untrusted count to bytes.
open Lean in
private def view (width : Nat) : MacroM Term := do
  `(fun (cd : Call) (pos count limit : Nat) => (do
    let size := dataSize cd
    let room := wdiv (wsub size pos) $(quote width)
    let fits := wand (wiszero (wlt size pos))
      (wand (wiszero (wlt limit count)) (wiszero (wlt room count)))
    if fits = 0 then throw []
    let len := wmul count fits
    return ((pos, len), wadd pos (wmul $(quote width) len)) : May ((Nat × Nat) × Nat)))

/-- A view (offset, byte length) and the next position. -/
scoped macro "Cursor.takeBytes" : term => view 1

/-- A view (offset, word count) and the next position. -/
scoped macro "Cursor.takeWords" : term => view 32

scoped macro "Cursor.readWord" : term => `(fun (cd : Call) (pos : Nat) => (do
  let next ← Cursor.skip cd pos 32
  return (cd pos, next) : May (Nat × Nat)))
scoped notation "Cursor.u256" => Cursor.readWord
scoped notation "Cursor.bytes32" => Cursor.readWord
scoped macro "Cursor.u32" : term => `(fun (cd : Call) (pos : Nat) => (do
  let next ← Cursor.skip cd pos 4
  return (wshr 224 (cd pos), next) : May (Nat × Nat)))
scoped macro "Cursor.u64" : term => `(fun (cd : Call) (pos : Nat) => (do
  let next ← Cursor.skip cd pos 8
  return (wshr 192 (cd pos), next) : May (Nat × Nat)))
scoped macro "Cursor.u128" : term => `(fun (cd : Call) (pos : Nat) => (do
  let next ← Cursor.skip cd pos 16
  return (wshr 128 (cd pos), next) : May (Nat × Nat)))

/-- Reject truncation and every trailing byte, including zero padding. -/
scoped macro "Cursor.requireEnd" : term => `(fun (cd : Call) (pos : Nat) => (do
  if dataSize cd ≠ pos then throw [] : May Unit))

open Lean in
/-- Read a complete fixed layout with one length check and literal loads. -/
scoped macro "readExact! " cd:term:arg start:num " [" fields:ident,+ "]" : term => do
  let mut pos := start.getNat
  let mut values := #[]
  for field in fields.getElems do
    let width ← match field.getId with
      | `u32 => pure 4
      | `u64 => pure 8
      | `u128 => pure 16
      | `u256 | `readWord | `bytes32 => pure 32
      | _ => Macro.throwErrorAt field "expected u32, u64, u128, u256, readWord or bytes32"
    let load ← `(Tarn.Call.word $cd $(quote pos))
    values := values.push (← if width == 32 then pure load else `(Tarn.wshr $(quote (256 - 8 * width)) $load))
    pos := pos + width
  if pos >= 2^256 then Macro.throwErrorAt start "packed layout exceeds the word address space"
  let mut result := values.back!
  for v in values.pop.reverse do result ← `(($v, $result))
  `(do
    Cursor.requireEnd $cd $(quote pos)
    return $result)

end Tarn.Prelude

namespace Tarn.Cursor
open scoped Tarn.Prelude

theorem requireEnd_iff (cd : Call) (pos : Nat) :
    Cursor.requireEnd cd pos = .ok () ↔ dataSize cd = pos := by
  by_cases h : dataSize cd = pos <;> simp [h] <;> rfl

theorem requireEnd_revert (cd : Call) (pos : Nat) (h : dataSize cd ≠ pos) :
    Cursor.requireEnd cd pos = .error [] := by
  simp [h]
  rfl

end Tarn.Cursor

namespace Tarn.Surface.View

scoped notation "Cursor.afterSelector" => Tarn.Cursor.afterSelector

-- Keep the comparison and the throw in the same May computation even
-- when a cursor is applied to a partially evaluated Core continuation.
open scoped Tarn.Prelude in
scoped macro "Cursor.remaining" : term =>
  `(fun (pos : Nat) => (fun cd => Cursor.remaining cd pos : View Nat))

open scoped Tarn.Prelude in
scoped macro "Cursor.skip" : term =>
  `(fun (pos len : Nat) => (fun cd => Cursor.skip cd pos len : View Nat))

-- Reuse the count-before-scaling checks and zero-length failure mask.
open Lean in
private def take (width : Nat) : MacroM Term := do
  let read ← Tarn.Prelude.view width
  `(fun (pos count limit : Nat) =>
    (fun cd => $read cd pos count limit : View ((Nat × Nat) × Nat)))

scoped macro "Cursor.takeBytes" : term => take 1
scoped macro "Cursor.takeWords" : term => take 32

open Lean in
private def scalar (width : Nat) : MacroM Term := do
  let shift := Nat.sub 256 (Nat.mul 8 width)
  let value ← if shift == 0 then `(word) else `(wshr $(quote shift) word)
  `(fun (pos : Nat) => (fun cd => do
    let next ← Cursor.skip pos $(quote width) cd
    let word := cd pos
    return ($value, next) : View (Nat × Nat)))

scoped macro "Cursor.u8" : term => scalar 1
scoped macro "Cursor.u16" : term => scalar 2
scoped macro "Cursor.u32" : term => scalar 4
scoped macro "Cursor.u64" : term => scalar 8
scoped macro "Cursor.u128" : term => scalar 16
scoped macro "Cursor.u256" : term => scalar 32
scoped notation "Cursor.readWord" => Cursor.u256
scoped notation "Cursor.bytes32" => Cursor.u256

open scoped Tarn.Prelude in
scoped macro "Cursor.requireEnd" : term =>
  `(fun (pos : Nat) => (fun cd => Cursor.requireEnd cd pos : View Unit))

end Tarn.Surface.View

/- Static workspace layouts over ordinary arrays. No runtime field metadata. -/
import Adder.Surface.Forward
import Lean

namespace Adder.Surface
open Lean

declare_syntax_cat bufferField
syntax ident ":" num ("@" num)? : bufferField

/-- A flat word workspace. Fields follow the previous high-water mark
    unless pinned with `@ offset`. Indexed fields require i < width, just
    like handwritten offsets. No runtime field checks or descriptors. -/
scoped macro "buffer! " layout:ident "[" fields:bufferField,+ "]" : command => do
  let member := fun (n : Name) => mkIdentFrom layout (layout.getId ++ n)
  let mut names := #[`size, `zeros, `get, `set, `read, `write]
  let mut ranges : Array (Nat × Nat) := #[]
  let mut size := 0
  let mut defs : Array (TSyntax `command) := #[]
  for field in fields.getElems do
    let `(bufferField| $id:ident : $n:num $[@ $off:num]?) := field | Macro.throwUnsupported
    if names.contains id.getId then Macro.throwErrorAt id "duplicate or reserved buffer field"
    names := names.push id.getId
    if n.getNat == 0 then Macro.throwErrorAt n "buffer field width must be positive"
    let start := off.map TSyntax.getNat |>.getD size
    let stop := start + n.getNat
    if ranges.any (fun (a,b) => start < b && a < stop) then
      Macro.throwErrorAt id "overlapping buffer fields"
    ranges := ranges.push (start, stop)
    size := max size stop
    let name := member id.getId
    defs := defs.push (← if n.getNat == 1 then
        `(@[adder_pure] def $name : Nat := $(quote start))
      else
        `(@[adder_pure] def $name (i : Nat) : Nat := Adder.wadd $(quote start) i))
  if size >= 2^32 then Macro.throwErrorAt layout "buffer must contain fewer than 2^32 words"
  let count := member `size
  let get := member `get
  let set := member `set
  let helpers ← `(
    @[adder_pure] def $count : Nat := $(quote size)
    def $(member `zeros) : Array Nat := Array.replicate $count 0
    @[adder_pure] def $get (xs : Array Nat) (i : Nat) : Nat := xs[i]!
    def $set (xs : Array Nat) (i x : Nat) : Array Nat := xs.set! i x
    def $(member `read) (xs : Array Nat) (i : Nat) : View Nat := pure ($get xs i)
    def $(member `write) (xs : Array Nat) (i x : Nat) : View (Array Nat) := pure ($set xs i x))
  return ⟨mkNullNode ((defs.map TSyntax.raw).push helpers.raw)⟩

end Adder.Surface

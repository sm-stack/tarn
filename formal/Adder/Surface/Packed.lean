/- Packed big-endian calldata. Only the generated structure and ordinary
   View operations appear in a contract. -/
import Adder.Surface.SurfaceAbi
import Adder.Surface.ByteSwap
import Adder.Surface.CoreRead

namespace Adder.Surface
open Lean

declare_syntax_cat packedBound
syntax num : packedBound
syntax "<" num : packedBound
syntax "<=" num : packedBound

declare_syntax_cat packedCount
syntax num : packedCount
syntax ident &"max" packedBound : packedCount

declare_syntax_cat packedField (behavior := both)
syntax group(ident ":") ident ("==" term)? : packedField
syntax group(ident ":" &"bytes") num : packedField
syntax &"slice" ident ":" ident &"max" packedBound : packedField
syntax &"group" ident ":" packedCount "*" num : packedField
syntax &"rest" ident : packedField
syntax &"nonpayable" : packedField

declare_syntax_cat packedEnd (behavior := both)
syntax &"exact" : packedEnd
syntax "<" : packedEnd
syntax "<=" : packedEnd

declare_syntax_cat packedStart
syntax "from" num ("+" ident &"max" packedBound)? : packedStart

-- Bounds are literals. Compute the greatest possible *sum* in Nat, before
-- emitting any word additions, including the base of a relative layout.
private def packedLimit (x : Ident) (bound : TSyntax `packedBound) :
    MacroM (Nat × Term) := do
  match bound with
  | `(packedBound| < $n:num) => return (n.getNat - 1, ← `($x < $n))
  | `(packedBound| <= $n:num) | `(packedBound| $n:num) =>
    return (n.getNat, ← `($x <= $n))
  | _ => Macro.throwUnsupported

private def packedWidth (ty : Ident) : MacroM Nat := do
  match ty.getId with
  | `u8 => return 1
  | `u16 => return 2
  | `u32 | `le32 | `be32 => return 4
  | `u64 | `le64 => return 8
  | `u128 | `le128 => return 16
  | `u256 => return 32
  | _ => Macro.throwErrorAt ty "expected u8, u16, u32, u64, u128, u256, be32, le32, le64, le128 or bytes N"

-- Layout declarations are available without opting into wrapping Nat operators.

-- Keep the established reduction behavior for layouts used in legacy code.
elab "packedBody% " core:term:arg legacy:term:arg : term <= ty => do
  Lean.Elab.Term.elabTermEnsuringType
    (if Adder.Read.adder.coreOnly.get (← getOptions) then core else legacy) ty

private def expandLayout (layout : Ident) (start : Option (TSyntax `packedStart))
    (fields : Array (TSyntax `packedField)) (mode : TSyntax `packedEnd)
    (external : Bool) : MacroM Syntax := do
  let mut names : Array Ident := #[]
  let mut values : Array Term := #[]
  let mut scalars : Array Name := #[]
  let mut accessors : Array (TSyntax `command) := #[]
  let mut direct : Array (Term → MacroM Term) := #[]
  let guardStep (p : Term) (k : Term) : MacroM Term :=
    `(Adder.Core.seq (m := View) (Adder.Core.req $p []) fun _ => $k)
  let mut steps : Array (TSyntax `doElem) := #[]
  let (initial, base, limit) ← if let some s := start then do
    let `(packedStart| from $n:num $[+ $x:ident max $b:packedBound]?) := s | Macro.throwUnsupported
    pure (n.getNat, x, b)
  else pure (0, none, none)
  let mut fixed := if external then 4 else initial
  let mut largest := fixed
  let mut dynamic : Option Term := none
  if let some x := base then
    let (upper, guard) ← packedLimit x limit.get!
    largest := Nat.add largest upper
    dynamic := some x
    direct := direct.push (guardStep guard)
    steps := steps.push (← `(doElem| require! $guard))
  let position (d : Option Term) (n : Nat) : MacroM Term := do
    match d with
    | none => return quote n
    | some x =>
      if n == 0 then return x
      if base.isNone then `(Adder.wadd $(quote n) $x) else `(Adder.wadd $x $(quote n))
  let mut ended := false
  for field in fields do
    if ended then Macro.throwErrorAt field "rest must be the last field"
    let pos ← position dynamic fixed
    match field with
    | `(packedField| nonpayable) =>
      unless external do
        direct := direct.push fun k => `(Adder.Core.seq (m := View) Adder.Core.callValue fun v =>
          Adder.Core.seq (Adder.Core.req (v == 0) []) fun _ => $k)
        steps := steps.push (← `(doElem| require! (← View.callValue) == 0))
    | `(packedField| rest $id:ident) =>
      names := names.push id
      values := values.push pos
      ended := true
    | `(packedField| group $id:ident : $count:packedCount * $stride:num) =>
      let width := stride.getNat
      if width == 0 || width >= 2^256 then Macro.throwErrorAt stride "expected a positive word stride"
      let offset := mkIdentFrom id (id.getId.appendAfter "Offset")
      let projection := mkIdentFrom id (layout.getId ++ offset.getId)
      let accessor := mkIdentFrom id (layout.getId ++ id.getId)
      names := names.push offset
      values := values.push pos
      accessors := accessors.push (← `(def $accessor (h : $layout) (i : Nat) : Nat :=
        Adder.wadd ($projection h) (Adder.wmul i $stride)))
      match count with
      | `(packedCount| $n:num) =>
        let span := Nat.mul n.getNat width
        fixed := Nat.add fixed span
        largest := Nat.add largest span
      | `(packedCount| $len:ident max $bound:packedBound) =>
        unless scalars.contains len.getId do
          Macro.throwErrorAt len "group count must name an earlier scalar"
        let (upper, guard) ← packedLimit len bound
        largest := Nat.add largest (Nat.mul upper width)
        direct := direct.push (guardStep guard)
        steps := steps.push (← `(doElem| require! $guard))
        let span ← `(Adder.wmul $len $stride)
        dynamic ← match dynamic with
          | none => pure (some span)
          | some d => pure (some (← `(Adder.wadd $d $span)))
      | _ => Macro.throwUnsupported
    | `(packedField| slice $id:ident : $len:ident max $bound:packedBound) =>
      unless scalars.contains len.getId do
        Macro.throwErrorAt len "slice length must name an earlier scalar"
      let (upper, guard) ← packedLimit len bound
      largest := Nat.add largest upper
      direct := direct.push (guardStep guard)
      steps := steps.push (← `(doElem| require! $guard))
      names := names.push id
      values := values.push pos
      dynamic ← match dynamic with
        | none => pure (some len)
        | some d => pure (some (← `(Adder.wadd $d $len)))
    | `(packedField| $id:ident : bytes $n:num) =>
      names := names.push id
      values := values.push pos
      fixed := Nat.add fixed n.getNat
      largest := Nat.add largest n.getNat
    | `(packedField| $id:ident : $ty:ident $[== $expected]?) =>
      let width ← packedWidth ty
      let read ← if ty.getId == `le32 then `(ByteSwap.le32 $pos)
        else if ty.getId == `le64 then `(ByteSwap.le64 $pos)
        else if ty.getId == `le128 then `(ByteSwap.le128 $pos)
        else if width == 32 then `(View.loadWord $pos)
        else `(do return Adder.wshr $(quote (Nat.sub 256 (Nat.mul 8 width))) (← View.loadWord $pos))
      direct := direct.push fun k => do
        let raw ← if width == 32 then `(word) else `(Adder.wshr $(quote (256 - 8 * width)) word)
        let value ← match ty.getId with
          | `le32 => `(ByteSwap.reverse32 $raw)
          | `le64 => `(ByteSwap.reverse64 $raw)
          | `le128 => `(ByteSwap.reverse128 $raw)
          | _ => pure raw
        `(Adder.Core.seq (m := View) (Adder.Core.callWord $pos) fun word => let $id := $value; $k)
      steps := steps.push (← `(doElem| let $id ← ($read:term)))
      if let some x := expected then
        direct := direct.push (guardStep (← `($id == $x)))
        steps := steps.push (← `(doElem| require! $id == $x))
      names := names.push id
      values := values.push id
      scalars := scalars.push id.getId
      fixed := Nat.add fixed width
      largest := Nat.add largest width
    | _ => Macro.throwUnsupported
  if names.isEmpty then Macro.throwErrorAt layout "expected at least one packed field"
  if let some x := base then
    if names.any (·.getId == x.getId) then Macro.throwErrorAt x "base offset shadows a field"
  if largest >= 2^256 then Macro.throwErrorAt layout "packed layout exceeds the word address space"
  let pos ← position dynamic fixed
  let check ← match mode with
    | `(packedEnd| exact) => `(doElem| require! $pos == (← View.calldataLength))
    | `(packedEnd| <) => `(doElem| require! $pos < (← View.calldataLength))
    | _ => `(doElem| require! $pos <= (← View.calldataLength))
  let parse := mkIdentFrom layout (layout.getId ++ `parse)
  let read := mkIdentFrom layout (layout.getId ++ `read)
  let mut body ← `(do $check:doElem; k ⟨$values,*⟩)
  for step in steps.reverse do body ← `(do $step:doElem; ($body:term))
  let cond ← match mode with
    | `(packedEnd| exact) => `($pos == size)
    | `(packedEnd| <) => `(decide ($pos < size))
    | _ => `(decide ($pos <= size))
  let mut core ← `(Adder.Core.seq (m := View) Adder.Core.callSize fun size =>
    Adder.Core.seq (Adder.Core.req $cond []) fun _ => k ⟨$values,*⟩)
  for step in direct.reverse do core ← step core
  body ← `(packedBody% ($core) ($body))
  if external then
    let parser := mkIdentFrom layout (layout.getId ++ `parseExternal)
    return (← `(@[packed_parser] def $parser {α : Type} (k : $layout → View α) : View α := $body)).raw
  let bases := base.toArray
  let decls ← `(structure $layout where
      ($names* : Nat)
    def $parse {α : Type} $[($bases : Nat)]* (k : $layout → View α) : View α := $body
    def $read $[($bases : Nat)]* : View $layout := $parse $bases* (packedBody% Adder.Core.ret pure))
  return mkNullNode (#[decls.raw] ++ accessors.map TSyntax.raw)

/-- Declare a structure of Nat values and byte offsets. `Header.read` is a
    View. `Header.parse k` places the continuation directly after the guards.

    packedLayout! Header [len : u16, nonpayable, key : bytes 20,
      slice body : len max 1024, rest trailer] <

    A group such as `group rows : 4 * 16` or `group rows : n max 4 * 16`
    exposes `h.rows i` for i below the count. Strides are bytes.
    Scalars are big-endian unless prefixed with le. Bytes, slices and rest store their starting
    offsets. Only earlier scalars can size slices. The final mode compares
    the consumed prefix with calldata length (exact, < or <=). A relative
    layout may start `from 4 + offset max < 65536`. -/
scoped macro "packedLayout! " layout:ident start:(packedStart)?
    "[" fields:packedField,+ "]" mode:packedEnd : command => do
  let decls ← expandLayout layout start fields.getElems mode false
  if let some s := start then
    unless s matches `(packedStart| from 4) do return ⟨decls⟩
  let parser ← expandLayout layout start fields.getElems mode true
  return ⟨mkNullNode #[decls, parser]⟩

end Adder.Surface

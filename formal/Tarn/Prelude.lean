/-
Open Tarn.Prelude locally around a contract. The reader sees the operations
of Plain directly, including inside Array Nat and for loops.
-/
import Tarn.Surface.Read
import Tarn.Surface.Forward
import Tarn.Surface.PreludeSpec
import Tarn.Surface.Cursor
import Tarn.Surface.Packed
import Tarn.Surface.Checked
import Tarn.Surface.Buffer
import Tarn.Surface.Table
import Tarn.Surface.SurfaceAbi
import Tarn.Surface.Dispatch

namespace Tarn.Library
open Lean Elab

-- Register the equation after both functions exist. Record the names so
-- imported implementations participate in exactly the same portfolio.
syntax (name := impl) &"impl " ident ident : attr

initialize implementations : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := Array.flatten
  }

initialize registerBuiltinAttribute {
  name := `impl
  descr := "Verified implementation equation, spec args = fast args"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    unless kind == .global do throwError "impl must be global"
    let target ← realizeGlobalConstNoOverloadWithInfo stx[1]
    let fast ← realizeGlobalConstNoOverloadWithInfo stx[2]
    let info ← getConstInfo decl
    unless info.isTheorem do throwError "impl belongs on an equality theorem"
    let some (_, lhs, rhs) := info.type.getForallBody.eq? |
      throwError "expected a proof of {target} … = {fast} …"
    unless lhs.isAppOf target && rhs.isAppOf fast && target != fast do
      throwError "expected {target} on the left and {fast} on the right"
    modifyEnv fun env => implementations.addEntry env (target,decl)
}

end Tarn.Library

namespace Tarn.Prelude

-- Keep the element type syntactically Nat, even under Array.
scoped notation "Word" => Nat
scoped notation "U256" => Nat

-- Preserve the slice constructor for the reader of keccakBytes.
scoped notation "calldataSlice" => Tarn.dataBytes

/-- Require a nonzero word in a May block. -/
scoped macro "require! " flag:term : doElem => `(doElem| if ($flag : Nat) = 0 then throw [])

scoped macro "requireErr! " flag:term ", " code:term : doElem =>
  `(doElem| if ($flag : Nat) = 0 then throw (customError $code))

scoped macro (name := zeroArray) "zeros " n:term:arg : term => `(Array.replicate $n (0 : Nat))

scoped macro (name := arrayWrite) (priority := high) a:ident noWs "[" i:term "]" " := " v:term : doElem =>
  `(doElem| $a:ident := Array.set! $a $i $v)

open Lean Elab Term Meta in
scoped elab:max (name := arrayRead) (priority := high) a:term noWs "[" i:term "]" : term <= expected => do
  let xs ← elabTerm a none
  if Read.isArr (← instantiateMVars (← whnf (← inferType xs))) then
    return ← mkAppM ``GetElem?.getElem! #[xs, ← elabTermEnsuringType i (mkConst ``Nat)]
  elabTerm (← `(getElem $a $i (by get_elem_tactic))) expected

-- Expand to the exact calls recognized by the precompile reader.
scoped macro "sha256 " cd:term:arg input:term:arg : term =>
  `(Tarn.precompileWord $cd .sha256 $input)
scoped notation "modexp" => Tarn.modexpWord
scoped macro "ecrecover " cd:term:arg digest:term:arg v:term:arg r:term:arg s:term:arg : term =>
  `(Tarn.precompileWord $cd .ecRecover ([$digest, $v, $r, $s].flatMap Tarn.wordBytes))
scoped macro "p256Verify " cd:term:arg digest:term:arg r:term:arg s:term:arg x:term:arg y:term:arg : term =>
  `(Tarn.precompileWord $cd .p256Verify ([$digest, $r, $s, $x, $y].flatMap Tarn.wordBytes))

-- A proof for a longer ABI head also discharges the shared prefix check.
@[simp↓] theorem headPrefix (cd : Call) (n : Nat) (h : ¬dataSize cd < n + 32) :
    wlt (dataSize cd) n = 0 := by
  unfold wlt
  split <;> omega

section
open Lean Meta Elab Term Command

/-- Resolve the signature of each method in declaration order. -/
def contractRoutes (fs : Array Ident) (signatures : Array (Option String)) :
    CommandElabM (Array (Name × String)) := do
  let mut routes := #[]
  for f in fs, sig in signatures do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
    let signature ← liftCoreM <| ABI.registerMethod n f sig
    routes := routes.push (n,signature)
  return routes

end

-- Array indices and packed lanes use wrapping arithmetic on Nat.
-- Opt in separately from the legacy word-valued predicates.
end Tarn.Prelude
namespace Tarn.Surface.WordOps
scoped infixl:65 (priority := high) " + " => Tarn.wadd
scoped infixl:65 (priority := high) " - " => Tarn.wsub
scoped infixl:70 (priority := high) " * " => Tarn.wmul
scoped infixl:70 (priority := high) " / " => Tarn.wdiv
scoped infixl:70 (priority := high) " % " => Tarn.wmod
scoped infixl:60 (priority := high) " &&& " => Tarn.wand
scoped infixl:55 (priority := high) " ||| " => Tarn.wor
scoped infixl:58 (priority := high) " ^^^ " => Tarn.wxor
scoped notation:75 (priority := high) x:75 " <<< " s:76 => Tarn.wshl s x
scoped notation:75 (priority := high) x:75 " >>> " s:76 => Tarn.wshr s x

end Tarn.Surface.WordOps
namespace Tarn.Prelude
scoped infixl:65 (priority := high) " + " => Tarn.wadd
scoped infixl:65 (priority := high) " - " => Tarn.wsub
scoped infixl:70 (priority := high) " * " => Tarn.wmul
scoped infixl:70 (priority := high) " / " => Tarn.wdiv
scoped infixl:70 (priority := high) " % " => Tarn.wmod
scoped infixl:60 (priority := high) " &&& " => Tarn.wand
scoped infixl:55 (priority := high) " ||| " => Tarn.wor
scoped infixl:58 (priority := high) " ^^^ " => Tarn.wxor
scoped notation:75 (priority := high) x:75 " <<< " s:76 => Tarn.wshl s x
scoped notation:75 (priority := high) x:75 " >>> " s:76 => Tarn.wshr s x

-- In a guard emit the proposition expected by if. In a word context
-- emit the 0/1 comparison directly.
open Lean Elab Term in
private def comparison (word : Term) (ty : Expr) : TermElabM Expr := do
  let ty ← instantiateMVars ty
  if ty.isMVar || ty.isProp then elabTerm (← `($word ≠ 0)) ty
  else elabTerm word ty

scoped elab:50 (priority := high) a:term:51 " < " b:term:51 : term <= ty => do
  comparison (← `(Tarn.wlt $a $b)) ty

scoped elab:50 (priority := high) a:term:51 " == " b:term:51 : term <= ty => do
  comparison (← `(Tarn.weq $a $b)) ty

scoped elab:50 (priority := high) a:term:51 " != " b:term:51 : term <= ty => do
  comparison (← `(Tarn.wiszero (Tarn.weq $a $b))) ty

scoped elab:50 (priority := high) a:term:51 " > " b:term:51 : term <= ty => do
  comparison (← `(Tarn.wlt $b $a)) ty

scoped elab:50 (priority := high) a:term:51 " >= " b:term:51 : term <= ty => do
  comparison (← `(Tarn.wiszero (Tarn.wlt $a $b))) ty

scoped elab:50 (priority := high) a:term:51 " <= " b:term:51 : term <= ty => do
  comparison (← `(Tarn.wiszero (Tarn.wlt $b $a))) ty

-- Truth means nonzero, including for inputs other than comparison flags.
-- Prelude is also open in metaprograms using Lean's ordinary Bool.
open Lean Elab Term in
private def logical (word boolean : Term) (ty : Expr) : TermElabM Expr := do
  if let some e ← observing? (withoutErrToSorry (comparison word ty)) then return e
  elabTerm boolean ty

scoped elab:40 (priority := high) "!" a:term:40 : term <= ty => do
  logical (← `(Tarn.wiszero $a)) (← `(Bool.not $a)) ty

scoped elab:35 (priority := high) a:term:35 " && " b:term:36 : term <= ty => do
  logical (← `(if ($a : Nat) = 0 then (0 : Nat) else Tarn.wiszero (Tarn.wiszero $b)))
    (← `(Bool.and $a $b)) ty

scoped elab:30 (priority := high) a:term:30 " || " b:term:31 : term <= ty => do
  logical (← `(if ($a : Nat) = 0 then Tarn.wiszero (Tarn.wiszero $b) else (1 : Nat)))
    (← `(Bool.or $a $b)) ty

-- Keep individual comparisons visible to Cnd.fails and check the right
-- conjunct only after the left one has passed.
scoped macro_rules
  | `(doElem| require! ($x)) => `(doElem| require! $x)
  | `(doElem| require! $x && $y) => `(doElem| do require! $x; require! $y)
  | `(doElem| requireErr! ($x), $code) => `(doElem| requireErr! $x, $code)
  | `(doElem| requireErr! $x && $y, $code) =>
    `(doElem| do requireErr! $x, $code; requireErr! $y, $code)

/-- Initialize a word array via a zero allocation followed by a bounded loop. -/
scoped macro "Array.fill " n:term:arg v:term:arg : term =>
  `(Id.run kernel_do
    let count := $n
    let value := $v
    let mut buf := Array.replicate count 0
    for i in [0:count] do
      buf := buf.set! i value
    return buf)

/- The same static list as spelling out the reads. Bind the array once. -/
open Lean in
scoped macro "returnWords! " n:num a:term:arg : term => do
  let items ← (Array.range n.getNat).mapM fun i => `(buf[$(quote i)]!)
  `(let buf : Array Nat := $a; ([$items,*] : List Nat))

-- Word-specialized forms. Keep the index loop visible to plain_kernel.
scoped macro "Array.tabulate " n:term:arg f:term:arg : term =>
  `(Id.run kernel_do
    let count : Nat := $n
    let fn : Nat → Nat := $f
    let mut buf := zeros count
    for i in [0:count] do
      buf[i] := fn i
    return buf)

scoped macro "Array.map " f:term:arg a:term:arg : term =>
  `(let xs : Array Nat := $a
    Array.tabulate xs.size (fun i => ($f : Nat → Nat) xs[i]))

scoped macro "Array.zipWith " f:term:arg a:term:arg b:term:arg : term =>
  `(let xs : Array Nat := $a
    let ys : Array Nat := $b
    let n := if xs.size < ys.size then xs.size else ys.size
    Array.tabulate n (fun i => ($f : Nat → Nat → Nat) xs[i] ys[i]))

scoped macro "Array.foldl " f:term:arg init:term:arg a:term:arg : term =>
  `(Id.run kernel_do
    let xs : Array Nat := $a
    let fn : Nat → Nat → Nat := $f
    let mut acc : Nat := $init
    for i in [0:xs.size] do
      acc := fn acc xs[i]
    return acc)

-- Comparisons already produce canonical flags. Other predicates need
-- normalization before the bitwise reduction, even for nonzero even words.
open Lean Elab Term in
scoped elab "predicateFlag% " x:term:arg : term => do
  let e ← instantiateMVars (← elabTermEnsuringType x (mkConst ``Nat))
  let test := e.consumeMData.headBeta.consumeMData
  if test.isAppOf ``wlt || test.isAppOf ``weq || test.isAppOf ``wiszero then return e
  return mkApp (mkConst ``wiszero) (mkApp (mkConst ``wiszero) e)

scoped macro "Array.all " a:term:arg p:term:arg : term =>
  `(Array.foldl (fun acc x => Tarn.wand acc (predicateFlag% (($p : Nat → Nat) x))) 1 $a)

scoped macro "Array.any " a:term:arg p:term:arg : term =>
  `(Array.foldl (fun acc x => Tarn.wor acc (predicateFlag% (($p : Nat → Nat) x))) 0 $a)

/-- Build n words in increasing lane order. The callback must produce a
    value fitting one lane. Larger results spill into the next lane. -/
scoped macro "PackedBuf.init " width:term:arg n:term:arg f:term:arg : term =>
  `(show May (Array Nat) from kernel_do
    let w : Lane := $width
    let count : Nat := $n
    let fn : Nat → Nat := $f
    let mut buf := zeros count
    for j in [0:count * w.count] do
      let i := j / w.count
      let shift := w.shift j
      let y := fn j
      buf[i] := buf[i] ||| (y <<< shift)
    return buf)

end Tarn.Prelude

namespace Tarn
scoped macro (priority := low) "revert! " code:term : doElem =>
  `(doElem| throw $code)
end Tarn

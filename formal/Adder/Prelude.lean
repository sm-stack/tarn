/-
Open Adder.Prelude locally around a contract. The reader sees the operations
of Plain directly, including inside Array Nat and for loops.
-/
import Adder.Read
import Adder.PreludeABI

namespace Adder.Prelude

export Adder (Call May Outcome)

-- Keep the element type syntactically Nat, even under Array.
scoped notation "Word" => Nat
scoped notation "U256" => Nat

/-- ABI argument i after the four-byte selector, zero padded like CALLDATALOAD. -/
def argWord (cd : Call) (i : Nat) := cd (wadd 4 (wmul 32 i))
def arg0 (cd : Call) := cd 4
def arg1 (cd : Call) := cd 36

-- Preserve the slice constructor for the reader of keccakBytes.
scoped notation "calldataSlice" => Adder.dataBytes

def selector (cd : Call) := wshr 224 (cd 0)

/-- A word flag for a nonpayable call with at least n static argument words. -/
def matchSelector (cd : Call) (sig n : Nat) :=
  wand (weq (selector cd) sig)
    (wand (wiszero (callValue cd)) (wiszero (wlt (dataSize cd) (4 + 32 * n))))

/-- Require a nonzero word in a pure Outcome. -/
def ensure (flag : Nat) (rest : Outcome) := Outcome.require flag [] rest

/-- Require a nonzero word in a May block. -/
scoped macro "require! " flag:term : doElem => `(doElem| if ($flag : Nat) = 0 then throw [])

/-- Revert payload of a Solidity custom error without arguments. -/
def customError (code : Nat) := Adder.selectorBytes code

scoped macro "requireErr! " flag:term ", " code:term : doElem =>
  `(doElem| if ($flag : Nat) = 0 then throw (customError $code))

-- Check head and tail independently of any wrapped address. The head
-- must contain the slot, and the aligned offset must point past that slot
-- with a full length word remaining. Only a valid offset can reach success.
private def abiTail (cd : Call) (slot : Nat) (capacity : Nat → Nat) : May (Nat × Nat) := do
  let size := dataSize cd
  let rel := argWord cd slot
  let head := wand (wiszero (wlt size 36)) (wlt slot (wdiv (wsub size 4) 32))
  let aligned := wand (wiszero (wmod rel 32)) (wlt slot (wdiv rel 32))
  let valid := wand (wand head aligned) (wiszero (wlt (wsub size 36) rel))
  let start := wadd rel 36
  let len := cd (wadd rel 4)
  -- Count complete words of room. Never multiply an untrusted count.
  let room := capacity (wdiv (wsub size start) 32)
  let fits := wand valid (wiszero (wlt room len))
  require! fits
  -- Branchless layouts can execute an unselected route's hash too.
  -- Mask invalid lengths even on paths that skip the requirement.
  return (start, wmul len fits)

/-- Absolute byte offset and length. Require the entire padded tail. -/
def abiBytes (cd : Call) (slot : Nat) : May (Nat × Nat) := abiTail cd slot (fun n => wmul n 32)

/-- Absolute byte offset and number of complete elements. -/
def abiUintArray (cd : Call) (slot : Nat) : May (Nat × Nat) := abiTail cd slot (fun n => n)

def abiBytes32Array := abiUintArray

-- Expand to the exact calls recognized by the precompile reader.
scoped macro "sha256 " cd:term:arg input:term:arg : term =>
  `(Adder.precompileWord $cd .sha256 $input)
scoped notation "modexp" => Adder.modexpWord
scoped macro "ecrecover " cd:term:arg digest:term:arg v:term:arg r:term:arg s:term:arg : term =>
  `(Adder.precompileWord $cd .ecRecover ([$digest, $v, $r, $s].flatMap Adder.wordBytes))
scoped macro "p256Verify " cd:term:arg digest:term:arg r:term:arg s:term:arg x:term:arg y:term:arg : term =>
  `(Adder.precompileWord $cd .p256Verify ([$digest, $r, $s, $x, $y].flatMap Adder.wordBytes))

open Lean in
private def dispatchRoutes (cd : Term) (routes : Array Term) (may : Bool) : MacroM Term := do
  let mut rest : Option Term := none
  let mut annotations := 0
  for item in routes.reverse do
    let (sig, arity, result, offsets) ← match item with
      | `(($abi:str, $result)) => do
        match ABI.route abi.getString with
        | .error msg => Macro.throwErrorAt abi msg
        | .ok (id, words, slots) =>
          pure (quote id, quote words, result, slots.filter (· + 1 < words))
      | `(($sig, $arity, $result)) => pure (sig, arity, result, #[])
      | `(($sig:num, $arity:num, $result, $_:str)) => pure (⟨sig.raw⟩, ⟨arity.raw⟩, result, #[])
      | _ => Macro.throwErrorAt item "expected (signature, handler) or (selector, argument count, handler) with an optional ABI signature"
    if let `(($_:str, $_)) := item then annotations := annotations + 1
    if let `(($_, $_, $_, $_:str)) := item then annotations := annotations + 1
    let mut flag ← `(matchSelector $cd $sig $arity)
    -- A decoder knows only its slot. Here we also know the full head.
    for slot in offsets do
      flag ← `(Adder.wand $flag (Adder.wiszero (Adder.wlt (argWord $cd $(quote slot)) (32 * $arity))))
    let yes ← if may then pure result else `(Adder.Outcome.returns $result)
    rest := some (← match rest with
      | none => if may then `(if $flag ≠ 0 then $yes else throw []) else `(ensure $flag $yes)
      | some other => `(if $flag ≠ 0 then $yes else $other))
  if annotations != 0 && annotations != routes.size then
    Macro.throwError "include ABI signatures on every route or set signatures in Adder.toml"
  return rest.get!

/-- Route a nonpayable call to a list of result words. -/
scoped macro "dispatch! " cd:term:arg " [" routes:term,+ "]" : term =>
  dispatchRoutes cd routes.getElems false

/-- Route a nonpayable call to a May handler, preserving its revert data. -/
scoped macro "dispatchMay! " cd:term:arg " [" routes:term,+ "]" : term =>
  dispatchRoutes cd routes.getElems true

scoped infixl:65 (priority := high) " + " => Adder.wadd
scoped infixl:65 (priority := high) " - " => Adder.wsub
scoped infixl:70 (priority := high) " * " => Adder.wmul
scoped infixl:70 (priority := high) " / " => Adder.wdiv
scoped infixl:70 (priority := high) " % " => Adder.wmod
scoped infixl:60 (priority := high) " &&& " => Adder.wand
scoped infixl:55 (priority := high) " ||| " => Adder.wor
scoped infixl:58 (priority := high) " ^^^ " => Adder.wxor
scoped notation:75 (priority := high) x:75 " <<< " s:76 => Adder.wshl s x
scoped notation:75 (priority := high) x:75 " >>> " s:76 => Adder.wshr s x

-- In a guard emit the proposition expected by if. In a word context
-- emit the 0/1 comparison directly.
open Lean Elab Term in
private def comparison (word : Term) (ty : Expr) : TermElabM Expr := do
  let ty ← instantiateMVars ty
  if ty.isMVar || ty.isProp then elabTerm (← `($word ≠ 0)) ty
  else elabTerm word ty

scoped elab:50 (priority := high) a:term:51 " < " b:term:51 : term <= ty => do
  comparison (← `(Adder.wlt $a $b)) ty

scoped elab:50 (priority := high) a:term:51 " == " b:term:51 : term <= ty => do
  comparison (← `(Adder.weq $a $b)) ty

scoped elab:50 (priority := high) a:term:51 " != " b:term:51 : term <= ty => do
  comparison (← `(Adder.wiszero (Adder.weq $a $b))) ty

scoped elab:50 (priority := high) a:term:51 " > " b:term:51 : term <= ty => do
  comparison (← `(Adder.wlt $b $a)) ty

scoped elab:50 (priority := high) a:term:51 " >= " b:term:51 : term <= ty => do
  comparison (← `(Adder.wiszero (Adder.wlt $a $b))) ty

scoped elab:50 (priority := high) a:term:51 " <= " b:term:51 : term <= ty => do
  comparison (← `(Adder.wiszero (Adder.wlt $b $a))) ty

/-- Initialize a word array via a zero allocation followed by a bounded loop. -/
scoped macro "Array.fill " n:term:arg v:term:arg : term =>
  `(Id.run do
    let count := $n
    let value := $v
    let mut buf := Array.replicate count 0
    for i in [0:count] do
      buf := buf.set! i value
    return buf)

end Adder.Prelude

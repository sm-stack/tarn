/-
Open Adder.Prelude locally around a contract. The reader sees the operations
of Plain directly, including inside Array Nat and for loops.
-/
import Adder.Read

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

scoped infixl:65 (priority := high) " + " => Adder.wadd
scoped infixl:65 (priority := high) " - " => Adder.wsub
scoped infixl:70 (priority := high) " * " => Adder.wmul
scoped infixl:60 (priority := high) " &&& " => Adder.wand
scoped infixl:55 (priority := high) " ||| " => Adder.wor
scoped infixl:58 (priority := high) " ^^^ " => Adder.wxor
scoped notation:75 (priority := high) x:75 " <<< " s:76 => Adder.wshl s x
scoped notation:75 (priority := high) x:75 " >>> " s:76 => Adder.wshr s x

-- In a guard, keep the proposition Lean's if expects. In a word
-- expression, emit the 0/1 comparison directly.
open Lean Elab Term in
scoped elab:50 (priority := high) a:term:51 " < " b:term:51 : term <= ty => do
  let ty ← instantiateMVars ty
  if ty.isMVar || ty.isProp then elabTerm (← `(Adder.wlt $a $b ≠ 0)) ty
  else elabTerm (← `(Adder.wlt $a $b)) ty

open Lean Elab Term in
scoped elab:50 (priority := high) a:term:51 " == " b:term:51 : term <= ty => do
  let ty ← instantiateMVars ty
  if ty.isMVar || ty.isProp then elabTerm (← `(Adder.weq $a $b ≠ 0)) ty
  else elabTerm (← `(Adder.weq $a $b)) ty


/-- Route a nonpayable call by selector, minimum argument count and result words.
    The last guard rejects unmatched calls. All branches return the same number of words. -/
scoped macro "dispatch! " cd:term:arg " [" routes:term,+ "]" : term => do
  let mut rest : Option (Lean.TSyntax `term) := none
  let mut annotations := 0
  for item in routes.getElems.reverse do
    let (sig, arity, result) ← match item with
      | `(($sig, $arity, $result)) => pure (sig, arity, result)
      | `(($sig:num, $arity:num, $result, $_:str)) => pure (⟨sig.raw⟩, ⟨arity.raw⟩, result)
      | _ => Lean.Macro.throwErrorAt item "expected (selector, argument count, result words) with an optional ABI signature"
    if let `(($_, $_, $_, $_:str)) := item then annotations := annotations + 1
    let flag ← `(matchSelector $cd $sig $arity)
    let yes ← `(Adder.Outcome.returns $result)
    rest := some (← match rest with
      | none => `(ensure $flag $yes)
      | some other => `(if $flag ≠ 0 then $yes else $other))
  if annotations != 0 && annotations != routes.getElems.size then
    Lean.Macro.throwError "include ABI signatures on every dispatch! route or set signatures in Adder.toml"
  return rest.get!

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

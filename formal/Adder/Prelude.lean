/-
Open Adder.Prelude locally around a contract. The reader sees the operations
of Plain directly, including inside Array Nat and for loops.
-/
import Adder.Read
import Adder.Cursor
import Adder.PreludeABI

def Adder.Call.byteAt (cd : Adder.Call) (o : Nat) := Adder.wbyte 0 (cd o)

namespace Adder.Prelude

export Adder (Call May Outcome wclz)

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

scoped macro (name := zeroArray) "zeros " n:term:arg : term => `(Array.replicate $n (0 : Nat))

scoped macro (name := arrayWrite) (priority := high) a:ident noWs "[" i:term "]" " := " v:term : doElem =>
  `(doElem| $a:ident := Array.set! $a $i $v)

open Lean Elab Term Meta in
scoped elab:max (name := arrayRead) (priority := high) a:term noWs "[" i:term "]" : term <= expected => do
  let xs ← elabTerm a none
  if Read.isArr (← instantiateMVars (← whnf (← inferType xs))) then
    return ← mkAppM ``GetElem?.getElem! #[xs, ← elabTermEnsuringType i (mkConst ``Nat)]
  elabTerm (← `(getElem $a $i (by get_elem_tactic))) expected

scoped macro (name := errorDecl) "error! " id:ident "(" ")" : command => do
  let sig := id.getId.getString! ++ "()"
  let code := ABI.keccak256 (sig.toUTF8.data.toList.map UInt8.toNat) >>> 224
  `(def $id : Nat := $(Lean.quote code))

structure BytesSlice where
  off : Word
  len : Word

structure ArraySlice where
  off : Word
  len : Word

def keccakSlice (cd : Call) (s : BytesSlice) := Adder.keccakBytes cd (Adder.dataBytes cd s.off s.len)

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

section
open Lean Meta Elab Term Command

-- Elaborate the result once. Project the fields of a local, never copies
-- of a call that may itself allocate, loop or revert.
elab "abi_words% " width:num x:term:arg : term => do
  let v ← elabTerm x none
  let t ← whnf (← inferType v)
  let may := t.isAppOfArity ``Except 2
  let result ← if may then whnf t.appArg! else pure t
  let n ← Read.staticWords result
  unless n == width.getNat do throwErrorAt x "ABI declares {width.getNat} results but the function returns {n} words"
  let m := mkApp (mkConst ``Except [0,0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
  let pack (r : Expr) := do
    let ws ← mkListLit (mkConst ``Nat) (← Read.encodeFields r).toList
    mkAppOptM ``Pure.pure #[some m, none, none, some ws]
  if may then
    let k ← withLocalDeclD `result result fun r => do mkLambdaFVars #[r] (← pack r)
    mkAppOptM ``Bind.bind #[some m, none, none, none, some v, some k]
  else
    withLetDecl `result result v fun r => do mkLetFVars #[r] (← pack r)

private def handler (cd : Ident) (name : Name) (sig : String) : TermElabM Term := do
  let .ok (inputs, outputs) := ABI.types sig | throwError "invalid ABI signature {sig}"
  if outputs.any (fun t => t.contains '[' || t == "bytes" || t == "string") then
    throwError "{name}: ABI results must be static words"
  let params ← forallTelescope (← getConstInfo name).type fun xs _ => xs.mapM fun x => do whnf (← inferType x)
  let call := params[0]?.any (·.isConstOf ``Call)
  unless params.size == inputs.size + call.toNat do throwError "{name}: expected {inputs.size} ABI parameters and an optional leading Call"
  let mut app : Term := mkIdent (`_root_ ++ name)
  if call then app ← `($app $cd)
  let mut decoders : Array (Ident × Term) := #[]
  for i in [:inputs.size] do
    let t := params[i + call.toNat]!
    let ty := inputs[i]!
    let slot := quote i
    let arg ← if ty == "bytes" || ty == "uint256[]" || ty == "bytes32[]" then do
      let bytes := ty == "bytes"
      let slice := if bytes then ``BytesSlice else ``ArraySlice
      unless t.isConstOf slice do throwError "{name}: input {i+1} ({ty}) expects {slice}"
      let pair := mkIdent (Name.mkSimple s!"slice{i}")
      let decoder ← if bytes then `(abiBytes $cd $slot) else `(abiUintArray $cd $slot)
      decoders := decoders.push (pair, decoder)
      if bytes then `(BytesSlice.mk $pair.1 $pair.2) else `(ArraySlice.mk $pair.1 $pair.2)
    else do
      unless t.isConstOf ``Nat && !ty.contains '[' && ty != "string" do
        throwError "{name}: input {i+1} ({ty}) expects a single Word, bytes or uint256[]"
      `(argWord $cd $slot)
    app ← `($app $arg)
  let mut body ← `(abi_words% $(Syntax.mkNumLit (toString outputs.size)) ($app))
  for (pair, decoder) in decoders.reverse do
    body ← `(Bind.bind $decoder (fun $pair => $body))
  return body

/-- Synthesize a transparent entry in the generated project module. -/
def exportContract (name : Name) : CommandElabM Name := do
  let routes := ABI.routes.getState (← getEnv)
  if routes.isEmpty then return name
  let entry := name ++ `entry
  let cd := mkIdent `cd
  let mut items := #[]
  let mut seen := #[]
  let mut width := none
  for (f,sig) in routes do
    let .ok (selector, _, _) := ABI.route sig | throwError "invalid ABI signature {sig}"
    let .ok (_, outputs) := ABI.types sig | throwError "invalid ABI signature {sig}"
    if let some n := width then
      unless n == outputs.size do
        throwError "{f}: all routes of one kernel must return the same number of words (expected {n}, got {outputs.size})"
    width := some outputs.size
    if seen.contains selector then throwError "duplicate selector for {f}"
    seen := seen.push selector
    let body ← liftTermElabM <| handler cd f sig
    items := items.push (← `(($(quote sig), $body)))
  elabCommand (← `(def $(mkIdent (`_root_ ++ entry)) ($cd : Adder.Call) : Adder.May (List Nat) :=
    dispatchMay! $cd [$items,*]))
  return entry

end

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

-- Truth means nonzero, including for inputs other than comparison flags.
-- Prelude is also open in metaprograms using Lean's ordinary Bool.
open Lean Elab Term in
private def logical (word boolean : Term) (ty : Expr) : TermElabM Expr := do
  if let some e ← observing? (withoutErrToSorry (comparison word ty)) then return e
  elabTerm boolean ty

scoped elab:40 (priority := high) "!" a:term:40 : term <= ty => do
  logical (← `(Adder.wiszero $a)) (← `(Bool.not $a)) ty

scoped elab:35 (priority := high) a:term:35 " && " b:term:36 : term <= ty => do
  logical (← `(if ($a : Nat) = 0 then (0 : Nat) else Adder.wiszero (Adder.wiszero $b)))
    (← `(Bool.and $a $b)) ty

scoped elab:30 (priority := high) a:term:30 " || " b:term:31 : term <= ty => do
  logical (← `(if ($a : Nat) = 0 then Adder.wiszero (Adder.wiszero $b) else (1 : Nat)))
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
  `(Id.run do
    let count := $n
    let value := $v
    let mut buf := Array.replicate count 0
    for i in [0:count] do
      buf := buf.set! i value
    return buf)

end Adder.Prelude

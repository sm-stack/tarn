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

namespace Tarn.ABI
open Lean Meta

syntax (name := abiError) &"abi_error " str : attr

initialize errors : SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := Array.flatten
  }

initialize registerBuiltinAttribute {
  name := `abiError
  descr := "Solidity error declaration"
  add := fun decl stx _ => do
    if let .original .. := stx[0].getHeadInfo then
      throwErrorAt stx "use error! to declare a Solidity error"
    let sig := stx[1].isStrLit?.getD ""
    modifyEnv fun env => errors.addEntry env (decl, sig)
}

end Tarn.ABI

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

scoped macro (name := errorDecl) "error! " id:ident "(" ")" : command => do
  let sig := id.getId.getString! ++ "()"
  let code := ABI.keccak256 (sig.toUTF8.data.toList.map UInt8.toNat) >>> 224
  `(@[abi_error $(Lean.quote sig)] def $id : Nat := $(Lean.quote code))

end Tarn.Prelude

namespace Tarn.Surface

open Lean in
scoped macro "error! " id:ident "(" fields:(ident ident),* ")" : command => do
  let mut params := #[]
  let mut names := #[]
  let mut types := #[]
  let mut values := #[]
  for field in fields.getElems do
    let ty := field.raw[0].getId.toString
    let arg : Ident := ⟨field.raw[1]⟩
    let t ← match ty with
      | "uint256" => `(Tarn.U256)
      | "bytes32" => `(Tarn.Bytes32)
      | "address" => `(Tarn.Address)
      | _ => do
        let some bits := ABI.signedBits? ty |
          Macro.throwErrorAt field "expected uint256, int8 through int256, bytes32 or address"
        `(Tarn.IntN $(quote bits))
    params := params.push (ty ++ " " ++ arg.getId.toString)
    names := names.push arg
    types := types.push t
    values := values.push (← `(($arg).val))
  if params.size > 8 then Macro.throwError "at most eight error arguments"
  let sig := id.getId.getString! ++ "(" ++ String.intercalate "," params.toList ++ ")"
  let .ok (code,_,_) := ABI.route sig | Macro.throwError "invalid error signature"
  `(@[abi_error $(quote sig)] def $id $[($names : $types)]* : List Nat :=
    Tarn.errorPayload $(quote code) [$values,*])

end Tarn.Surface
namespace Tarn.Prelude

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

open Lean in
private def dispatchRoutes (cd : Term) (routes : Array Term) (may : Bool) : MacroM Term := do
  let mut parsed := #[]
  let mut annotations := 0
  for item in routes do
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
    parsed := parsed.push (sig, arity, result, offsets)
  if annotations != 0 && annotations != routes.size then
    Macro.throwError "include ABI signatures on every route or set signatures in Tarn.toml"
  -- Explicit selector routes may use an expression for the arity. For
  -- unknown widths only the four selector bytes are common.
  let minimum := (parsed.map fun (_,a,_,_) => a.raw.isNatLit?.getD 0).min?.getD 0
  let reject (bad body : Term) : MacroM Term :=
    if may then `(if $bad ≠ 0 then throw [] else $body) else `(ensure (Tarn.wiszero $bad) $body)
  let mut rest : Option Term := none
  for (sig, arity, result, offsets) in parsed.reverse do
    let mut arm ← if may then pure result else `(Tarn.Outcome.returns $result)
    -- A decoder knows only its slot. Here we also know the full head.
    let overlaps ← offsets.mapM fun slot => `(Tarn.wlt (argWord $cd $(quote slot)) (32 * $arity))
    if routes.size == 1 then
      let mut flag ← `(matchSelector $cd $sig $arity)
      for bad in overlaps do flag ← `(Tarn.wand $flag (Tarn.wiszero $bad))
      if may then return ← `(if $flag ≠ 0 then $arm else throw [])
      return ← `(ensure $flag $arm)
    let mut invalid := overlaps
    if arity.raw.isNatLit? != some minimum then
      invalid := invalid.push (← `(Tarn.wlt (Tarn.dataSize $cd) (4 + 32 * $arity)))
    if let some first := invalid[0]? then
      arm ← reject (← invalid[1:].foldlM (fun a b => `(Tarn.wor $a $b)) first) arm
    -- Each head includes the selector, even for zero-argument routes.
    rest := some (← match rest with
      | some next => `(if Tarn.weq sel $sig ≠ 0 then $arm else $next)
      | none =>
        -- Pure Outcome branches must end in equal-width returns.
        if may then `(if Tarn.weq sel $sig ≠ 0 then $arm else throw [])
        else `(ensure (Tarn.weq sel $sig) $arm))
  let chain ← `(let sel := Tarn.wshr 224 (Tarn.Call.word $cd 0)
                $(rest.get!))
  -- Keep the selector-only guard in the same positive form as
  -- matchSelector for proofs that unfold a zero-argument dispatcher.
  if minimum == 0 then
    let valid ← `(Tarn.wand (Tarn.wiszero (Tarn.callValue $cd))
      (Tarn.wiszero (Tarn.wlt (Tarn.dataSize $cd) 4)))
    if may then return ← `(if $valid ≠ 0 then $chain else throw [])
    return ← `(ensure $valid $chain)
  let invalid ← `(Tarn.wor (Tarn.callValue $cd)
    (Tarn.wlt (Tarn.dataSize $cd) $(quote (4 + 32 * minimum))))
  reject invalid chain

/-- Route a nonpayable call to a list of result words. -/
scoped macro "dispatch! " cd:term:arg " [" routes:term,+ "]" : term =>
  dispatchRoutes cd routes.getElems false

/-- Route a nonpayable call to a May handler, preserving its revert data. -/
scoped macro "dispatchMay! " cd:term:arg " [" routes:term,+ "]" : term =>
  dispatchRoutes cd routes.getElems true

section
open Lean Meta Elab Term Command

private def signedArray? (t : String) : Option Nat := do
  _root_.guard (t.endsWith "[]")
  ABI.signedBits? (t.dropEnd 2).toString

private def dynamicField (t : String) := (signedArray? t).isSome || t == "bytes" || ["uint256[]", "bytes32[]", "address[]", "bool[]"].contains t

private def headWords (fields : Array String) : Nat :=
  fields.foldl (fun n t => n + ((ABI.layout t).toOption.getD (1, false)).1) 0

def pairedReturn (env : Environment) : Bool :=
  (ABI.routes.getState env).any fun (_,sig) =>
    match ABI.types sig with
    | .ok (_,outs) => (outs.filter dynamicField).size == 2
    | _ => false

-- Computed arrays occupy checked output slots, just like a static result.
register_option tarn.returnWords : Nat := {
  defValue := 0
  descr := "explicit computed array limit in words (longer results revert)"
}

/-- A uniform width for the dispatcher's output. Single calldata
    slices use only the ABI head and length. -/
def returnSlots (env : Environment) : Option Nat := Id.run do
  let mut widths := #[]
  let mut dynamic := false
  for (_,sig) in ABI.routes.getState env do
    let .ok (_,outs) := ABI.types sig | continue
    let tails := (outs.filter dynamicField).size
    dynamic := dynamic || tails > 0
    widths := widths.push (headWords outs + min 1 tails)
  if dynamic || widths.any (· != widths[0]!) then return some (widths.foldl max 0)
  return none

-- Inspect the return type after unfolding aliases. Calldata arrays
-- need no payload slots, even alongside computed arrays on other routes.
private def outputWidth (payloadSlots : Nat) : MetaM (Option Nat) := do
  let env ← getEnv
  let some width := returnSlots env | return none
  let mut width := width
  for (f,sig) in ABI.routes.getState env do
    let .ok (_,outs) := ABI.types sig | continue
    unless outs.any (·.endsWith "[]") do continue
    let heap ← forallTelescope (← getConstInfo f).type fun _ result => do
      let t ← whnf (if result.isAppOf ``Surface.Pure then mkApp (mkConst ``May [0]) result.appArg! else result)
      let mut t ← if t.isAppOfArity ``Except 2 then whnf t.appArg! else pure t
      for i in [:outs.size] do
        let last := i+1 == outs.size
        unless last || t.isAppOf ``Prod do return false
        if (← whnf (if last then t else t.getArg! 0)).isAppOf ``Array then return true
        unless last do t ← whnf t.appArg!
      return false
    if heap then width := max width (headWords outs + 1 + payloadSlots)
  return some width

-- Check the actual projected words, including bool fields inside tuples.
private partial def checkBoolWords (types : Array String) (words : Array Expr) : MetaM Unit := do
  let mut i := 0
  for ty in types do
    if ty == "bool" && !words[i]?.any (·.isAppOf ``Bool.toNat) then
      throwError "an ABI bool result requires a Lean Bool"
    if ty.startsWith "(" && ty.endsWith ")" then
      let .ok fields := ABI.fields ((ty.drop 1).dropEnd 1).toString | throwError "invalid tuple"
      checkBoolWords fields words[i:].toArray
    i := i + headWords #[ty]

-- Elaborate the result once, then project the fields of a local.
elab "abi_words% " signature:str x:term:arg : term => do
  let .ok (_,outs) := ABI.types signature.getString | throwError "invalid ABI signature"
  let payloadSlots := tarn.returnWords.get (← getOptions)
  let slots ← outputWidth payloadSlots
  let pair := pairedReturn (← getEnv)
  let v ← elabTerm x none
  let t ← whnf (← inferType v)
  let may := t.isAppOfArity ``Except 2
  let result ← if may then whnf t.appArg! else pure t
  let m := mkApp (mkConst ``Except [0,0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
  let pack (r : Expr) := do
    let lit := mkRawNatLit
    let list := mkListLit (mkConst ``Nat)
    let pad (n : Nat) := List.replicate (slots.getD n - n) (lit 0)
    let header (h off n : Expr) := [h,off,n] ++ List.replicate (if pair then 4 else 0) (lit 0)
    if outs.any dynamicField then
      let mut t := result
      let mut value := r
      let mut head := #[]
      let mut tails := #[]
      let width := headWords outs + 1
      let mut offset := lit (32*headWords outs)
      let mut heap := none
      for i in [:outs.size] do
        let last := i+1 == outs.size
        unless last || t.isAppOf ``Prod do throwErrorAt x "expected a tuple of ABI results"
        let field := if last then value else mkProj ``Prod 0 value
        let ty ← whnf (if last then t else t.getArg! 0)
        if dynamicField outs[i]! then
          head := head.push offset
          let bytes := outs[i]! == "bytes"
          if outs[i]! == "bool[]" then
            unless ty.isAppOf ``Array do throwErrorAt x "an ABI bool[] result requires Array Bool"
            unless (← whnf ty.appArg!).isConstOf ``Bool do throwErrorAt x "an ABI bool[] result requires Array Bool"
          if !bytes && ty.isAppOf ``Array then
            if (outs.filter dynamicField).size != 1 then throwErrorAt x "expected a single computed array"
            heap := some field
          else
            let elem := match signedArray? outs[i]! with
              | some bits => mkApp (mkConst ``IntN) (lit bits)
              | none => mkConst (if outs[i]! == "bytes32[]" then ``Bytes32 else ``Tarn.U256)
            let typed ← isDefEq ty (mkApp (mkConst ``CallArray) elem)
            let slice := if bytes && ty.isConstOf ``Surface.BytesSlice then ``Surface.BytesSlice
              else if bytes then ``BytesSlice else if typed then ``CallArray else ``ArraySlice
            unless ty.isAppOf slice do throwErrorAt x "expected {if bytes then "BytesSlice" else "Array Word, CallArray U256 or ArraySlice"}"
            let off := mkProj slice 0 field
            let n := mkProj slice 1 field
            let len := if bytes then n else mkApp2 (mkConst ``wmul) n (lit 32)
            tails := tails.push (off,n,len,bytes)
            let k := mkApp2 (mkConst ``wdiv) (mkApp2 (mkConst ``wadd) len (lit 31)) (lit 32)
            offset := mkApp2 (mkConst ``wadd) (lit (32*width)) (mkApp2 (mkConst ``wmul) k (lit 32))
        else
          let fields ← Read.encodeStatic field
          unless fields.size == headWords #[outs[i]!] do throwErrorAt x "inconsistent ABI result width"
          checkBoolWords #[outs[i]!] fields
          head := head ++ fields
        unless last do
          value := mkProj ``Prod 1 value
          t ← whnf t.appArg!
      if let some field := heap then
        unless (← getOptions).contains `tarn.returnWords do
          throwErrorAt x "computed ABI arrays require an explicit bound. Use 'set_option tarn.returnWords N' before export. Results longer than N revert. Calldata slices need no bound."
        let n ← mkAppM ``Array.size #[field]
        let h := mkApp2 (mkConst ``wadd) (lit width) n
        let words ← (List.range payloadSlots).mapM fun i => do
          let item ← mkAppM ``GetElem?.getElem! #[field,lit i]
          let #[word] ← Read.encodeStatic item | throwErrorAt x "expected a one-word array element"
          return word
        let ws ← list (header h (lit 0) (lit 0) ++ head.toList ++ [n] ++ words ++ pad (width + payloadSlots))
        return mkApp3 (mkConst ``checkedSlice) n (lit (payloadSlots+1)) ws
      let rest := head.toList ++ [tails[0]!.2.1] ++ pad width
      match tails.toList with
      | [(off,n,len,bytes)] =>
        let ws ← list (header (lit width) off len ++ rest)
        return mkApp3 (mkConst ``checkedSlice) n (lit (if bytes then 2^248 else 2^243)) ws
      | [(a,n,len,bytes),(b,m,len',bytes')] =>
        let ws ← list ([lit width,a,len,b,len',m,lit 1] ++ rest)
        return mkAppN (mkConst ``checkedPair) #[n,lit (if bytes then 2^248 else 2^243),m,lit (if bytes' then 2^248 else 2^243),ws]
      | _ => throwErrorAt x "expected one or two dynamic slices"
    let values ← Read.encodeStatic r
    let n := values.size
    unless n == headWords outs do throwErrorAt x "ABI declares {headWords outs} result words but the function returns {n} words"
    checkBoolWords outs values
    let values := values.toList
    let ws ← list (if slots.isSome then header (lit n) (lit 0) (lit 0) ++ values ++ pad n else values)
    mkAppOptM ``_root_.Pure.pure #[some m, none, none, some ws]
  if may then
    let k ← withLocalDeclD `result result fun r => do mkLambdaFVars #[r] (← pack r)
    let env ← getEnv
    if v.getAppFn.constName?.any (fun n => (env.find? n).any Read.coreView) then
      mkAppM ``Except.bind #[v,k]
    else mkAppOptM ``Bind.bind #[some m, none, none, none, some v, some k]
  else
    withLetDecl `result result v fun r => do mkLetFVars #[r] (← pack r)

-- A descriptor supplies the top-level pointer or slice. Nested fields
-- are relative to that pointer and use the same typed adapter in both forms.
private partial def decodeInput (cd : Ident) (base slot width : Term) (ty : String) (t : Expr)
    (provided : Option Term := none) :
    StateT (Array (Ident × Term)) TermElabM Term := do
  let t ← whnf t
  let bindDecoder (v : Term) := do
    let id := mkIdent (Name.mkSimple s!"decoded{(← get).size}")
    modify (·.push (id,v))
    return id
  let outer (v : Term) := do
    if let some x := provided then return x
    return (← bindDecoder v)
  if t.isConstOf ``Nat then
    ABI.checkNatInput ty
    return ← `($cd (Tarn.wadd $base (Tarn.wmul $slot 32)))
  if ty == "uint256" && t.isAppOf ``Tarn.Fp then
    let some p ← getNatValue? (← whnf t.appArg!) | throwError "expected a constant field modulus"
    let checked ← bindDecoder (← `(checkedWord ($cd (Tarn.wadd $base (Tarn.wmul $slot 32))) $(quote p)))
    return ← `(Tarn.Fp.ofWord $checked)
  if ty.startsWith "(" && ty.endsWith ")" then
    let .ok fs := ABI.fields ((ty.drop 1).dropEnd 1).toString | throwError "invalid tuple"
    let prod := t.isAppOf ``Prod
    unless prod || (t.isConst && isStructure (← getEnv) t.constName!) do throwError "expected structure for {ty}"
    let ctor := (← getConstInfoInduct t.getAppFn.constName!).ctors.head!
    let mut fields := (← getConstInfo ctor).type
    if prod then
      for arg in t.getAppArgs do fields := fields.bindingBody!.instantiate1 arg
    let mut result : Term := mkIdent (`_root_ ++ ctor)
    let .ok (_,dynamic) := ABI.layout ty | throwError "invalid ABI type {ty}"
    let ptr ← if let some x := provided then pure x else if dynamic then bindDecoder (← `(abiPointer $cd $base $slot $width))
      else pure (← `(Tarn.wadd $base (Tarn.wmul $slot 32)))
    let mut offset := 0
    for f in fs do
      unless fields.isForall do throwError "too few fields for {ty}"
      let v ← decodeInput cd ptr (quote offset) (quote (headWords fs)) f fields.bindingDomain!
      result ← `($result $v)
      fields := fields.bindingBody!
      offset := offset + headWords #[f]
    if fields.isForall then throwError "too many fields for {ty}"
    return result
  if let some bits := signedArray? ty then
    unless t.isAppOf ``Array || t.isAppOf ``CallArray do throwError "{ty} does not match {t}"
    unless ← isDefEq t.appArg! (mkApp (mkConst ``IntN) (mkRawNatLit bits)) do
      throwError "{ty} does not match {t}"
    let p ← outer (← `(abiTailAt $cd $base $slot (fun n => n) $width))
    let len ← if bits < 256 then do
      let checked ← bindDecoder (← `(checkedSignedElements $cd $p.1 $p.2 $(quote bits)))
      pure (checked : Term)
    else `($p.2)
    if t.isAppOf ``CallArray then return ← `(Tarn.CallArray.mk $p.1 $len)
    return ← `(Tarn.ABI.tabulate $len (fun i =>
      (Tarn.IntN.read $cd (Tarn.wadd $p.1 (Tarn.wmul i 32)) : Tarn.IntN $(quote bits))))
  if t.isAppOf ``Array && ty.endsWith "[]" then
    let .ok (stride,false) := ABI.layout (ty.dropEnd 2).toString | throwError "unsupported nested ABI array {ty}"
    unless stride == 1 do throwError "expected one word per ABI array element"
    let p ← outer (← `(abiTailAt $cd $base $slot (fun n => n) $width))
    let len ← if ty == "bool[]" || ty == "address[]" then do
      let bound := if ty == "bool[]" then 2 else (1 <<< 160 : Nat)
      let checked ← bindDecoder (← `(checkedElements $cd $p.1 $p.2 $(quote bound)))
      pure (checked : Term)
    else `($p.2)
    let i := mkIdent `index
    let off ← `(Tarn.wadd $p.1 (Tarn.wmul $i 32))
    let value ← match ty with
      | "bytes32[]" => `((Tarn.Word256.read $cd $off : Tarn.Bytes32))
      | "uint256[]" => `((Tarn.Word256.read $cd $off : Tarn.U256))
      | "address[]" => `(Tarn.Address.ofWord ($cd $off))
      | "bool[]" => `(decide ($cd $off = 1))
      | _ => throwError "unsupported ABI type {ty}"
    return ← `(Tarn.ABI.tabulate $len (fun $i => $value))
  if ty == "bytes" || ty.endsWith "[]" then
    let expected ← elabTerm (← match ty with
      | "bytes" => `(Tarn.Surface.BytesSlice)
      | "bytes[]" => `(Tarn.Surface.BytesArray)
      | "uint256[][]" => `(Tarn.CallArray (Tarn.CallArray Tarn.U256))
      | "uint256[]" => `(Tarn.CallArray Tarn.U256)
      | "bytes32[]" => `(Tarn.CallArray Tarn.Bytes32)
      | _ => throwError "unsupported array {ty}") none
    unless ← isDefEq t expected do throwError "expected {expected} for {ty}"
    let cap ← if ty == "bytes" then `(fun n => Tarn.wmul n 32) else `(fun n => n)
    let p ← outer (← `(abiTailAt $cd $base $slot $cap $width))
    if ty == "bytes" then return ← `(Tarn.Surface.BytesSlice.mk $p.1 $p.2)
    return ← `(Tarn.CallArray.mk $p.1 $p.2)
  let off ← `(Tarn.wadd $base (Tarn.wmul $slot 32))
  if t.isAppOf ``IntN then
    let bits ← ABI.intWidth t
    unless ABI.signedBits? ty == some bits do throwError "{ty} does not match {t}"
    if bits < 256 then
      let _ ← bindDecoder (← `(checkedSigned ($cd $off) $(quote bits)))
    return ← `(Tarn.IntN.read $cd $off)
  if ty == "bool" && t.isConstOf ``Bool then
    let checked ← bindDecoder (← `(checkedBool ($cd $off)))
    return ← `(decide ($checked = 1))
  if ty == "address" && t.isConstOf ``Address then
    let checked ← bindDecoder (← `(checkedAddress ($cd $off)))
    return ← `(Tarn.Address.ofWord $checked)
  unless (ty == "uint256" || ty == "bytes32") && (← isDefEq t (mkConst (if ty == "uint256" then ``Tarn.U256 else ``Bytes32))) do
    throwError "unsupported tuple field {ty} for {t}"
  return ← `(Tarn.Word256.read $cd $off)

-- The specialization below already checks argument types against the
-- signature. Keep only the information needed by the fixed interpreter.
private partial def wireType (ty : String) : TermElabM Term := do
  if ty.endsWith "[]" then
    return ← `(SolidityABI.AbiType.dynArray $(← wireType (ty.dropEnd 2).toString))
  if ty.startsWith "(" then
    let .ok fs := ABI.fields ((ty.drop 1).dropEnd 1).toString | throwError "invalid tuple"
    let fields ← fs.mapM wireType
    return ← `(SolidityABI.AbiType.tuple [$fields,*])
  if let some bits := ABI.signedBits? ty then return ← `(SolidityABI.AbiType.int $(quote bits))
  match ty with
  | "bool" => `(SolidityABI.AbiType.bool)
  | "address" => `(SolidityABI.AbiType.address)
  | "uint256" => `(SolidityABI.AbiType.uint256)
  | "bytes32" => `(SolidityABI.AbiType.bytes32)
  | "bytes" => `(SolidityABI.AbiType.bytes)
  | _ => throwError "unsupported ABI field {ty}"

private def param (ty : String) (t : Expr) (legacy : Bool) : TermElabM Term := do
  if ty.startsWith "(" then
    let .ok (words,dyn) := ABI.layout ty | throwError "invalid tuple"
    let .ok fs := ABI.fields ((ty.drop 1).dropEnd 1).toString | throwError "invalid tuple"
    let fields ← fs.mapM wireType
    return ← `(Tarn.ABI.AbiParam.tuple [$fields,*] $(quote words) $(quote dyn))
  if ty == "bytes" then return ← `(Tarn.ABI.AbiParam.tail none $(quote legacy))
  if ty.endsWith "[]" then
    let elem ← wireType (ty.dropEnd 2).toString
    return ← `(Tarn.ABI.AbiParam.tail (some $elem) $(quote legacy))
  if t.isConstOf ``Nat then return ← `(Tarn.ABI.AbiParam.nat $(quote (ty == "bytes32")))
  if t.isAppOf ``Tarn.Fp then
    let some p ← getNatValue? (← whnf t.appArg!) | throwError "expected constant modulus"
    return ← `(Tarn.ABI.AbiParam.field $(quote p))
  if let some bits := ABI.signedBits? ty then return ← `(Tarn.ABI.AbiParam.int $(quote bits))
  match ty with
  | "bool" => `(Tarn.ABI.AbiParam.bool)
  | "address" => `(Tarn.ABI.AbiParam.address)
  | "uint256" => `(Tarn.ABI.AbiParam.uint256)
  | "bytes32" => `(Tarn.ABI.AbiParam.bytes32)
  | _ => throwError "unsupported ABI type {ty}"

private def handler (cd : Ident) (name : Name) (sig : String) : TermElabM (Term × Bool × Option Term) := do
  let .ok (inputs, outputs) := ABI.types sig | throwError "invalid ABI signature {sig}"
  if outputs.any (fun t => (t.contains '[' || t == "string") && !dynamicField t) then
    throwError "{name}: unsupported dynamic ABI result"
  let params ← forallTelescope (← getConstInfo name).type fun xs _ => xs.mapM fun x => do whnf (← inferType x)
  let chain := params[0]?.any (·.isConstOf ``ChainCtx)
  let implicitCall := params[0]?.any (·.isConstOf ``CallCtx)
  let call := chain || implicitCall || params[0]?.any (·.isConstOf ``Call)
  unless params.size == inputs.size + call.toNat do throwError "{name}: expected {inputs.size} ABI parameters and an optional leading Call"
  let mut app : Term := mkIdent (`_root_ ++ name)
  if chain then app ← `(@$(mkIdent (`_root_ ++ name)) (Tarn.ChainCtx.mk (Tarn.Call.chain $cd)))
  else if implicitCall then app ← `(@$(mkIdent (`_root_ ++ name)) (Tarn.CallCtx.mk $cd))
  else if call then app ← `($app $cd)
  if let some t := params[call.toNat]? then
    if let some parser := ABI.packedParser? (← getEnv) t then
      unless inputs == #["bytes"] && (← getConstInfo name).type.getForallBody.isAppOf ``Surface.Pure do
        throwError "{name}: packed layouts require a single bytes selector and a Pure result"
      return (← `(abi_words% $(quote sig) ($(mkIdent (`_root_ ++ parser)) $app $cd)), true, none)
  let args := mkIdent `args
  let mut xs : Term := args
  let mut typedApp := app
  let mut ps := #[]
  let mut adapters := #[]
  let mut nested := #[]
  let mut decoders : Array (Ident × Term) := #[]
  let mut index := 0
  for i in [:inputs.size] do
    let t := params[i + call.toNat]!
    let ty := inputs[i]!
    let slot := quote index
    let supplied ← `(Prod.fst $xs)
    xs ← `(Prod.snd $xs)
    let mut typedArg := supplied
    let mut legacy := false
    let arg ← if t.isAppOf ``IntN || (signedArray? ty).isSome || t.isConstOf ``Bool || t.isConstOf ``Address || t.isAppOf ``Tarn.Fp || t.isAppOf ``Array || ty.startsWith "(" || ty == "bytes[]" || ty == "uint256[][]" || t.isConstOf ``Surface.BytesSlice then do
      let (arg,ds) ← (decodeInput cd (quote 4) slot (quote (headWords inputs)) ty t).run decoders
      let .ok (_,dyn) := ABI.layout ty | throwError "invalid ABI type {ty}"
      if dyn || ty.startsWith "(" then
        -- Check all top-level slots first, then construct nested values.
        let n := decoders.size + dyn.toNat
        nested := nested ++ (ds[n:].toArray.map Prod.fst)
        decoders := ds
        let (x,checks) ← (decodeInput cd (quote 4) slot (quote (headWords inputs)) ty t
          (some supplied)).run adapters
        typedArg := x
        adapters := checks
      else decoders := ds
      pure arg
    else if ty == "bytes" || ty == "uint256[]" || ty == "bytes32[]" then do
      let bytes := ty == "bytes"
      let slice := if bytes then ``BytesSlice else ``ArraySlice
      let typed := !bytes && t.isAppOf ``CallArray
      if typed then
        let elem := if ty == "uint256[]" then ``Tarn.U256 else ``Bytes32
        unless ← isDefEq t.appArg! (mkConst elem) do throwError "{name}: expected CallArray {elem}"
      unless typed || t.isConstOf slice do throwError "{name}: input {i+1} ({ty}) expects {slice}"
      let pair := mkIdent (Name.mkSimple s!"slice{i}")
      let decoder ← if bytes then `(abiBytes $cd $slot) else `(abiUintArray $cd $slot)
      decoders := decoders.push (pair, decoder)
      legacy := true
      typedArg ← if typed then `(Tarn.CallArray.mk $supplied.1 $supplied.2)
        else if bytes then `(BytesSlice.mk $supplied.1 $supplied.2)
        else `(ArraySlice.mk $supplied.1 $supplied.2)
      if typed then `(Tarn.CallArray.mk $pair.1 $pair.2)
      else if bytes then `(BytesSlice.mk $pair.1 $pair.2) else `(ArraySlice.mk $pair.1 $pair.2)
    else if t.isAppOf ``Word256 then do
      let expected := if ty == "uint256" then ``Tarn.U256 else ``Bytes32
      unless (ty == "uint256" || ty == "bytes32") && (← isDefEq t (mkConst expected)) do
        throwError "{name}: {ty} does not match {t}"
      `(Tarn.Word256.read $cd $(quote (4 + index * 32)))
    else do
      unless t.isConstOf ``Nat do
        throwError "{name}: input {i+1} ({ty}) expects a single Word, bytes or uint256[]"
      ABI.checkNatInput ty
      `(argWord $cd $slot)
    index := index + headWords #[ty]
    app ← `($app $arg)
    ps := ps.push (← param ty t legacy)
    typedApp ← `($typedApp $typedArg)
  if (← getConstInfo name).type.getForallBody.isAppOf ``Surface.Pure then
    app ← `($app $cd)
    typedApp ← `($typedApp $cd)
  let mut body ← `(abi_words% $(quote sig) ($app))
  let (outer,inner) := decoders.partition fun d => !nested.contains d.1
  for (pair, decoder) in (outer ++ inner).reverse do
    body ← if Read.coreView (← getConstInfo name) then
        `(Except.bind $decoder (fun $pair => $body))
      else `(Bind.bind $decoder (fun $pair => $body))
  let mut invoke ← `(abi_words% $(quote sig) ($typedApp))
  for (pair, decoder) in adapters.reverse do
    invoke ← `(Except.bind $decoder (fun $pair => $invoke))
  let .ok (id, _, _) := ABI.route sig | throwError "invalid ABI signature {sig}"
  let env ← getEnv
  let enc ← if pairedReturn env then `(Tarn.ABI.ReturnEncoding.pair)
    else if (returnSlots env).isSome then `(Tarn.ABI.ReturnEncoding.slice)
    else `(Tarn.ABI.ReturnEncoding.words)
  let method ← `(Tarn.ABI.Method.mk $(quote sig) $(quote id) [$ps,*] $enc
    (fun $cd $args => $invoke))
  return (body, false, some method)

-- Reduce projections of ABI tuples and immutable arrays before the ordinary
-- reader pass. The composed equality keeps the original dispatcher
-- as the statement checked by the auditor.
def lowerInputs (entry : Name) : CommandElabM Bool := do
  let routes := ABI.routes.getState (← getEnv)
  if routes.isEmpty then return false
  let spec := Read.specialization (← getEnv) entry
  let .defnInfo info ← getConstInfo spec | return false
  let tuples := routes.filterMap fun (n, sig) => do
    let (ins, _) ← (ABI.types sig).toOption
    if ins.contains "bool" || ins.any (fun t => t.startsWith "(" && (ABI.layout t).toOption.any fun v => !v.2) then some n else none
  let env ← getEnv
  let replicated := routes.filterMap fun (n, _) => do
    let some (.defnInfo d) := env.find? n | none
    if d.type.getForallBody.isAppOf ``Array && d.value.getUsedConstants.contains ``Array.replicate then some n else none
  if tuples.isEmpty && replicated.isEmpty && !info.value.getUsedConstants.contains ``ABI.tabulate then return false
  let (value, proof) ← liftTermElabM do
    let mut rules : SimpTheorems := {}
    for lemma in [``ABI.get_tabulate, ``ABI.size_tabulate, ``ABI.read_tabulate, ``ABI.default_tabulate, ``ABI.bang_tabulate, ``ABI.selectWord, ``ABI.selectInt, ``ABI.selectAddress,
        ``Array.size_replicate, ``ABI.bang_replicate, ``Read.chooseEq] do
      rules ← rules.addConst lemma
    let e ← Core.transform info.value (pre := fun x => do
      if let .const n _ := x.getAppFn then
        if tuples.contains n || replicated.contains n || (routes.any (·.1 == n) && x.getUsedConstants.contains ``ABI.tabulate) then
          if let .defnInfo d ← getConstInfo n then return .done (d.value.beta x.getAppArgs)
      return .continue)
    -- Expose reads performed by local helpers on immutable ABI arrays.
    let e ← Core.transform e (pre := fun x => do
      if let .letE _ _ val body _ := x then
        if val.getUsedConstants.contains ``ABI.tabulate then return .visit (body.instantiate1 val)
      if let .const n _ := x.getAppFn then
        if (env.getModuleIdxFor? n).isNone && x.isApp && x.getUsedConstants.contains ``ABI.tabulate then
          if let some (.defnInfo d) := env.find? n then
            if d.type.getUsedConstants.contains ``Array && !hasSmartUnfoldingDecl env n then
              return .visit (d.value.beta x.getAppArgs)
      return .continue)
    -- Reduce projections also in implicit decision instances. Their
    -- arguments must match the condition visible to the reader.
    let env ← getEnv
    let e ← Core.transform e (post := fun x => do
      let some n := x.getAppFn.constName? | return .continue
      let some p := env.getProjectionFnInfo? n | return .continue
      unless x.getAppNumArgs == p.numParams + 1 && x.appArg!.isAppOf p.ctorName do return .continue
      return .done (x.appArg!.getArg! (p.numParams + p.i)))
    rules ← rules.addConst ``decide_eq_true_eq
    let ctx ← Simp.mkContext (simpTheorems := #[rules])
    let (r, _) ← Meta.simp e ctx
    if r.expr.getUsedConstants.contains ``ABI.tabulate then
      throwError "unsupported ABI array operation. Use size, indexing or CallArray"
    return (r.expr, ← mkEqSymm (← r.getProof))
  let proof ← if spec == entry then pure proof else
    liftTermElabM <| mkEqTrans proof (mkConst (spec ++ `same))
  let name := entry ++ `abiReads
  liftCoreM <| addDecl (.defnDecl { info with name, value })
  let type ← liftTermElabM <| mkEq (mkConst name) (mkConst entry)
  let same := name ++ `same
  liftCoreM <| addDecl (.thmDecl {name := same, levelParams := [], type, value := proof})
  let lowered ← Read.lowerEntry name
  if let some base := lowered then
    let link := base ++ `spec
    let proof ← liftTermElabM <| mkEqTrans (mkConst (base ++ `same)) (mkConst same)
    let type ← liftTermElabM <| mkEq (mkConst base) (mkConst entry)
    liftCoreM <| addDecl (.thmDecl {name := link, levelParams := [], type, value := proof})
    Read.declareLowered entry entry base (some link)
  else
    Read.declareLowered entry entry name
  let src := lowered.getD name
  let dst := entry ++ `lowered
  if let some (.defnInfo d) := (← getEnv).find? src then
    unless (← getEnv).contains dst do liftCoreM <| addDecl (.defnDecl { d with name := dst })
  return true

/-- A definition of this file, among those `todo` reaches, that Lean closed
    with its error term after an error of its own. -/
private partial def unfinished (env : Environment) (todo : List Name) (seen : NameSet := {}) : Option Name :=
  match todo with
  | [] => none
  | n :: rest =>
    if seen.contains n || (env.getModuleIdxFor? n).isSome then unfinished env rest seen else
    match env.find? n with
    | none => unfinished env rest (seen.insert n)
    | some info =>
      let used := info.type.getUsedConstants ++ (info.value?.map (·.getUsedConstants)).getD #[]
      if info.type.hasSorry || info.value?.any (·.hasSorry) then some n
      else unfinished env (used.toList ++ rest) (seen.insert n)

/-- Synthesize a transparent entry in the generated project module. -/
def exportContract (name : Name) : CommandElabM Name := do
  let routes := ABI.routes.getState (← getEnv)
  if routes.isEmpty then return name
  -- A method that did not elaborate holds Lean's error term: its error is
  -- above, and reading on from it need not end.
  if let some bad := unfinished (← getEnv) (routes.map (·.1)).toList then
    throwError "{bad} has an error of its own above: the contract is not read until it elaborates"
  let entry := name ++ `entry
  let cd := mkIdent `cd
  let mut items := #[]
  let mut methods := #[]
  let mut packed := #[]
  let mut seen := #[]
  for (f,sig) in routes do
    liftTermElabM <| Read.checkControl f
    let .ok (selector, _, _) := ABI.route sig | throwError "invalid ABI signature {sig}"
    if seen.contains selector then throwError "duplicate selector for {f}"
    seen := seen.push selector
    let (body, isPacked, method) ← liftTermElabM <| handler cd f sig
    if let some m := method then methods := methods.push m
    if isPacked then packed := packed.push (selector, body)
    else items := items.push (← `(($(quote sig), $body)))
  -- Packed parsers already include the four selector bytes in their one
  -- length test. Never insert an ABI head or dynamic-offset guard here.
  let mut dispatch ← if items.isEmpty then `(throw []) else `(dispatchMay! $cd [$items,*])
  for (id, body) in packed.reverse do
    dispatch ← `(if Tarn.weq (selector $cd) $(quote id) ≠ 0 then
      (if Tarn.callValue $cd = 0 then $body else throw []) else $dispatch)
  let define (n : Name) (rhs : Term) := do
    elabCommand (← `(def $(mkIdent (`_root_ ++ n)) ($cd : Tarn.Call) : Tarn.May (List Nat) := $rhs))
  if methods.size == routes.size then
    let table := mkIdent (`_root_ ++ entry ++ `methods)
    elabCommand (← `(def $table : List Tarn.ABI.Method := [$methods,*]))
    define entry (← `(Tarn.ABI.dispatch $table $cd))
    let spec := entry ++ `specialized
    define spec dispatch
    -- Check the entire specialization by conversion, before normalization.
    let type ← liftTermElabM <| mkEq (mkConst spec) (mkConst entry)
    let value ← liftTermElabM <| mkEqRefl (mkConst spec)
    liftCoreM <| addDecl (.thmDecl {name := spec ++ `same, levelParams := [], type, value})
  else define entry dispatch
  if (returnSlots (← getEnv)).isSome then
    let decode := if pairedReturn (← getEnv) then ``Tarn.Kernel.DynamicReturn.Pair.result else ``Tarn.Kernel.DynamicReturn.result
    elabCommand (← `(def $(mkIdent (`_root_ ++ entry ++ `response)) ($cd : Tarn.Call) :=
      $(mkIdent decode) $cd (Tarn.Outcome.of ($(mkIdent entry) $cd))))
  return entry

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
  `(doElem| throw (Tarn.Prelude.customError $code))
end Tarn

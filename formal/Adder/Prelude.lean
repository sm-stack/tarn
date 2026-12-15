/-
Open Adder.Prelude locally around a contract. The reader sees the operations
of Plain directly, including inside Array Nat and for loops.
-/
import Adder.Read
import Adder.Cursor
import Adder.SurfaceAbi
import Adder.DynamicReturn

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
  `(@[abi_error $(Lean.quote sig)] def $id : Nat := $(Lean.quote code))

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

-- Validate the parent head before accepting a relative pointer. The
-- subtraction bounds the addition even for a malicious 256-bit offset.
def abiPointer (cd : Call) (base slot width : Nat) : May Nat := do
  let size := dataSize cd
  let rel := cd (wadd base (wmul slot 32))
  let room := wsub size base
  let head := wand (wiszero (wlt size base)) (wlt slot width)
  let aligned := wand (wiszero (wmod rel 32)) (wiszero (wlt (wdiv rel 32) width))
  let valid := wand (wand head aligned) (wiszero (wlt room rel))
  require! valid
  -- An unselected branch may still compute a hash. At the end of the
  -- input there is no length word, so the tail check masks its length.
  return choose valid (wadd base rel) size

def abiTailAt (cd : Call) (base slot : Nat) (capacity : Nat → Nat)
    (width : Nat := wadd slot 1) : May (Nat × Nat) := do
  let ptr ← abiPointer cd base slot width
  let size := dataSize cd
  let start := wadd ptr 32
  let len := cd ptr
  let fits := wand (wiszero (wlt (wsub size ptr) 32))
    (wiszero (wlt (capacity (wdiv (wsub size start) 32)) len))
  require! fits
  return (start, wmul len fits)

end Adder.Prelude

/-- Number of leading zero bits in a 256-bit word, including 256 for zero. -/
def Adder.U256.clz (x : Adder.U256) : Adder.U256 :=
  ⟨Adder.wclz x.val, by
    have h : Adder.wclz x.val ≤ 256 := by
      unfold Adder.wclz Adder.clzW
      dsimp only
      split <;> omega
    exact Nat.lt_of_le_of_lt h (by decide)⟩

def Adder.U256.mulmod (a b m : Adder.U256) : Adder.U256 :=
  ⟨Adder.wmulmod a.val b.val m.val, by
    unfold Adder.wmulmod
    split
    · decide
    · exact Nat.lt_trans (Nat.mod_lt _ (by omega)) m.bound⟩

def Adder.Word256.bitNot {d} (x : Adder.Word256 d) : Adder.Word256 d := ~~~x

namespace Adder.Surface
export Adder.U256 (clz)
export Adder (CallCtx May U256 Bytes32 Address CallArray)

structure BytesSlice where
  off : Nat
  len : Nat

abbrev BytesArray := CallArray BytesSlice

def wordAt [CallCtx] (pos : Nat) : U256 := Word256.read currentCall pos
/-- Word operations for packed lanes and array indices in the WordOps scope. -/
def loadWord [CallCtx] (pos : Nat) : Nat := currentCall pos
def calldataLength [CallCtx] : Nat := dataSize currentCall
class MulMod (α : Type) where
  mulmod : α → α → α → α

instance : MulMod Nat := ⟨wmulmod⟩
instance : MulMod U256 := ⟨U256.mulmod⟩
export MulMod (mulmod)
export Adder.Word256 (bitNot)
def leadingZeros (x : Nat) := wclz x

/-- Hash big-endian (word, byte offset, byte count) slices in order. -/
def keccakPacked [CallCtx] (parts : List (Nat × Nat × Nat)) : Nat :=
  keccakOf currentCall parts

/-- Follow the header with the same slice of every word in a fixed buffer. -/
def keccakPrefixArray [CallCtx] (header : List (Nat × Nat × Nat))
    (xs : Array Nat) (offset width : Nat) : Nat :=
  keccakPacked (header ++ Read.packedParts xs offset width)

/-- Hash a header and a fixed number of lanes starting at a word index.
    Like an ordinary array read, a missing lane contributes a zero word. -/
def keccakPrefixRange [CallCtx] (header : List (Nat × Nat × Nat))
    (xs : Array Nat) (start count offset width : Nat) : Nat :=
  keccakPrefixArray header (Read.tabulate (fun i => xs[wadd start i]!) 0 count).toArray offset width

/-- Hash a full word and a variable-length, zero-padded calldata slice. -/
def keccakPrefixSlice [CallCtx] (word : Nat) (s : BytesSlice) : Nat :=
  Adder.keccakBytes currentCall (wordBytes word ++ dataBytes currentCall s.off s.len)

/-- Read a big-endian scalar of up to 32 bytes, right-aligned and zero
    padded. The caller validates the width and the enclosing slice. -/
def readScalar [CallCtx] (start size : Nat) : Bytes32 :=
  let shift : Bytes32 := ⟨wsub 256 (wmul 8 size), Nat.mod_lt _ (by decide)⟩
  Word256.read currentCall start >>> shift

def byteAt [CallCtx] (pos : Nat) : U256 :=
  ⟨wbyte 0 (currentCall pos), by simp [wbyte]; exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 256)) (by decide)⟩
def calldataSize [CallCtx] : U256 := ⟨dataSize currentCall, Nat.mod_lt _ (by decide)⟩
def callValue [CallCtx] : U256 := ⟨Adder.callValue currentCall, Nat.mod_lt _ (by decide)⟩
def keccakBytes [CallCtx] (off len : Nat) : Bytes32 :=
  ⟨Adder.keccakBytes currentCall (dataBytes currentCall off len), Nat.mod_lt _ (by decide)⟩
def keccakWords [CallCtx] (xs : List U256) : Bytes32 :=
  ⟨Adder.keccakOf currentCall (xs.map fun x => (x.val, 0, 32)), Nat.mod_lt _ (by decide)⟩
def keccakWord [CallCtx] (x : U256) : Bytes32 :=
  ⟨Adder.keccak currentCall [x.val], Nat.mod_lt _ (by decide)⟩
def BytesSlice.wordAt [CallCtx] (s : BytesSlice) (i : Nat) := Surface.wordAt (wadd s.off i)
def BytesSlice.byteAt [CallCtx] (s : BytesSlice) (i : Nat) := Surface.byteAt (wadd s.off i)
def BytesSlice.keccak [CallCtx] (s : BytesSlice) := keccakBytes s.off s.len
def BytesSlice.slice [CallCtx] (s : BytesSlice) (i n : Nat) : May BytesSlice := do
  if i > s.len then throw []
  if n > wsub s.len i then throw []
  return ⟨wadd s.off i,n⟩

instance : CallArray.Reader BytesSlice (May BytesSlice) where
  read ctx xs i := do
    let p ← Prelude.abiTailAt ctx.cd xs.off i (fun n => wmul n 32) xs.len
    return ⟨p.1,p.2⟩

instance {d : Domain} : CallArray.Reader (CallArray (Word256 d)) (May (CallArray (Word256 d))) where
  read ctx xs i := do
    let p ← Prelude.abiTailAt ctx.cd xs.off i (fun n => n) xs.len
    return ⟨p.1,p.2⟩

scoped macro "require! " flag:term : doElem => `(doElem| if !($flag : Bool) then throw [])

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
      | "uint256" => `(Adder.U256)
      | "bytes32" => `(Adder.Bytes32)
      | "address" => `(Adder.Address)
      | _ => Macro.throwErrorAt field "expected uint256, bytes32 or address"
    params := params.push (ty ++ " " ++ arg.getId.toString)
    names := names.push arg
    types := types.push t
    values := values.push (← `(($arg).val))
  if params.size > 8 then Macro.throwError "at most eight error arguments"
  let sig := id.getId.getString! ++ "(" ++ String.intercalate "," params.toList ++ ")"
  let .ok (code,_,_) := ABI.route sig | Macro.throwError "invalid error signature"
  `(@[abi_error $(quote sig)] def $id $[($names : $types)]* : List Nat :=
    Adder.errorPayload $(quote code) [$values,*])

scoped macro "require! " flag:term ", " err:term : doElem =>
  `(doElem| if !($flag : Bool) then throw $err)
scoped macro "revert! " err:term : doElem => `(doElem| throw $err)

end Adder.Surface
namespace Adder.Prelude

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

private def dynamicField (t : String) := t == "bytes" || ["uint256[]", "bytes32[]", "address[]", "bool[]"].contains t

private def headWords (fields : Array String) : Nat :=
  fields.foldl (fun n t => n + ((ABI.layout t).toOption.getD (1, false)).1) 0

def pairedReturn (env : Environment) : Bool :=
  (ABI.routes.getState env).any fun (_,sig) =>
    match ABI.types sig with
    | .ok (_,outs) => (outs.filter dynamicField).size == 2
    | _ => false

-- Computed arrays occupy checked output slots, just like a static result.
register_option adder.returnWords : Nat := {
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
      let t ← whnf (if result.isAppOf ``Surface.View then mkApp (mkConst ``May [0]) result.appArg! else result)
      let mut t ← if t.isAppOfArity ``Except 2 then whnf t.appArg! else pure t
      for i in [:outs.size] do
        let last := i+1 == outs.size
        unless last || t.isAppOf ``Prod do return false
        if (← whnf (if last then t else t.getArg! 0)).isAppOf ``Array then return true
        unless last do t ← whnf t.appArg!
      return false
    if heap then width := max width (headWords outs + 1 + payloadSlots)
  return some width

private def checkedSlice (n bound : Nat) (ws : List Nat) : May (List Nat) := do
  require! wlt n bound
  return ws

private def checkedPair (a boundA b boundB : Nat) (ws : List Nat) : May (List Nat) := do
  require! wlt a boundA
  checkedSlice b boundB ws

-- Elaborate the result once, then project the fields of a local.
elab "abi_words% " signature:str x:term:arg : term => do
  let .ok (_,outs) := ABI.types signature.getString | throwError "invalid ABI signature"
  let payloadSlots := adder.returnWords.get (← getOptions)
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
          if !bytes && ty.isAppOf ``Array then
            if (outs.filter dynamicField).size != 1 then throwErrorAt x "expected a single computed array"
            heap := some field
          else
            let elem := if outs[i]! == "bytes32[]" then ``Bytes32 else ``Adder.U256
            let typed ← isDefEq ty (mkApp (mkConst ``CallArray) (mkConst elem))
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
          head := head ++ fields
        unless last do
          value := mkProj ``Prod 1 value
          t ← whnf t.appArg!
      if let some field := heap then
        unless (← getOptions).contains `adder.returnWords do
          throwErrorAt x "computed ABI arrays require an explicit bound. Use 'set_option adder.returnWords N' before export. Results longer than N revert. Calldata slices need no bound."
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
    let values := (← Read.encodeStatic r).toList
    let n := values.length
    unless n == headWords outs do throwErrorAt x "ABI declares {headWords outs} result words but the function returns {n} words"
    let ws ← list (if slots.isSome then header (lit n) (lit 0) (lit 0) ++ values ++ pad n else values)
    mkAppOptM ``Pure.pure #[some m, none, none, some ws]
  if may then
    let k ← withLocalDeclD `result result fun r => do mkLambdaFVars #[r] (← pack r)
    mkAppOptM ``Bind.bind #[some m, none, none, none, some v, some k]
  else
    withLetDecl `result result v fun r => do mkLetFVars #[r] (← pack r)

private def checkedBool (x : Nat) : May Nat := do
  require! wlt x 2
  return x

private def checkedAddress (x : Nat) : May Nat := do
  require! wlt x (1 <<< 160)
  return x

-- Check the entire tail before exposing the immutable array, even when
-- the handler observes only its length or a single element.
def checkedElements (cd : Call) (start n bound : Nat) : May Nat := do
  let mut valid := 1
  for i in [0:n] do
    valid := wand valid (wlt (cd (wadd start (wmul i 32))) bound)
  require! valid
  return n

private partial def decodeInput (cd : Ident) (base slot width : Term) (ty : String) (t : Expr) :
    StateT (Array (Ident × Term)) TermElabM Term := do
  let t ← whnf t
  let bindDecoder (v : Term) := do
    let id := mkIdent (Name.mkSimple s!"decoded{(← get).size}")
    modify (·.push (id,v))
    return id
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
    let ptr ← if dynamic then bindDecoder (← `(abiPointer $cd $base $slot $width))
      else pure (← `(Adder.wadd $base (Adder.wmul $slot 32)))
    let mut offset := 0
    for f in fs do
      unless fields.isForall do throwError "too few fields for {ty}"
      let v ← decodeInput cd ptr (quote offset) (quote (headWords fs)) f fields.bindingDomain!
      result ← `($result $v)
      fields := fields.bindingBody!
      offset := offset + headWords #[f]
    if fields.isForall then throwError "too many fields for {ty}"
    return result
  if t.isAppOf ``Array && ty.endsWith "[]" then
    let .ok (stride,false) := ABI.layout (ty.dropEnd 2).toString | throwError "unsupported nested ABI array {ty}"
    unless stride == 1 do throwError "expected one word per ABI array element"
    let p ← bindDecoder (← `(abiTailAt $cd $base $slot (fun n => n) $width))
    let len ← if ty == "bool[]" || ty == "address[]" then do
      let bound := if ty == "bool[]" then 2 else (1 <<< 160 : Nat)
      let checked ← bindDecoder (← `(checkedElements $cd $p.1 $p.2 $(quote bound)))
      pure (checked : Term)
    else `($p.2)
    let i := mkIdent `index
    let off ← `(Adder.wadd $p.1 (Adder.wmul $i 32))
    let value ← match ty with
      | "bytes32[]" => `((Adder.Word256.read $cd $off : Adder.Bytes32))
      | "uint256[]" => `((Adder.Word256.read $cd $off : Adder.U256))
      | "address[]" => `(Adder.Address.ofWord ($cd $off))
      | "bool[]" => `(decide ($cd $off = 1))
      | _ => throwError "unsupported ABI type {ty}"
    return ← `(Adder.ABI.tabulate $len (fun $i => $value))
  if ty == "bytes" || ty.endsWith "[]" then
    let expected ← elabTerm (← match ty with
      | "bytes" => `(Adder.Surface.BytesSlice)
      | "bytes[]" => `(Adder.Surface.BytesArray)
      | "uint256[][]" => `(Adder.CallArray (Adder.CallArray Adder.U256))
      | "uint256[]" => `(Adder.CallArray Adder.U256)
      | "bytes32[]" => `(Adder.CallArray Adder.Bytes32)
      | _ => throwError "unsupported array {ty}") none
    unless ← isDefEq t expected do throwError "expected {expected} for {ty}"
    let cap ← if ty == "bytes" then `(fun n => Adder.wmul n 32) else `(fun n => n)
    let p ← bindDecoder (← `(abiTailAt $cd $base $slot $cap $width))
    if ty == "bytes" then return ← `(Adder.Surface.BytesSlice.mk $p.1 $p.2)
    return ← `(Adder.CallArray.mk $p.1 $p.2)
  let off ← `(Adder.wadd $base (Adder.wmul $slot 32))
  if ty == "bool" && t.isConstOf ``Bool then
    let checked ← bindDecoder (← `(checkedBool ($cd $off)))
    return ← `(decide ($checked = 1))
  if ty == "address" && t.isConstOf ``Address then
    let checked ← bindDecoder (← `(checkedAddress ($cd $off)))
    return ← `(Adder.Address.ofWord $checked)
  if ty == "uint256" && t.isConstOf ``Nat then return ← `($cd $off)
  unless (ty == "uint256" || ty == "bytes32") && (← isDefEq t (mkConst (if ty == "uint256" then ``Adder.U256 else ``Bytes32))) do
    throwError "unsupported tuple field {ty} for {t}"
  return ← `(Adder.Word256.read $cd $off)

private def handler (cd : Ident) (name : Name) (sig : String) : TermElabM Term := do
  let .ok (inputs, outputs) := ABI.types sig | throwError "invalid ABI signature {sig}"
  if outputs.any (fun t => (t.contains '[' || t == "string") && !dynamicField t) then
    throwError "{name}: unsupported dynamic ABI result"
  let params ← forallTelescope (← getConstInfo name).type fun xs _ => xs.mapM fun x => do whnf (← inferType x)
  let implicitCall := params[0]?.any (·.isConstOf ``CallCtx)
  let call := implicitCall || params[0]?.any (·.isConstOf ``Call)
  unless params.size == inputs.size + call.toNat do throwError "{name}: expected {inputs.size} ABI parameters and an optional leading Call"
  let mut app : Term := mkIdent (`_root_ ++ name)
  if implicitCall then app ← `(@$(mkIdent (`_root_ ++ name)) (Adder.CallCtx.mk $cd))
  else if call then app ← `($app $cd)
  let mut decoders : Array (Ident × Term) := #[]
  let mut index := 0
  for i in [:inputs.size] do
    let t := params[i + call.toNat]!
    let ty := inputs[i]!
    let slot := quote index
    let arg ← if t.isConstOf ``Bool || t.isConstOf ``Address || t.isAppOf ``Array || ty.startsWith "(" || ty == "bytes[]" || ty == "uint256[][]" || t.isConstOf ``Surface.BytesSlice then do
      let (arg,ds) ← (decodeInput cd (quote 4) slot (quote (headWords inputs)) ty t).run decoders
      decoders := ds
      pure arg
    else if ty == "bytes" || ty == "uint256[]" || ty == "bytes32[]" then do
      let bytes := ty == "bytes"
      let slice := if bytes then ``BytesSlice else ``ArraySlice
      let typed := !bytes && t.isAppOf ``CallArray
      if typed then
        let elem := if ty == "uint256[]" then ``Adder.U256 else ``Bytes32
        unless ← isDefEq t.appArg! (mkConst elem) do throwError "{name}: expected CallArray {elem}"
      unless typed || t.isConstOf slice do throwError "{name}: input {i+1} ({ty}) expects {slice}"
      let pair := mkIdent (Name.mkSimple s!"slice{i}")
      let decoder ← if bytes then `(abiBytes $cd $slot) else `(abiUintArray $cd $slot)
      decoders := decoders.push (pair, decoder)
      if typed then `(Adder.CallArray.mk $pair.1 $pair.2)
      else if bytes then `(BytesSlice.mk $pair.1 $pair.2) else `(ArraySlice.mk $pair.1 $pair.2)
    else if t.isAppOf ``Word256 then do
      let expected := if ty == "uint256" then ``Adder.U256 else ``Bytes32
      unless (ty == "uint256" || ty == "bytes32") && (← isDefEq t (mkConst expected)) do
        throwError "{name}: {ty} does not match {t}"
      `(Adder.Word256.read $cd $(quote (4 + index * 32)))
    else if t.isAppOf ``Adder.Fp && ty == "uint256" then
      `(Adder.Fp.ofWord (argWord $cd $slot))
    else do
      unless t.isConstOf ``Nat && !ty.contains '[' && ty != "string" do
        throwError "{name}: input {i+1} ({ty}) expects a single Word, bytes or uint256[]"
      `(argWord $cd $slot)
    index := index + headWords #[ty]
    app ← `($app $arg)
  if (← getConstInfo name).type.getForallBody.isAppOf ``Surface.View then app ← `($app $cd)
  let mut body ← `(abi_words% $(quote sig) ($app))
  for (pair, decoder) in decoders.reverse do
    body ← `(Bind.bind $decoder (fun $pair => $body))
  return body

-- Reduce projections of ABI tuples and immutable arrays before the ordinary
-- reader pass. The composed equality keeps the original dispatcher
-- as the statement checked by the auditor.
def lowerInputs (entry : Name) : CommandElabM Bool := do
  let routes := ABI.routes.getState (← getEnv)
  if routes.isEmpty then return false
  let .defnInfo info ← getConstInfo entry | return false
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
    for lemma in [``ABI.size_tabulate, ``ABI.read_tabulate, ``ABI.default_tabulate, ``ABI.bang_tabulate, ``ABI.selectWord, ``ABI.selectAddress,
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
  -- A project names its frames from `entry.lowered` and its counted form,
  -- as `plain_kernel` leaves them: the same definitions under those names.
  let final := lowered.getD name
  for (src, dst) in [(final, entry ++ `lowered), (Read.countedName final, Read.countedName (entry ++ `lowered))] do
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
  let mut seen := #[]
  for (f,sig) in routes do
    let .ok (selector, _, _) := ABI.route sig | throwError "invalid ABI signature {sig}"
    if seen.contains selector then throwError "duplicate selector for {f}"
    seen := seen.push selector
    let body ← liftTermElabM <| handler cd f sig
    items := items.push (← `(($(quote sig), $body)))
  elabCommand (← `(def $(mkIdent (`_root_ ++ entry)) ($cd : Adder.Call) : Adder.May (List Nat) :=
    dispatchMay! $cd [$items,*]))
  if (returnSlots (← getEnv)).isSome then
    let decode := if pairedReturn (← getEnv) then ``Adder.Kernel.DynamicReturn.Pair.result else ``Adder.Kernel.DynamicReturn.result
    elabCommand (← `(def $(mkIdent (`_root_ ++ entry ++ `response)) ($cd : Adder.Call) :=
      $(mkIdent decode) $cd (Adder.Outcome.of ($(mkIdent entry) $cd))))
  return entry

end

-- Array indices and packed lanes use wrapping arithmetic on Nat.
-- Opt in separately from the legacy word-valued predicates.
end Adder.Prelude
namespace Adder.Surface.WordOps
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

end Adder.Surface.WordOps
namespace Adder.Prelude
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

/-- Unchecked word access. The caller supplies an index below the slice
    length. Like CALLDATALOAD, the offset is absolute after adding the base. -/
def ArraySlice.get (xs : ArraySlice) (cd : Call) (i : Word) :=
  cd (xs.off + 32 * i)

/-- Carry the next address, so there is no index multiplication per turn. -/
def ArraySlice.foldl (xs : ArraySlice) (cd : Call) (init : Word)
    (step : Word → Word → Word) : Word :=
  (iterate xs.len (init, xs.off) fun _ ((acc, pos) : Word × Word) =>
    (step acc (cd pos), pos + 32)).1

/-- Predicates return word flags. Any nonzero word counts as true. -/
def ArraySlice.all (xs : ArraySlice) (cd : Call) (p : Word → Word) :=
  xs.foldl cd 1 fun acc x => wand acc (wiszero (wiszero (p x)))

def ArraySlice.any (xs : ArraySlice) (cd : Call) (p : Word → Word) :=
  xs.foldl cd 0 fun acc x => wor acc (wiszero (wiszero (p x)))

def BytesSlice.keccak (bs : BytesSlice) (cd : Call) := keccakSlice cd bs

/-- Unchecked byte offset, including for word reads. A partial final word
    may include adjacent calldata. -/
def BytesSlice.wordAt (bs : BytesSlice) (cd : Call) (i : Word) := cd (bs.off + i)
def BytesSlice.byteAt (bs : BytesSlice) (cd : Call) (i : Word) := wbyte 0 (bs.wordAt cd i)

/- The same static list as spelling out the reads. Bind the array once. -/
open Lean in
scoped macro "returnWords! " n:num a:term:arg : term => do
  let items ← (Array.range n.getNat).mapM fun i => `(buf[$(quote i)]!)
  `(let buf : Array Nat := $a; ([$items,*] : List Nat))

-- Word-specialized forms. Keep the index loop visible to plain_kernel.
scoped macro "Array.tabulate " n:term:arg f:term:arg : term =>
  `(Id.run do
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
  `(Id.run do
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
  `(Array.foldl (fun acc x => Adder.wand acc (predicateFlag% (($p : Nat → Nat) x))) 1 $a)

scoped macro "Array.any " a:term:arg p:term:arg : term =>
  `(Array.foldl (fun acc x => Adder.wor acc (predicateFlag% (($p : Nat → Nat) x))) 0 $a)

inductive Lane where
  | u64 | u32 | u16

def Lane.bits : Lane → Nat
  | .u64 => 64
  | .u32 => 32
  | .u16 => 16

def Lane.count (w : Lane) := 256 / w.bits
def Lane.shift (w : Lane) (j : Word) := (j % w.count) * w.bits

/-- Unchecked packed calldata, starting at a word index. Within each word
    the first lane occupies the least significant bits. -/
structure PackedSlice where
  width : Lane
  start : Word

def PackedSlice.get (xs : PackedSlice) (cd : Call) (j : Word) :=
  let w := xs.width
  let x := cd (32 * xs.start + 32 * (j / w.count))
  (x >>> w.shift j) &&& (2 ^ w.bits - 1)

/-- Build n words in increasing lane order. The callback must produce a
    value fitting one lane. Larger results spill into the next lane. -/
scoped macro "PackedBuf.init " width:term:arg n:term:arg f:term:arg : term =>
  `(show May (Array Nat) from do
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

def Fp.add (p a b : Word) := waddmod a b p
def Fp.mul (p a b : Word) := wmulmod a b p

/-- BabyScalar semantics: multiply and add as wrapping words, then reduce.
    For field arithmetic with wider intermediates use add and mul separately. -/
def Fp.madd (p a s b : Word) := (a * s + b) % p

end Adder.Prelude

namespace Adder
scoped macro "revert! " code:term : doElem =>
  `(doElem| throw (Adder.Prelude.customError $code))
end Adder

namespace Adder.Prelude.BytesSlice

/-- Typed digest using the dispatcher's instance. -/
def hash [CallCtx] (bs : BytesSlice) : Bytes32 :=
  ⟨bs.keccak currentCall, Nat.mod_lt _ (by decide)⟩

def readByte [CallCtx] (bs : BytesSlice) (i : Nat) := bs.byteAt currentCall i

end Adder.Prelude.BytesSlice

namespace Adder.Surface
export Adder (Call)

/-- A fixed-width slice of a big-endian word. The offset defaults to
    zero. A low counter byte can be packed directly at offset 31. -/
structure BytesN (n : Nat) (offset : Nat := 0) where
  word : Nat
  deriving Inhabited

abbrev Bytes18 := BytesN 18
abbrev Bytes8 := BytesN 8
abbrev Bytes7 := BytesN 7
abbrev Bytes4 := BytesN 4
abbrev UInt8 := BytesN 1 31

def Bytes8.zero : Bytes8 := ⟨0⟩
def Bytes8.ofU32 (x : Nat) : Bytes8 := ⟨wshl 192 x⟩
def Bytes8.tree (level index : Nat) : Bytes8 :=
  ⟨wor (wshl 224 level) (wshl (wsub 192 level) index)⟩
def Bytes7.ofU32 (x : Nat) : Bytes7 := ⟨wshl 224 x⟩
def Bytes4.toNat (x : Bytes4) := wshr 224 x.word
def Bytes18.padded (x : Bytes18) := wshl 112 (wshr 112 x.word)
def nibbleAt (x i : Nat) := wand (wshr (wsub 252 (wmul 4 i)) x) 15

def UInt8.ofNat (x : Nat) : UInt8 := ⟨x⟩
def Bytes8.counter (x : Nat) : BytesN 8 24 := ⟨x⟩

/-- Each component contributes big-endian (word, offset, width) cuts. -/
class KeccakPart (α : Type) where
  parts : α → List (Nat × Nat × Nat)

open KeccakPart in
instance [KeccakPart α] [KeccakPart β] : KeccakPart (α × β) :=
  ⟨fun p => parts p.1 ++ parts p.2⟩
instance : KeccakPart Nat := ⟨fun x => [(x,0,32)]⟩
instance : KeccakPart (Word256 d) := ⟨fun x => [(x.val,0,32)]⟩
instance : KeccakPart Address := ⟨fun x => [(x.val,12,20)]⟩
instance : KeccakPart (BytesN n off) := ⟨fun x => [(x.word,off,n)]⟩
instance : KeccakPart _root_.UInt8 := ⟨fun x => [(x.toNat,31,1)]⟩
instance : KeccakPart (Array (BytesN n off)) :=
  ⟨fun xs => Read.packedPartsOf xs BytesN.word off n⟩

def digest [KeccakPart α] (cd : Call) (x : α) := keccakOf cd (KeccakPart.parts x)

def keccak [KeccakPart α] (x : α) : View Bytes32 :=
  fun cd => pure ⟨digest cd x, Nat.mod_lt _ (by decide)⟩

def foldRange (lo hi : Nat) (init : α) (step : Nat → α → α) : α :=
  forIn (m := Id) [lo:hi] init fun i a => ForInStep.yield (step i a)

def mapRange (n : Nat) (f : Nat → α) : Array α :=
  (Read.tabulate f 0 n).toArray

namespace View
def context : View Call := fun cd => pure cd
def fail {α : Type} (data : List Nat := []) : View α := throw data
def loadWord (pos : Nat) : View Nat := fun cd => pure (cd pos)
def wordAt (pos : Nat) : View U256 := fun cd => pure (Word256.read cd pos)
def byteAt (pos : Nat) : View Nat := fun cd => pure (cd.byteAt pos)
def callValue : View U256 := fun cd => pure (@Surface.callValue ⟨cd⟩)
def calldataLength : View Nat := fun cd => pure (dataSize cd)
def readScalar (start size : Nat) : View Bytes32 :=
  fun cd => pure (@Surface.readScalar ⟨cd⟩ start size)
def keccakBytes (off len : Nat) : View Bytes32 :=
  fun cd => pure (@Surface.keccakBytes ⟨cd⟩ off len)
def keccakWord (x : U256) := keccak x
def keccakWords (xs : List U256) : View Bytes32 := fun cd => pure (@Surface.keccakWords ⟨cd⟩ xs)
def keccakPacked (parts : List (Nat × Nat × Nat)) : View Nat :=
  fun cd => pure (keccakOf cd parts)
def keccakPrefixArray (header : List (Nat × Nat × Nat)) (xs : Array Nat) (off width : Nat) : View Nat :=
  fun cd => pure (@Surface.keccakPrefixArray ⟨cd⟩ header xs off width)
def keccakPrefixRange (header : List (Nat × Nat × Nat)) (xs : Array Nat) (start count off width : Nat) : View Nat :=
  fun cd => pure (@Surface.keccakPrefixRange ⟨cd⟩ header xs start count off width)
def keccakPrefixSlice (word : Nat) (s : BytesSlice) : View Nat :=
  fun cd => pure (@Surface.keccakPrefixSlice ⟨cd⟩ word s)

def foldRange (lo hi : Nat) (init : α) (step : Nat → α → View α) : View α :=
  forIn [lo:hi] init fun i a => do return .yield (← step i a)

def mapRange [Inhabited α] (n : Nat) (f : Nat → View α) : View (Array α) :=
  foldRange 0 n (Array.replicate n default) fun i xs => do return xs.set! i (← f i)

end View

def BytesSlice.readBytes18 (s : BytesSlice) (i : Nat) : View Bytes18 := do
  return ⟨← View.loadWord (wadd s.off i)⟩
def BytesSlice.readBytes4 (s : BytesSlice) (i : Nat) : View Bytes4 := do
  return ⟨← View.loadWord (wadd s.off i)⟩
def readU32 (pos : Nat) : View Nat := do return wshr 224 (← View.loadWord pos)
def readU16 (pos : Nat) : View Nat := do return wshr 240 (← View.loadWord pos)

end Adder.Surface

def Adder.Bytes32.high18 (x : Adder.Bytes32) : Adder.Surface.Bytes18 := ⟨x.val⟩

-- When writing View algorithms on packed Nat lanes and array indices,
-- use word semantics. U256 and other types keep their own instances.
namespace Adder.Surface.View
scoped instance (priority := high) : Add Nat := ⟨wadd⟩
scoped instance (priority := high) : Sub Nat := ⟨wsub⟩
scoped instance (priority := high) : Mul Nat := ⟨wmul⟩
scoped instance (priority := high) : Div Nat := ⟨wdiv⟩
scoped instance (priority := high) : Mod Nat := ⟨wmod⟩
scoped instance (priority := high) : AndOp Nat := ⟨wand⟩
scoped instance (priority := high) : OrOp Nat := ⟨wor⟩
scoped instance (priority := high) : XorOp Nat := ⟨wxor⟩
scoped instance (priority := high) : ShiftLeft Nat := ⟨fun x i => wshl i x⟩
scoped instance (priority := high) : ShiftRight Nat := ⟨fun x i => wshr i x⟩
end Adder.Surface.View

namespace Adder.Surface
def bytes32At (pos : Nat) : View Bytes32 := fun cd => pure (Word256.read cd pos)
def lane16 (x : Bytes32) (i : Nat) := wand (wshr (wsub 240 (wmul 16 i)) x.val) 65535
def keyNibble (x : Bytes32) (i : Nat) := wshr 252 (wshl (wmul i 4) x.val)
def pathBits (x : Bytes32) (depth shift : Nat) := wshl shift (wshr shift (wshl (wmul 4 depth) x.val))
end Adder.Surface

namespace Adder.Surface
def high18 (x : Nat) : Bytes18 := ⟨x⟩
def high4 (x : Nat) : Bytes4 := ⟨x⟩
end Adder.Surface

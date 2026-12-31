/- Infer the same canonical routes consumed by the dispatcher, metadata
   writer and audit. Keep nominal word domains until after inference. -/
import Tarn.Surface.Helpers
import Tarn.Surface.PreludeABI
import Tarn.Surface.Checked

namespace Tarn.ABI
open Lean Meta

initialize errors : SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := Array.flatten
  }

private def unsupported {α} (t : Expr) : MetaM α :=
  throwError "cannot infer ABI type for {t}. Use U256 for an unsigned word or give an explicit signature in contract"

def signedBits? (ty : String) : Option Nat := do
  let bits ← (ty.drop 3).toString.toNat?
  guard (ty == s!"int{bits}" && bits >= 8 && bits <= 256 && bits % 8 == 0)
  return bits

def intWidth (t : Expr) : MetaM Nat := do
  let some bits ← getNatValue? (← whnf t.appArg!) | unsupported t
  unless (signedBits? s!"int{bits}").isSome do
    throwError "IntN width must be a multiple of 8 from 8 to 256"
  return bits

private partial def canonical (type : Expr) (seen : NameSet := {}) : MetaM String := do
  let t ← whnf type
  if t.isConstOf ``Nat then unsupported type
  else if t.isAppOf ``IntN then return s!"int{← intWidth t}"
  else if t.isAppOf ``Word256 then
    if ← isDefEq t (mkConst ``U256) then return "uint256"
    if ← isDefEq t (mkConst ``Bytes32) then return "bytes32"
    unsupported type
  else if t.isConstOf ``Address then return "address"
  else if t.isConstOf ``Bool then return "bool"
  else if t.isAppOf ``CallArray && (← isDefEq t (mkApp (mkConst ``CallArray) (mkApp (mkConst ``Tarn.Fp) (mkRawNatLit 256)))) then return "bytes"
  else if t.isAppOf ``Array || t.isAppOf ``CallArray then
    return (← canonical t.appArg! seen) ++ "[]"
  else if t.isAppOf ``Prod then
    return "(" ++ (← canonical (t.getArg! 0) seen) ++ "," ++ (← canonical t.appArg! seen) ++ ")"
  else
    let .const n [] := t | unsupported type
    let env ← getEnv
    unless isStructure env n && !seen.contains n &&
        (env.getModuleIdxFor? n).all (fun i =>
          ![`Lean, `Std, `Init, `Tarn].contains env.header.moduleNames[i.toNat]!.getRoot) do
      unsupported type
    let ctor := (← getConstInfoInduct n).ctors.head!
    let mut fields := #[]
    let mut ty := (← getConstInfo ctor).type
    while ty.isForall do
      if ty.bindingDomain!.hasLooseBVars then unsupported type
      fields := fields.push (← canonical ty.bindingDomain! (seen.insert n))
      ty := ty.bindingBody!
    if fields.isEmpty then unsupported type
    return "(" ++ String.intercalate "," fields.toList ++ ")"

initialize packedParsers : TagAttribute ←
  registerTagAttribute `packed_parser "selector-relative packedLayout! parser"

def packedParser? (env : Environment) (t : Expr) : Option Name := do
  let n ← t.constName?
  let parser := n ++ `parseExternal
  guard (packedParsers.hasTag env parser)
  return parser

/-- A product in result position is a list of Solidity results. A
    structure is one tuple result, with fields in constructor order. -/
def inferSignature (decl : Name) : MetaM String := do
  let info ← getConstInfo decl
  forallTelescope info.type fun xs result => do
    let mut ins := #[]
    for x in xs, i in [:xs.size] do
      let t ← inferType x
      let ty ← whnf t
      if i == 0 && (ty.isConstOf ``Call || ty.isConstOf ``CallCtx || ty.isConstOf ``ChainCtx) then continue
      if (packedParser? (← getEnv) ty).isSome then
        unless xs.size == i + 1 && ins.isEmpty && result.isAppOf ``Surface.Pure do
          throwError "a packed layout must be the sole payload of a Pure entry"
        -- The selector names a byte payload. Its wire format is the layout.
        ins := ins.push "bytes"
      else ins := ins.push (← canonical t)
    -- Keep opt-in monads outside the Prelude import closure.
    let action := result.isAppOf ``Surface.Pure || Surface.Forward.registeredAction (← getEnv) result
    let mut t ← whnf (if action then mkApp (mkConst ``May [0]) result.appArg! else result)
    if t.isAppOfArity ``Except 2 then
      unless ← isDefEq (t.getArg! 0) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) do unsupported result
      t ← whnf t.appArg!
    let mut outs := #[]
    while t.isAppOf ``Prod do
      outs := outs.push (← canonical (t.getArg! 0))
      t ← whnf t.appArg!
    unless outs.isEmpty && (t.isConstOf ``Unit || t.isConstOf ``PUnit) do
      outs := outs.push (← canonical t)
    return decl.getString! ++ "(" ++ String.intercalate "," ins.toList ++ ")(" ++
      String.intercalate "," outs.toList ++ ")"

variable {α : Type} (n : Nat) (f : Nat → α) (i : Nat)

theorem size_tabulate : (tabulate n f).size = n := by simp only [tabulate, List.size_toArray, List.length_ofFn]

theorem read_tabulate (h : i < (tabulate n f).size) :
    (tabulate n f)[i] = f i := by simp only [tabulate, List.getElem_toArray, List.getElem_ofFn]

theorem default_tabulate (x : α) :
    (tabulate n f)[i]?.getD x = if wlt i n ≠ 0 then f i else x := by
  simp only [show (wlt i n ≠ 0) ↔ i < n by simp [wlt]]
  by_cases h : i < n
  · rw [getElem?_pos _ _ (by simpa [size_tabulate] using h), read_tabulate, ite_eq_left h]
    rfl
  · rw [getElem?_neg _ _ (by simpa [size_tabulate] using h), ite_eq_right h]
    rfl

theorem bang_tabulate [Inhabited α] :
    (tabulate n f)[i]! = if wlt i n ≠ 0 then f i else default := by
  simp only [show (wlt i n ≠ 0) ↔ i < n by simp [wlt]]
  by_cases h : i < n
  · rw [getElem!_pos _ _ (by simpa [size_tabulate] using h), read_tabulate, ite_eq_left h]
  · rw [getElem!_neg _ _ (by simpa [size_tabulate] using h), ite_eq_right h]

theorem get_tabulate [Inhabited α] [Monad m] [MonadExceptOf (List Nat) m] :
    Surface.Checked.get (m := m) (tabulate n f) i =
      if i < n then pure (f i) else throw (Surface.panicPayload 0x32) := by
  unfold Surface.Checked.get
  by_cases h : i < n
  · rw [ite_eq_left (by simpa [size_tabulate] using h), getElem!_pos _ _ (by simpa [size_tabulate] using h),
        read_tabulate, ite_eq_left h]
  · rw [ite_eq_right (by simpa [size_tabulate] using h), ite_eq_right h]

-- Project a selected word before the reader encounters the bounds proof.
theorem selectWord {d : Domain} (p : Prop) [Decidable p] (x y : Word256 d) :
    (if p then x else y) =
      Word256.mk (if p then x.val else y.val) (by split <;> first | exact x.bound | exact y.bound) := by
  split <;> rfl

theorem selectInt {bits : Nat} (p : Prop) [Decidable p] (x y : IntN bits) :
    (if p then x else y) =
      IntN.mk (if p then x.val else y.val) (by split <;> first | exact x.bound | exact y.bound) := by
  split <;> rfl

theorem selectAddress (p : Prop) [Decidable p] (x y : Address) :
    (if p then x else y) =
      Address.mk (if p then x.val else y.val) (by split <;> first | exact x.bound | exact y.bound) := by
  split <;> rfl

theorem bang_replicate [Inhabited α] (x : α) :
    (Array.replicate n x)[i]! = if wlt i n ≠ 0 then x else default := by
  simp only [show (wlt i n ≠ 0) ↔ i < n by simp [wlt]]
  by_cases h : i < n
  · rw [getElem!_pos _ _ (by simpa using h), Array.getElem_replicate, ite_eq_left h]
  · rw [getElem!_neg _ _ (by simpa using h), ite_eq_right h]

def checkNatInput (ty : String) : MetaM Unit := do
  if let some bits := signedBits? ty then
    throwError "Use IntN {bits} for {ty} to preserve signed arithmetic"
  unless ty == "uint256" || ty == "bytes32" do
    throwError "Nat parameters only support uint256 or bytes32. Use Address for address, Bool for bool, or a typed decoder for {ty}"

/-- Register a signature only when a contract lists the handler. -/
def registerMethod (decl : Name) (stx : Syntax) (signature : Option String) : CoreM String := do
    let sig ← if let some sig := signature then do
      if let .error e := route sig then throwErrorAt stx e
      -- An action without a value has no results, and they can be left out.
      let result := (← getConstInfo decl).type.getForallBody
      let unit := result.isApp && (result.appArg!.isConstOf ``Unit || result.appArg!.isConstOf ``PUnit)
      let sig := if unit && !(types sig).toBool then sig ++ "()" else sig
      let .ok (inputs, _) := types sig | throwErrorAt stx "invalid ABI signature {sig}"
      MetaM.run' <| forallTelescope (← getConstInfo decl).type fun xs _ => do
        let mut i := 0
        for x in xs do
          let t ← whnf (← inferType x)
          if i == 0 && (t.isConstOf ``Call || t.isConstOf ``CallCtx || t.isConstOf ``ChainCtx) then continue
          if let some ty := inputs[i]? then
            if t.isConstOf ``Nat then checkNatInput ty
            -- The decoder returns only an offset and length. Check the
            -- element type before the polymorphic adapter loses its unit.
            let element := match ty with
              | "bytes" => some (mkApp (mkConst ``Tarn.Fp) (mkRawNatLit 256))
              | "uint256[]" => some (mkConst ``U256)
              | "bytes32[]" => some (mkConst ``Bytes32)
              | "address[]" => some (mkConst ``Address)
              | _ => none
            if let some a := element then
              unless ← isDefEq t (mkApp (mkConst ``CallArray) a) do
                throwErrorAt stx "incompatible calldata element type for ABI argument {ty}"
          i := i + 1
      pure sig
    else do
      let sig ← MetaM.run' (inferSignature decl)
      if let .error e := types sig then throwErrorAt stx "invalid ABI signature {sig}: {e}"
      pure sig
    let prior := (routes.getState (← getEnv)).filter (·.1 == decl)
    for (_,previous) in prior do
      unless previous == sig do
        throwErrorAt stx "conflicting ABI signature for {decl}: already registered as {previous}, requested {sig}"
    if prior.isEmpty then modifyEnv fun env => routes.addEntry env (decl, sig)
    return sig

end Tarn.ABI

namespace Tarn.Read
open Lean

/-- `@[internal]` on a function of numbers that returns a number or a tuple
    of numbers: where another function calls it, the reader keeps it a
    function of the kernel, read once and called, and does not write it out
    where it is called. Nothing else changes: what the kernel's theorem
    says is the function that calls it, as written. -/
initialize plainFnLabels : LabelExtension ←
  registerLabelAttr `internal "a function the reader keeps as a function of the kernel"

-- Project manifests can name helpers in imported modules. A TagAttribute
-- only accepts declarations from the module currently being elaborated.
def plainFn.hasTag (env : Environment) (name : Name) : Bool :=
  (plainFnLabels.getState env).contains name

end Tarn.Read

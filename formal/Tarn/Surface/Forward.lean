/- Validate the declared result and array ownership. Both entry points
   delegate control flow and binding to Lean's standard do elaborator. -/
import Tarn.Surface.StdDo
import Tarn.Surface.SurfaceAbi

namespace Tarn.Surface.Forward
open Lean Elab Term Meta Parser.Term

-- Check arithmetic trees recursively, stopping only at language
-- primitives and library leaves registered at their definitions.
private def primitive (env : Environment) (n : Name) : Bool :=
  leafHelpers.hasTag env n ||
  [``Surface.foldRange, ``Surface.mapRange, ``Surface.Pure.byteAt, ``ChainCtx, ``CallCtx, ``Tarn.Domain.digest, ``Tarn.hashTwo,
   ``_root_.ite, ``Array.size, ``Call.word, ``Tarn.dataSize, ``Tarn.Word256.read, ``Tarn.currentCall, ``Tarn.wmulmod,
   ``Tarn.waddmod, ``Tarn.wclz, ``Tarn.wnot, ``stringPayload, ``Tarn.wordBytes, ``Tarn.sltW,
   ``Tarn.sarW, ``Tarn.sdivW, ``Option.some, ``Option.none, ``panicPayload, ``Tarn.wadd,
   ``Tarn.wsub, ``Tarn.wmul, ``Tarn.wdiv, ``Tarn.wmod, ``Tarn.wexp, ``Tarn.wand, ``Tarn.wor,
   ``Tarn.wxor, ``Tarn.wshl, ``Tarn.wshr, ``Tarn.weq, ``Tarn.wlt, ``Tarn.wiszero, ``Tarn.choose,
   ``Checked.Operand.pack, ``Checked.Operand.val, ``Word256.val, ``IntN.val, ``IntN.ofWord, ``U256.max,
   ``Bool.and, ``Bool.or, ``Bool.true, ``Bool.false, ``Bool.not, ``decide, ``LE.le, ``LT.lt, ``BEq.beq, ``bne, ``Bool.toNat,
   ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor,
   ``MulMod.mulmod, ``Tarn.keccak, ``Tarn.keccakOf, ``Tarn.keccakBytes, ``Tarn.arrBytes, ``Tarn.dataBytes,
   ``GetElem?.getElem!, ``List, ``List.toArray, ``List.cons, ``List.nil,
   ``Prod, ``Nat.add, ``Nat.mul, ``Nat.sub, ``Nat.div, ``Nat.mod,
   ``Nat, ``Bool, ``OfNat.ofNat,
   ``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod].contains n

private def definingModule? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

private def callChain (path : List Name) : MessageData :=
  MessageData.joinSep (path.reverse.map fun c => m!"'{c}'") " → "

-- Share the visited set across all roots of one check. Only safe definitions
-- have bodies we can inline. Stop at unsupported Lean operations before
-- descending into their implementation details.
def checkHelper (env : Environment) (n : Name) (path : List Name) :
    Nat → StateT NameSet MetaM Unit
  | 0 => throwError "tarn_do: pure helper depth exceeded at {callChain (n :: path)}"
  | fuel+1 => do
    if (← get).contains n then return
    modify (·.insert n)
    Lean.Core.checkMaxHeartbeats "tarn_do"
    if isStructure env n || primitive env n || Read.plainFn.hasTag env n ||
        (env.getProjectionFnInfo? n).isSome then return
    let info := env.find? n
    if let some (.ctorInfo ctor) := info then
      if isStructure env ctor.induct then return
    let mod := definingModule? env n
    if let some m := mod then
      if [`Init, `Tarn.Surface.Types, `Tarn.Surface.PreludeSpec].any (·.isPrefixOf m) &&
          (← isInstance n) then return
    let unsupported :=
      if path.isEmpty then m!"tarn_do: unsupported pure helper '{n}'"
      else m!"tarn_do: {callChain path} uses unsupported pure helper '{n}'"
    let some (.defnInfo d) := info | throwError unsupported
    if d.safety != .safe || mod.any (fun m => [`Init, `Std, `Lean].contains m.getRoot) then
      throwError unsupported
    -- Tuple lets use generated matchers. Allow product elimination only
    -- inside those matchers, checking all their other dependencies.
    let matcher := isMatcherCore env n
    for c in d.value.getUsedConstants do
      if matcher && c == ``Prod.casesOn then continue
      checkHelper env c (n :: path) fuel

-- Select arithmetic roots at the surface and in hand-written Core terms.
-- A single traversal covers all helpers referenced by the same caller.
def checkHelpers (env : Environment) (roots : Array Name) : MetaM Unit := do
  let check : StateT NameSet MetaM Unit := do
    for c in roots do
      let some info := env.find? c | continue
      let ty := info.type.getForallBody
      -- Resolve aliases such as a named limb width or a tuple of words.
      let result ← if ty.isConst then withReducible (whnf ty) else pure ty
      let some head := result.getAppFn.constName? | continue
      let record := isStructure env head && !isClass env head &&
        !(definingModule? env head).any (fun m => [`Init, `Std, `Lean, `Tarn].contains m.getRoot)
      if [``Nat, ``Bool, ``Prod, ``BytesN].contains head || record then
        checkHelper env c [] 64
  check.run' {}

private partial def findLet? (s : Syntax) (name : Name) : Option Syntax :=
  if s.isOfKind ``doLet then
    let d := s[3][0]
    if d.isOfKind ``letIdDecl && d[0][0].getId.eraseMacroScopes == name then some d[4]
    else s.getArgs.findSome? (findLet? · name)
  else
    s.getArgs.findSome? (findLet? · name)

-- A mutable binding can take ownership of a parameter only if the
-- continuation no longer uses it. Check binding identities after elaboration.
private def checkArrays (block : Syntax) (term : Expr) : MetaM Unit := term.forEach fun e => do
  if let .letE n ty value body _ := e then
    if !n.hasMacroScopes && !ty.hasLooseBVars then
      if ← StdDo.isAction ty then
        let msg := m!"Tarn: '{n}' binds a checked operation or action with ':=', use '←' instead"
        if let some ref := findLet? block n then
          throwErrorAt ref msg
        else
          throwError msg
    -- Strip identity applications without unfolding user definitions or
    -- evaluating the array. The term can still contain bound variables.
    let mut v := value.consumeMData
    while v.isAppOfArity ``id 2 do v := v.appArg!.consumeMData
    let alias := match v with
      | .fvar id => v != value.consumeMData || body.containsFVar id
      | .bvar i => v != value.consumeMData || body.hasLooseBVar (i + 1)
      | _ => false
    if alias && ty.getAppFn.isConst then
      if (← withReducible <| whnf ty).isAppOf ``Array then
        throwError "tarn_do: non-linear array alias, use indexing or update the original array"
  -- A named binding can discard an action just like a wildcard binding.
  unless e.isAppOfArity ``Bind.bind 6 && e.appArg!.isLambda &&
      !e.appArg!.bindingBody!.hasLooseBVar 0 do return
  let x := (e.getArg! 4).consumeMData
  let read := if x.isAppOf ``liftM then x.appArg!.consumeMData else x
  if read.isAppOf ``GetElem.getElem && !(e.getArg! 2).getAppFn.isBVar then
    if ← StdDo.isAction (e.getArg! 2) then throwError StdDo.discardMessage

elab:max "tarn_do " block:doSeq : term <= expected => do
  let ty ← instantiateMVars expected
  let tx := Surface.Forward.registeredAction (← getEnv) ty
  unless tx || ty.isAppOf ``Surface.Pure do
    throwError "tarn_do requires a Pure return type; low-level May/Id kernels use kernel_do"
  let t ← if tx then `(std_tx% $block) else `(std_view% $block)
  let e ← elabTermEnsuringType t expected
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  checkArrays block e
  checkHelpers (← getEnv) e.getUsedConstants
  return e

elab:max "kernel_do " block:doSeq : term <= expected => do
  let ty ← instantiateMVars expected
  unless ty.isAppOf ``Id || ty.isAppOf ``May || ty.isAppOf ``Except do
    throwError "kernel_do requires a May, Id or Except return type"
  elabTermEnsuringType (← `(std_kernel% $block)) expected

end Tarn.Surface.Forward

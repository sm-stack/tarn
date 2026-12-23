/- Constructors. A project writes `construct` over typed arguments and
   `tx_constructor` derives the deployed entry `create image args`: refuse
   value, decode ABI words from the bytes after the image, run the body and
   return the image with the immutable words after it. The chain's part, what
   it installs from those bytes, is outside: see bridges/ethlib.

   Arguments shorter than their head read as zeros. solc reverts there. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Image

namespace Tarn.Tx.Constructor
open Lean Meta Elab Command

abbrev Entry := Tx (List Nat)

def unpaid (k : Entry) : Entry :=
  Core.callValue >>= fun v => Core.req (decide (v = 0)) [] >>= fun _ => k

def word (args : List Nat) (i : Nat) (k : U256 → Entry) : Entry := codeArg args i >>= k

def addr (args : List Nat) (i : Nat) (k : Address → Entry) : Entry :=
  codeArg args i >>= fun w => Core.req (decide (w.val ≤ 2^160-1)) [] >>= fun _ =>
    k (Address.ofWord w.val)

def flag (args : List Nat) (i : Nat) (k : Bool → Entry) : Entry :=
  codeArg args i >>= fun w => Core.req (decide (w.val ≤ 1)) [] >>= fun _ =>
    k (decide (w.val = 1))

/-- `tx_constructor create := construct`. The body returns `Unit`, or the
    immutable words that follow the image. -/
elab "tx_constructor " id:ident " := " body:ident : command => Read.withRoom do
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo body
  let (kinds,unit) ← liftTermElabM <| forallTelescope (← getConstInfo src).type fun xs r => do
    let kinds ← xs.mapM fun x => do
      let t ← inferType x
      if ← isDefEq t (mkConst ``U256) then return ``word
      if ← isDefEq t (mkConst ``Address) then return ``addr
      if ← isDefEq t (mkConst ``Bool) then return ``flag
      throwErrorAt body "a constructor takes U256, Address and Bool, not {t}"
    unless r.isAppOfArity ``Tx 1 do throwErrorAt body "expected a Tx constructor body"
    if ← isDefEq r.appArg! (mkConst ``Unit) then return (kinds,true)
    unless ← isDefEq r.appArg! (toTypeExpr (List Nat)) do
      throwErrorAt body "expected Unit or the list of immutable words"
    return (kinds,false)
  let image := mkIdent `image
  let args := mkIdent `args
  let xs := (Array.range kinds.size).map fun i => mkIdent (.mkSimple s!"arg{i}")
  let call ← `($body $xs*)
  let mut out ← if unit then `($call >>= fun _ => deploy $image []) else `($call >>= deploy $image)
  for i in (List.range kinds.size).reverse do
    out ← `($(mkIdent kinds[i]!) $args $(quote i) fun $(xs[i]!) => $out)
  elabCommand (← `(def $id ($image $args : List Nat) : Tx (List Nat) := unpaid $out))
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  Read.specializeTx name #[src,``unpaid,``word,``addr,``flag] #[]
  elabCommand (← `(plain_kernel $(mkIdent (`_root_ ++ name ++ `specialized))))
  unless (← get).messages.hasErrors do
    let sub (n : Name) := mkIdent (`_root_ ++ name ++ n)
    elabCommand (← `(abbrev $(sub `ap) := $(sub `specialized.ap)))
    elabCommand (← `(abbrev $(sub `read) := $(sub `specialized.read)))
    elabCommand (← `(theorem $(sub `stdCore) (image args : List Nat) :
        $id image args = ($(sub `read)).runWith image args :=
      Eq.trans (congrFun (congrFun $(sub `specialized.same) image) args)
        ($(sub `specialized.stdCore) image args)))

/-- The prologue followed by any image of the length in the layout and any
    arguments. A constructor is small: one check covers it. -/
theorem deploys {a b : DAG.Entry} {src : List Nat → List Nat → Entry} {w l code}
    (eq : ∀ image args, src image args = a.runWith image args)
    (same : b.Same a) (u : DAG.upper b.nodes w = true)
    (h : DAG.check b.nodes w l code b.body (DAG.cut 0 []) none = true)
    {image : List Nat} (size : image.length = l.image) (args : List Nat) (cd pre) :
    Runs cd pre (code ++ (image ++ args)) (src image args cd pre) := by
  rw [eq,← same]
  exact DAG.check_ok (DAG.upper_ok u) cd ⟨[],image,args⟩ size
    _ _ none (fun _ => True) (fun _ _ => .halts) h (by simp) Tarn.Kernel.noEnv pre
    ⟨0,[],fun _ => 0⟩ trivial (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,Tarn.Kernel.memOk_nil' _⟩

/-- `tx_deploys create runtime code witness cuts` states the theorem for one
    runtime: whatever ABI words follow it. -/
elab "tx_deploys " source:ident runtime:ident code:ident w:ident l:ident : command => Read.withRoom (serial := true) do
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let (read,fuses) ← DAG.addFused (mkIdent (`_root_ ++ src ++ `read))
  let eq := mkIdent (`_root_ ++ src ++ `stdCore)
  elabCommand (← `(theorem $(mkIdent `upperCheck) : DAG.upper ($read).nodes $w = true := by decide +kernel))
  elabCommand (← `(theorem $(mkIdent `checked) : DAG.check ($read).nodes $w $l $code ($read).body
      (DAG.cut 0 []) none = true := by decide +kernel))
  elabCommand (← `(theorem $(mkIdent `imageSize) : ($runtime).length = ($l).image := by decide +kernel))
  elabCommand (← `(theorem $(mkIdent `bytecode) (args : List Nat) (cd : TxCall) (pre : Own) :
      Runs cd pre ($code ++ ($runtime ++ args)) ($source $runtime args cd pre) :=
    deploys $eq $fuses $(mkIdent `upperCheck) $(mkIdent `checked) $(mkIdent `imageSize) args cd pre))

end Tarn.Tx.Constructor

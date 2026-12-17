/-
Dispatch plain_kernel and assemble declarations, checks and outcome
theorems for each entry.
-/
import Adder.Surface.Read.Link

namespace Adder.Read

open Lean Meta Elab Term Command

register_option adder.deferKernel : Bool := {
  defValue := false
  descr := "In the Lean editor, defer plain_kernel declarations until a command-line build"
}

/-- Defer the whole command in the language server. Never produce a stub
    for a kernel or a source equation that has not been checked. -/
private def deferKernel : CommandElabM Bool := do
  let opts ← getOptions
  unless Elab.inServer.get opts && adder.deferKernel.get opts do return false
  logInfo "Deferred plain_kernel in the editor. Run adder build to check the source equation."
  return true

/-- Declares what the reader's header lists for the function `name`, under
    `name` itself or, with `placed`, under `name.placed`: there every
    function is written out where it is called. Says whether the body has
    a function of its own. With `say`, a function that `name` is and the
    theorem that it is (`@name = @say`): the theorems then state that
    function, of the kernel read from `name`. -/
def declare (name : Name) (placed : Bool) (say : Option (Name × Name) := none) (as : Option Name := none)
    (place : Option Name := none) : CommandElabM Bool := do
  let (takesCall, arity, kind) ← liftTermElabM <| signature name
  -- With `place`, under `name.placing.g` for that function `g`, written
  -- out where it is called while each other one is kept.
  let under := match place with
    | some g => as.getD name ++ `placing ++ Name.mkSimple g.getString!
    | none => if placed then as.getD name ++ `placed else as.getD name
  let placing := (place.map fun g => #[mkIdent (`_root_ ++ g)]).getD #[]
  let part (suffix : Name) : Ident := mkIdent (`_root_ ++ under ++ suffix)
  let (fn, cd) := (mkIdent (`_root_ ++ name), mkIdent `cd)
  let args ← (Array.range arity).mapM fun i => `(($cd $(quote (4 + 32 * i))))
  let args := if takesCall then #[(cd : Term)] ++ args else args
  let valueOf (fn : Term) : CommandElabM Term := do
    let call ← `($fn $args*)
    if kind == .number then `([$call]) else pure call
  let value ← valueOf fn
  let (read, expr, link, kernel, checked) := (part `read, part `expr, part `link, part `kernel, part `checked)
  let (body, fns, fits) := (part `body, part `fns, part `fits)
  if kind == .may then
    if place.isSome then
      elabCommand (← `(set_option maxRecDepth 1000000 in
        def $read : Nat × List (Nat × Nat × Adder.Prog) × Adder.Dp := reify_placing% $fn $placing*))
    else if placed then
      elabCommand (← `(set_option maxRecDepth 1000000 in
        def $read : Nat × List (Nat × Nat × Adder.Prog) × Adder.Dp := reify_may_placed% $fn))
    else
      elabCommand (← `(set_option maxRecDepth 1000000 in
        def $read : Nat × List (Nat × Nat × Adder.Prog) × Adder.Dp := reify_may% $fn))
  else if place.isSome then
    elabCommand (← `(set_option maxRecDepth 1000000 in def $read : Nat × Adder.Prog := reify_placing% $fn $placing*))
  else if placed then
    elabCommand (← `(set_option maxRecDepth 1000000 in def $read : Nat × Adder.Prog := reify_placed% $fn))
  else
    elabCommand (← `(set_option maxRecDepth 1000000 in def $read : Nat × Adder.Prog := reify% $fn))
  -- What the reader refuses is said once.
  if (← get).messages.hasErrors then return false
  if kind == .may then
    elabCommand (← `(def $fns : List (Nat × Nat × Adder.Prog) := ($read).2.1))
    elabCommand (← `(def $body : Adder.Dp := ($read).2.2))
    elabCommand (← `(def $expr : Adder.Prog := Adder.Dp.whole $fns $body))
  else
    elabCommand (← `(def $expr : Adder.Prog := ($read).2))
  -- The modulus the reader found, written out from here on.
  let modulus ← liftTermElabM do
    closed Nat (mkProj ``Prod 0 (mkConst (under ++ `read)))
  let m := Syntax.mkNumLit (toString modulus)
  -- The reader refuses what the check would; this says so if it did not.
  let passes ← liftTermElabM do
    closed Bool
      (mkApp2 (mkConst ``Adder.Prog.checked) (mkRawNatLit modulus) (mkConst (under ++ `expr)))
  unless passes do
    throwError "the reader read {name} as a body that does not pass `Prog.checked` (Expr.lean)"
  if adder.checkOnly.get (← getOptions) then return false
  let meaning ← if kind == .outcome then `(Adder.Prog.out) else `(Adder.Prog.den)
  if kind == .may then
    -- The function is its `Dp`, by unfolding; the `Dp` passes; and so it is the body.
    elabCommand (← `(set_option maxRecDepth 1000000 in
      kernel_rfl $link : ∀ $cd : Adder.Call,
        Adder.Dp.run $m $cd $body (Adder.fnsOf $m $cd $fns Adder.noFns) Adder.Trie.nil 0 0 (List Nat)
          (fun outs c => Except.ok (Adder.denOuts $m $cd outs c 0)) = $value))
    if (← get).messages.hasErrors then return false
    elabCommand (← `(set_option maxRecDepth 1000000 in
      theorem $fits : Adder.Dp.fits true $body Adder.Trie.nil [] 0 = true := by decide +kernel))
  else
    elabCommand (← `(set_option maxRecDepth 1000000 in
      kernel_rfl $link : ∀ $cd : Adder.Call, $meaning $m $cd $expr Adder.noFns Adder.Trie.nil 0 0 = $value))
  -- Where the kernel did not finish, that is said once.
  if (← get).messages.hasErrors then return false
  elabCommand (← `(def $kernel : Adder.Kernel.Compiled := Adder.Prog.kernel $m $expr))
  elabCommand (← `(set_option maxRecDepth 1000000 in
    theorem $checked : Adder.Prog.checked $m $expr = true := by decide +kernel))
  let (meant, proved, what) ← if kind == .outcome || kind == .may then pure (← `(Adder.Kernel.Compiled.outcome), ← `(Adder.outcome_plain), part `outcome)
    else pure (← `(Adder.Kernel.Compiled.denote), ← `(Adder.denote_plain), part `denote)
  -- Of a `do` function the theorem says what a call of it does: `Outcome.of`.
  let tied ← if kind == .may then
      `(($proved $m $cd $expr $checked).trans
        ((Adder.run_whole $m $cd $fns $body $fits).symm.trans (congrArg Adder.Outcome.of ($link $cd))))
    else `(($proved $m $cd $expr $checked).trans ($link $cd))
  let outcomeOf (v : Term) : CommandElabM Term := if kind == .may then `(Adder.Outcome.of $v) else pure v
  let value ← outcomeOf value
  match say with
  | none =>
    elabCommand (← `(theorem $what ($cd : Adder.Call) : $meant $kernel $cd = $value :=
      $tied))
  | some (stated, same) =>
    -- The same of the function it is.
    let g := mkIdent `g
    let (said, as_) := (← outcomeOf (← valueOf (mkIdent (`_root_ ++ stated))), ← outcomeOf (← valueOf g))
    elabCommand (← `(theorem $what ($cd : Adder.Call) : $meant $kernel $cd = $said :=
      Eq.mp (congrArg (fun $g => $meant $kernel $cd = $as_) $(mkIdent (`_root_ ++ same)))
        $tied))
  -- A body with a function of its own starts with one.
  liftTermElabM do
    let body ← headForm (mkProj ``Prod 1 (← headForm (mkConst (under ++ `read))))
    if kind == .may then return (← headForm (mkProj ``Prod 0 body)).isAppOf ``List.cons
    return body.isAppOf ``Adder.Prog.fn

-- Diagnostic replay only. Count source operations in execution order so
-- the project driver can attach the original spelling and location even
-- when no graph was emitted. The kernel still checks Ap.checked itself.
private def boundName : E → String
  | .var i => s!"variable #{i}"
  | .num n => toString n
  | .arg i => s!"argument #{i}"
  | _ => "computed expression"

private def explainBody (scope : String) (masks : Array (List Bool)) (p : Ap) (top : Bool)
    (B : Trie Nat) (tp : Nat) : StateT (Nat × Nat) (Except String) (List Bool × Bool) := do
  match p with
  | .ret vs => return (fitMask B vs, false)
  | .word d o rest =>
    if let .nat op x y := o then
      unless natOk op false x y B [] do
        let kind := match op with | .add => "wadd" | .mul => "wmul" | .sub => "wsub"
        throw s!"[adder-site {scope} {kind} local] {scope}: unbounded Nat arithmetic at variable #{d}. How to fix: use wrapping word arithmetic (open Adder.Prelude) or bound the operands first."
    explainBody scope masks rest top (bput B d (o.hi B)) (d+1)
  | .arr _ op rest =>
    if let .anew len _ := op then
      let i ← modifyGet fun (a,l) => (a, (a+1,l))
      unless hiBelow B len do
        throw s!"[adder-site {scope} anew {i}] anew length ({boundName len}) is not known below 2^256. How to fix: bind the length as n and write `require! n < 4096` before `let mut a := zeros n` outside branches."
    explainBody scope masks rest top B tp
  | .req alt c _ _ rest =>
    let B := if top then learnB (if alt then .not c else c) B tp else B
    let (m, _) ← explainBody scope masks rest top B tp
    return (m, true)
  | .join _ a b ks d rest =>
    let (ma, fa) ← explainBody scope masks a false B tp
    let (mb, fb) ← explainBody scope masks b false B tp
    let (m, f) ← explainBody scope masks rest top (withFit (List.zipWith (· && ·) ma mb) ks d B) (d + ks.length)
    return (m, fa || fb || f)
  | .loop count ks init cw wc ca body d rest =>
    let i ← modifyGet fun (a,l) => (l, (a,l+1))
    let site := s!"[adder-site {scope} loop {i}] for loop ({boundName count})"
    if wc && !hiBelow B count then
      throw s!"{site} needs a count below 2^256. How to fix: write `require! n < 4096` before `for j in [0:n] do` outside branches."
    let cws := cwAll count cw wc
    let on := fitLoop ks init body B cws
    let (_, fails) ← explainBody scope masks body true (captureB B cws ks.length (withFit on ks 0 .nil))
      (ks.length + cws.length + ca.length)
    if fails && !top then
      throw s!"{site} still has a guarded failure after scheduling."
    let (m, f) ← explainBody scope masks rest top (withFit on ks d B) (d + ks.length)
    return (m, fails || f)
  | .call g _ ks d rest =>
    explainBody scope masks rest top (withFit (masks[g]?.getD []) ks d B) (d + ks.length)

/-- Explain a rejected body without changing the acceptance predicate. -/
def explainApFailure (fns : List (List Bool × Ap)) (p : Ap) : String := Id.run do
  let mut masks := #[]
  for (pk, body) in fns do
    match (explainBody s!"frame{masks.size}" masks body true (fitBind pk 0 .nil (List.replicate (nF pk) true)) pk.length).run' (0,0) with
    | .error msg => return msg
    | .ok (m,_) => masks := masks.push m
  match (explainBody "entry" masks p true .nil 0).run' (0,0) with
  | .error msg => return msg
  | .ok _ => return "Unsupported array body. How to fix: use word operations in arrays and return only words."

private def failureChars (fns : List (List Bool × Ap)) (p : Ap) : List Nat :=
  (explainApFailure fns p).toList.map Char.toNat

section
-- Quote the same raw numerals as the reader, including in array indices.
local instance : ToExpr Nat where
  toTypeExpr := Lean.mkConst ``Nat
  toExpr := mkRawNatLit
deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for Precompile
deriving instance Lean.ToExpr for E
deriving instance Lean.ToExpr for NOp
deriving instance Lean.ToExpr for Cnd
deriving instance Lean.ToExpr for Val
deriving instance Lean.ToExpr for WOp
deriving instance Lean.ToExpr for AOp
deriving instance Lean.ToExpr for Ap

private def emitValue (name : Name) (type value : Expr) : MetaM Unit :=
  addAndCompile (.defnDecl {
    name, type, value := ShareCommon.shareCommon value,
    levelParams := [], hints := .regular 1, safety := .safe })

-- Evaluation only proposes a literal. Check each equation separately so
-- the kernel can release its reduction cache before checking the next pass.
private def passEq (name : Name) (y x : Expr) : MetaM Unit := do
  let type ← mkEq y x
  let value ← mkEqRefl y
  limited .all (budget := 300000) <| withOptions (Elab.async.set · false) <|
    addDecl (.thmDecl { name, type, value, levelParams := [] })

private def emitThin (name : Name) : MetaM Unit := do
  let ty := Lean.mkConst ``Ap
  let x := mkApp (mkConst ``Ap.thin) (mkConst (name ++ `beforeThin))
  let p ← unsafe Meta.evalExpr Ap ty x
  emitValue (name ++ `body) ty (toExpr p)
  passEq (name ++ `thinEq) (mkConst (name ++ `body)) x

private structure Emitted where
  frames : Array (Name × Array Bool × Array Bool)
  framesChanged : Bool
  bodyChanged : Bool
  wide : Bool

private def emitProgram (name shown : Name) : MetaM Emitted := do
  checkControl name
  let p ← readProgram name (arr := true)
  let direct := adder.directJoins.get (← getOptions)
  let raw ← p.literal false direct
  let pair := raw.appArg!
  let read := shown ++ `read
  emitValue read (mkApp2 (mkConst ``Prod [0,0]) (raw.getArg! 0) (raw.getArg! 1)) raw
  let frames := p.frames.map fun (n,pk,rk,_) => (n,pk,rk)
  let (fs,entry) ← unsafe Meta.evalExpr (List (List Bool × Ap) × Ap)
    (raw.getArg! 1) (mkProj ``Prod 1 (mkConst read))
  let fns := Ap.scheduleFns direct fs
  let body := Ap.schedule direct (Ap.effectsOf fns) 0 entry
  let wide := Ap.Schedule.any (fun | .loop _ _ _ _ _ (_::_::_) .. => true | _ => false) body
  let table := toExpr fns
  let code := toExpr body
  let framesChanged := table != pair.getArg! 2
  let changed := code != pair.appArg!
  if framesChanged then emitValue (shown ++ `fns) (pair.getArg! 0) table
  if changed then emitValue (shown ++ (if wide then `beforeThin else `body)) (mkConst ``Ap) code
  return ⟨frames,framesChanged,changed,wide⟩
end

theorem scheduleRun (direct effects p q) (e : q = Ap.schedule direct effects 0 p)
    (μ : Nat) (cd : Call) (F : AFns) :
    q.run μ cd F .nil .nil 0 (List Nat) (fun vs w _ => .ok (wds μ cd vs w 0)) =
    p.run μ cd F .nil .nil 0 (List Nat) (fun vs w _ => .ok (wds μ cd vs w 0)) := by
  rw [e, Ap.schedule_sound _ _ _ _ _ _ _ _ _ _ _ _ (Ap.Schedule.output μ cd 0)]

theorem scheduleFnsRun (direct fs gs) (e : gs = Ap.scheduleFns direct fs) (μ : Nat) (cd : Call) :
    afnsOf μ cd gs = afnsOf μ cd fs := by
  rw [e, Ap.scheduleFns_sound]

theorem thinRun (p q : Ap) (e : q = p.thin) (μ : Nat) (cd : Call) (F : AFns) (c : Trie Nat)
    (ac : Trie (Array Nat)) (r : Nat) (α : Type) (K : Ap.Thin.Cont α) :
    q.run μ cd F c ac r α K = p.run μ cd F c ac r α K := by
  rw [e, Ap.thin_sound]

-- Ask the kernel for the equation once. On refusal, distinguish a failed
-- check (which has a source diagnostic) from a declaration error.
private def checkProgram (shown : Name) : MetaM Bool := do
  let test := mkApp2 (mkConst ``Ap.checked) (mkConst (shown ++ `fns)) (mkConst (shown ++ `body))
  if adder.checkOnly.get (← getOptions) then return ← closed Bool test
  let type ← mkEq test (mkConst ``Bool.true)
  let value ← mkEqRefl (mkConst ``Bool.true)
  try
    limited .all (budget := 300000) <| withOptions (Elab.async.set · false) <|
      addDecl (.thmDecl { name := shown ++ `checked, type, value, levelParams := [] })
    return true
  catch e =>
    if ← closed Bool test then throw e
    return false

/-- Declares, for a function `name` that keeps arrays, what the reader's
    header lists of one, under `as` where given: `read`, `fns`, `body`,
    `link`, `kernel`, `checked` and `outcome`. With `say`, a function
    that `name` is and the theorem that it is: `outcome` states that one. -/
def declareArr (name : Name) (say : Option (Name × Name) := none) (as : Option Name := none) : CommandElabM Unit := do
  let (takesCall, arity, kind) ← liftTermElabM <| signature name
  let shown := as.getD name
  unless kind == .may do
    throwError "the reader cannot read {shown}: a function that keeps arrays returns `May (List Nat)`"
  let part (suffix : Name) : Ident := mkIdent (`_root_ ++ shown ++ suffix)
  let (fn, cd) := (mkIdent (`_root_ ++ name), mkIdent `cd)
  let args ← (Array.range arity).mapM fun i => `(($cd $(quote (4 + 32 * i))))
  let args := if takesCall then #[(cd : Term)] ++ args else args
  let value ← `($fn $args*)
  let (read, link, kernel, checked, body, fns) :=
    (part `read, part `link, part `kernel, part `checked, part `body, part `fns)
  let ⟨frames,framesChanged,changed,wide⟩ ← liftTermElabM <|
    withAtLeastMaxRecDepth 1000000 (emitProgram name shown)
  if (← get).messages.hasErrors then return
  let rawFns := part `rawFns
  let raw := part `raw
  let direct := adder.directJoins.get (← getOptions)
  elabCommand (← `(def $rawFns : List (List Bool × Adder.Ap) := ($read).2.1))
  elabCommand (← `(def $raw : Adder.Ap := ($read).2.2))
  if framesChanged then
    liftTermElabM <| passEq (shown ++ `scheduleFnsEq) (mkConst (shown ++ `fns))
      (mkApp2 (mkConst ``Ap.scheduleFns) (bool direct) (mkConst (shown ++ `rawFns)))
  else elabCommand (← `(def $fns := $rawFns))
  let scheduled : Ident := if wide then part `beforeThin else body
  if changed then
    liftTermElabM <| passEq (shown ++ `scheduleEq)
      (mkConst (shown ++ (if wide then `beforeThin else `body)))
      (mkApp4 (mkConst ``Ap.schedule) (bool direct)
        (mkApp (mkConst ``Ap.effectsOf) (mkConst (shown ++ `fns))) (mkRawNatLit 0) (mkConst (shown ++ `raw)))
  else elabCommand (← `(def $scheduled := $raw))
  if wide then liftTermElabM <| withAtLeastMaxRecDepth 1000000 (emitThin shown)
  let modulus ← liftTermElabM do
    closed Nat (mkProj ``Prod 0 (mkConst (shown ++ `read)))
  let m := Syntax.mkNumLit (toString modulus)
  let actual ← `((Adder.afnsOf $m $cd $rawFns 0 Adder.noAFns))
  let mut impl := actual
  let mut eqImpl ← `(rfl)
  if adder.scalarFrames.get (← getOptions) && !adder.checkOnly.get (← getOptions) then
    if adder.closedFrames.get (← getOptions) then
      impl ← `(Adder.noAFns)
      for i in [:frames.size] do
        let (c,pk,rk) := frames[i]!
        let index := quote i
        let base := part (Name.mkSimple s!"prefix{i}")
        let sym := part (Name.mkSimple s!"source{i}")
        let lemma := part (Name.mkSimple s!"prefixEq{i}")
        elabCommand (← `(noncomputable def $base ($cd : Adder.Call) : Adder.AFns :=
          Adder.Read.extendTable $m $cd $impl $index (List.getD $rawFns $index ([], .ret []))))
        let prev := impl
        let next ← `(($base $cd))
        let (takes,may) ← liftTermElabM <| forallTelescope (← getConstInfo c).type fun xs t => do
          let kinds ← xs.mapM fun x => do pure ((← headForm (← inferType x)).isConstOf ``Call)
          return (kinds, (← headForm t).isAppOf ``Except)
        let mut eq ← `(rfl)
        impl := next
        let raw ← liftTermElabM do
          let ty := (← getConstInfo c).type
          let env ← getEnv
          return !ty.getUsedConstants.any (fun t => frameRecord env t || t == ``Option || t == ``Bool)
        if raw && (takes.filter (!·)).size == pk.size then
          let helper := mkIdent (`_root_ ++ c)
          let ws := mkIdent `ws
          let arrays := mkIdent `arrays
          let mut args := #[]
          let mut j := 0
          let mut ar ← `(($arrays : List (Array Nat)))
          let mut words := #[]
          let mut supplied := #[]
          let mut reads ← `(($ws : List Nat))
          let mut applied := #[]
          for isCall in takes do
            if isCall then
              args := args.push (cd : Term)
              applied := applied.push (cd : Term)
            else
              if pk[j]! then
                args := args.push (← `(Adder.ahd $ar))
                applied := applied.push (← `(Adder.ahd $ar))
                ar ← `(List.tail $ar)
              else
                let param := mkIdent (Name.mkSimple s!"arg{j}")
                words := words.push param
                let w ← `(Adder.nth $reads 0)
                applied := applied.push w
                supplied := supplied.push w
                reads ← `(List.tail $reads)
                args := args.push (param : Term)
              j := j+1
          let mut acc ← `(($helper $args*))
          unless may do acc ← `(Except.ok $acc)
          let mut val ← `(($helper $applied*))
          unless may do val ← `(Except.ok $val)
          let v ← `((fun $ws $arrays => $val))
          let mut matchArgs := acc
          for a in words.reverse do
            matchArgs ← `((Adder.Read.takeArg $ws (fun $a $ws => $matchArgs)))
          let matched ← `((fun $ws $arrays => $matchArgs))
          let result := quote rk.toList
          let entry ← `((List.getD $rawFns $index ([], .ret [])))
          elabCommand (← `(noncomputable def $sym ($cd : Adder.Call) : Adder.AFns :=
            Adder.Read.sourceTable $next $index $result $matched))
          let check := part (Name.mkSimple s!"bodyEq{i}")
          let mut packed ← `(([] : List Nat))
          for arg in words.reverse do packed ← `(($arg :: $packed))
          elabCommand (← `(frame_body $check $(quote c.toString) : ∀ ($cd : Adder.Call) $[($words : Nat)]* ($arrays : List (Array Nat)),
              $next $index $result $packed $arrays = $acc))
          if (← get).messages.hasErrors then return
          let mut norm ← `(([] : List Nat))
          for a in supplied.reverse do norm ← `(($a :: $norm))
          elabCommand (← `(theorem $lemma ($cd : Adder.Call) : $sym $cd = $next := by
            unfold $sym
            try simp only [Adder.StK, Adder.Ty, Adder.Read.takeArg_eq]
            exact Adder.Read.extend_eq $m $cd $index $prev $entry $result $v (fun $ws => $norm) rfl (fun $ws $arrays => $check $cd $supplied* $arrays)))
          if (← get).messages.hasErrors then return
          impl ← `(($sym $cd))
          eq ← `(($lemma $cd))
        let step := part (Name.mkSimple s!"step{i}")
        let tail := quote (i+1)
        elabCommand (← `(theorem $step ($cd : Adder.Call) :
            Adder.afnsOf $m $cd (List.drop $tail $rawFns) $tail $impl = $actual :=
          Adder.Read.nextFrame $m $cd $index $prev $impl $actual (List.drop $index $rawFns)
            (List.getD $rawFns $index ([], .ret [])) (List.drop $tail $rawFns) rfl $eq $eqImpl))
        if (← get).messages.hasErrors then return
        eqImpl ← `(($step $cd))
    else
      for i in [:frames.size] do
        let (c,pk,rk) := frames[i]!
        if pk.contains true || rk != #[false] || !(← getEnv).contains c then continue
        let ok ← liftTermElabM <| forallTelescope (← getConstInfo c).type fun xs t =>
          pure (xs.size == pk.size && t.isConstOf ``Nat)
        unless ok do continue
        let helper := mkIdent (`_root_ ++ c)
        let ws := mkIdent `ws
        let terms := (Array.range pk.size).map fun k => mkIdent (Name.mkSimple s!"arg{k}")
        let mut acc ← `((Except.ok ($helper $terms*)))
        for a in terms.reverse do
          acc ← `((Adder.Read.withArg $ws (fun $a $ws => $acc)))
        let v ← `((fun $ws : List Nat => $acc))
        let index := quote i
        let sym := part (Name.mkSimple s!"frame{i}")
        let lemma := part (Name.mkSimple s!"frameEq{i}")
        elabCommand (← `(noncomputable def $sym ($cd : Adder.Call) : Adder.AFns := Adder.Read.frame $impl $index $v))
        let arity := Syntax.mkNumLit (toString pk.size)
        elabCommand (← `(theorem $lemma ($cd : Adder.Call) : $sym $cd = $actual := by
          exact (Adder.Read.frame_eq $impl $index $v (by frame_refl $arity)).trans $eqImpl))
        if (← get).messages.hasErrors then return
        impl ← `(($sym $cd))
        eqImpl ← `(($lemma $cd))
  unless ← liftTermElabM (checkProgram shown) do
    let why ← liftTermElabM do
      let chars := mkApp2 (mkConst ``failureChars) (mkConst (shown ++ `fns)) (mkConst (shown ++ `body))
      -- A computed diagnostic can exceed the default depth while reducing UTF-8.
      let codes ← withAtLeastMaxRecDepth 65536 (closed (List Nat) chars)
      return String.ofList (codes.map Char.ofNat)
    let names := String.intercalate " " (frames.toList.map fun f => f.1.toString)
    let context := if names.isEmpty then "" else s!" [adder-frames {names}]"
    throwError "Ap.checked refused {shown}. {why}{context}"
  if adder.checkOnly.get (← getOptions) then return
  elabCommand (← `(def $kernel : Adder.Kernel.Compiled := Adder.Ap.kernel $m $fns $body))
  let budget := maxHeartbeats.get (← getOptions)
  let linkBudget := Syntax.mkNumLit (toString (max budget 5000000))
  if adder.closedFrames.get (← getOptions) then
    elabCommand (← `(set_option maxRecDepth 1000000 in
      set_option maxHeartbeats $linkBudget in frame_body $link "" : ∀ $cd : Adder.Call,
        Adder.Ap.run $m $cd $impl $raw Adder.Trie.nil Adder.Trie.nil 0 (List Nat)
          (fun vals c _ => Except.ok (Adder.wds $m $cd vals c 0)) = $value))
  else
    elabCommand (← `(set_option maxRecDepth 1000000 in
      set_option maxHeartbeats $linkBudget in kernel_rfl $link : ∀ $cd : Adder.Call,
        Adder.Ap.run $m $cd $impl $raw Adder.Trie.nil Adder.Trie.nil 0 (List Nat)
          (fun vals c _ => Except.ok (Adder.wds $m $cd vals c 0)) = $value))
  if (← get).messages.hasErrors then return
  let linked ← if impl == actual then `(($link $cd)) else
    `((Eq.trans (congrArg (fun F => Adder.Ap.run $m $cd F $raw Adder.Trie.nil Adder.Trie.nil 0 (List Nat)
        (fun vals c _ => Except.ok (Adder.wds $m $cd vals c 0))) (Eq.symm $eqImpl)) ($link $cd)))
  let same ← if changed then
      `((Adder.Read.scheduleRun $(quote direct) (Adder.Ap.effectsOf $fns) $raw $scheduled
        $(part `scheduleEq) $m $cd (Adder.afnsOf $m $cd $rawFns 0 Adder.noAFns)).trans $linked)
    else pure linked
  let same ← if wide then
      `((Adder.Read.thinRun $scheduled $body $(part `thinEq) $m $cd (Adder.afnsOf $m $cd $rawFns 0 Adder.noAFns)
          Adder.Trie.nil Adder.Trie.nil 0 (List Nat)
          (fun vals c _ => Except.ok (Adder.wds $m $cd vals c 0))).trans $same)
    else pure same
  let same ← if framesChanged then
      `((Adder.Read.linkScheduled $m $cd $body $fns $rawFns $value
        (Adder.Read.scheduleFnsRun $(quote direct) $rawFns $fns $(part `scheduleFnsEq) $m $cd) $same))
    else pure same
  if (← get).messages.hasErrors then return
  let tied ← `((Adder.arr_plain $m $cd $fns $body $checked).trans (congrArg Adder.Outcome.of $same))
  let what := part `outcome
  match say with
  | none =>
    elabCommand (← `(theorem $what ($cd : Adder.Call) :
      Adder.Kernel.Compiled.outcome $kernel $cd = Adder.Outcome.of $value := $tied))
  | some (stated, same) =>
    let g := mkIdent `g
    elabCommand (← `(theorem $what ($cd : Adder.Call) :
        Adder.Kernel.Compiled.outcome $kernel $cd = Adder.Outcome.of ($(mkIdent (`_root_ ++ stated)) $args*) :=
      Eq.mp (congrArg (fun $g => Adder.Kernel.Compiled.outcome $kernel $cd = Adder.Outcome.of ($g $args*))
        $(mkIdent (`_root_ ++ same))) $tied))

/-- The kernel read from `name` with each function it reaches whose count
    of turns has a bound taken by cases of the count, under `name.upto`,
    stating `name`: whether there is one. Nothing where no function is
    such. `less` takes each bound that much smaller than it is found, to
    show that a bound too small is refused: the theorem that the function
    by cases is the function then has no proof. Raise `limit` explicitly for
    larger tables when the extra proof and layout work is worthwhile. -/
def uptoForm (name : Name) (less : Nat := 0) (limit : Nat := uptoMost) : CommandElabM Bool := do
  let bounds ← liftTermElabM <| countBounds name limit
  if bounds.isEmpty then return false
  let saved ← get
  for (g, i, n) in bounds.toList do uptoCases g i (n - less)
  let seen := bounds.foldl (fun m g (_, n) => m.insert g (some (uptoCasesName g (n - less))))
    ({} : NameMap (Option Name))
  let refuse (why : MessageData) : CommandElabM Unit := do
    set saved
    let names := bounds.toList.map fun (g, _, n) => m!"{g} at most {n - less}"
    throwError "{name}: a count is not shown to be within its bound ({MessageData.joinSep names ", "}): {why}"
  let top? ← try (upto name).run' seen catch e => refuse e.toMessageData; pure none
  let some top := top? | set saved; return false
  if (← get).messages.hasErrors then refuse "the proof that it is the function fails"
  let same := top ++ `same
  discard <| declare top false (some (name, same)) (some (uptoName name))
  return true

def declareLowered (source name base : Name) (link : Option Name := none) : CommandElabM Unit := do
  let same := link.getD (base ++ `same)
  if ← liftCoreM (keepsArrays base) then declareArr base (some (source,same)) (some name)
  else discard <| declare base false (some (source,same)) (some name)

/-- Declares what the reader's header lists, for the function `f`; and
    where the function calls one kept as a function (`plain_fn`), the same
    under `f.placed` for the kernel with every function written out where
    it is called: both state `f`, and the optimizer keeps the cheaper. -/
elab "plain_kernel " f:ident : command => do
  if ← deferKernel then return
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  liftTermElabM <| checkControl name
  try
    let source ← liftTermElabM <| sourceEntry name
    if source != name then
      elabCommand (← `(def $(mkIdent (`_root_ ++ source)) := word_entry% $f))
      if (← get).messages.hasErrors then return
    if let some base ← lowerEntry source then return ← declareLowered source name base
    if ← liftCoreM (keepsArrays source) then return ← declareArr source none (some name)
    if source != name then
      discard <| declare source false none (some name)
      return
    let k := adder.unroll.get (← getOptions)
    if k != 1 then
      let e := k.log2
      unless 2 ≤ k && 2 ^ e == k && e < 256 do
        throwError "adder.unroll expects a power of two below 2^256"
      let some c ← (unroll e name).run' {}
        | throwError "adder.unroll needs an iterate step independent of the turns left"
      discard <| declare c false (some (name, c ++ `same)) (some name)
      return
    let oriented ← (orientLiterals name).run' {}
    let base := oriented.getD name
    let link := oriented.map fun n => (name,n ++ `same)
    if ← declare base false link (some name) then
      -- Where the body cannot be read with its functions written out, a loop
      -- then lying inside a loop, there is the one kernel.
      let saved ← get
      try discard <| declare base true link (some name) catch _ => set saved
      if (← get).messages.hasErrors then set saved
  catch e => throw (← liftCoreM <| located #[name] e)

/-- `plain_kernel f called`: as `plain_kernel f`, with nothing under
    `f.placed`. For a function that calls functions so often that the
    kernel with each written out where it is called is many times its
    size and would not be laid out: that kernel is then not read. -/
elab "plain_kernel " f:ident &" called" : command => do
  if ← deferKernel then return
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  liftTermElabM <| checkControl name
  try discard <| declare name false
  catch e => throw (← liftCoreM <| located #[name] e)

/-- `plain_kernel f placing`: after `plain_kernel f called`, for each
    function `g` marked `plain_fn` that `f` reaches, the same once more
    under `f.placing.g`: the kernel read from `f` with `g` written out
    where it is called and each other function kept. Each states `f` as
    it is written; which is laid out is the optimizer's to choose, by
    what each costs. With functions named, for those alone. One that
    cannot be read so, a loop then lying inside a loop, is left out and
    said. With none named, also `f.upto` where a function `f` reaches
    loops a count that has a bound wherever it is called (`uptoForm`). -/
elab "plain_kernel " f:ident &" placing" gs:ident* : command => do
  if ← deferKernel then return
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  liftTermElabM <| checkControl name
  let given ← liftCoreM <| gs.mapM fun g => realizeGlobalConstNoOverloadWithInfo g
  let each ← if given.isEmpty then liftCoreM (keptBelow name) else pure given
  if each.isEmpty then throwErrorAt f "{name} reaches no function marked `plain_fn`"
  for g in each do
    let saved ← get
    -- What `declare` answers is whether a function is left, not this.
    let done ← try discard <| declare name false none none (some g); pure true catch _ => pure false
    if !done || (← get).messages.hasErrors then
      set saved
      logInfo m!"{name} with {g} written out where it is called is not read"
  -- And with each function whose count has a bound taken by cases of it.
  if given.isEmpty then
    let saved ← get
    try discard <| uptoForm name catch e =>
      set saved
      logInfo m!"{name} with a function by cases of its count is not read: {e.toMessageData}"
    if (← get).messages.hasErrors then set saved

/-- `plain_kernel f unrolled 4 8`: as `plain_kernel f`, and for each number
    given, a power of two, the same once more under `f.by4`, `f.by8`: the
    kernel read from `f` with each loop whose step does not read the turns
    left taken that many turns at a time, and after them the turns that
    remain. Each states `f` as it is written; which is laid out is the
    optimizer's to choose. A loop whose step reads the turns left, a
    table's entry among them, stays as it is. -/
elab "plain_kernel " f:ident " unrolled " ks:num+ : command => do
  if ← deferKernel then return
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  liftTermElabM <| checkControl name
  -- The kernel as written, unless `plain_kernel f` declared it already.
  if !(← getEnv).contains (name ++ `read) then
    let oriented ← (orientLiterals name).run' {}
    let base := oriented.getD name
    let link := oriented.map fun n => (name,n ++ `same)
    if ← declare base false link (some name) then
      let saved ← get
      try discard <| declare base true link (some name) catch _ => set saved
      if (← get).messages.hasErrors then set saved
  for arg in ks do
    let k := arg.getNat
    let e := k.log2
    unless 2 ≤ k && 2 ^ e == k && e < 256 do
      throwErrorAt arg "a loop is unrolled 2, 4, 8, ... turns at a time: {k} is no such number"
    let some by_ ← (unroll e name).run' {}
      | throwErrorAt f "{name} has no loop to unroll: none whose count is not written and whose step does not read the turns left"
    let say := some (name, by_ ++ `same)
    if ← declare by_ false say then
      let saved ← get
      try discard <| declare by_ true say catch _ => set saved
      if (← get).messages.hasErrors then set saved

end Adder.Read

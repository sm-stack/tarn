/-
Structural scheduling of marked Ap literals. All decisions depend only on
input data and the supplied policy. Link checks the resulting schedule.
-/
import Adder.Surface.Read.Base
import Adder.Surface.ApPass

namespace Adder.Read

open Lean

-- A call may hide an allocation or a failing turn several frames deep.
-- The reader emits callees first, so this table needs just one pass.
def guardedCall (effects : Array Bool) (p : Expr) : Bool :=
  (p.find? fun x => x.isAppOfArity ``Ap.call 5 &&
    effects[(x.getArg! 0).rawNatLit?.getD effects.size]?.getD true).isSome

register_option adder.directJoins : Bool := {
  defValue := false
  descr := "Keep native array joins instead of lowering conditional effects to guarded loops"
}

private def breakJoin (p : Expr) : Bool :=
  -- A native break already guards the remaining straight-line stores.
  -- Keep its exit edge instead of copying the full state into a new loop.
  let exits (side : Expr) := side.isAppOf ``Ap.ret && side.appArg!.isAppOf ``List.cons &&
    side.appArg!.appFn!.appArg! == valW (mkApp (mkConst ``E.num) (mkRawNatLit 1))
  let rest := p.appArg!
  rest.isAppOf ``Ap.ret && rest.appArg!.isAppOf ``List.cons &&
    var? rest.appArg!.appFn!.appArg!.appArg! == varNo? (p.getArg! 4) &&
    (exits (p.getArg! 1) || exits (p.getArg! 2))

private def guardedJoin (effects : Array Bool) (p : Expr) : Bool := Id.run do
  if !p.isAppOf ``Ap.join then return false
  let arrays := (p.getArg! 3).listLit?.get!.2.any (·.isConstOf ``Bool.true)
  let early := breakJoin p
  for side in [p.getArg! 1, p.getArg! 2] do
    let used := side.getUsedConstants
    if guardedCall effects side || (arrays && ((!early && used.contains ``Ap.arr) || used.contains ``Ap.loop ||
        used.contains ``Ap.call)) || (side.find? fun x => x.isAppOfArity ``Ap.loop 9 &&
          (x.getArg! 6).getUsedConstants.contains ``Ap.req).isSome then return true
  return false

-- These are monomorphic constructors. Building their lists needs no
-- inference, metavariables or access to the environment.
private def listOf (ty : Name) (xs : List Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) (mkConst ty) x t)
    (mkApp (mkConst ``List.nil [0]) (mkConst ty))

private def retLit (xs : Array Expr) := mkApp (mkConst ``Ap.ret) (listOf ``Val xs.toList)

private def flags (ks : Array Bool) := listOf ``Bool (ks.toList.map bool)

private def slotWord (i : Nat) := mkApp (mkConst ``E.var) (mkRawNatLit i)
def literalWord (n : Nat) := mkApp (mkConst ``E.num) (mkRawNatLit n)

-- For a read-only hash choice or two fresh allocations consumed only by
-- final word reads, return those words from each arm. No fresh region
-- crosses the back edge. Calls and loops stay in the shared continuation.
def consumerJoin? (p : Expr) : Option Expr := Id.run do
  let a := p.getArg! 1
  let b := p.getArg! 2
  let rest := p.appArg!
  unless p.getArg! 3 == (flags #[true]) do return none
  let hash := a.isAppOf ``Ap.ret && b.isAppOf ``Ap.ret && a != b &&
    rest.getUsedConstants.contains ``WOp.ahash
  let fresh (x : Expr) := x.isAppOf ``Ap.arr && (x.getArg! 1).isAppOf ``AOp.anew &&
    x.appArg!.isAppOf ``Ap.ret && x.appArg!.appArg!.listLit?.map Prod.snd == some [valA (x.getArg! 0)]
  unless hash || (fresh a && fresh b) do return none
  let mut q := rest
  while q.isAppOf ``Ap.word do q := q.appArg!
  unless q.isAppOf ``Ap.ret do return none
  let vs := q.appArg!.listLit?.get!.2
  unless vs.all (·.isAppOf ``Val.w) do return none
  let d := p.getArg! 4
  let use := fun x => if !hash then mkApp3 (mkConst ``Ap.arr) d (x.getArg! 1) rest else
    renumberFrame (fun i =>
      if some i == varNo? d then (varNo? x.appArg!.appFn!.appArg!.appArg!).get! else i) rest
  let slot := (varNo? d <|> d.rawNatLit?).get!
  return some (mkAppN p.getAppFn #[p.getArg! 0, use a, use b,
    flags (Array.replicate vs.length false), d,
    retLit ((Array.range vs.length).map fun i => valW (slotWord (slot+i)))])

/-- Lift a loop-invariant local zero buffer to an additional loop slot. The stores
    at the back edge make the next iteration see a fresh array. We only
    schedule a straight chain here. Read.Link checks the actual
    reset, all variable numbers and the continuation. -/
private def localBuffer (p : Expr) : Option (Expr × Expr) := Id.run do
  unless p.isAppOfArity ``Ap.loop 9 && (p.getArg! 1).isAppOf ``List.cons do return none
  let mut b := p.getArg! 6
  while b.isAppOf ``Ap.word || b.isAppOf ``Ap.arr do
    if b.isAppOf ``Ap.arr && (b.getArg! 1).isAppOf ``AOp.anew then
      let mut rest := b.appArg!
      while rest.isAppOf ``Ap.word || rest.isAppOf ``Ap.arr do
        if rest.isAppOf ``Ap.arr && (rest.getArg! 1).isAppOf ``AOp.anew then return none
        rest := rest.appArg!
      unless rest.isAppOf ``Ap.ret do return none
      let o := b.getArg! 1
      unless num? o.appArg! == some 0 do return none
      let len := o.getArg! 0
      if (num? len).isSome then return some (b,len)
      if let some i := var? len then
        let some (_,ks) := (p.getArg! 1).listLit? | return none
        let some (_,cw) := (p.getArg! 3).listLit? | return none
        if i ≥ ks.length then
          if let some v := cw[i-ks.length]? then return some (b,v)
          if i == ks.length + cw.length && (p.getArg! 4).isConstOf ``Bool.true then
            return some (b,p.getArg! 0)
      return none
    b := b.appArg!
  return none

def consLit (ty : Name) (h t : Expr) := mkApp3 (mkConst ``List.cons [0]) (mkConst ty) h t

private def liftBuffer (p alloc len : Expr) : Expr := Id.run do
  let a := p.getAppArgs
  let d := (varNo? a[7]!).get!
  let localId := (varNo? (alloc.getArg! 0)).get!
  let move := renumberFrame fun i => if i == localId then 0 else i+1
  let mut b := a[6]!
  let mut ops := #[]
  let mut fresh := localId+2
  let mut cur := localId
  let mut writes := #[]
  while b.isAppOf ``Ap.word || b.isAppOf ``Ap.arr do
    if b != alloc then
      let j := (varNo? (b.getArg! 0)).get!
      fresh := max fresh (j+2)
      if b.isAppOf ``Ap.arr && (b.getArg! 1).isAppOf ``AOp.aset &&
          varNo? ((b.getArg! 1).getArg! 0) == some cur then
        writes := writes.push (move ((b.getArg! 1).getArg! 1))
        cur := j
      ops := ops.push (move b.appFn!)
    b := b.appArg!
  unless b.isAppOf ``Ap.ret do return p
  let mut slot := if cur == localId then 0 else cur+1
  let num := fun i => mkApp (mkConst ``E.num) (mkRawNatLit i)
  for index in writes.reverse, i in [:writes.size] do
    let set := mkApp3 (mkConst ``AOp.aset) (varNo slot) index (num 0)
    ops := ops.push (mkApp2 (mkConst ``Ap.arr) (varNo (fresh+i)) set)
    slot := fresh+i
  let vs := move b.appArg!
  let vals := mkApp vs.appFn! (consLit ``Val (valA (varNo slot)) vs.appArg!)
  let body := ops.foldr (fun o x => mkApp o x) (mkApp (mkConst ``Ap.ret) vals)
  let ks := consLit ``Bool (mkConst ``Bool.true) a[1]!
  let init := consLit ``Val (valA a[7]!) a[2]!
  let rest := renumberFrame (fun i => if i < d then i else i+1) a[8]!
  let loop := mkAppN p.getAppFn ((((a.set! 1 ks).set! 2 init).set! 6 body).set! 8 rest)
  return mkApp3 (mkConst ``Ap.arr) a[7]! (mkApp2 (mkConst ``AOp.anew) len (num 0)) loop

/-- References to slots in this frame. A nested body has its own numbering. -/
private partial def mentions (j : Nat) (x : Expr) (word := false) : Bool := Id.run do
  if (if word then var? x else varNo? x) == some j then return true
  if !x.isApp then return false
  if x.isAppOfArity ``Ap.loop 9 then
    return (x.getAppArgs.set! 6 (mkRawNatLit 0)).any (mentions j · word)
  return mentions j x.appArg! word || mentions j x.appFn! word

-- Walk backwards from each result to the incoming array it updates. This
-- only chooses a layout. The one-turn proofs check the actual slot mapping.
private def roots (p : Expr) (base : Nat) : Array (Option Nat) := Id.run do
  let mut path := #[]
  let mut q := p
  while !q.isAppOf ``Ap.ret do
    path := path.push q
    q := q.appArg!
  let mut ids := q.appArg!.listLit?.get!.2.toArray.map fun v => varNo? v.appArg!
  for op in path.reverse do
    if op.isAppOf ``Ap.arr && (op.getArg! 1).isAppOf ``AOp.aset then
      ids := ids.map fun j => if j == varNo? (op.getArg! 0) then varNo? ((op.getArg! 1).getArg! 0) else j
    if op.isAppOf ``Ap.loop || op.isAppOf ``Ap.call then
      let loop := op.isAppOf ``Ap.loop
      let d := (varNo? (op.getArg! (if loop then 7 else 3))).get!
      let args := (op.getArg! (if loop then 2 else 1)).listLit?.get!.2
      let ks := (op.getArg! (if loop then 1 else 2)).listLit?.get!.2
      let arrays := args.filterMap fun v => varNo? v.appArg!
      ids := ids.map fun j => do
        let i ← j
        if i < d || i ≥ d + ks.length then return i
        arrays[((ks.take (i-d)).filter (·.isConstOf ``Bool.true)).length]?
  return ids.map fun i => i.filter (· < base)

/-- A guarded arm is a fresh frame. Only free variables are captured.
    Array roots occupy state slots, so an in-place update does not also
    pass a second, read-only alias of the same region. -/
private def armLoop (p count ks init : Expr) (slots : Array (Option Nat)) (base d : Nat)
    (rest : Expr) : Expr := Id.run do
  let k := slots.size
  let mut ws := #[]
  let mut ars := #[]
  for i in [:base] do
    if mentions i p && !slots.contains (some i) then ars := ars.push i
    if mentions i p true then ws := ws.push i
  let mut cw := ws.map slotWord
  if k == 0 && cw.isEmpty then cw := #[count]
  let start := k + cw.size + ars.size
  let move (i : Nat) :=
    if i ≥ base then start + (i - base)
    else if let some j := slots.idxOf? (some i) then j
    else if let some j := ars.idxOf? i then k + cw.size + j
    else k + ws.idxOf i
  let mut q := renumberFrame move p
  let mut ops := #[]
  while !q.isAppOf ``Ap.ret do
    ops := ops.push q.appFn!
    q := q.appArg!
  let values := consLit ``Val (valW (literalWord 0)) q.appArg!
  let body := ops.foldr (fun op t => mkApp op t) (mkApp q.appFn! values)
  return mkAppN (mkConst ``Ap.loop) #[count,ks,init,listOf ``E cw.toList,
    bool false,listOf ``Nat (ars.map varNo).toList,body,varNo d,rest]

private def guardArms (p : Expr) (base : Nat) : Expr := Id.run do
  let a := p.getArg! 1
  let b := p.getArg! 2
  let ks := p.getArg! 3
  let kinds := ks.listLit?.get!.2.toArray
  let d := (varNo? (p.getArg! 4)).get!
  let flag := mkApp (mkConst ``Cnd.word) (p.getArg! 0)
  let zero := literalWord 0
  let isZero := mkApp (mkConst ``E.op1) (mkConst ``Op.iszero)
  let neg := mkApp isZero flag
  let pos := mkApp isZero neg
  if a.isAppOf ``Ap.ret || b.isAppOf ``Ap.ret then
    let (skip,arm,n) := if a.isAppOf ``Ap.ret then (a,b,neg) else (b,a,pos)
    return armLoop arm n ks skip.appArg! (roots skip base) base d p.appArg!
  -- Save the Boolean before either arm. The first result becomes the
  -- second loop's initial state, passed through unchanged on a zero count.
  let left := roots a base
  let right := roots b base
  let slots := left.zipWith (fun x y => x <|> y) right
  let mut seed := #[]
  let mut fresh := #[]
  for isArray in kinds, j in [:kinds.size] do
    if isArray.isConstOf ``Bool.true then
      let i := slots[j]!.getD (d + fresh.size)
      if slots[j]!.isNone then fresh := fresh.push i
      seed := seed.push (valA (varNo i))
    else seed := seed.push (valW zero)
  let saved := d + fresh.size
  let mid := saved + 1
  let last := mid + kinds.size
  let pass := kinds.mapIdx fun i ty => if ty.isConstOf ``Bool.true then valA (varNo (mid+i)) else valW (slotWord (mid+i))
  let rest := renumberFrame (fun i => if i < d then i else last + (i-d)) p.appArg!
  let second := armLoop b (mkApp isZero (slotWord saved)) ks
    (listOf ``Val pass.toList) slots base last rest
  let first := armLoop a (slotWord saved) ks (listOf ``Val seed.toList) slots base mid second
  let snap := mkApp (mkConst ``WOp.of) pos
  let empty := mkApp (mkConst ``AOp.alit) (listOf ``Nat [])
  return fresh.foldr (fun i q => mkApp3 (mkConst ``Ap.arr) (varNo i) empty q)
    (mkApp3 (mkConst ``Ap.word) (varNo saved) snap first)

/-- Schedule a marked Ap body. The caller supplies the join policy and
    the effect flags of previously scheduled callees. -/
partial def schedule (directJoins : Bool) (p : Expr) (base : Nat := 0) (effects : Array Bool := #[]) : Expr := Id.run do
  if p.isAppOf ``Ap.ret then return p
  let a := p.getAppArgs
  let len := fun i => a[i]!.listLit?.get!.2.length
  let slot := fun i => (varNo? a[i]!).get!
  let next := if p.isAppOf ``Ap.loop then slot 7 + len 1
    else if p.isAppOf ``Ap.join then slot 4 + len 3
    else if p.isAppOf ``Ap.call then slot 3 + len 2
    else if p.isAppOf ``Ap.req then base else slot 0 + 1
  let tail := schedule directJoins p.appArg! next effects
  let q := mkApp p.appFn! tail
  if p.isAppOf ``Ap.loop then
    if let some (alloc,n) := localBuffer p then return liftBuffer q alloc n
    let start := len 1 + len 3 + len 5 + (if a[4]!.isConstOf ``Bool.true then 1 else 0)
    return mkAppN p.getAppFn (q.getAppArgs.set! 6 (schedule directJoins a[6]! start effects))
  if p.isAppOf ``Ap.join then
    -- Decide before scheduling nested stores. Turning a store into a loop
    -- would itself force the enclosing break into another guarded loop.
    if directJoins || (breakJoin q && !guardedJoin effects q) then return q
    if let some h := consumerJoin? q then
      if (h.getArg! 1).isAppOf ``Ap.arr then return guardArms h base
      return h
    let x := schedule directJoins a[1]! base effects
    let y := schedule directJoins a[2]! base effects
    let j := mkAppN p.getAppFn ((q.getAppArgs.set! 1 x).set! 2 y)
    if guardedJoin effects j then return guardArms j base
    return j
  return q

/-- Skip the scheduling traversal when neither rewrite can apply. -/
def needsSchedule (program : Expr) : Bool :=
  (program.find? fun op => op.isAppOfArity ``Ap.join 6 || (localBuffer op).isSome).isSome

/-- Ap.thin operates on the scheduled entry, after erasing slot markers.
    Avoid introducing a reduction in the kernel for narrow programs. -/
def needsThin (body : Expr) : Bool :=
  (body.find? fun op => op.isAppOfArity ``Ap.loop 9 &&
    (op.getArg! 5).listLit?.any (fun xs => xs.2.length ≥ 2)).isSome

end Adder.Read

/- Independent local checks for an ordered page. Only the final join
   needs the code pins and the already verified continuation. -/
import Tarn.Tx.PagePlan

namespace Tarn.Tx.PackedCall

/-- Extend the page's table pins by splitting on the same Boolean as lookup. -/
theorem pinTable {cd : TxCall} {tables : List (Nat × List Nat)} {a data}
    (h : cd.chain.codeAt a = data)
    (tail : ∀ b v, tables.lookup b = some v → cd.chain.codeAt b = v) :
    ∀ b v, ((a,data)::tables).lookup b = some v → cd.chain.codeAt b = v := by
  intro b v hv
  cases eq : b == a with
  | false => exact tail b v (by simpa only [List.lookup,eq] using hv)
  | true =>
    have e : b = a := eq_of_beq eq
    have val : data = v := Option.some.inj (by simpa only [List.lookup,eq] using hv)
    rw [e,h,val]

structure Target where
  addr : Nat
  code : List Nat
  entry : Point
  height : Nat

def Target.ready (a : Image) (t : Target) : Prop :=
  a.original.chain.codeAt t.addr = t.code ∧
  a.base + 32*t.height + a.original.size < W ∧
  ∀ n, At {a with page := t.code, header := a.base + 32*t.height}
    ⟨t.entry.pc,t.entry.pos,some t.height⟩ n

structure Page where
  code : List Nat
  page : List Nat
  header : Nat
  base : Nat
  plan : Plan
  tables : List (Nat × List Nat)
  target : Option Target

def Page.image (s : Page) (original : TxCall) : Image :=
  ⟨original,s.code,s.page,s.header,s.base⟩

def Page.ready (s : Page) (original : TxCall) : Prop :=
  EVM.isDest s.code 0 = false ∧
  (∀ addr data, s.tables.lookup addr = some data → original.chain.codeAt addr = data) ∧
  ∀ t, s.target = some t → t.ready (s.image original)

def Page.check (s : Page) (l : Line) : Bool :=
  let x := l.point
  let next := l.next
  let stop := l.stop
  let go (f : Nat → Nat) (test : Nat → Bool) :=
    (s.plan.loc next).any fun pos => test pos && s.plan.member (x.after next pos f)
  let both (src dst : List Instr) (f : Nat → Nat) :=
    decide (path s.code x.pc src = some next) &&
    decide (path s.page x.pos dst = some stop) && go f (edge s.page stop)
  match l.rule with
  | .plain ops => !ops.isEmpty && go (fun n => ops.foldl height n) (fun pos =>
      straight s.code s.page x.pc x.pos next pos ops)
  | .word v form => decide (v < W) && decide (path s.code x.pc [.push v] = some next) &&
      decide (literalAt s.page x.pos v form = some stop) && go (·+1) (edge s.page stop)
  | .size => both [.cdsize] (visibleSize s.header) (·+1)
  | .load => both [.cdload] (inputLoad s.header) id
  | .value => decide (s.header = 0) && both [.callvalue] [.callvalue] (·+1)
  | .store off => decide (off+32 ≤ s.base) && both [.push off,.mstore] [.push off,.mstore] (·-1)
  | .write upper => go (·-2) fun pos => storeAt s.code s.page x.pc x.pos next pos s.base upper
  | .copy upper amount => go (·-3) fun pos => copyAt s.code s.page x.pc x.pos next pos s.header s.base upper amount
  | .fill off => decide (s.code.length ≤ off) &&
      decide (path s.code x.pc [.push off,.swap 1,.codecopy] = some next) &&
      decide (zeroFill s.code s.page x.pos off = some stop) && go (·-2) (edge s.page stop)
  | .table base start upper => decide (32 ≤ s.base) &&
      go (·-2) fun pos => packedRead s.code s.page s.page x.pc x.pos next pos base start upper none
  | .rom base start upper addr => decide (32 ≤ s.base) && (s.tables.lookup addr).any fun data =>
      go (·-2) fun pos => packedRead s.code s.page data x.pc x.pos next pos base start upper (some addr)
  | .jump target c =>
      let pop (n : Nat) := if c then n-1 else n
      decide (path s.code x.pc [.push target,if c then .jumpi else .jump] = some next) &&
      mappedJump s.page s.plan.loc x.pc target next c &&
      decide (s.plan.loc x.pc = some x.pos) && s.plan.edge x target pop && (!c || s.plan.edge x next pop)
  | .finish revert =>
      let op := if revert then Instr.revert else Instr.ret
      decide (path s.code x.pc [op] = some next) && decide (path s.page x.pos [op] = some stop)
  | .send => (s.target.any fun t =>
      decide (0 < s.base ∧ x.depth = some t.height ∧ x.pc = t.entry.pc) &&
      crossing s.page t.code x.pos s.header s.base t.height t.addr t.entry.pos)

theorem Page.sound {s : Page} {cd : TxCall} (ready : s.ready cd)
    (l : Line) (ok : s.check l = true) :
    Valid (s.image cd) (fun x => s.plan.member x = true) l.point := by
  rcases l with ⟨x,next,stop,r⟩
  cases r <;> simp only [Page.check,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  case plain ops =>
    obtain ⟨ne,_,_,h,go⟩ := ok
    exact span (by intro e; subst ops; contradiction) h go
  case word =>
    obtain ⟨⟨⟨small,h⟩,k⟩,_,_,edge',go⟩ := ok
    exact literal small h k edge' go
  case size =>
    obtain ⟨⟨h,k⟩,_,_,edge',go⟩ := ok
    exact inputSize h k edge' go
  case load =>
    obtain ⟨⟨h,k⟩,_,_,edge',go⟩ := ok
    exact inputWord h k edge' go
  case value =>
    obtain ⟨rootPage,⟨h,k⟩,_,_,edge',go⟩ := ok
    exact value rootPage h k edge' go
  case store =>
    obtain ⟨room,⟨h,k⟩,_,_,edge',go⟩ := ok
    exact fixedStore room h k edge' go
  case write =>
    obtain ⟨_,_,h,go⟩ := ok
    exact store ready.1 h go
  case copy =>
    obtain ⟨_,_,h,go⟩ := ok
    exact copy ready.1 h go
  case fill =>
    obtain ⟨⟨⟨past,h⟩,k⟩,_,_,edge',go⟩ := ok
    exact fillZero past h k edge' go
  case table =>
    obtain ⟨room,_,_,h,go⟩ := ok
    exact readTable ready.1 rfl room h go
  case rom _ _ _ addr =>
    obtain ⟨room,_,atAddr,_,_,h,go⟩ := ok
    exact readTable (addr := some addr) ready.1 (ready.2.1 _ _ atAddr) room h go
  case jump target c =>
    obtain ⟨⟨⟨⟨src,dst⟩,start⟩,take⟩,miss⟩ := ok
    apply branch src dst start
    intro pc which pos atPos
    have h := match which with
      | .inl e => e.symm ▸ take
      | .inr ⟨hc,e⟩ => e.symm ▸ (Bool.or_eq_true_iff.mp miss).resolve_left (by simp [hc])
    obtain ⟨_,p,member⟩ := Plan.edge_ok h
    rw [atPos] at p
    cases p
    exact member
  case finish revert =>
    exact finish (by cases revert <;> simp) ok.1 ok.2
  case send =>
    obtain ⟨t,ht,⟨positive,depth,pc⟩,h⟩ := ok
    obtain ⟨pin,fits,suffix⟩ := ready.2.2 t ht
    exact transfer positive depth h pin fits (by rw [pc]; exact suffix)

theorem Page.runs {s : Page} {cd : TxCall} {x : Point} (ready : s.ready cd)
    (all : s.plan.range s.check 0 s.plan.count = true) (start : s.plan.member x = true) :
    ∀ n, At (s.image cd) x n :=
  Plan.complete (Page.sound ready) all start

end Tarn.Tx.PackedCall

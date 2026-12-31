/- The rules of an open buffer on codes written by hand, and codes that one
   check alone refuses.

   A mutant has nodes and states that are true of its code, so everything else
   about it holds: `Case.alone` shows the checks before the place, the
   conditions there by name and the checks after it as if they had held. That
   the names are all that a rule asks is a theorem for each rule. Then the
   machine runs the code, and what it does is not what the flow says. -/
import Tarn.Tx.Generate

namespace Test.Tx.Buffer
open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel
open EVM (ofStock)

/-! ### The conditions of each rule, by name -/

abbrev Named := List (String × Bool)
def Named.holds (xs : Named) : Bool := xs.all (·.2)
def Named.refused (xs : Named) : List String := (xs.filter (!·.2)).map (·.1)

section
variable (g : Nodes) (w : Witness) (code : List Nat) (base stop : Nat) (s : CState)

def rest (n : Nat) : Named :=
  [("flat",(drop n s.tags).all flat),("beneath",beneath base (remember flat s.mem))]

def putParts (x stop' : Nat) (cap : Nat) : Named :=
  let pc := PackedCall.boundedPc code s.pc 1 cap
  [("opcode",decide (opcode code pc = some (ofStock .mstore,pc+1))),("operands",operands g w s.tags [stop,x]),
   ("plus",plus (bare g) stop' stop 32)] ++ rest base s 2

theorem put_parts (x stop' cap) : (putWord g w code base stop stop' x cap s).isSome = (putParts g w code base stop s x stop' cap).holds := by
  unfold putWord putParts rest Named.holds tidy
  dsimp only
  split <;> simp_all

def rawParts (off len stop' : Nat) (cap amount : Nat) : Named :=
  let pc := PackedCall.boundedPc code (PackedCall.boundedPc code s.pc 1 cap) 3 amount
  [("opcode",decide (opcode code pc = some (ofStock .cdcopy,pc+1))),("operands",operands g w s.tags [stop,off,len]),
   ("sumOf",sumOf (bare g) stop' stop len)] ++ rest base s 3

theorem raw_parts (off len stop' cap amount) : (putRaw g w code base stop stop' off len cap amount s).isSome = (rawParts g w code base stop s off len stop' cap amount).holds := by
  unfold putRaw rawParts rest Named.holds tidy
  dsimp only
  split <;> simp_all

def bytesParts (off len last stop' : Nat) : Named :=
  match s.tags with
  | a :: .lit z :: b :: c :: d :: ts =>
    [("opcodes",decide (opcode code s.pc = some (ofStock .mstore,s.pc+1) ∧ opcode code (s.pc+1) = some (ofStock .cdcopy,s.pc+2))),
     ("zero",decide (z = 0)),("operands",operands g w [a,b,c,d] [last,stop,off,len]),("sumOf",sumOf (bare g) last stop len),
     ("padded",padded (bare g) stop' stop len),("flat",ts.all flat),("beneath",beneath base (remember flat s.mem))]
  | _ => [("stack",false)]

theorem bytes_parts (off len last stop') :
    (putBytes g w code base stop stop' off len last s).isSome = (bytesParts g w code base stop s off len last stop').holds := by
  unfold putBytes bytesParts Named.holds tidy
  split
  · split <;> simp_all
  · split
    · rename_i no _ _ _ _ _ _ _ h; exact absurd h (no _ _ _ _ _ _)
    · rfl

def partParts (n x y stop' : Nat) (cap : Nat) : Named :=
  let pc := PackedCall.boundedPc code s.pc 1 cap
  [("some",decide (0 < n ∧ n < 32)),("opcode",decide (opcode code pc = some (ofStock .mstore,pc+1))),
   ("operands",operands g w s.tags [stop,y]),("raised",raised (bare g) y x n),("plus",plus (bare g) stop' stop n)] ++ rest base s 2

theorem part_parts (n x y stop' cap) : (putPart g w code base stop stop' n x y cap s).isSome = (partParts g w code base stop s n x y stop' cap).holds := by
  unfold putPart partParts rest Named.holds tidy
  dsimp only
  split <;> simp_all

def replyParts (full : Bool) (len last stop' : Nat) : Named :=
  match full,s.tags with
  | true,a :: .lit z :: b :: .lit o :: d :: ts =>
    [("opcodes",decide (opcode code s.pc = some (ofStock .mstore,s.pc+1) ∧ opcode code (s.pc+1) = some (EVM.Instr.retcopy,s.pc+2))),
     ("zero",decide (z = 0)),("offset",decide (o = 0)),("operands",operands g w [a,b,d] [last,stop,len]),
     ("sumOf",sumOf (bare g) last stop len),("padded",padded (bare g) stop' stop len),
     ("flat",ts.all flat),("beneath",beneath base (remember flat s.mem))]
  | false,b :: .lit o :: d :: ts =>
    [("opcode",decide (opcode code s.pc = some (EVM.Instr.retcopy,s.pc+1))),("offset",decide (o = 0)),
     ("operands",operands g w [b,d] [stop,len]),("sumOf",sumOf (bare g) stop' stop len),
     ("flat",ts.all flat),("beneath",beneath base (remember flat s.mem))]
  | _,_ => [("stack",false)]

theorem reply_parts (full len last stop') :
    (putReply g w code base stop stop' full len last s).isSome = (replyParts g w code base stop s full len last stop').holds := by
  unfold putReply replyParts Named.holds tidy
  split
  · split <;> simp_all
  · split <;> simp_all
  · split
    · rename_i eq no _; exact absurd eq (no _ _ _ _ _ _ rfl)
    · rename_i eq _ no; exact absurd eq (no _ _ _ _ rfl)
    · rfl

def boundParts (j : Nat) (rule : Option CState) : Named :=
  [("fresh",(stop : Stop).calm g [j]),("closed",rule.isSome)]

def readParts (fs : List Nat) (q : Read) (j : Nat) : Named :=
  boundParts g stop j (reads g w code s fs q j) ++ [("below",q.single || Nat.ble 32 base)]

theorem load_parts (fs q j) : (loadB g w stop code base fs s q j).isSome = (readParts g w code base stop s fs q j).holds := by
  unfold loadB readParts boundParts Named.holds
  cases (stop : Stop).calm g [j] <;> cases (q.single || Nat.ble 32 base) <;> simp

theorem look_parts (q j) : (lookB g w stop code s q j).isSome = (boundParts g stop j (look g w code s q j)).holds := by
  unfold lookB boundParts Named.holds
  cases (stop : Stop).calm g [j] <;> simp

def holdParts (b : DAG.Span) : Named :=
  let span := advance w.graph code {s with mem := tableScratch s.mem} b
  [("span",span.isSome),("beneath",span.all fun t => beneath base t.mem)]

theorem hold_parts (b) : (hold w code base s b).isSome = (holdParts w code base s b).holds := by
  unfold hold holdParts Named.holds
  cases e : advance w.graph code {s with mem := tableScratch s.mem} b with
  | none => simp
  | some t => cases h : beneath base t.mem <;> simp [h]

def liesParts (size : Nat) (l : Lead) (off : Nat) (len : Tag) : Named :=
  (match l.sel with
    | none => [("base",decide (off + 32 * l.xs.length = base)),("nodes",allBelowB g.length l.xs),
        ("lead",checkOuts P (bare w.low) s.mem off (l.xs.map w.atN))]
    | some sel => [("base",decide (28 ≤ off ∧ off - 28 + 32 * (l.xs.length+1) = base)),("nodes",allBelowB g.length (sel::l.xs)),
        ("lead",checkOuts P (bare w.low) s.mem (off-28) ((sel::l.xs).map w.atN))]) ++
    [("less",less (bare g) size stop off),("length",wordOperand g w [len] size)]

theorem lies_parts (size l off len) : Lead.lies g w base stop size s l off len = (liesParts g w base stop s size l off len).holds := by
  unfold Lead.lies liesParts Named.holds
  cases l.sel <;> simp [Bool.and_assoc]

def atParts (size : Nat) (l : Lead) (off len : Tag) : Named :=
  match off with
  | .lit off => liesParts g w base stop s size l off len
  | _ => [("stack",false)]

theorem at_parts (size l off len) : atLit (Lead.lies g w base stop size s l) off len = (atParts g w base stop s size l off len).holds := by
  cases off <;> first | exact lies_parts .. | rfl

def outParts (size : Nat) (l : Lead) (near : Nat → Bool) (o : DAG.Out) : Named :=
  let lies := atParts g w base stop s size l
  match o,s.tags with
  | .ret,off :: len :: _ => ("opcode",decide (opcode code s.pc = some (ofStock .ret,s.pc+1))) :: lies off len
  | .revert,off :: len :: _ => ("opcode",decide (opcode code s.pc = some (ofStock .revert,s.pc+1))) :: lies off len
  | .log topics,off :: len :: ts =>
    ("opcode",decide (opcode code s.pc = some (.log topics.length,s.pc+1))) :: lies off len ++ [("topics",operands g w ts topics)]
  | .hash j,off :: len :: ts =>
    ("opcode",decide (opcode code s.pc = some (ofStock .keccak,s.pc+1))) :: lies off len ++
      [("word",decide ((bare w.low).node (w.atN j) = some (.wvar j))),("fresh",fresh w.low j (w.atN j) ts)]
  | .ask q j,ts => match drop q.args.length ts with
    | off :: len :: .lit _ :: .lit 0 :: us =>
      [("opcode",decide (opcode code s.pc = some (q.op,s.pc+1))),("operands",operands g w ts q.args),
       ("address",narrow (bare w.low) (w.atN q.addr) || near q.addr),("gas",q.gasOk (bare w.low) w)] ++ lies off len ++
      [("word",decide ((bare w.low).node (w.atN j) = some (.wvar j))),("fresh",fresh w.low j (w.atN j) us)]
    | _ => [("stack",false)]
  | .close,_ => []
  | _,_ => [("stack",false)]

theorem out_parts (size l near o) :
    DAG.Out.check g w code (atLit (l.lies g w base stop size s)) near s (fun _ => true) o = (outParts g w code base stop s size l near o).holds := by
  obtain ⟨pc,tags,mem⟩ := s
  cases o with
  | ask q j =>
    unfold DAG.Out.check outParts dial
    dsimp only
    split
    · rename_i h
      simp only [h,at_parts]
      split <;> simp_all [Named.holds]
    · rename_i no
      split
      · rename_i h; exact absurd h (no _ _ _ _)
      · rfl
  | _ =>
    rcases tags with _ | ⟨t,_ | ⟨len,ts⟩⟩ <;> try rfl
    all_goals simp [DAG.Out.check,outParts,Named.holds,at_parts,Bool.and_assoc]

def pacedParts (h : Head) (body : List Nat) (at_ last : Nat) : Named :=
  [("place",match (bare g).node at_ with
    | some (.op .add [o,p]) => decide (p = stop ∧ o < at_ ∧ p < at_) && (match (bare g).node o with
      | some (.op .shl [f,i]) => decide (i = h.i ∧ f < o ∧ i < o) && DAG.isNum (bare g) f 5
      | _ => false)
    | _ => false),("step",plus (bare g) last at_ 32),("start",(g.take (stop+1)).all (avoids (h.ids ++ body)))]

theorem paced_parts (h body at_ last) : paced g h body stop at_ last = (pacedParts g stop h body at_ last).holds := by
  simp only [paced,pacedParts,Named.holds,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]
  rfl
end

/-! ### A code, its flow and a place in it -/

deriving instance Lean.ToExpr for Tag
deriving instance Lean.ToExpr for Tarn.Kernel.Place
deriving instance Lean.ToExpr for Seg
deriving instance Lean.ToExpr for DAG.Span
deriving instance Lean.ToExpr for CState

open Lean Elab Term Meta in
/-- The spans that the search finds, as a literal for the kernel. -/
elab "found% " t:term : term => do
  let ty ← mkAppM ``Except #[mkConst ``String,← elabType (← `(Spans × Joins))]
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  match ← unsafe evalExpr (Except String (Spans × Joins)) ty (← instantiateMVars e) with
  | .ok d => return toExpr d
  | .error why => throwError why

/-- The place where a mutant fails: a step of its flow, the span after the
    last step or the instruction that takes the bytes. -/
inductive Spot where
  | step (n : Nat)
  | last
  | out

/-- A guard on word 0, then a buffer from `base` on, whose first end is node 4. -/
structure Case where
  g : Nodes
  code : List Nat
  base : Nat
  steps : Grow
  lead : Lead := {}
  out : DAG.Out := .ret
  goes : Flow := .finish []
  at_ : Spot := .out

namespace Case
variable (c : Case)

def w : Witness := ⟨c.g,List.range c.g.length,c.g,[],[],[]⟩
def flow : Flow := .require 3 [] (.built c.base 4 c.steps c.lead c.out c.goes)

def way (l : Layout) : Way := l.way c.w c.code c.base

/-- A step, by the rules of the checker. -/
def stride (l : Layout) (stop : Nat) (fs : List Nat) (s : CState) : Grow → Option (Grow × List Nat × Nat × CState)
  | .put x stop' p => ((c.way l).go s).bind fun t => (putWord c.g c.w c.code c.base stop stop' x 0 t).map (p,fs,stop',·)
  | .bytes off len last stop' p => ((c.way l).go s).bind fun t =>
    (putBytes c.g c.w c.code c.base stop stop' off len last t).map (p,fs,stop',·)
  | .raw off len stop' p => ((c.way l).go s).bind fun t => (putRaw c.g c.w c.code c.base stop stop' off len 0 0 t).map (p,fs,stop',·)
  | .part n x y stop' p => ((c.way l).go s).bind fun t => (putPart c.g c.w c.code c.base stop stop' n x y 0 t).map (p,fs,stop',·)
  | .read q j p => ((c.way l).go s).bind fun t => (loadB c.g c.w stop c.code c.base fs t q j).map (p,readFacts c.g q j fs,stop,·)
  | .look q j p => ((c.way l).go s).bind fun t => (lookB c.g c.w stop c.code t q j).map (p,kept c.g [j] fs,stop,·)
  | .take f size (.log ts) p => ((c.way l).go s).bind fun t =>
    ((DAG.Out.log ts).leads c.g c.w c.code (atLit (f.lead.lies c.g c.w c.base stop size t)) (elem · fs) t).bind fun u => (shut u).map (p,fs,stop,·)
  | .require i data p => ((c.way l).go s).bind fun t => (DAG.fork c.g c.w c.code t i).bind fun (a,b) =>
    cond ((c.way l).bad b data) (some (p,learn (bare c.g) 16 true i fs,stop,a)) none
  | _ => none

def walk (l : Layout) : Nat → Grow × List Nat × Nat × CState → Option (Grow × List Nat × Nat × CState)
  | 0,x => some x
  | n+1,(p,fs,stop,s) => (c.stride l stop fs s p).bind (walk l n)

def length : Grow → Nat
  | .read _ _ p | .look _ _ p | .require _ _ p | .put _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p | .loop _ _ _ _ p
  | .take _ _ _ p => length p + 1
  | _ => 0
def next : Grow → Grow
  | .read _ _ p | .look _ _ p | .require _ _ p | .put _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p | .loop _ _ _ _ p
  | .take _ _ _ p => p
  | p => p

/-- What the rule at the place asks, and what it would leave: the end of the
    buffer and the state. -/
def asks (p : Grow) (fs : List Nat) (stop : Nat) (s : CState) : Named × Nat × Option CState :=
  let kept := remember flat s.mem
  match p with
  | .put x stop' _ => (putParts c.g c.w c.code c.base stop s x stop' 0,stop',some ⟨PackedCall.boundedPc c.code s.pc 1 0+1,drop 2 s.tags,kept⟩)
  | .bytes off len last stop' _ => (bytesParts c.g c.w c.code c.base stop s off len last stop',stop',some ⟨s.pc+2,drop 5 s.tags,kept⟩)
  | .raw off len stop' _ => (rawParts c.g c.w c.code c.base stop s off len stop' 0 0,stop',some ⟨PackedCall.boundedPc c.code (PackedCall.boundedPc c.code s.pc 1 0) 3 0+1,drop 3 s.tags,kept⟩)
  | .part n x y stop' _ => (partParts c.g c.w c.code c.base stop s n x y stop' 0,stop',some ⟨PackedCall.boundedPc c.code s.pc 1 0+1,drop 2 s.tags,kept⟩)
  | .read q j _ => (readParts c.g c.w c.code c.base stop s fs q j,stop,reads c.g c.w c.code s fs q j)
  | .look q j _ => let r := look c.g c.w c.code s q j; (boundParts c.g stop j r,stop,r)
  | .done size => (outParts c.g c.w c.code c.base stop s size c.lead (elem · fs) c.out,stop,match c.out with
    | .ask q j => let r := c.w.atN j; some ⟨s.pc+1,.is r :: drop (q.args.length+4) s.tags,remember (live r) s.mem⟩
    | o => o.leads c.g c.w c.code (fun _ _ => false) (fun _ => false) s)
  | _ => ([],stop,none)

def opened (l : Layout) : Option (List Nat × CState) :=
  ((l.next c.w c.code (cut 0 [])).bind fun t => DAG.fork c.g c.w c.code t 3).bind fun (u,_) =>
    (begin c.g c.base 4 u).map fun t => (learn (bare c.g) 16 true 3 [],t)

def leaves (l : Layout) (s : CState) : Bool := (shut s).any (checkFrom none c.g c.w l c.code c.goes [] · none)
def takes (l : Layout) (fs : List Nat) (stop : Stop) (size : Nat) (s : CState) : Bool :=
  c.out.check c.g c.w c.code (atLit (c.lead.lies c.g c.w c.base stop size s)) (elem · fs) s (c.leaves l)

/-- The checks before the place, what fails there and the checks after it. -/
def alone (d : Spans × Joins) : Bool × List String × Bool :=
  let l := layout d.1 d.2
  let n := match c.at_ with | .step n => n | _ => length c.steps
  match ((c.opened l).bind fun (fs,t) => c.walk l n (c.steps,fs,4,t)) with
  | none => (false,[],false)
  | some (p,fs,stop,s) =>
    let goes := (c.way l).go s
    match c.at_,p with
    | .last,.done size =>
      let b := (l.spans.get s.pc).getD ⟨0,[]⟩
      (true,(holdParts c.w c.code c.base s b).refused,(advance c.w.graph c.code s b).any (c.takes l fs stop size))
    | .out,.done _ => match goes with
      | some s =>
        let (ps,_,t) := c.asks p fs stop s
        (true,ps.refused,c.out matches .ret | .revert || t.any (c.leaves l))
      | none => (false,[],false)
    | .step _,.loop h at_ pace body rest =>
      match goes.bind fun t => (l.join t).map (t,·) with
      | none => (false,[],false)
      | some (t,j) =>
        let o := c.way l
        let size := c.base + 1 + 2^160*pace.room
        let ends := match pace with
          | .words last => pacedParts c.g stop h body.binds at_ last
          | .bytes _ => [("carried",pace.holds c.g h body.binds stop at_)]
        (true,Named.refused <| [("head",headOk c.g c.w h body.binds t j)] ++ ends ++
            [("flat",j.tags.all flat),("stays",decide (remember flat j.mem = j.mem)),("count",elem h.count fs)],
          (o.go j).any fun u => (DAG.fork c.g c.w c.code u h.test).any fun (a,b) =>
            body.check c.g c.w c.code c.base o (fun _ _ _ _ => false) ⟨none,size,[]⟩ [] at_ size a
              (some ⟨pace.last at_,size+pace.room,turned c.w h j,at_,b,settles c.w h.js body.binds b⟩) &&
            rest.check c.g c.w c.code c.base o (c.takes l) ⟨none,c.base+1,[]⟩ (kept c.g h.ids fs) at_ (size+pace.room) b none)
    | .step _,p => match goes with
      | some s =>
        let (ps,stop',t) := c.asks p fs stop s
        (true,ps.refused,t.any fun t => (next p).check c.g c.w c.code c.base (c.way l) (c.takes l) ⟨none,c.base+1,[]⟩ fs stop' (c.base+1) t none)
      | none => (false,[],false)
    | _,_ => (false,[],false)

/-- The spans of such a code. A step that fails one check is gone past. -/
partial def follow (p : Grow) (fs : List Nat) (stop : Nat) (s : CState) : Except Fault Discovery := do
  let nearly (s : CState) := let (ps,stop',t) := c.asks p fs stop s
    if ps.refused.length ≤ 1 then t.map (stop',·) else none
  let l := layout []
  let to (op : EVM.Instr) := place c.w c.code l none s!"nothing for {repr p}" (· == op) nearly s
  let go (r : Spans × Nat × CState) (fs : List Nat) := do
    let d ← follow (next p) fs r.2.1 r.2.2
    return {d with spans := r.1 ++ d.spans}
  match p with
  | .put .. | .bytes .. | .part .. => go (← to (ofStock .mstore)) fs
  | .raw .. => go (← to (ofStock .cdcopy)) fs
  | .read q j _ => go (← to q.op) (kept c.g [j] fs)
  | .look q j _ => go (← to q.op) (kept c.g [j] fs)
  | .take f size o _ => do
    let taken (t : CState) := (o.leads c.g c.w c.code (atLit (f.lead.lies c.g c.w c.base stop size t)) (elem · fs) t).bind shut
    let (xs,t) ← place c.w c.code l (some size) s!"nothing for {repr p}" (fun i => i matches .log _) taken s
    go (xs,stop,t) fs
  | .require i _ p =>
    let (b,t) ← span c.w c.code s none (some i)
    let some (u,v) := DAG.fork c.g c.w c.code t i | throw s!"guard {i} at PC {t.pc}, {OrderedText.state t}"
    let (d,_) ← span c.w c.code v none
    let e ← follow p (learn (bare c.g) 16 true i fs) stop u
    return {e with spans := (s.pc,b) :: (v.pc,d) :: e.spans}
  | .fork i a b =>
    let (r,t) ← span c.w c.code s none (some i)
    let some (u,v) := DAG.fork c.g c.w c.code t i | throw s!"condition {i} at PC {t.pc}, {OrderedText.state t}"
    let yes ← follow a (learn (bare c.g) 16 true i fs) stop u
    let no ← follow b (learn (bare c.g) 16 false i fs) stop v
    return {no with spans := (s.pc,r) :: yes.spans ++ no.spans}
  | .loop h at_ pace body rest =>
    headed [] c.g c.w c.code l h body.binds true s (fun _ j => do
      let (b,u) ← span c.w c.code j none (some h.test)
      let some (x,y) := DAG.fork c.g c.w c.code u h.test | throw s!"loop test at PC {u.pc}, {OrderedText.state u}"
      let d ← grown [] c.g c.w c.code l c.base (fun _ _ _ _ => throw "the bytes end in a turn") none body [] at_ x
        (some ⟨pace.last at_,0,turned c.w h j,at_,y,settles c.w h.js body.binds y⟩)
      return ({d with spans := (j.pc,b) :: d.spans},y)) fun y => follow rest (kept c.g h.ids fs) at_ y

  | .done size =>
    let op := match c.out with
      | .ret => ofStock .ret | .revert => ofStock .revert | .log ts => .log ts.length | .hash _ => ofStock .keccak | .ask q _ => q.op
      | .close => ofStock .jumpdest
    let nearly (t : CState) := if (c.asks p fs stop t).1.refused.length ≤ 1 then some (c.asks p fs stop t).2.2 else none
    let (xs,t) ← place c.w c.code l (some size) s!"nothing takes node {size}" (· == op) nearly s
    let some t := t.bind shut | return {spans := xs}
    let d ← discover ⟨c.g,c.goes⟩ c.w c.code l none c.goes t none
    return {d with spans := xs ++ d.spans}
  | _ => throw "no such step here"

def find : Except String (Spans × Joins) := do
  let (b,t) ← span c.w c.code (cut 0 []) none (some 3)
  let some (u,v) := DAG.fork c.g c.w c.code t 3 | throw s!"no guard at PC {t.pc}, {OrderedText.state t}"
  let (d,_) ← span c.w c.code v none
  let some u := begin c.g c.base 4 u | throw "no buffer"
  let e ← c.follow c.steps (learn (bare c.g) 16 true 3 []) 4 u
  return ((0,b) :: (v.pc,d) :: e.spans,e.joins)

/-- What the generator itself finds. -/
def search : Except String (Spans × Joins) := do
  let d ← discover ⟨c.g,c.flow⟩ c.w c.code (layout []) none c.flow (cut 0 []) none
  return (d.spans,d.joins)

def holds (d : Spans × Joins) : Bool := check c.g c.w (layout d.1 d.2) c.code c.flow (cut 0 []) none

/-! What the code does and what the flow says, with some answers. -/

private local instance : Inhabited Run := ⟨.halts⟩

partial def machine (cd : TxCall) (code : List Nat) (m : EVM.State) : Run :=
  match EVM.segment cd code 4096 m with
  | some (.done r) => r
  | some (.ask q s k) => .ask q s fun a => machine cd code (k a)
  | none => .halts

/-- What is seen of a run: the end, the logs and each question. The `n`-th
    answer about an account's code is `sizes[n]`, and a call returns 3 bytes. -/
partial def seen (sizes : List Nat) : Run → List (String × List Nat)
  | .pure ws s => ("return",wordsBytes ws) :: s.logs.map fun l => (s!"log {l.topics}",l.data)
  | .raw d s => ("return",d) :: s.logs.map fun l => (s!"log {l.topics}",l.data)
  | .reverts d => [("revert",d)]
  | .halts => [("halt",[])]
  | .destroys .. => [("destroys",[])]
  | .ask q s f => match q with
    | .gas => seen sizes (f (100000 : Nat))
    | .codeSize _ => seen (sizes.drop 1) (f (sizes.headD 0 : Nat))
    | .call a v _ d => (s!"call {a} {v}",d) :: seen sizes (f (Reply.ok [1,2,3] s.store []))
    | _ => [("another question",[])]

def call (data : List Nat) : TxCall where
  data i := data[i]?.getD 0
  size := data.length
  value := 0
  chain := {hash := fun bs => bs.foldl (fun h b => (h * 257 + b + 1) % (2^255-19)) bs.length}
  caller := 7
  static := false
  self := 8
  blockCtx := ⟨0,0,0,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,0⟩

def own (slots : List Nat) : Own := ⟨⟨fun k => slots[k]?.getD 0,fun _ => 0,0⟩,[]⟩

variable (data : List Nat) (slots : List Nat := []) (sizes : List Nat := [])
def does := seen sizes (machine (call data) c.code (EVM.start (own slots)))
def says := seen sizes ((⟨c.g,c.flow⟩ : DAG.Entry).run (call data) (own slots))
def agrees : Bool := c.does data slots sizes == c.says data slots sizes
end Case

/-! ### Codes -/

private def P (n : Nat) : List Nat := [0x60,n]
private def len : List Nat := [0x5f,0x35]
/-- A guard on word 0 below 2^64, after `pre`. -/
private def front (pre : List Nat := []) : List Nat :=
  pre ++ len ++ 0x67 :: List.replicate 8 0xff ++ [0x10,0x15] ++ P (19+pre.length) ++ [0x57,0x5f,0x5f,0xfd,0x5b]

/-- The nodes of all. 10 is where `bytes` of the calldata from 32 on end, up to
    whole words, and 11 without them. -/
private def nodes (base : Nat) (more : Nodes := []) : Nodes :=
  [.num (2^64-1),.word 0,.op .lt [0,1],.op .iszero [2],.num base,.num 32,.num 31,.num (W-32),
   .op .add [1,6],.op .and [8,7],.op .add [4,9],.op .add [4,1],.num 0] ++ more

private def lead := P 32 ++ [0x5f,0x52] ++ len ++ P 32 ++ [0x52]
private def copy (base : Nat) := len ++ P 32 ++ P base ++ [0x5f] ++ len ++ P base ++ [0x01,0x52,0x37]
/-- Node 10. -/
private def end_ (base : Nat) := P 31 ++ [0x19] ++ P 31 ++ len ++ [0x01,0x16] ++ P base ++ [0x01]

private def code_ (base : Nat) (body : List Nat) (pre : List Nat := []) := front pre ++ copy base ++ body
private def words : Lead := {xs := [5,1]}

/-- A length, some bytes of that length, and what follows them. -/
private def data (n : Nat) (more : Nat := 40) : List Nat := bytesOf 32 n ++ (List.range (n+more)).map (· % 255 + 1)

section
local notation "ret" => [0x5f,0xf3]

/-- 32, the length and the bytes up to whole words, returned. -/
private def tail : Case := ⟨nodes 64,code_ 64 (lead ++ end_ 64 ++ ret),64,.bytes 5 1 11 10 (.done 10),words,.ret,.finish [],.out⟩

/-- The same handed over in each way. `less` is what the number of bytes is
    short of the end by, or 32 too many, and `base` where the buffer starts. -/
private def outs (base : Nat) (over : Bool) : List Case :=
  let more : Nodes := [.op .add [10,5],.wvar 14]
  let g := nodes base more
  let size := if over then 13 else 10
  let sized := if over then P 32 ++ end_ base ++ [0x01] else end_ base
  let one (o : DAG.Out) (before after : List Nat) (goes : Flow := .finish []) : Case :=
    ⟨g,code_ base (lead ++ before ++ sized ++ [0x5f] ++ after),base,.bytes 5 1 11 10 (.done size),words,o,goes,.out⟩
  [one .ret [] [0xf3],one (.log [5]) (P 32) [0xa1,0],
   one (.hash 14) [] ([0x20,0x5f,0x52] ++ P 32 ++ ret) (.finish [14]),one .revert [] [0xfd]]

private def handed (i base : Nat) (over : Bool) : Case := (outs base over)[i]?.getD tail

/-- A selector goes before the words, and a call takes them. -/
private def sent (base short : Nat) : Case where
  g := nodes base [.num short,.op .sub [10,13],.wvar 15,.wvar 16,.num 0xaa,.num 0x01020304]
  code := code_ base ([0x63,1,2,3,4,0x5f,0x52] ++ P 32 ++ P 32 ++ [0x52] ++ len ++ P 64 ++ [0x52,0x5f,0x5f] ++
    P short ++ end_ base ++ [0x03] ++ P 28 ++ [0x5f] ++ P 0xaa ++ [0x5a,0xf1,0])
  base := base
  steps := .bytes 5 1 11 10 (.look .gas 15 (.done 14))
  lead := {sel := some 18,xs := [5,1]}
  out := .ask (.call 17 12 15) 16

/-- The bytes, the length once more and 32. The first word takes `n` bytes. -/
private def twoWords (n : Nat) : Case where
  g := nodes 64 [.num n,.op .add [10,13],.op .add [14,5]]
  code :=
    let first := P n ++ end_ 64 ++ [0x01]
    code_ 64 (len ++ end_ 64 ++ [0x52] ++ P 32 ++ first ++ [0x52] ++ lead ++ P 32 ++ first ++ [0x01] ++ ret)
  base := 64
  steps := .bytes 5 1 11 10 (.put 1 14 (.put 5 15 (.done 15)))
  lead := words
  at_ := .step 1

/-- The bytes, the last two of 0x1901, moved up by `by_` bits, and the length
    `n` bytes behind them. -/
private def piece (by_ n : Nat) : Case where
  g := nodes 64 [.num 0xaa1901,.word 32,.num by_,.op .shl [15,14],.num n,.op .add [10,17],.op .add [18,5]]
  code :=
    let second := P n ++ end_ 64 ++ [0x01]
    code_ 64 (P 32 ++ [0x35] ++ P by_ ++ [0x1b] ++ end_ 64 ++ [0x52] ++ len ++ second ++ [0x52] ++ lead ++ P 32 ++ second ++ [0x01] ++ ret)
  base := 64
  steps := .bytes 5 1 11 10 (.part 2 14 16 18 (.put 1 19 (.done 19)))
  lead := words
  at_ := .step 1

/-- The bytes end where they end, not at a whole word. -/
private def short : Case := {tail with
  code := code_ 64 (lead ++ len ++ P 64 ++ [0x01] ++ ret), steps := .bytes 5 1 11 11 (.done 11), at_ := .step 0}

/-- The bytes twice. -/
private def pair : Case where
  g := nodes 64 [.op .add [10,1],.op .add [10,9]]
  code :=
    let whole := P 31 ++ [0x19] ++ P 31 ++ len ++ [0x01,0x16]
    code_ 64 (len ++ P 32 ++ end_ 64 ++ [0x5f] ++ len ++ end_ 64 ++ [0x01,0x52,0x37] ++ lead ++ whole ++ end_ 64 ++ [0x01] ++ ret)
  base := 64
  steps := .bytes 5 1 11 10 (.bytes 5 1 13 14 (.done 14))
  lead := words

/-- Memory has other bytes there, and the zero goes `n` bytes further. -/
private def stained (n : Nat) : Case where
  g := nodes 64 [.num n,.op .add [1,13],.op .add [4,14]]
  code := front ([0x5f,0x19] ++ P 96 ++ [0x52]) ++ len ++ P 32 ++ P 64 ++ [0x5f] ++ P n ++ len ++ [0x01] ++ P 64 ++ [0x01,0x52,0x37] ++
    lead ++ end_ 64 ++ ret
  base := 64
  steps := .bytes 5 1 15 10 (.done 10)
  lead := words
  at_ := .step 0

/-- The bytes alone, and an end `n` bytes after them. -/
private def raw (n : Nat) : Case := {stained n with
  code := front ++ len ++ P 32 ++ P 64 ++ [0x37] ++ lead ++ P n ++ len ++ [0x01] ++ P 64 ++ [0x01] ++ ret
  steps := .raw 5 1 15 (.done 15)}
private def rawTail : Case := {raw 0 with
  code := front ++ len ++ P 32 ++ P 64 ++ [0x37] ++ lead ++ len ++ P 64 ++ [0x01] ++ ret
  steps := .raw 5 1 11 (.done 11)}

/-- A zero goes over the first word of the buffer. -/
private def wiped : Case := {tail with
  code := code_ 64 (lead ++ [0x5f] ++ P 64 ++ [0x52] ++ end_ 64 ++ ret), at_ := .last}

/-- A guard on the word on the stack at PC `pc`. -/
private def guarded (pc : Nat) := [0x80,0x67] ++ List.replicate 8 0xff ++ [0x10,0x15] ++ P (pc+18) ++ [0x57,0x5f,0x5f,0xfd,0x5b]

/-- As many bytes as word 13 says, which is bound again after the copy. The
    end is of the word that is there last. -/
private def rebound (first second : List Nat) (one : Nat → Grow → Grow) (two : Option (Nat → Grow → Grow)) : Case where
  g := nodes 64 [.wvar 13,.op .lt [0,13],.op .iszero [14],.op .add [4,13],.num 1,.num 0xaa]
  code := front ++ first ++ guarded (20+first.length) ++ [0x80] ++ P 32 ++ P 64 ++ [0x37] ++ (if two.isSome then 0x50 :: second else []) ++
    lead ++ P 64 ++ [0x01] ++ ret
  base := 64
  steps := one 13 (.require 15 [] (.raw 5 13 16 ((two.getD fun _ p => p) 13 (.done 16))))
  lead := words
  at_ := if two.isSome then .step 3 else .out
private def loads (two : Bool) := rebound [0x5f,0x54] (P 1 ++ [0x54]) (.read (.slot 12)) (if two then some (.read (.slot 17)) else none)
private def looks (two : Bool) := rebound (P 0xaa ++ [0x3b]) (P 0xaa ++ [0x3b]) (.look (.codeSize 18)) (if two then some (.look (.codeSize 18)) else none)

/-- 32, the length, the bytes and 7, or 8 where the length is 0. -/
private def either : Case where
  g := nodes 64 [.num 7,.num 8,.op .add [10,5]]
  code :=
    let arm (x : Nat) := P x ++ end_ 64 ++ [0x52] ++ P 32 ++ end_ 64 ++ [0x01] ++ ret
    let before := code_ 64 lead ++ len
    before ++ P (before.length+3+(arm 8).length) ++ [0x57] ++ arm 8 ++ [0x5b] ++ arm 7
  base := 64
  steps := .bytes 5 1 11 10 (.fork 1 (.put 13 15 (.done 15)) (.put 14 15 (.done 15)))
  lead := words

/-- The storage words 0, 1 and on, as many as word 0 says. Word `i` goes to
    `i << by_`, and without `puts` a turn writes nothing. -/
private def slots (by_ : Nat) (puts : Bool) : Case where
  g := nodes 64 [.num by_,.wvar 14,.op .lt [14,1],.op .shl [13,14],.op .add [16,4],.op .add [17,5],.num 1,.op .add [14,19],.wvar 21]
  code :=
    let after := lead ++ P 64 ++ [0x90] ++ P by_ ++ [0x1b,0x01] ++ ret
    front ++ [0x5f,0x5b] ++ len ++ [0x81,0x10] ++ P (29+after.length) ++ [0x57] ++ after ++ [0x5b] ++
      (if puts then [0x80,0x54] ++ P 64 ++ [0x82] ++ P by_ ++ [0x1b,0x01,0x52] else []) ++ P 1 ++ [0x90,0x01] ++ P 21 ++ [0x56]
  base := 64
  steps := .loop ⟨14,12,15,20,1,[],[],false⟩ 17 (.words (if puts then 18 else 17))
    (if puts then .read (.slot 14) 21 (.put 21 18 (.next [] [])) else .next [] []) (.done 17)
  lead := words
  at_ := .step 0

/-- The same up to a storage word that is zero. The word before the length is
    the last one that was read: a turn that leaves has another than the head. -/
private def stops : Case where
  g := nodes 64 [.num 5,.wvar 14,.op .lt [14,1],.op .shl [13,14],.op .add [16,4],.op .add [17,5],.num 1,.op .add [14,19],.wvar 21,.wvar 22]
  code :=
    let after := [0x5b,0x81,0x5f,0x52] ++ len ++ P 32 ++ [0x52] ++ P 64 ++ [0x90] ++ P 5 ++ [0x1b,0x01] ++ ret
    let turn := 31 + after.length
    front ++ P 1 ++ [0x5f,0x5b] ++ len ++ [0x81,0x10] ++ P turn ++ [0x57] ++ after ++ [0x5b,0x80,0x54,0x80] ++ P (turn+12) ++
      [0x57,0x91,0x50] ++ P 31 ++ [0x56] ++ [0x5b,0x80] ++ P 64 ++ [0x83] ++ P 5 ++ [0x1b,0x01,0x52,0x91,0x50] ++ P 1 ++ [0x01] ++
      P 23 ++ [0x56]
  base := 64
  steps := stopping (.leave [21] [22])
  lead := {xs := [21,1]}
  at_ := .step 0
where
  stopping (way : Grow) : Grow := .loop ⟨14,12,15,20,1,[21],[19],false⟩ 17 (.words 18)
    (.read (.slot 14) 22 (.fork 22 (.put 22 18 (.next [21] [22])) way)) (.done 17)

/-- Bytes as many as word 14 says and then the storage words. With `anew` the
    loop has word 14 as 32, and its writes start from there. -/
private def after (anew : Bool) : Case where
  g := nodes 64 [.num 5,.wvar 14,.op .lt [0,14],.op .iszero [15],.op .add [4,14],.wvar 18,.op .lt [18,1],.op .shl [13,18],
    .op .add [20,17],.op .add [21,5],.num 1,.op .add [18,23],.wvar 25]
  code :=
    let before := front ++ [0x5f,0x54] ++ guarded 22 ++ [0x80] ++ P 32 ++ P 64 ++ [0x37] ++ (if anew then 0x50 :: P 32 else []) ++ [0x5f]
    let last := lead ++ P 5 ++ [0x1b,0x90] ++ P 64 ++ [0x01,0x90,0x01] ++ ret
    before ++ [0x5b] ++ len ++ [0x81,0x10] ++ P (before.length+8+last.length) ++ [0x57] ++ last ++ [0x5b,0x80,0x54,0x82] ++ P 64 ++
      [0x01,0x82] ++ P 5 ++ [0x1b,0x01,0x52] ++ P 1 ++ [0x90,0x01] ++ P before.length ++ [0x56]
  base := 64
  steps := .read (.slot 12) 14 (.require 16 [] (.raw 5 14 17 (.loop ⟨18,12,19,24,1,if anew then [14] else [],if anew then [5] else [],false⟩ 21 (.words 22)
    (.read (.slot 18) 25 (.put 25 22 (.next [] []))) (.done 21))))
  lead := words
  at_ := .step 3
end

/-! ### What holds, and what one check alone refuses

`refuses` says it of a code: the checks before the place hold, there only the
named one fails, and those after it hold. All that is said to the kernel. Then
the code does something else than the flow says, and with `holds` the same. -/

syntax "holds " term " on " term:max+ : command
syntax "refuses " term " by " str " on " term:max+ : command
macro_rules
  | `(holds $c on $xs*) => `(
    example : Case.holds $c (found% Case.find $c) = true := by decide +kernel
    #guard Case.agrees $c $xs*)
  | `(refuses $c by $why on $xs*) => `(
    example : Case.alone $c (found% Case.find $c) = (true,[$why],true) := by decide +kernel
    example : Case.holds $c (found% Case.find $c) = false := by decide +kernel
    #guard !Case.agrees $c $xs*)

holds tail on (data 0)
holds tail on (data 33)
holds pair on (data 33)
holds twoWords 32 on (data 33)
holds rawTail on (data 33)
holds loads false on (data 33) [40]
holds looks false on (data 33) [] [40]
holds slots 5 true on (data 0) [40,8,7,6]
holds slots 5 true on (data 3) [40,8,7,6]
holds after false on (data 3) [40,8,7,6]
holds handed 1 64 false on (data 33)
holds handed 2 64 false on (data 33)
holds handed 3 64 false on (data 33)
holds piece 240 2 on (data 33)
holds stops on (data 3) [40,8,7,6]
holds stops on (data 3) [40,0,7,6]
holds stops on (data 0) [40,0,7,6]
holds either on (data 0)
holds either on (data 33)
holds sent 96 28 on (data 33)

-- A write of a span in the buffer.
refuses wiped by "beneath" on (data 33)
-- The end after a word, after bytes and where the zeros go.
refuses twoWords 64 by "plus" on (data 33)
refuses short by "padded" on (data 33)
refuses stained 32 by "sumOf" on (data 33)
refuses raw 1 by "sumOf" on (data 33)
-- A piece is moved up by other than 32 bytes less its own, or the next one
-- comes a byte later.
refuses piece 232 2 by "raised" on (data 33)
refuses piece 240 3 by "plus" on (data 33)
-- How many bytes are handed over: RETURN, REVERT, LOG, KECCAK256 and CALL.
refuses handed 3 64 true by "less" on (data 33)
refuses handed 3 96 false by "base" on (data 33)
refuses handed 0 64 true by "less" on (data 33)
refuses handed 1 64 true by "less" on (data 33)
refuses handed 2 64 true by "less" on (data 33)
refuses sent 96 27 by "less" on (data 33)
-- A word lies free between those of `Lead` and the buffer.
refuses handed 0 96 false by "base" on (data 33)
refuses handed 1 96 false by "base" on (data 33)
refuses handed 2 96 false by "base" on (data 33)
refuses sent 128 28 by "base" on (data 33)
-- Where a turn writes, how much, and from where.
refuses slots 6 true by "place" on (data 3) [40,8,7,6]
refuses slots 5 false by "step" on (data 3) [40,8,7,6]
refuses after true by "start" on (data 3) [40,8,7,6]
-- A word that the end is of is bound again.
refuses loads true by "fresh" on (data 33) [40,8]
refuses looks true by "fresh" on (data 33) [] [40,8]

/-! ### Where a buffer opens, and what the search says -/

-- What memory holds is still known where all of it is below the buffer.
private def opens (mem : List Seg) := (begin tail.g 64 4 {cut 0 [] with mem}).map (·.mem)
#guard opens [.word 32 (.lit 1)] == some [.word 32 (.lit 1)]
#guard opens [.word 32 (.lit 1),.word 33 (.lit 2)] == some []
#guard opens [.word 64 (.lit 2)] == some []

/-- The loop where the guard says only what the count is not. -/
private def loose : Case := {slots 5 true with g := (slots 5 true).g.set 2 (.op .eq [0,1]), code := (slots 5 true).code.set 11 0x14}
private def said (c : Case) : Option String :=
  match discover ⟨c.g,c.flow⟩ c.w c.code (layout []) none c.flow (cut 0 []) none with | .ok _ => none | .error why => some why.said
#guard said (slots 5 true) == none
#guard (said loose).any (·.startsWith "a loop that writes a list ends at a count the path knows nothing of")

/-! ### Changed bytes under the certificate of the honest code -/

private def edit (c : Case) (pc byte : Nat) : Case := {c with code := c.code.set pc byte}

/-- The checker refuses each change, and each does something else. -/
syntax "edits " term " at " "[" (num ":" num),+ "]" " on " term:max+ : command
macro_rules
  | `(edits $c at [$[$pc:num : $byte:num],*] on $xs*) => `(
    example : [$[($pc,$byte)],*].all (fun (pc,byte) => !Case.holds (edit $c pc byte) (found% Case.find $c)) = true := by decide +kernel
    #guard [$[($pc,$byte)],*].all fun (pc,byte) => !Case.agrees (edit $c pc byte) $xs*)

-- The length goes over the buffer or one byte into it, the padding is not
-- zero, another head, and one byte too many. The padding is the size of the
-- calldata, of which only the second byte from the end is in the buffer.
edits tail at [41:64,41:33,26:54,35:0,53:65] on (data 33 300)
edits pair at [50:54] on (data 33 300)
-- The length goes over the buffer, a word too many and one too few, each
-- write a word later, and every other word.
edits slots 5 true at [36:64,39:96,39:32,51:96,59:2] on (data 3) [40,8,7,6]

-- The turn that leaves goes on with the word of the head, to the head and to
-- right behind the JUMPDEST. And the word is the last where it is not zero.
edits stops at [56:91,59:23,59:32,52:21] on (data 3) [40,0,7,6]

/-! ### The bytes of a reply

Only a call gives some, so these are the rules alone. The programs that copy
them are in tests/pieces. -/

private def replyNodes : Nodes := nodes 64
private def replyWitness : Witness := ⟨replyNodes,List.range replyNodes.length,replyNodes,[],[],[]⟩
/-- What fails for the copy of `len` bytes, from the state at the first of
    `code`: that is 0x52 and 0x3e with zeros and 0x3e without. -/
private def copies (full : Bool) (code : List Nat) (tags : List Tag) (len last stop' : Nat) (mem : List Seg := []) : List String :=
  Named.refused (replyParts replyNodes replyWitness code 64 4 ⟨0,tags,mem⟩ full len last stop')
private def filled_ : List Tag := [.is 11,.lit 0,.lit 64,.lit 0,.word 0]
private def alone_ : List Tag := [.lit 64,.lit 0,.word 0]

example : (copies true [0x52,0x3e] filled_ 1 11 10,copies false [0x3e] alone_ 1 11 11) = ([],[]) := by decide +kernel
-- Bytes of the calldata, from another place of the reply, to another place, as
-- many as another word says, with other than zeros and with another end.
example : copies true [0x52,0x37] filled_ 1 11 10 = ["opcodes"] := by decide +kernel
example : copies true [0x52,0x3e] [.is 11,.lit 0,.lit 64,.lit 1,.word 0] 1 11 10 = ["offset"] := by decide +kernel
example : copies true [0x52,0x3e] [.is 11,.lit 0,.lit 32,.lit 0,.word 0] 1 11 10 = ["operands"] := by decide +kernel
example : copies true [0x52,0x3e] [.is 11,.lit 0,.lit 64,.lit 0,.word 32] 1 11 10 = ["operands"] := by decide +kernel
example : copies true [0x52,0x3e] [.is 11,.lit 1,.lit 64,.lit 0,.word 0] 1 11 10 = ["zero"] := by decide +kernel
example : copies true [0x52,0x3e] filled_ 1 11 11 = ["padded"] := by decide +kernel
example : copies true [0x52,0x3e] [.is 10,.lit 0,.lit 64,.lit 0,.word 0] 1 10 10 = ["sumOf"] := by decide +kernel
example : copies false [0x37] alone_ 1 11 11 = ["opcode"] := by decide +kernel
example : copies false [0x3e] [.lit 64,.lit 1,.word 0] 1 11 11 = ["offset"] := by decide +kernel
example : copies false [0x3e] [.lit 32,.lit 0,.word 0] 1 11 11 = ["operands"] := by decide +kernel
example : copies false [0x3e] alone_ 1 11 10 = ["sumOf"] := by decide +kernel
example : copies false [0x3e] alone_ 1 11 11 [.word 64 (.lit 7)] = ["beneath"] := by decide +kernel

/-! ### Another flow under the certificate of the honest code -/

/-- The checker refuses other steps, and the code does something else. -/
syntax "denies " term " of " term " on " term:max+ : command
macro_rules
  | `(denies $p of $c on $xs*) => `(
    example : Case.holds {$c with steps := $p} (found% Case.find $c) = false := by decide +kernel
    #guard !Case.agrees {$c with steps := $p} $xs*)

-- The arms of a choice change places, and it is made by another word.
denies .bytes 5 1 11 10 (.fork 1 (.put 14 15 (.done 15)) (.put 13 15 (.done 15))) of either on (data 33)
denies .bytes 5 1 11 10 (.fork 2 (.put 13 15 (.done 15)) (.put 14 15 (.done 15))) of either on (data 33)
-- The turn that leaves keeps the word of the head, or is one more turn.
denies stops.stopping (.leave [21] [21]) of stops on (data 3) [40,0,7,6]
denies stops.stopping (.next [21] [22]) of stops on (data 3) [40,0,7,6]
-- A guard reverts with a byte that the code does not give, and asks the opposite.
denies .read (.slot 12) 13 (.require 15 [1] (.raw 5 13 16 (.done 16))) of loads false on (data 33) [2^64]
denies .read (.slot 12) 13 (.require 14 [] (.raw 5 13 16 (.done 16))) of loads false on (data 33) [40]

/-! ### An end that is carried, and a region on another

The certificate is what the search finds for a flow that is true of the code.
Another flow of the same code, or the same bytes with one changed, is refused
under it, and what refuses it is stated beside it. -/

/-- The search finds a certificate, and the code does what the flow says. -/
syntax "found " term " on " term:max+ : command
syntax "bars " term " by " term " under " term " on " term:max+ : command
macro_rules
  | `(found $c on $xs*) => `(
    example : Case.holds $c (found% Case.search $c) = true := by decide +kernel
    #guard Case.agrees $c $xs*)
  | `(bars $c by $why under $d on $xs*) => `(
    example : $why = false := by decide +kernel
    example : Case.holds $c (found% Case.search $d) = false := by decide +kernel
    #guard !Case.agrees $c $xs*)

/-- The storage words 0, 1 and on, as many as word 0 says. The end is node 16,
    from word `first` on, and `gives` leaves the next one above the old one. -/
private def carried (first : Nat) (gives : List Nat) (init : Nat) (turn : Grow) : Case where
  g := nodes 64 [.wvar 13,.num 1,.op .add [13,14],.wvar 16,.op .lt [13,1],.wvar 18,.op .add [16,5],.num 96]
  code := front ++ P first ++ [0x5f,0x5b] ++ len ++ [0x81,0x10] ++ P 43 ++ [0x57] ++ lead ++ [0x50,0x5f,0xf3] ++
    [0x5b,0x80,0x54,0x82,0x52] ++ P 1 ++ [0x01,0x90,0x80] ++ P 32 ++ [0x01] ++ gives ++ [0x92,0x90,0x50,0x90,0x50] ++ P 23 ++ [0x56]
  base := 64
  steps := .loop ⟨13,12,17,15,1,[16],[init],false⟩ 16 (.bytes 32) (.read (.slot 13) 18 turn) (.done 16)
  lead := words
  at_ := .step 0

/-- The word goes to the end, which moves by 32. -/
private def moves : Case := carried 64 [0x80] 4 (.put 18 19 (.next [16] [19]))
/-- Each turn starts where the region does. -/
private def resets : Case := carried 64 (P 64) 4 (.put 18 19 (.clear 4 (.next [16] [4])))

found moves on (data 0) [40,8,7,6]
found moves on (data 3) [40,8,7,6]
found resets on (data 3) [40,8,7,6]
-- The carried word starts a word behind the end of the region.
refuses carried 96 [0x80] 20 (.put 18 19 (.next [16] [19])) by "carried" on (data 3) [40,8,7,6]
-- The end is node 15, which is no word of the loop. What the flow does names no
-- end, so it agrees with the code, and the check of the end alone refuses it.
example : (paired [16] [4] 16 4,paired [16] [4] 15 4) = (true,false) := by decide +kernel
example : Case.holds {moves with steps := .loop ⟨13,12,17,15,1,[16],[4],false⟩ 15 (.bytes 32) (.read (.slot 13) 18 (.put 18 19 (.next [16] [19]))) (.done 16)}
    (found% Case.search moves) = false := by decide +kernel
-- A turn leaves the end from before its word.
bars {edit moves 56 0x81 with steps := (carried 64 [] 4 (.put 18 19 (.next [16] [16]))).steps} by paired [16] [16] 16 19
  under moves on (data 3) [40,8,7,6]
-- A turn leaves the start of the region, with its word still in the list.
bars {resets with steps := (carried 64 [] 4 (.put 18 19 (.next [16] [4]))).steps} by paired [16] [4] 16 19
  under resets on (data 3) [40,8,7,6]

/-- A turn calls account 0xaa with no bytes and adds the size of the last reply
    to the list, which it reads after the call or, with `late`, before it. -/
private def counting (late : Bool) : Case := {moves with
  g := nodes 64 [.wvar 13,.num 1,.op .add [13,14],.wvar 16,.op .lt [13,1],.wvar 18,.op .add [16,5],.num 0xaa,.op .sub [16,16],
    .op .sub [19,19],.wvar 23,.wvar 24]
  code :=
    let size := [0x3d,0x82,0x52]
    let call (to : List Nat) := [0x5f,0x5f,0x83] ++ to ++ [0x80,0x80,0x03,0x90,0x5f] ++ P 0xaa ++ [0x5a,0xf1,0x50]
    front ++ P 64 ++ [0x5f,0x5b] ++ len ++ [0x81,0x10] ++ P 43 ++ [0x57] ++ lead ++ [0x50,0x5f,0xf3,0x5b] ++
      (if late then size ++ call (P 32 ++ [0x01]) else call [] ++ size) ++
      P 1 ++ [0x01,0x90] ++ P 32 ++ [0x01,0x90] ++ P 23 ++ [0x56]
  steps :=
    let size (p : Grow) : Grow := .read .retSize 18 (.put 18 19 p)
    let call (at_ n : Nat) (p : Grow) : Grow := .look .gas 23 (.built at_ 0 none (.done n) {off := at_} (.ask (.call 20 12 23) 24) p)
    let turn := if late then size (call 19 22 (.next [16] [19])) else call 16 21 (size (.next [16] [19]))
    .loop ⟨13,12,17,15,1,[16],[4],false⟩ 16 (.bytes 32) turn (.done 16)}
private def body : Grow → Grow
  | .loop _ _ _ b _ => b
  | p => p

found counting false on (data 3)
-- What a turn reads first is the size of the reply of the turn before it.
bars counting true by (body (counting true).steps).deaf under counting true on (data 3)

private def put (x to : Nat) := P x ++ P to ++ [0x52]
private def from_ (start stop : Nat) := P start ++ P stop ++ [0x03] ++ P start
private def logs (start stop : Nat) := from_ start stop ++ [0xa0]

/-- 32, 31 and 170 as nodes 5, 6 and 15. The bytes 96, 128 and 160 are nodes 13,
    14 and 19, and between them lie as many as 16, 17, 18 and 20 say. -/
private def regions (body : List Nat) (steps : Grow) : Case where
  g := nodes 64 [.num 96,.num 128,.num 0xaa,.op .sub [13,4],.op .sub [14,4],.op .sub [14,13],.num 160,.op .sub [19,13]]
  code := front ++ body
  base := 64
  steps := steps
private def first (p : Grow) : Grow := .put 5 13 p
private def log_ : DAG.Out := .log []

/-- 32 is returned, and a log has 170 and 31, the first put before the second. -/
private def above : Case := regions (put 32 64 ++ put 31 128 ++ put 170 96 ++ logs 96 160 ++ from_ 64 96 ++ [0xf3])
  (first (.built 14 1 none (.put 6 19 (.done 20)) {lead := {xs := [15]},places := [13],off := 13} log_ (.done 16)))
/-- 32 is logged, and 32 and 31 are returned. -/
private def taken (size stop : Nat) : Case := regions (put 32 64 ++ logs 64 96 ++ put 31 96 ++ from_ 64 stop ++ [0xf3])
  (first (.take {} 16 log_ (.put 6 14 (.done size))))
/-- Another word in place of 32, logged and returned. -/
private def again (x n : Nat) : Case := regions (put 32 64 ++ put x 64 ++ logs 64 96 ++ from_ 64 96 ++ [0xf3])
  (first (.clear 4 (.put n 13 (.take {} 16 log_ (.done 16)))))
/-- Two words, and then another one alone. -/
private def anew : Case := regions (put 32 64 ++ put 31 96 ++ put 170 64 ++ logs 64 96 ++ from_ 64 96 ++ [0xf3])
  (first (.put 6 14 (.clear 4 (.put 15 13 (.take {} 16 log_ (.done 16))))))
/-- A write below both regions while the upper one is open. -/
private def beside : Case := regions (put 32 64 ++ [0x5f,0x60,0,0x52] ++ put 31 96 ++ logs 96 128 ++ from_ 64 96 ++ [0xf3])
  (first (.built 13 0 none (.put 6 14 (.done 18)) {off := 13} log_ (.done 16)))
/-- The whole reply, of which there is none yet. -/
private def replies (ok : Bool) : Case := regions (put 32 64 ++ [0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xf3]) (first (.relay ok))

found above on (data 3)
found taken 17 128 on (data 3)
found again 31 6 on (data 3)
found anew on (data 3)
found beside on (data 3)
found replies true on (data 3)
-- The upper region starts where the lower one does, which has a word.
bars {again 31 6 with steps := first (.built 4 0 none (.put 6 13 (.done 16)) {off := 4} log_ (.done 16))}
  by beyond (bare (again 31 6).g) 4 13 0 under again 31 6 on (data 3)
-- It starts at the end, and the word before it has no room of its own.
bars {again 170 15 with steps := first (.built 13 0 none (.done 16) {lead := {xs := [15]},places := [4],off := 4} log_ (.done 16))}
  by beyond (bare (again 170 15).g) 4 13 0 under again 170 15 on (data 3)
-- The lower region is written while the upper one is open.
bars edit beside 27 64 by beneath 64 [.word 64 (.lit 0)] under beside on (data 3)
-- More was put since the first hand-over, and the second has its size.
refuses taken 16 96 by "less" on (data 3)
-- What starts anew is the upper region and not the lower one.
bars {anew with steps := first (.built 13 0 none (.put 6 14 (.clear 4 (.put 15 13 (.done 16)))) {off := 4} log_ (.done 16))}
  by Stand.starts ⟨some (13,0),0,[]⟩ anew.g 64 4 under anew on (data 3)
-- A reply is returned, and the flow reverts with it.
bars replies false by relays (replies true).code ⟨25,[],[]⟩ false under replies true on (data 3)

/-! ### A region as a table

Two words, 32 and 31, and then a word at an index. Nodes 12, 17 and 16 are 0, 1
and 2, the number of words. Node 21 is where the word at index `x` lies, and 22
says that `x`, word 0 of the calldata, is below 2. -/

private def table (body : List Nat) (steps : Grow) : Case where
  g := nodes 64 [.num 96,.num 128,.op .sub [14,4],.num 2,.num 1,.wvar 18,.num 5,.op .shl [19,1],.op .add [20,4],.op .lt [1,16]]
  code := front ++ put 32 64 ++ put 31 96 ++ body
  base := 64
  steps := .put 5 13 (.put 6 14 steps)

/-- The first word over the second one, and both are returned. -/
private def over (i a : Nat) : Case := table (P 64 ++ [0x51] ++ P 96 ++ [0x52] ++ from_ 64 128 ++ [0xf3])
  (.peek 0 i 16 a 18 (.poke 0 17 16 13 18 (.done 15)))
/-- The word at index `x` over the first one, after the test of `x`. -/
private def pick (steps : Grow → Grow) : Case := table (P 2 ++ len ++ [0x10] ++ P 41 ++ [0x57,0x5f,0x5f,0xfd,0x5b] ++
    len ++ P 5 ++ [0x1b] ++ P 64 ++ [0x01,0x51] ++ P 64 ++ [0x52] ++ from_ 64 128 ++ [0xf3])
  (steps (.peek 0 1 16 21 18 (.poke 0 12 16 4 18 (.done 15))))
/-- The first word is returned from below the region, which nothing takes. -/
private def closed : Case := {table (P 64 ++ [0x51,0x5f,0x52] ++ P 32 ++ [0x5f,0xf3]) (.peek 0 12 16 4 18 (.done 0)) with
  out := .close, goes := .finish [18]}

found over 12 4 on (data 3)
found pick (.require 22 []) on (data 0)
found pick (.require 22 []) on (data 1)
found pick (.require 22 []) on (data 3)
found closed on (data 3)
-- The read is of the second word, and the write goes to the first one.
bars over 17 13 by spot (bare (over 17 13).g) (Stand.starts ⟨none,0,[]⟩ (over 17 13).g 64) (some 64) 4 17 under over 12 4 on (data 3)
bars edit (over 12 4) 31 96 by (over 12 4).code == (edit (over 12 4) 31 96).code under over 12 4 on (data 3)
bars edit (over 12 4) 34 64 by (over 12 4).code == (edit (over 12 4) 34 64).code under over 12 4 on (data 3)
-- Index 2 is that of no word, and neither is one that no test is about. Memory
-- is zero there, so the flow agrees with the code and the check alone refuses it.
example : (isBelow (bare (over 12 4).g) [] 17 16,isBelow (bare (over 12 4).g) [] 16 16) = (true,false) := by decide +kernel
example : (isBelow (bare (over 12 4).g) [22] 1 16,isBelow (bare (over 12 4).g) [0,3] 1 16) = (true,false) := by decide +kernel
example : Case.holds (over 16 14) (found% Case.search (over 12 4)) = false := by decide +kernel
-- The flow has the test after the read.
example : Case.holds (pick fun p => match p with
    | .peek 0 i n a j p => .peek 0 i n a j (.require 22 [] p)
    | p => p) (found% Case.search (pick (.require 22 []))) = false := by decide +kernel
-- A turn knows its index small only where the count is.
example : (tallied (over 12 4).g ⟨18,12,22,22,1,[],[],false⟩ [],tallied (over 12 4).g ⟨18,12,22,22,1,[],[],false⟩ [1]) = ([],[18,1]) := by
  decide +kernel

/-! ### Two regions that grow in one loop

Each turn puts storage word `i` at the end of both. The upper region starts
`each` bytes for each turn after 64, where the lower one does. The upper is
logged and the lower one returned. -/

/-- `turns` is how often there is room for: word 0 as node 1, or 1 as node 16.
    `below` and `ends` are what a turn does to the lower region. -/
private def two (each : Nat) (turns : Nat × List Nat) (below : Grow → Grow) (ends : Nat) (puts moves : List Nat) : Case :=
  let roof := turns.2 ++ P each ++ [0x02] ++ P 64 ++ [0x01]
  let init := front ++ roof ++ P 64 ++ [0x5f]
  let after := [0x50,0x90] ++ roof ++ [0x80,0x91,0x03,0x90,0xa0] ++ P 64 ++ [0x90,0x03] ++ P 64 ++ [0xf3]
  { g := nodes 64 [.num each,.op .mul [13,turns.1],.op .add [4,14],.num 1,.wvar 17,.op .add [17,16],.wvar 19,.wvar 20,.op .lt [17,1],
      .wvar 22,.op .add [19,5],.op .add [20,5],.op .sub [19,15],.op .sub [20,4],.op .add [24,5]]
    code := init ++ [0x5b] ++ len ++ [0x81,0x10] ++ P (init.length+8+after.length) ++ [0x57] ++ after ++
      [0x5b,0x80,0x54,0x80,0x84,0x52] ++ puts ++ P 1 ++ [0x01,0x90] ++ moves ++ [0x90,0x91] ++ P 32 ++ [0x01,0x91] ++ P init.length ++ [0x56]
    base := 64
    steps := .built 15 0 (some ⟨15,each,turns.1⟩)
      (.loop ⟨17,12,21,18,1,[19,20],[15,4],false⟩ 19 (.bytes 32) (.read (.slot 17) 22 (.put 22 23 (below (.next [19,20] [23,ends])))) (.done 25))
      {off := 15} (.log []) (.done 26) }
private def one : List Nat := [0x82,0x52]
private def on32 : List Nat := P 32 ++ [0x01]
private def all : Nat × List Nat := (1,len)

/-- One word in each region. -/
private def couple : Case := two 32 all (.under 22 24) 24 one on32

found couple on (data 0) [40,8,7,6]
found couple on (data 3) [40,8,7,6]
-- Each turn has room for half of the word that it puts.
bars two 16 all (.under 22 24) 24 one on32 by Nat.ble 32 16 under couple on (data 3) [40,8,7,6]
-- There is room for one turn, whatever their number is.
bars two 32 (16,P 1) (.under 22 24) 24 one on32 by ((Room.turns 32 16).split 1).isSome under couple on (data 3) [40,8,7,6]
-- A turn leaves the end of the lower region from before its word.
bars two 32 all (.under 22 24) 20 one [] by comes couple.g 24 20 [19,20] [23,20] under couple on (data 3) [40,8,7,6]
-- The lower region starts again while the upper one lies on it.
example : Case.holds (two 32 all (fun p => .clear 4 (.under 22 24 p)) 24 one on32) (found% Case.search couple) = false := by decide +kernel

/-! ### A loop in the turn of a loop that writes the list

The inner loop puts its index at the end that both loops carry. What a turn of
the outer one can add is counted by how often the inner one turns, which has to
be known: by a constant, or by a test on the way. -/

/-- As many turns as word 0 says, each with `count` words: that is a node, which
    `size` puts on the stack. A turn of the outer loop has `room` bytes. -/
private def nested (count : Nat) (size : List Nat) (room : Nat) (ends : Nat := 21) : Case where
  g := nodes 64 [.wvar 13,.num 1,.op .add [13,14],.wvar 16,.op .lt [13,1],.num 2,.wvar 19,.op .add [19,14],.wvar 21,.op .lt [19,count],
    .op .add [21,5]]
  code :=
    let last := lead ++ [0x50,0x5f,0xf3]
    let turn := 31 + last.length
    let inner := turn + 2
    let step := inner + size.length + 13
    front ++ P 64 ++ [0x5f,0x5b] ++ len ++ [0x81,0x10] ++ P turn ++ [0x57] ++ last ++
      [0x5b,0x5f] ++ [0x5b] ++ size ++ [0x81,0x10] ++ P step ++ [0x57,0x50] ++ P 1 ++ [0x01] ++ P 23 ++ [0x56] ++
      [0x5b,0x80,0x83,0x52] ++ P 1 ++ [0x01,0x91] ++ P 32 ++ [0x01,0x91] ++ P inner ++ [0x56]
  base := 64
  steps := .loop ⟨13,12,17,15,1,[16],[4],false⟩ 16 (.bytes room)
    (.loop ⟨19,12,22,20,count,[21],[16],false⟩ 21 (.bytes 32) (.put 19 23 (.next [21] [23])) (.next [16] [ends])) (.done 16)
  lead := words
  at_ := .step 0

private def twice (room : Nat) := nested 18 (P 2) room
private def often (room : Nat) := nested 1 len room

found twice 96 on (data 0)
found twice 96 on (data 3)
found often ((2^64+1)*32) on (data 0)
found often ((2^64+1)*32) on (data 3)
-- What flows here is the same, so each is true of its code. The room is less
-- than two words and the end behind them take.
example : Case.holds (twice 64) (found% Case.search (twice 96)) = false := by decide +kernel
-- Room for two words is not enough where word 0 says how many there are.
example : Case.holds (often 96) (found% Case.search (often ((2^64+1)*32))) = false := by decide +kernel
-- A turn leaves the end from before the loop in it.
example : Case.holds (nested 18 (P 2) 96 16) (found% Case.search (twice 96)) = false := by decide +kernel
-- The inner loop writes each word where the one before it is.
bars edit (twice 96) (31 + (lead ++ [0x50,0x5f,0xf3]).length + 2 + 2 + 13 + 9) 0 by plus (bare (twice 96).g) 23 21 0
  under twice 96 on (data 3)

/-- What the generator says of the counts before it looks at the code, where the
    path knows `fs`. -/
private def told (c : Case) (fs : List Nat) : Option String := uncounted c.g false c.steps fs
private def guard_ (c : Case) : List Nat := learn (bare c.g) 16 true 3 []

#guard (told (twice 96) (guard_ (twice 96)),told (often ((2^64+1)*32)) (guard_ (often 0))) == (none,none)
-- Nothing is known of word 0. Then the inner loop has another count, the index
-- of the outer one, and then the outer one has room for more than memory has.
#guard told (twice 96) [] ==
  some "a loop adds to a list up to a count that is not known to be small: check it first, as in `Core.req (decide (n < 2^64)) []`"
#guard told (nested 13 [0x81] 96) (guard_ (twice 96)) ==
  some "a loop in a turn of another adds to a list up to a count that is not known to be small: check it first, as in `Core.req (decide (n < 2^64)) []`"
#guard told (twice (2^200)) (guard_ (twice 96)) ==
  some "the turns of loops in loops can add more to a list than memory has room for. The count of each has to be small: check it first, as in `Core.req (decide (n < 2^64)) []`"

/-! How many turns a loop has at most: a constant says it, and so does a test of
its count that came out true, until the count is another word. -/
private def counts : Nodes := [.wvar 0,.num 7,.op .lt [0,1],.op .iszero [2],.op .lt [1,0],.op .iszero [4],.wvar 6]
private def most (fs : List Nat) (n : Nat) : Nat := atMost (bare counts) fs n

example : (most [] 1,most [] 0,most (learn (bare counts) 16 true 2 []) 0,most (learn (bare counts) 16 true 5 []) 0) = (7,W,7,7) := by decide +kernel
-- The other way of each test bounds nothing.
example : (most (learn (bare counts) 16 false 2 []) 0,most (learn (bare counts) 16 true 4 []) 0) = (W,W) := by decide +kernel
-- It is the bound of word 0 and of no other, and ends where word 0 does.
example : (most (learn (bare counts) 16 true 2 []) 6,most (kept counts [0] (learn (bare counts) 16 true 2 [])) 0) = (W,W) := by decide +kernel
example : (few (bare counts) [] 0,few (bare counts) [] 1,few (bare counts) (learn (bare counts) 16 true 2 []) 0) = (false,true,true) := by decide +kernel

/-! ### A length that is known before a loop

Each turn writes the hash of bytes and starts at PC 1 or 3. That a length is
below 2^64 is known only from before the loop. It holds in a turn where the
length is the same word, and not where a turn leaves another one. -/

private def turnNodes : Nodes := nodes 64
  [.wvar 13,.op .lt [13,1],.num 1,.op .add [13,15],.wvar 17,.op .add [4,17],.wvar 19]
private def turnWitness : Witness := ⟨turnNodes,List.range turnNodes.length,turnNodes,[],[],[]⟩

/-- A loop with the bytes of a turn: `init` before it, and in a turn how to put
    the length on the stack and what goes on from the hash. -/
private structure Turns where
  init : List Nat
  size : List Nat
  goes : List Nat
  head : Head
  body : Flow

namespace Turns
private def code (c : Turns) : List Nat :=
  let head := c.init.length
  c.init ++ [0x5b] ++ len ++ [0x81,0x10] ++ P (head+9) ++ [0x57,0x00,0x5b] ++ lead ++ c.size ++ P 32 ++ P 64 ++ [0x37] ++
    c.size ++ P 64 ++ [0x01,0x5f,0x20] ++ c.goes ++ P 1 ++ [0x90,0x01] ++ P head ++ [0x56]
private def flow (c : Turns) : Flow := .loop c.head c.body (.finish [])

/-- The spans that the search finds where a turn knows `fs`. -/
private def find (c : Turns) (fs : List Nat) : Except Fault (Spans × Joins) := do
  let search (p : Flow) (x : CState) (turn : Option CState) (fs : List Nat) :=
    discover ⟨turnNodes,c.flow⟩ turnWitness c.code (layout []) none p x none (turn.map (·,none)) fs
  let d ← headed [] turnNodes turnWitness c.code (layout []) c.head c.body.binds false (cut 0 []) (fun _ j => do
    let (b,u) ← span turnWitness c.code j none (some c.head.test)
    let some (x,y) := DAG.fork turnNodes turnWitness c.code u c.head.test | throw "no test"
    let d ← search c.body x (some (turned turnWitness c.head j)) fs
    return ({d with spans := (j.pc,b) :: d.spans},y)) fun y => search (.finish []) y none []
  return (d.spans,d.joins)

private def passes (c : Turns) (d : Spans × Joins) (fs : List Nat) : Bool :=
  checkFrom none turnNodes turnWitness (layout d.1 d.2) c.code c.flow fs (cut 0 []) none
/-- The check of the turn alone, as if it knew `fs`. -/
private def turn (c : Turns) (d : Spans × Joins) (fs : List Nat) : Bool :=
  let l := layout d.1 d.2
  ((l.next turnWitness c.code (cut 0 [])).bind l.join).any fun j => (l.next turnWitness c.code j).any fun u =>
    (DAG.fork turnNodes turnWitness c.code u c.head.test).any fun (a,_) =>
      checkFrom none turnNodes turnWitness l c.code c.body fs a (some (turned turnWitness c.head j))
end Turns

/-- As many bytes as word 0 says. -/
private def same : Turns := ⟨[0x5f],len,[0x81,0x55],⟨13,12,14,16,1,[],[],false⟩,
  .built 64 4 (.raw 5 1 11 (.done 11)) words (.hash 19) (.write false 13 19 (.next [] []))⟩
/-- As many as word 0 says in the first turn, and then as the last hash says. -/
private def grows : Turns := ⟨len ++ [0x5f],[0x81],[0x80,0x82,0x55,0x91,0x50],⟨13,12,14,16,1,[17],[1],false⟩,
  .built 64 4 (.raw 5 17 18 (.done 18)) words (.hash 19) (.write false 13 19 (.next [17] [19]))⟩

example : same.passes (found% same.find [1]) [1] = true := by decide +kernel
-- Nothing is known, or something of another word.
example : (same.passes (found% same.find [1]) [] || same.passes (found% same.find [1]) [11]) = false := by decide +kernel
-- All else holds of the turn, and no fact from before the loop is enough.
example : grows.turn (found% grows.find [17]) [17] = true := by decide +kernel
example : (grows.passes (found% grows.find [17]) [17] || grows.passes (found% grows.find [17]) [1,17]) = false := by decide +kernel

/-- info: 'Test.Tx.Buffer.out_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms out_parts

/-! ### Indexed frames -/

namespace Frames

private def first := Regions.first 64
private def second := first.push 96 0 (by decide) (fun _ => none)
private def third := second.push 128 0 (by decide) (fun _ => none)
private def fourth := third.push 160 0 (by decide) (fun _ => none)
private def changed (i : Nat) : Nat := if i = 96 then 17 else 0

private theorem depthTwo : Lies fourth none (refill Kernel.noEnv (setRegion Kernel.noEnv.arr 2 [17])) changed := by
  have start : Lies fourth none Kernel.noEnv (fun _ => 0) := by
    refine ⟨rfl,?_,nofun⟩
    intro k hk
    change k < 3 at hk
    match k with
    | 0 => exact ⟨rfl,by decide,nofun⟩
    | 1 => exact ⟨rfl,by decide,nofun⟩
    | 2 => exact ⟨rfl,by decide,nofun⟩
    | k+3 => omega
  refine start.write (k := 1) (bs := [17]) ⟨by decide,rfl⟩ (by decide) rfl ?_ rfl
  intro i hi
  change i < 96 ∨ 128 ≤ i at hi
  exact ite_eq_right (by omega)

example : ¬ (fourth.push 160 0 (by decide) (fun _ => some [])).Writable 3 := by
  intro h
  cases h.2

-- The same depth can be shortened without changing any other frame.
example : Lies fourth none (refill Kernel.noEnv
    (setRegion (setRegion Kernel.noEnv.arr 2 [17]) 2 [])) changed :=
  depthTwo.trim (e := refill Kernel.noEnv (setRegion Kernel.noEnv.arr 2 [17])) (k := 2) (.inr ⟨by decide,rfl⟩) (xs := [17]) rfl

-- The requested slice can start below the top. Every boundary matters.
private def adjacent := ((first.push 65 0 (by decide) (fun _ => none)).push 66 0 (by decide)
  (fun _ => none)).push 67 0 (by decide) (fun _ => none)
private def lists (k : Nat) := [k]
example : adjacent.slice lists 1 2 = some [3,2,1] := by decide +kernel
example : fourth.slice lists 1 2 = none := by decide +kernel

private def openFour : Stand := ((({most := 65} : Stand).above 1 0 66).above 2 0 67).above 3 0 68
example : openFour.range (4 : Nat) 1 2 = some (3,none) := by decide +kernel
example : openFour.range (4 : Nat) 1 3 = none := by decide +kernel
example : (openFour.above 4 1 101).range (5 : Nat) 0 4 = none := by decide +kernel
example : Regions.Keeps true [1,2] [3,4] := rfl
example : ¬ Regions.Keeps true [1,2] [3] := by intro h; cases h.length
example : ¬ Regions.Keeps false [1,2] [3,4] := by intro h; cases h

-- An indexed suffix cannot borrow more than the child's reserved gap,
-- or start anywhere other than the end of its parent.
private def withGap := (openFour.above 4 1 101).above 5 0 102
example (g w code base go s) :
    withGap.finish (6 : Nat) g w code base go {span := (2,0), extra := [(1,7),(2,8)]} 4 s = none := rfl
example (g w code base go s) :
    withGap.finish (6 : Nat) g w code base go {span := (2,0), extra := [(1,7)]} 3 s = none := rfl

end Frames

end Test.Tx.Buffer

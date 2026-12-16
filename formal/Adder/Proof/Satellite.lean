/- Dense word frames. The stubs and dispatcher are checked against the
   instruction table, just like the ordinary local function body. -/
import Adder.Proof.Rom
import Adder.Proof.Call
import Adder.Proof.ArrLoop
import Adder.Proof.Slice

namespace Adder.Kernel.Dense
open Rom

variable {cd : Call} {c : Ctx} {g : List Node} {μ : Nat}

theorem samePre {a b : Call} (h : a.chain = b.chain) (p bs i) :
    preAt a p bs i = preAt b p bs i := by
  cases i <;> simp only [preAt, precompileWord, precompileBytes, h]

def memoryPart : Part → Bool
  | .data .. => false
  | _ => true

theorem sameParts (a b : Call) (xs : List Nat) (ys : List (List Nat)) {ps : List Part}
    (ok : ps.all memoryPart = true) :
    ps.flatMap (partBytes a xs ys) = ps.flatMap (partBytes b xs ys) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rw [List.flatMap_cons,List.flatMap_cons,ih ok.2]
    have hp := ok.1
    cases p <;> first | rfl | contradiction

def closed : Node → Bool
  | .input .. | .word .. | .read .. | .size | .value | .acopy .. => false
  | .pre _ _ ps _ | .hashOf ps => ps.all memoryPart
  | _ => true

theorem sameEval {a b : Call} (h : a.chain = b.chain) (L : Loops) (e : Env)
    {ns : List Node} (ok : ns.all closed = true) : eval μ a L e ns = eval μ b L e ns := by
  suffices ∀ xs ys, evalFrom μ a L e ns xs ys = evalFrom μ b L e ns xs ys from this [] []
  induction ns with
  | nil => intros; rfl
  | cons n ns ih =>
    intro xs ys
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have hn : evalNode μ a L e xs ys n = evalNode μ b L e xs ys n := by
      have good := ok.1
      cases n <;> simp only [closed] at good <;> first
        | contradiction
        | rfl
        | simp only [evalNode,sameParts a b xs ys good,samePre h,h]
        | simp only [evalNode,Call.hashWords,Call.hashParts,h]
    rw [evalFrom, evalFrom, hn, ih ok.2]

-- Only projections the body reads must agree. Compute the closure over
-- earlier bodies, so an unrelated calldata reader cannot taint a sibling.
def allowed (ok : Nat → Bool) : Node → Bool
  | .loop j .. | .call j .. => ok j
  | _ => true

def flags (bs : List Body) : Nat → Nat → Bool
  | 0 => fun _ => false
  | n+1 =>
    let prev := flags bs n
    let good := match bodyAt bs n with
      | none => false
      | some B => B.nodes.all closed && B.nodes.all (allowed prev)
    fun j => if j = n then good else prev j

def safeBelow (bs : List Body) (n : Nat) (ns : List Node) :=
  ns.all (allowed (flags bs n))

def Agree (ok : Nat → Bool) (L R : Loops) : Prop :=
  ∀ j, ok j = true → L.turned j = R.turned j ∧ L.called j = R.called j

variable {ok : Nat → Bool} {L R : Loops}

theorem agreeEval (a : Call) (h : Agree ok L R) (e : Env) {ns : List Node}
    (good : ns.all (allowed ok) = true) : eval μ a L e ns = eval μ a R e ns := by
  suffices ∀ xs ys, evalFrom μ a L e ns xs ys = evalFrom μ a R e ns xs ys from this [] []
  induction ns with
  | nil => intros; rfl
  | cons x ns ih =>
    intro xs ys
    simp only [List.all_cons,Bool.and_eq_true] at good
    have hn : evalNode μ a L e xs ys x = evalNode μ a R e xs ys x := by
      cases x <;> first
        | rfl
        | simp only [evalNode,(h _ good.1).1,(h _ good.1).2]
    rw [evalFrom,evalFrom,hn,ih good.2]

theorem agreeFailure (h : Agree ok L R) {ns : List Node} (good : ns.all (allowed ok) = true)
    (xs : List Nat) (ys : List (List Nat)) (rs : List Req) :
    firstFailure L ns xs ys rs = firstFailure R ns xs ys rs := by
  have atEq (i : Nat) : (nodeAt ns i).bind (failureAt L xs ys) =
      (nodeAt ns i).bind (failureAt R xs ys) := by
    induction ns generalizing i with
    | nil => rfl
    | cons x ns ih =>
      simp only [List.all_cons,Bool.and_eq_true] at good
      cases i with
      | succ i => exact ih good.2 i
      | zero =>
        cases x <;> first
          | rfl
          | simp only [nodeAt,Option.bind,failureAt,(h _ good.1).1,(h _ good.1).2]
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp only [firstFailure,atEq,ih]

private theorem agreeBody {a b : Call} (ch : a.chain = b.chain) (h : Agree ok L R)
    {B : Body} (good : B.nodes.all closed = true ∧ B.nodes.all (allowed ok) = true) :
    turns μ a L B = turns μ b R B ∧ applied μ a L B = applied μ b R B := by
  have he (e : Env) : eval μ a L e B.nodes = eval μ b R e B.nodes := by
    rw [agreeEval a h e good.2,sameEval ch _ _ good.1]
  have hf := agreeFailure h good.2
  constructor
  · funext r σ
    induction r generalizing σ with
    | zero => rfl
    | succ r recH =>
      have ht : turn μ a L B (r+1) σ = turn μ b R B (r+1) σ := by
        unfold turn
        simp only [he,hf]
      rw [turns,turns,ht]
      split <;> first | rfl | apply recH
  · funext args
    simp only [applied,he,hf]

theorem agreeBelow {a b : Call} (ch : a.chain = b.chain) (bs : List Body) (n : Nat) :
    Agree (flags bs n) (loopsBelow μ a bs n) (loopsBelow μ b bs n) := by
  induction n with
  | zero => intro j _; exact ⟨rfl,rfl⟩
  | succ n ih =>
    intro j good
    rw [flags] at good
    rw [loopsBelow, loopsBelow]
    by_cases hj : j = n
    · subst j
      cases hb : bodyAt bs n with
      | none => simp [hb] at good
      | some B =>
        simp only [hb, ite_true, Bool.and_eq_true] at good
        have eq := agreeBody (μ := μ) ch ih (B := B) good
        simp [eq.1,eq.2]
    · simp [hj] at good
      simp [hj,(ih j good).1,(ih j good).2]

theorem sameBelow {a b : Call} (ch : a.chain = b.chain) {bs : List Body} {n : Nat}
    {ns : List Node} (ok : safeBelow bs n ns = true) (e : Env) :
    eval μ a (loopsBelow μ a bs n) e ns = eval μ a (loopsBelow μ b bs n) e ns :=
  agreeEval a (agreeBelow ch bs n) e ok

theorem args_eq (xs tail : List Nat) :
    (List.range xs.length).map (nth (xs ++ tail)) = xs := by
  have aux : ∀ (ys : List Nat) start (f : Nat → Nat),
      (∀ j, j < ys.length → f (start+j) = nth ys j) →
      (List.range' start ys.length).map f = ys := by
    intro ys
    induction ys with
    | nil => intros; rfl
    | cons x xs ih =>
      intro o f h
      rw [List.length_cons,List.range'_succ,List.map_cons,show f o = x from h 0 (by simp)]
      congr 1
      apply ih
      intro j hj
      rw [show o+1+j=o+(j+1) by omega]
      exact h (j+1)  (by simpa using hj)
  rw [List.range_eq_range']
  exact aux xs 0 _ fun j hj => by rw [Nat.zero_add]; exact nth_append_left _ _ _ hj

def stores (o : Nat) : Nat → List Instr
  | 0 => []
  | k+1 => [.swap 1,.push o,.mstore] ++ stores (o+32) k

theorem pack (code : List Nat) (r : Nat) (s : List Nat) (xs : List Nat)
    (o : Nat) (mem : Nat → Nat) (hw : ∀ x ∈ xs, x < W) :
    ∃ m, Block cd code (stores o xs.length) (r::(xs ++ s)) mem (r::s) m ∧
      readWords m o xs.length = xs ∧ (∀ i, i < o ∨ o+32*xs.length ≤ i → m i = mem i) := by
  induction xs generalizing o mem with
  | nil => exact ⟨mem,.nil,rfl,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨m,h,read,away⟩ := ih (o+32) (storeWord mem o x) (fun y hy => hw y (by simp [hy]))
    refine ⟨m,.cons (t := x::r::(xs++s)) (n := mem) (fun _ _ => rfl)
      (.cons (t := o::x::r::(xs++s)) (n := mem) (fun _ _ => rfl)
        (.cons (fun _ _ => rfl) h)), ?_, ?_⟩
    · rw [List.length_cons,readWords,read,loadWord_congr (g := storeWord mem o x)
        (fun j hj => away _ (by omega)),loadWord_store_same,Nat.mod_eq_of_lt (hw x (by simp))]
    · intro i hi
      rw [List.length_cons] at hi
      rw [away i (by omega),storeWord_out _ _ _ (by omega)]

def loads (o : Nat) : Nat → List Instr
  | 0 => []
  | k+1 => loads (o+32) k ++ [.push o,.mload,.swap 1]

theorem unpack (code : List Nat) (r : Nat) (s : List Nat) (m : Nat → Nat) (n o : Nat) :
    Block cd code (loads o n) (r::s) m (r::(readWords m o n ++ s)) m := by
  induction n generalizing o with
  | zero => exact .nil
  | succ n ih =>
    exact (ih (o+32)).append <|
      .cons (t := o::r::(readWords m (o+32) n ++ s)) (n := m) (fun _ _ => rfl) <|
      .cons (t := loadWord m o::r::(readWords m (o+32) n ++ s)) (n := m) (fun _ _ => rfl) <|
      .cons (fun _ _ => rfl) .nil

def inputs (cd : Call) (k : Nat) := readWords cd.data 32 k

def readArgs (o : Nat) : Nat → List Instr
  | 0 => []
  | k+1 => readArgs (o+32) k ++ [.push o,.cdload]

theorem readBlockArgs (code : List Nat) (m : Nat → Nat) (k o : Nat) :
    Block cd code (readArgs o k) [] m (readWords cd.data o k) m := by
  induction k generalizing o with
  | zero => exact .nil
  | succ k ih =>
    exact (ih (o+32)).append <|
      .cons (t := o::readWords cd.data (o+32) k) (n := m) (fun _ _ => rfl) <|
      .cons (fun _ _ => rfl) .nil

theorem readProps (m : Nat → Nat) (n o : Nat) :
    (readWords m o n).length = n ∧ ∀ x ∈ readWords m o n, x < W := by
  induction n generalizing o with
  | zero => simp [readWords]
  | succ n ih =>
    obtain ⟨hl,hw⟩ := ih (o+32)
    simpa [readWords,hl,loadWord_lt] using hw

theorem read_congr {m m' : Nat → Nat} (n o t : Nat)
    (h : ∀ i, i < 32*n → m (o+i) % 256 = m' (t+i) % 256) :
    readWords m o n = readWords m' t n := by
  induction n generalizing o t with
  | zero => rfl
  | succ n ih =>
    rw [readWords,readWords,loadWord,loadWord,bytesAt_congr 32 o t (fun i hi => h i (by omega)),
      ih (o+32) (t+32) (fun i hi => by rw [Nat.add_assoc,Nat.add_assoc]; exact h _ (by omega))]

theorem copied (cd : Call) (ws : List Nat) (m : Nat → Nat) (o : Nat) (hw : ∀ x ∈ ws, x < W) :
    readWords (copyBytes (wordsBytes ws) o (32*ws.length) m) o ws.length = ws := by
  obtain ⟨m',_,hr,_⟩ := pack (cd := cd) [] 0 [] ws o m hw
  have hb := bytesAt_words m' ws.length o
  rw [hr] at hb
  refine Eq.trans (read_congr _ _ _ ?_) hr
  intro i hi
  rw [← hb,copyBytes,bytesAt_length, Nat.min_self, ite_eq_left (And.intro (Nat.le_add_right o i) (Nat.add_lt_add_left hi o)),Nat.add_sub_cancel_left,
    bytesAt_getD _ _ _ _ hi,Nat.mod_mod,Nat.mod_mod]

theorem bounded_nth (xs : List Nat) (hw : ∀ x ∈ xs, x < W) (i : Nat) (hi : i < xs.length) :
    nth xs i < W := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => exact hw x (by simp)
    | succ i => exact ih (fun y hy => hw y (by simp [hy])) i (by simpa using hi)

def result (μ : Nat) (bs : List Body) (f : Nat) (body : List Node) (next : List Nat)
    (k : Nat) (cd : Call) : List Nat :=
  wapplied μ cd (loopsBelow μ cd bs f) body next (inputs cd k)

def Good (out : Outcome) : Prop :=
  match out with
  | .returns ws => ∀ x ∈ ws, x < W
  | .raw _ => False
  | .reverts _ => True

def At (cd : Call) (code : List Nat) (pc : Nat) (out : Outcome) :=
  Reaches cd code ⟨pc,[],fun _ => 0⟩ out ∧ Good out

def enter (k r e : Nat) := [.jumpdest] ++ readArgs 32 k ++ [.push r,.push e]
def leave (n : Nat) := [.jumpdest,.push 0] ++ stores 0 n ++ [.push (32*n),.push 0]

theorem frame (hc : CtxOk g c) {bs f body next k e R E pc j d r t u}
    (fn : FnCode μ cd c.code (loopsBelow μ cd bs f) body next k e (k::List.range k)
      (List.range next.length) R [] 0 1 E)
    (a : trace c (enter k r e) pc = some j) (b : c.instr j = some (.jump,d))
    (de : c.dest e = true) (dr : c.dest r = true) (hr : r < W)
    (l : trace c (leave next.length) r = some t) (z : c.instr t = some (.ret,u)) :
    At cd c.code pc (.returns (result μ bs f body next k cd)) := by
  let xs := inputs cd k
  let ws := result μ bs f body next k cd
  let mem := fun _ : Nat => 0
  have hk : xs.length = k := (readProps cd.data k 32).1
  have hl : ws.length = next.length := List.length_map _
  have hi : (k::List.range k).map (nth (xs ++ [r,0])) = r::xs := by
    rw [← hk,List.map_cons,nth_ret,args_eq]
  have hw : ∀ j ∈ k::List.range k, nth (xs ++ [r,0]) j < W := by
    intro j hj
    have h := List.mem_map_of_mem (f := nth (xs ++ [r,0])) hj
    rw [hi] at h
    exact (List.mem_cons.mp h).elim (fun e => e.symm ▸ hr) (fun p => (readProps cd.data k 32).2 _ p)
  let Q := fun m => Reaches cd c.code m (.returns ws) ∧ Good (.returns ws)
  have back : Back cd c.code Q :=
    ⟨fun _ _ h q => ⟨reaches_next h q.1,q.2⟩,
     fun _ _ h q => ⟨(back_reaches cd c.code _).through _ _ h q.1,q.2⟩⟩
  have start : Block cd c.code (enter k r e) [] mem (e::r::xs) mem := by
    exact (Block.cons (i := .jumpdest) (t := []) (n := mem) (fun _ _ => rfl)
      (readBlockArgs c.code mem k 32)).append <|
      .cons (t := r::xs) (n := mem) (fun _ _ => rfl) <| .cons (fun _ _ => rfl) .nil
  apply start.back hc back a
  apply back.next _ ⟨e,r::xs,mem⟩ (by simp [step,instr_decode hc b,execI,dest_sound hc de])
  have go := fn xs hk r (dest_sound hc dr) 0 (by decide) (by decide) hw [] mem Q (back.within _)
  simp only [hi,List.append_nil] at go
  apply go
  intro m _ bound _
  change ∀ i ∈ List.range next.length, nth ws i < W at bound
  have eq : (List.range next.length).map (nth ws) = ws := by
    simpa [hl] using args_eq ws []
  have good : ∀ x ∈ ws, x < W := by
    intro x hx
    rw [← eq] at hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact bound i hi
  change Q ⟨r,(List.range next.length).map (nth ws),m⟩
  rw [eq]
  obtain ⟨p,hp,read,_⟩ := pack (cd := cd) c.code 0 [] ws 0 m good
  rw [hl,List.append_nil] at hp
  have fin : Block cd c.code (leave next.length) ws m [0,32*next.length,0] p :=
    (Block.cons (i := .jumpdest) (t := ws) (n := m) (fun _ _ => rfl)
      (.cons (i := .push 0) (fun _ _ => rfl) hp)).append <|
        .cons (t := [32*next.length,0]) (n := p) (fun _ _ => rfl) <| .cons (fun _ _ => rfl) .nil
  apply fin.back hc back l
  refine ⟨reaches_done ?_,good⟩
  rw [hl] at read
  simp [step,instr_decode hc z,execI,read]

def test (id pc : Nat) : List Instr := [.push 0,.cdload,.push id,.eq,.push pc]

theorem branch (hc : CtxOk g c) {id pc target j d yes no}
    (a : trace c (test id target) pc = some j) (b : c.instr j = some (.jumpi,d))
    (dest : c.dest target = true) (hy : At cd c.code target yes) (hn : At cd c.code (j+d) no) :
    At cd c.code pc (if id = cd 0 then yes else no) := by
  let m := fun _ : Nat => 0
  have h : Block cd c.code (test id target) [] m [target,if id = cd 0 then 1 else 0] m :=
    .cons (t := [0]) (n := m) (fun _ _ => rfl) <|
    .cons (t := [cd 0]) (n := m) (fun _ _ => rfl) <|
    .cons (t := [id,cd 0]) (n := m) (fun _ _ => rfl) <|
    .cons (t := [if id = cd 0 then 1 else 0]) (n := m) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil
  refine ⟨h.back hc (back_reaches ..) a ?_, by split; exact hy.2; exact hn.2⟩
  split
  · exact reaches_next (by simp [step,instr_decode hc b,execI,dest_sound hc dest,m]) hy.1
  · exact reaches_next (by simp [step,instr_decode hc b,execI,m]) hn.1

theorem fallback (hc : CtxOk g c) {pc j d}
    (a : trace c [.push 0,.push 0] pc = some j) (b : c.instr j = some (.revert,d)) :
    At cd c.code pc (.reverts []) := by
  let m := fun _ : Nat => 0
  have h : Block cd c.code [.push 0,.push 0] [] m [0,0] m :=
    .cons (t := [0]) (n := m) (fun _ _ => rfl) <| .cons (fun _ _ => rfl) .nil
  exact ⟨h.back hc (back_reaches ..) a (reaches_done (by simp [step,instr_decode hc b,execI,bytesAt])), trivial⟩

theorem blockUnder {code is s m t n} (block : Block cd code is s m t n) (rest : List Nat) :
    Block cd code is (s ++ rest) m (t ++ rest) n := by
  induction block with
  | nil => exact .nil
  | @cons i is s m t n u p h _ ih =>
    exact .cons (t := t ++ rest) (n := n) (fun pc d => execI_under cd code _ _ _ _ rest (h pc d)) ih

def send (a : Satellite) (o : Nat) : List Instr :=
  [.jumpdest,.push a.id,.swap 1] ++ stores o (a.inputs+1) ++
  [.push (32*a.outputs),.push o,.push (32*(a.inputs+1)),.push o,.push a.addr,.push 0,.not]

def scratch (o k n : Nat) : Region := [(o,32*max (k+1) n)]

/-- Reuse the satellite's nonempty-code certificate. In Main, even
    descriptor equality uses reflexivity and never walks the code list. -/
theorem certified {addr id k n : Nat} {code : List Nat}
    (nonempty : code.isEmpty = false)
    (safe : (Precompile.ofAddr addr).isNone = true)
    (bounds : 256 ≤ addr ∧ addr < 2^160 ∧ id < W) :
    satelliteOk ⟨addr,code,id,k,n⟩ ⟨addr,code,id,k,n⟩ = true := by
  simp [satelliteOk, nonempty, safe, bounds]

/-- A call stub satisfies the local calling convention including the
    hidden stack, exact result width and a bounded memory clobber. -/
theorem stub (hc : CtxOk g c) {bs f} {body : List Node} {next : List Nat} {k e o addr code id pc j ok t}
    (checked : satelliteOk ⟨addr,code,id,k,next.length⟩ ⟨addr,code,id,k,next.length⟩ = true)
    (pin : cd.chain.codeAt addr = code)
    (pureBody : body.all closed = true) (pureBelow : safeBelow bs f body = true)
    (remote : ∀ input : Call, input.chain = cd.chain → input 0 = id →
      At input code 0 (.returns (result μ bs f body next k input)))
    (a : trace c (send ⟨addr,code,id,k,next.length⟩ o) e = some pc)
    (b : c.instr pc = some (.staticcall,1))
    (jump : trace c [.push ok] (pc+1) = some j) (cond : c.instr j = some (.jumpi,1))
    (_fail : trace c [.push 0,.push 0,.revert] (j+1) = some ok)
    (dest : c.dest ok = true) (get : trace c (.jumpdest :: loads o next.length) ok = some t)
    (endOp : c.instr t = some (.jump,1)) :
    FnCode μ cd c.code (loopsBelow μ cd bs f) body next k e (k::List.range k)
      (List.range next.length) (scratch o k next.length) [] 0 1 [] := by
  intro args hk r hr δ _ _ hw below mem Q back kont
  subst k
  let route : Satellite := ⟨addr,code,id,args.length,next.length⟩
  let ws := wapplied μ cd (loopsBelow μ cd bs f) body next args
  have hl : ws.length = next.length := List.length_map _
  have hi : (args.length::List.range args.length).map (nth (args ++ [r,δ])) = r::args := by
    rw [List.map_cons,nth_ret,args_eq]
  have words : ∀ x ∈ id::args, x < W := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [satelliteOk,Bool.and_eq_true,decide_eq_true_eq] at checked
      exact checked.2.2.2
    have h : x ∈ (args.length::List.range args.length).map (nth (args ++ [r,δ])) := by simp [hi,hx]
    obtain ⟨i,hj,rfl⟩ := List.mem_map.mp h
    exact hw i hj
  obtain ⟨m,sendWords,read,away⟩ := pack (cd := cd) c.code r [] (id::args) o mem words
  rw [List.length_cons] at read away
  let input := satelliteInput cd m o (32*(args.length+1))
  have same : readWords input.data 0 (args.length+1) = id::args := by
    refine Eq.trans (read_congr _ _ _ ?_) read
    intro i h
    simp [input,satelliteInput,h]
  rw [readWords,List.cons.injEq] at same
  have res : result μ bs f body next args.length input = ws := by
    have ch : input.chain = cd.chain := rfl
    unfold result inputs ws wapplied den
    simp only [same.2,sameBelow ch pureBelow _,sameEval ch _ _ pureBody]
  have run := remote input rfl same.1
  rw [res] at run
  have good : ∀ x ∈ ws, x < W := run.2
  let p := copyBytes (wordsBytes ws) o (32*next.length) m
  have eq : (List.range next.length).map (nth ws) = ws := by simpa [hl] using args_eq ws []
  rw [hi]
  have kept : Kept (scratch o args.length next.length) mem p := by
    intro i h
    have hi : i < o ∨ o+32*max (args.length+1) next.length ≤ i := by
      by_cases lo : i < o
      · exact Or.inl lo
      right
      apply Nat.le_of_not_lt
      intro lt
      exact h ⟨(o,32*max (args.length+1) next.length),List.mem_singleton_self _,Nat.le_of_not_lt lo,lt⟩
    simp only [p,copyBytes,ite_eq_right (by omega : ¬(o ≤ i ∧ i < o + min (32*next.length) (wordsBytes ws).length))]
    exact away i (by omega)
  refine back.through _ ⟨r,ws ++ below,p⟩ ?_ kept ?_
  · intro extra out tail
    let s := below ++ extra
    have packAll : Block cd c.code (stores o (args.length+1)) (r::((id::args)++s)) mem (r::s) m := by
      simpa using blockUnder sendWords s
    let n := 32*next.length
    let l := 32*(args.length+1)
    have start : Block cd c.code (send route o) (r::(args++s)) mem
        ((W-1)::addr::o::l::o::n::r::s) m :=
      (Block.cons (i := .jumpdest) (t := r::(args++s)) (n := mem) (fun _ _ => rfl) <|
       .cons (i := .push id) (t := id::r::(args++s)) (n := mem) (fun _ _ => rfl) <|
       .cons (i := .swap 1) (fun _ _ => rfl) packAll).append <|
        .cons (t := n::r::s) (n := m) (fun _ _ => rfl) <|
        .cons (t := o::n::r::s) (n := m) (fun _ _ => rfl) <|
        .cons (t := l::o::n::r::s) (n := m) (fun _ _ => rfl) <|
        .cons (t := o::l::o::n::r::s) (n := m) (fun _ _ => rfl) <|
        .cons (t := addr::o::l::o::n::r::s) (n := m) (fun _ _ => rfl) <|
        .cons (t := 0::addr::o::l::o::n::r::s) (n := m) (fun _ _ => rfl) <|
        .cons (fun _ _ => rfl) .nil
    simp only [List.append_assoc,List.cons_append] at tail ⊢
    apply start.back hc (back_reaches ..) a
    apply satellite_sound checked pin (instr_decode hc b) same.1 (fun _ _ h => h.symm ▸ run.1) hl
    have push : Block cd c.code [.push ok] (1::r::s) p (ok::1::r::s) p := .cons (fun _ _ => rfl) .nil
    apply push.back hc (back_reaches ..) jump
    apply reaches_next (m' := ⟨ok,r::s,p⟩) (by simp [step,instr_decode hc cond,execI,dest_sound hc dest])
    have final := unpack (cd := cd) c.code r s p next.length o
    have readOut : readWords p o next.length = ws := by simpa [p,hl] using copied cd ws m o good
    rw [readOut] at final
    apply (Block.cons (i := .jumpdest) (t := r::s) (n := p) (fun _ _ => rfl) final).back hc (back_reaches ..) get
    exact reaches_next (by simp [step,instr_decode hc endOp,execI,hr,s]) tail
  · change Q ⟨r,ws++below,p⟩
    rw [← eq]
    apply kont p kept
    · intro i hi
      exact bounded_nth ws good i (by rw [hl]; exact List.mem_range.mp hi)
    · intro x off start len h i hi
      have := landed_get len off start h i hi
      cases this


-- The tail cursor is a physical argument, invisible to the source.
def writesAt (i : Nat) : Nat → List Instr
  | 0 => []
  | n+1 => [.swap 1,.dup 2,.push i,.add,.mstore] ++ writesAt (i+32) n

def readsAt (i : Nat) : Nat → List Instr
  | 0 => []
  | n+1 => readsAt (i+32) n ++ [.dup 1,.push i,.add,.mload,.swap 2,.swap 1]

theorem writeBlock (code : List Nat) (xs s : List Nat) (d i : Nat) (mem : Nat → Nat)
    (hw : ∀ x ∈ xs, x < W) (fit : d + i + 32*xs.length < W) :
    ∃ m, Block cd code (writesAt i xs.length) (d::(xs ++ s)) mem (d::s) m ∧
      readWords m (d+i) xs.length = xs ∧
      (∀ j, j < d+i ∨ d+i+32*xs.length ≤ j → m j = mem j) := by
  induction xs generalizing i mem with
  | nil => exact ⟨mem,.nil,rfl,fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at fit
    let p := storeWord mem (d+i) x
    obtain ⟨m,run,read,away⟩ := ih (i+32) p (fun y hy => hw y (by simp [hy])) (by omega)
    refine ⟨m, .cons (t := x::d::(xs++s)) (n := mem) (fun _ _ => rfl) <|
      .cons (t := d::x::d::(xs++s)) (n := mem) (fun _ _ => rfl) <|
      .cons (t := i::d::x::d::(xs++s)) (n := mem) (fun _ _ => rfl) <|
      .cons (t := (d+i)::x::d::(xs++s)) (n := mem)
        (fun _ _ => by simp only [execI,Nat.mod_eq_of_lt (show d+i < W by omega),Nat.add_comm i d]) <|
      .cons (fun _ _ => rfl) run, ?_, ?_⟩
    · rw [List.length_cons,readWords,Nat.add_assoc d i,read,loadWord_congr (g := p)
        (fun j hj => away _ (by omega)),loadWord_store_same,Nat.mod_eq_of_lt (hw x (by simp))]
    · intro j hj
      rw [List.length_cons] at hj
      rw [away _ (by omega)]; unfold p; rw [storeWord_out _ _ _ (by omega)]

theorem readBlock (code : List Nat) (d r : Nat) (s : List Nat) (m : Nat → Nat) (n i : Nat)
    (fit : d+i+32*n < W) :
    Block cd code (readsAt i n) (d::r::s) m (d::r::(readWords m (d+i) n ++ s)) m := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih =>
    let u := readWords m (d+(i+32)) n ++ s
    let x := loadWord m (d+i)
    rw [readWords,Nat.add_assoc d i]
    exact (ih (i+32) (by omega)).append <|
      .cons (t := d::d::r::u) (n := m) (fun _ _ => rfl) <|
      .cons (t := i::d::d::r::u) (n := m) (fun _ _ => rfl) <|
      .cons (t := (d+i)::d::r::u) (n := m)
        (fun _ _ => by simp only [execI,Nat.mod_eq_of_lt (show d+i < W by omega),Nat.add_comm i d]) <|
      .cons (t := x::d::r::u) (n := m) (fun _ _ => rfl) <|
      .cons (t := r::d::x::u) (n := m) (fun _ _ => rfl) <|
      .cons (fun _ _ => rfl) .nil

theorem cursorSwap (xs : List Nat) (d r : Nat) (s : List Nat) :
    swapN (xs.length+1) (r::(xs++d::s)) = some (d::(xs++r::s)) := by
  have aux : nth? (xs++d::s) xs.length = some d ∧ setN (xs++d::s) xs.length r = xs++r::s := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih => simp [nth?,setN,ih]
  simp [swapN,aux]

-- A calldata window follows the dense words at its original offset.
-- A masked runtime length can use either literal operand as its bound.
def sliceLimit (g : List Node) (i : Nat) : Option Nat :=
  match nodeAt g i with
  | some (.num n) => some n
  | some (.op .and [a,b]) =>
    if a < i ∧ b < i then
      match nodeAt g a, nodeAt g b with
      | some (.num n), _ | _, some (.num n) => some n
      | _, _ => none
    else none
  | _ => none

theorem sliceLimit_sound {i n : Nat} (h : sliceLimit g i = some n) :
    den μ cd L env g i ≤ n := by
  unfold sliceLimit at h
  split at h
  · rename_i k hk
    rw [den_num μ cd L env g hk, Option.some.inj h]
    exact Nat.le_refl _
  · rename_i a b hop
    split at h
    · rename_i ha
      rw [den_op μ cd L env g hop ⟨ha.1,ha.2,trivial⟩]
      simp only [List.map,Op.eval]
      split at h
      · rename_i k hk
        rw [den_num μ cd L env g hk,Option.some.inj h]
        exact Nat.and_le_left
      · rename_i k hk _
        rw [den_num μ cd L env g hk,Option.some.inj h]
        exact Nat.and_le_right
      · contradiction
    · contradiction
  · contradiction

def coveredPart (g : List Node) (low high i : Nat) : Part → Bool
  | .data x y =>
    match nodeAt g x, sliceLimit g y with
    | some (.num o), some n => decide (x < i ∧ y < i ∧ low ≤ o ∧ o+n ≤ high)
    | _,_ => false
  | _ => true

def covered (g : List Node) (low high : Nat) : Nat → List Node → Bool
  | _, [] => true
  | i, n::ns =>
    (match n with
      | .pre _ _ ps _ | .hashOf ps => ps.all (coveredPart g low high i)
      | _ => closed n) && covered g low high (i+1) ns

theorem windowEval {a b : Call} (ch : a.chain = b.chain) (L : Loops) (e : Env)
    {low high : Nat} (ok : covered g low high 0 g = true)
    (same : ∀ k, low ≤ k → k < high → a.data k % 256 = b.data k % 256) :
    eval μ a L e g = eval μ b L e g := by
  suffices ∀ ns xs ys, covered g low high (List.length xs) ns = true →
      evalFrom μ a L e ns xs ys = eval μ a L e g →
      evalFrom μ a L e ns xs ys = evalFrom μ b L e ns xs ys from this g [] [] ok rfl
  intro ns
  induction ns with
  | nil => intros; rfl
  | cons n ns ih =>
    intro xs ys check eq
    simp only [covered,Bool.and_eq_true] at check
    have lit {i v} (hi : i < xs.length) (hv : nodeAt g i = some (.num v)) : nth xs i = v := by
      rw [← evalFrom_prefix μ a L e (n::ns) xs ys i hi,eq]
      exact den_num _ _ _ _ _ hv
    have parts (ps : List Part) (hp : ps.all (coveredPart g low high xs.length) = true) :
        ps.flatMap (partBytes a xs ys) = ps.flatMap (partBytes b xs ys) := by
      induction ps with
      | nil => rfl
      | cons p ps tail =>
        simp only [List.all_cons,Bool.and_eq_true] at hp
        rw [List.flatMap_cons,List.flatMap_cons,tail hp.2]
        congr 1
        have good := hp.1
        cases p with
        | data x y =>
          simp only [coveredPart] at good
          split at good
          · rename_i o l ho hl
            obtain ⟨hx,hy,hlo,hhi⟩ := of_decide_eq_true good
            have bound : nth xs y ≤ l := by
              rw [← evalFrom_prefix μ a L e (n::ns) xs ys y hy,eq]
              exact sliceLimit_sound hl
            rw [partBytes,partBytes,lit hx ho]
            exact bytesAt_congr _ _ _ (fun i hi => same _ (by omega) (by omega))
          · contradiction
        | _ => rfl
    have hn : evalNode μ a L e xs ys n = evalNode μ b L e xs ys n := by
      have good := check.1
      cases n <;> simp only [closed] at good <;> first
        | contradiction
        | rfl
        | simp only [evalNode,parts _ good,samePre ch,ch]
        | simp only [evalNode,Call.hashWords,Call.hashParts,ch]
    rw [evalFrom,evalFrom,← hn]
    exact ih _ _ (by simpa using check.2) eq

def extendData (o words : Nat) : List Instr :=
  if words = 0 then [] else [.push (32*words),.push o,.dup 3,.push o,.add,.cdcopy]

theorem extendBlock (code : List Nat) (s : List Nat) (d o w : Nat) (m : Nat → Nat)
    (h : d+o < W) : Block cd code (extendData o w) (d::s) m (d::s)
      (copyData cd.data o (d+o) (32*w) m) := by
  unfold extendData
  split
  · subst w
    rw [show copyData cd.data o (d+o) (32*0) m = m by funext i; simp [copyData]; omega]
    exact .nil
  · exact .cons (t := (32*w)::d::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := o::(32*w)::d::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := d::o::(32*w)::d::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := o::d::o::(32*w)::d::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := (d+o)::o::(32*w)::d::s) (n := m) (fun _ _ => by simp [execI,Nat.add_comm o d,Nat.mod_eq_of_lt h]) <|
      .cons (fun _ _ => rfl) .nil

def sendArr (a : Satellite) (w : Nat) : List Instr :=
  [.jumpdest,.swap (a.inputs+1),.push a.id,.swap 1] ++ (writesAt 0 (a.inputs+1) ++ extendData (32*(a.inputs+1)) w) ++
  [.push (32*a.outputs),.dup 2,.push (32*(a.inputs+w+1)),.dup 4,.push a.addr,.push 0,.not]

def varSlots (c : Ctx) : Nat → Nat → List Tag → Bool
  | _, 0, [] => true
  | i, k+1, .is x::ts => decide (c.node x = some (.wvar i)) && varSlots c (i+1) k ts
  | _, _, _ => false

variable {L : Loops} {env : Env}

theorem varSlots_iff (hc : CtxOk g c) {ts : List Tag} {i k : Nat}
    (ok : varSlots c i k ts = true) (rest : List Tag) (st : List Nat) :
    Rel (TagOk μ cd L env g) (ts ++ rest) st ↔
      ∃ below, st = (List.range' i k).map env.word ++ below ∧
        (∀ x ∈ (List.range' i k).map env.word, x < W) ∧ Rel (TagOk μ cd L env g) rest below := by
  induction k generalizing i ts st with
  | zero =>
    cases ts <;> simp_all [varSlots]
  | succ k ih =>
    match ts with
    | [] => contradiction
    | t::ts =>
      cases t <;> try contradiction
      simp only [varSlots,Bool.and_eq_true,decide_eq_true_eq] at ok
      cases st with
      | nil => simp [Rel,List.range'_succ]
      | cons v vs =>
        simp only [List.cons_append,Rel,TagOk,den_wvar μ cd L env g (ctx_node hc ok.1),
          ih ok.2 vs,List.range'_succ,List.map_cons,List.cons.injEq]
        constructor
        · rintro ⟨⟨rfl,h⟩,b,rfl,w,t⟩
          exact ⟨b,⟨rfl,rfl⟩,by simp only [List.forall_mem_cons]; exact ⟨h,w⟩,t⟩
        · rintro ⟨b,⟨rfl,rfl⟩,w,t⟩
          exact ⟨⟨rfl,w _ (by simp)⟩,b,rfl,fun x hx => w x (by simp [hx]),t⟩

theorem argsRange (args : List Nat) :
    (List.range' 0 args.length).map (nth args) = args := by
  simpa [List.range_eq_range'] using args_eq args []

def matchesOut (μ : Nat) (c : Ctx) : List Tag → List Nat → Bool
  | [], [] => true
  | t::ts, x::xs => exactIs μ c t x && matchesOut μ c ts xs
  | _, _ => false

theorem matchesOut_sound [Modulus μ] (hc : CtxOk g c) {ts xs st}
    (ok : matchesOut μ c ts xs = true) (h : Rel (TagOk μ cd L env g) ts st) :
    st = xs.map (den μ cd L env g) ∧ ∀ x ∈ st, x < W := by
  induction xs generalizing ts st with
  | nil => cases ts <;> cases st <;> simp_all [matchesOut,Rel]
  | cons x xs ih =>
    cases ts <;> cases st <;> try contradiction
    simp only [matchesOut,Bool.and_eq_true] at ok
    obtain ⟨eq,w⟩ := exactIs_sound hc h.1 ok.1
    obtain ⟨e,b⟩ := ih ok.2 h.2
    exact ⟨by rw [eq,e]; rfl,by simp only [List.forall_mem_cons]; exact ⟨w,b⟩⟩

def endpoint (cd : Call) (code ws : List Nat) (m : Machine) : Prop :=
  Reaches cd code m (.returns ws) ∧ Good (.returns ws)

theorem endpointBack (cd : Call) (code ws : List Nat) : Back cd code (endpoint cd code ws) :=
  ⟨fun _ _ h q => ⟨reaches_next h q.1,q.2⟩,
   fun _ _ h q => ⟨(back_reaches cd code _).through _ _ h q.1,q.2⟩⟩

def enterArr (lo k r e : Nat) := [.jumpdest,.push lo] ++ readArgs 32 k ++ [.push r,.push e]

/-- A word endpoint starts with no live regions, but its first allocation
    must start at the cursor passed by the wrapper. -/
theorem frameArr (hc : CtxOk g c) {bs f next lo k e pc j r ts}
    (vars : varSlots c 0 k ts = true)
    (a : trace c (enterArr lo k r e) pc = some j) (b : c.instr j = some (.jump,1))
    (de : c.dest e = true)
    (body : ∀ m, AState μ cd (loopsBelow μ cd bs f)
        (withRegs (laid lo (fun _ => 0)) (wcallEnv (inputs cd k))) g
        ⟨e,.lit r :: (ts ++ [.lit lo]),[Slice.reserve]⟩ m →
        endpoint cd c.code (result μ bs f g next k cd) m) :
    At cd c.code pc (.returns (result μ bs f g next k cd)) := by
  let xs := inputs cd k
  let mem := fun _ : Nat => 0
  have hk : xs.length = k := (readProps cd.data k 32).1
  have read := blockUnder (readBlockArgs (cd := cd) c.code mem k 32) [lo]
  have start : Block cd c.code (enterArr lo k r e) [] mem (e::r::(xs++[lo])) mem :=
    (Block.cons (i := .jumpdest) (t := []) (n := mem) (fun _ _ => rfl) <|
      .cons (i := .push lo) (fun _ _ => rfl) read).append <|
      .cons (t := r::(xs++[lo])) (n := mem) (fun _ _ => rfl) <| .cons (fun _ _ => rfl) .nil
  apply start.back hc (endpointBack cd c.code (result μ bs f g next k cd)) a
  apply (endpointBack ..).next _ ⟨e,r::(xs++[lo]),mem⟩ (by simp [step,instr_decode hc b,execI,dest_sound hc de])
  apply body
  have fresh := Slice.seal_ok (u := ⟨0,[],[Slice.reserve]⟩) (by decide +kernel)
    (astart_ok μ cd (loopsBelow μ cd bs f) (withRegs (laid lo (fun _ => 0)) (wcallEnv xs)) g)
  refine ⟨⟨rfl,⟨rfl,?_⟩,fresh.1.2.2⟩,fresh.2⟩
  apply (varSlots_iff hc vars _ _).mpr
  have h : (List.range' 0 k).map (withRegs (laid lo (fun _ => 0)) (wcallEnv xs)).word = xs := by
    rw [← hk]; exact argsRange xs
  rw [h]
  exact ⟨[lo],rfl,(readProps cd.data k 32).2,⟨rfl,trivial⟩⟩

theorem finishArr [Modulus μ] (hc : CtxOk g c) {s : CState} {m next t E}
    (ok : matchesOut μ c s.tags next = true)
    (l : trace c (leave next.length) s.pc = some t) (z : c.instr t = some (.ret,1))
    (hm : AState μ cd L (withRegs E env) g s m) :
    endpoint cd c.code (next.map (den μ cd L env g)) m := by
  rw [← show den μ cd L (withRegs E env) g = den μ cd L env g from
    funext (den_regs μ cd L E env g)]
  obtain ⟨pc,st,mem⟩ := m
  obtain ⟨eq,good⟩ := matchesOut_sound hc ok hm.1.2.1
  change st = _ at eq
  have hp : pc = s.pc := hm.1.1
  subst pc
  rw [← eq]
  have hl : st.length = next.length := by rw [eq,List.length_map]
  obtain ⟨p,block,read,_⟩ := pack (cd := cd) c.code 0 [] st 0 mem good
  rw [hl,List.append_nil] at block
  have fin : Block cd c.code (leave next.length) st mem [0,32*next.length,0] p :=
    (Block.cons (i := .jumpdest) (t := st) (n := mem) (fun _ _ => rfl)
      (.cons (i := .push 0) (fun _ _ => rfl) block)).append <|
        .cons (t := [32*next.length,0]) (n := p) (fun _ _ => rfl) <| .cons (fun _ _ => rfl) .nil
  apply fin.back hc (endpointBack ..) l
  refine ⟨reaches_done ?_,good⟩
  rw [hl] at read
  simp [step,instr_decode hc z,execI,read]

theorem tagOutputs (xs : List Nat) (good : ∀ x ∈ xs.map (den μ cd L env g), x < W) :
    Rel (TagOk μ cd L env g) (xs.map Tag.is) (xs.map (den μ cd L env g)) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.map_cons,List.forall_mem_cons] at good
    exact ⟨⟨rfl,good.1⟩,ih good.2⟩

/-- The physical last argument is GenArr's reserved tail. All tags in
    the borrowed memory view survive, including hidden caller regions. -/
theorem stubArr (hc : CtxOk g c) {next : List Nat} {w bs f addr code pc j ok t e r lo region}
    {args : List Nat} {E : Env} {ts rest : List Tag} {cursor : Tag} {view : List Seg}
    {m : Machine} {Q : Machine → Prop}
    (back : Back cd c.code Q)
    (checked : satelliteOk ⟨addr,code,f,args.length+w,next.length⟩ ⟨addr,code,f,args.length+w,next.length⟩ = true)
    (pin : cd.chain.codeAt addr = code)
    (pureBody : covered g (32*(args.length+1)) (32*(args.length+w+1)) 0 g = true) (pureBelow : safeBelow bs f g = true)
    (remote : ∀ input : Call, input.chain = cd.chain → input 0 = f →
      At input code 0 (.returns (result μ bs f g next args.length input)))
    (vars : varSlots c 0 args.length ts = true)
    (safe : Slice.scratch view cursor region lo = true)
    (small : args.length < 16 ∧ next.length ≤ 16 ∧ w ≤ 2047)
    (a : trace c (sendArr ⟨addr,code,f,args.length,next.length⟩ w) e = some pc)
    (b : c.instr pc = some (.staticcall,1))
    (jump : trace c [.push ok] (pc+1) = some j) (cond : c.instr j = some (.jumpi,1))
    (_fail : trace c [.push 0,.push 0,.revert] (j+1) = some ok)
    (dest : c.dest ok = true) (get : trace c ([.jumpdest] ++ readsAt 0 next.length ++ [.pop]) ok = some t)
    (endOp : c.instr t = some (.jump,1)) (hr : c.dest r = true)
    (hm : AState μ cd (loopsBelow μ cd bs f) (withRegs E (wcallEnv args)) g
        ⟨e,.lit r :: (ts ++ cursor::rest),view⟩ m)
    (kont : ∀ m', AState μ cd (loopsBelow μ cd bs f) (withRegs E (wcallEnv args)) g
        ⟨r,next.map Tag.is ++ rest,view⟩ m' → Q m') : Q m := by
  obtain ⟨start,stack,mem⟩ := m
  have hp : start = e := hm.1.1
  subst start
  cases stack with
  | nil => cases hm.1.2.1
  | cons ret stack =>
    have he : ret = r := hm.1.2.1.1
    subst ret
    obtain ⟨tail,eq,words,hrest⟩ := (varSlots_iff hc vars _ _).mp hm.1.2.1.2
    change stack = (List.range' 0 args.length).map (nth args) ++ tail at eq
    change ∀ x ∈ (List.range' 0 args.length).map (nth args), x < W at words
    rw [argsRange] at eq words
    subst stack
    cases tail with
    | nil => cases hrest
    | cons d below =>
      have hd := (Slice.location hm.2 hrest.1 safe).2.1
      have hf : f < W := by
        simp only [satelliteOk,Bool.and_eq_true,decide_eq_true_eq] at checked
        exact checked.2.2.2
      have all : ∀ x ∈ f::args, x < W := by rw [List.forall_mem_cons]; exact ⟨hf,words⟩
      obtain ⟨u,put,read,away⟩ := writeBlock (cd := cd) c.code (f::args) [] d 0 mem all
        (by rw [List.length_cons]; omega)
      rw [List.length_cons] at read away
      let o := 32*(args.length+1)
      let m := copyData cd.data o (d+o) (32*w) u
      let input := satelliteInput cd m d (32*(args.length+w+1))
      have window : ∀ k, o ≤ k → k < 32*(args.length+w+1) → input.data k % 256 = cd.data k % 256 := by
        intro k hk h
        have add : o+(d+k-(d+o)) = k := by omega
        simp only [input,satelliteInput,ite_eq_left h,m,copyData,
          ite_eq_left (show d+o ≤ d+k ∧ d+k < d+o+32*w by constructor <;> omega), add,Nat.mod_mod]
      have same : readWords input.data 0 (args.length+1) = f::args := by
        refine Eq.trans (read_congr _ _ _ ?_) read
        intro i h
        simp only [input,satelliteInput,Nat.zero_add,Nat.add_zero,ite_eq_left (show i < 32*(args.length+w+1) by omega),
          m,copyData,ite_eq_right (show ¬(d+o ≤ d+i ∧ d+i < d+o+32*w) by omega),Nat.mod_mod]
      rw [readWords,List.cons.injEq] at same
      let ws := next.map (den μ cd (loopsBelow μ cd bs f) (withRegs E (wcallEnv args)) g)
      have hl : ws.length = next.length := List.length_map _
      have res : result μ bs f g next args.length input = ws := by
        have ch : input.chain = cd.chain := rfl
        unfold result inputs ws wapplied
        simp only [same.2]
        congr 1
        funext x
        rw [den_regs,den,den,sameBelow ch pureBelow _,windowEval ch _ _ pureBody window]
      have run := remote input rfl same.1
      rw [res] at run
      have good : ∀ x ∈ ws, x < W := run.2
      let p := copyBytes (wordsBytes ws) d (32*next.length) m
      obtain ⟨memOk,regs⟩ := Slice.memory (m := p) hm.2 hm.1.2.2 hrest.1 safe (by
        intro i hi
        simp only [p,copyBytes,ite_eq_right (by omega : ¬(d ≤ i ∧ i < d + min (32*next.length) (wordsBytes ws).length))]
        have big : 2^32 < W := by decide
        unfold m
        rw [copyData,ite_eq_right (show ¬(d+o ≤ i ∧ i < d+o+32*w) by omega)]
        exact away i (by omega))
      apply back.through _ ⟨r,ws++below,p⟩ _ (kont _ ⟨⟨rfl,rel_append _ _ (tagOutputs next good) hrest.2,memOk⟩,regs⟩)
      intro extra out tail
      let s := below ++ extra
      have packAll : Block cd c.code (writesAt 0 (args.length+1) ++ extendData o w) (d::((f::args)++r::s)) mem (d::r::s) m := by
        apply Block.append (t := d::r::s) (n := u)
        · simpa using blockUnder put (r::s)
        · exact extendBlock _ _ _ _ _ _ (by omega)
      let n := 32*next.length
      let l := 32*(args.length+w+1)
      have start : Block cd c.code (sendArr ⟨addr,code,f,args.length,next.length⟩ w) (r::(args++d::s)) mem
          ((W-1)::addr::d::l::d::n::d::r::s) m :=
        (Block.cons (i := .jumpdest) (t := r::(args++d::s)) (n := mem) (fun _ _ => rfl) <|
         .cons (i := .swap (args.length+1)) (t := d::(args++r::s)) (n := mem)
            (fun _ _ => by simp only [execI,cursorSwap]) <|
         .cons (i := .push f) (t := f::d::(args++r::s)) (n := mem) (fun _ _ => rfl) <|
         .cons (i := .swap 1) (fun _ _ => rfl) packAll).append <|
          .cons (t := n::d::r::s) (n := m) (fun _ _ => rfl) <|
          .cons (t := d::n::d::r::s) (n := m) (fun _ _ => rfl) <|
          .cons (t := l::d::n::d::r::s) (n := m) (fun _ _ => rfl) <|
          .cons (t := d::l::d::n::d::r::s) (n := m) (fun _ _ => rfl) <|
          .cons (t := addr::d::l::d::n::d::r::s) (n := m) (fun _ _ => rfl) <|
          .cons (t := 0::addr::d::l::d::n::d::r::s) (n := m) (fun _ _ => rfl) <|
          .cons (fun _ _ => rfl) .nil
      simp only [List.append_assoc,List.cons_append] at tail ⊢
      apply start.back hc (back_reaches ..) a
      apply satellite_sound checked pin (instr_decode hc b) same.1 (fun _ _ h => h.symm ▸ run.1) hl
      have push : Block cd c.code [.push ok] (1::d::r::s) p (ok::1::d::r::s) p := .cons (fun _ _ => rfl) .nil
      apply push.back hc (back_reaches ..) jump
      apply reaches_next (m' := ⟨ok,d::r::s,p⟩) (by simp [step,instr_decode hc cond,execI,dest_sound hc dest])
      have final := readBlock (cd := cd) c.code d r s p next.length 0 (by omega)
      have readOut : readWords p (d+0) next.length = ws := by simpa [p,hl] using copied cd ws m d good
      rw [readOut] at final
      have finish := (Block.cons (i := .jumpdest) (t := d::r::s) (n := p) (fun _ _ => rfl) final).append
        (Block.cons (i := .pop) (t := r::(ws++s)) (n := p) (fun _ _ => rfl) .nil)
      apply finish.back hc (back_reaches ..) get
      exact reaches_next (by simp [step,instr_decode hc endOp,execI,dest_sound hc hr,s]) tail
end Adder.Kernel.Dense

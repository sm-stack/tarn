/- Dense word frames. The stubs and dispatcher are checked against the
   instruction table, just like the ordinary local function body. -/
import Adder.Rom
import Adder.Call

namespace Adder.Kernel.Dense
open Rom

variable {cd : Call} {c : Ctx} {g : List Node} {μ : Nat}

def closed : Node → Bool
  | .input .. | .word .. | .read .. | .size | .value | .acopy .. | .pre .. | .hashOf .. => false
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
      cases n <;> simp only [closed] at good <;> first | contradiction | rfl | simp only [evalNode,Call.hashWords,Call.hashParts,h]
    rw [evalFrom, evalFrom, hn, ih ok.2]

def closedBelow (bs : List Body) : Nat → Bool
  | 0 => true
  | n+1 => closedBelow bs n && ((bodyAt bs n).map (fun b => b.nodes.all closed)).getD true

theorem sameLoops {a b : Call} (h : a.chain = b.chain) (bs : List Body) (n : Nat)
    (ok : closedBelow bs n = true) : loopsBelow μ a bs n = loopsBelow μ b bs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [closedBelow,Bool.and_eq_true] at ok
    rw [loopsBelow,loopsBelow,ih ok.1]
    cases ht : bodyAt bs n with
    | none => rfl
    | some B =>
      have hc : B.nodes.all closed = true := by simpa [ht] using ok.2
      let L := loopsBelow μ b bs n
      have ht : turns μ a L B = turns μ b L B := by
        funext r σ
        induction r generalizing σ with
        | zero => rfl
        | succ r ih =>
          have he : turn μ a L B (r+1) σ = turn μ b L B (r+1) σ := by
            unfold turn
            rw [sameEval h L _ hc]
          rw [turns,turns,he]
          split <;> first | rfl | apply ih
      have ha : applied μ a L B = applied μ b L B := by
        funext args
        unfold applied
        rw [sameEval h L _ hc]
      simp only [L] at ht ha
      simp only [ht,ha]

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
  rw [← hb,copyBytes,bytesAt_length, Nat.min_self, if_pos (And.intro (Nat.le_add_right o i) (Nat.add_lt_add_left hi o)),Nat.add_sub_cancel_left,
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
    (pureBody : body.all closed = true) (pureBelow : closedBelow bs f = true)
    (remote : ∀ input : Call, input 0 = id →
      At input code 0 (.returns (result μ bs f body next k input)))
    (a : trace c (send ⟨addr,code,id,k,next.length⟩ o) e = some pc)
    (b : c.instr pc = some (.staticcall,1))
    (jump : trace c [.push ok] (pc+1) = some j) (cond : c.instr j = some (.jumpi,1))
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
    simp only [same.2,sameLoops ch bs f pureBelow,sameEval ch _ _ pureBody]
  have run := remote input same.1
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
    simp only [p,copyBytes,if_neg (by omega : ¬(o ≤ i ∧ i < o + min (32*next.length) (wordsBytes ws).length))]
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

end Adder.Kernel.Dense

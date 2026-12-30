/- EXTCODECOPY of whole words in generated code. The words come from the
   code that `codeAt` gives or, where it gives none, from one answer about
   the account, and the rule covers both with the same instructions. All
   other knowledge of memory is given up. No span holds this instruction
   (`localOp`). The bytes are bytes: nothing says that a call runs them. -/
import Tarn.Tx.Loop
import Tarn.Tx.Calls

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame segment)

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- Words `i` to `i+n-1`. -/
def pick (f : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, i => f i :: pick f n (i+1)

def atWords (a : Nat) : List Nat → List Seg
  | [] => []
  | r::rs => Seg.word a (.is r) :: atWords (a+32) rs

/-- The words go to a literal address and become words `js`. -/
def codeCopy (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (a off : Nat) (js : List Nat) :
    Option CState :=
  match s.tags with
  | x :: .lit dst :: o :: .lit len :: ts =>
    if (opcode code s.pc = some (ofStock .extcodecopy,s.pc+1) ∧ operands g w [x,o] [a,off] = true ∧
        len = 32 * js.length ∧ js.Nodup) ∧
        (js.all fun j => decide ((bare w.low).node (w.atN j) = some (.wvar j)) &&
          fresh w.low j (w.atN j) ts) = true then
      some ⟨s.pc+1,ts,atWords dst (js.map w.atN)⟩
    else none
  | _ => none

theorem rebinds {g cd ts} : ∀ {e st} js xs, (∀ j ∈ js, ∃ r, fresh g j r ts = true) →
    Stack g cd e ts st → Stack g cd (assign e js xs) ts st
  | _, _, [], _, _, h => h
  | _, _, _::_, [], _, h => h
  | _, _, j::js, x::xs, fr, h => by
    obtain ⟨r,hr⟩ := fr j (List.mem_cons_self ..)
    exact rebinds js xs (fun k hk => fr k (List.mem_cons_of_mem _ hk)) (rebind hr x h)

theorem heldOver {g cd e mem ws} (base : Holding g cd e ws mem) : ∀ (rs : List Nat) (a : Nat),
    (∀ i r, rs[i]? = some r → loadWord mem (a+32*i) = value g cd e r) →
    MemOk P cd.toCall Kernel.noLoops e g (atWords a rs ++ ws) mem
  | [], _, _ => base
  | r::rs, a, h => fun asm ha => by
    have lt := loadWord_lt mem a
    have eq := h 0 r rfl
    rw [Nat.mul_zero,Nat.add_zero] at eq
    refine holds_here (w := Seg.word a _) (a := a) rfl ⟨eq,lt⟩ (fun k h1 h2 => ?_) (fun _ _ => rfl) (fun _ _ => lt)
      (heldOver base rs (a+32) (fun i q hq => ?_) asm ha)
    · have h2 : k < a + 32 := h2
      rw [Nat.zero_add,getD_loadWord _ a (by omega : k - a < 32),Nat.add_sub_cancel' h1]
    · have := h (i+1) q hq
      rwa [show a+32*(i+1) = a+32+32*i by omega] at this

private theorem held {g cd e mem} (rs : List Nat) (a : Nat)
    (h : ∀ i r, rs[i]? = some r → loadWord mem (a+32*i) = value g cd e r) :
    MemOk P cd.toCall Kernel.noLoops e g (atWords a rs) mem := by
  rw [← List.append_nil (atWords _ _)]
  exact heldOver (memOk_nil' _) rs a h

theorem picked (f : Nat → Nat) : ∀ n i k, k < n → (pick f n i)[k]? = some (f (i+k))
  | 0, _, _, h => by omega
  | n+1, i, 0, _ => rfl
  | n+1, i, k+1, h => by
    rw [pick,List.getElem?_cons_succ,picked f n (i+1) k (by omega)]
    congr 2; omega

theorem pick_size (f : Nat → Nat) : ∀ n i, (pick f n i).length = n
  | 0, _ => rfl
  | n+1, i => congrArg Nat.succ (pick_size f n (i+1))

theorem pick_mem {f : Nat → Nat} {x} : ∀ {n i}, x ∈ pick f n i → ∃ k, x = f k
  | n+1, i, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨i,rfl⟩
    · exact pick_mem h

private theorem copied (bs : List Nat) (off dst n i : Nat) (mem : Nat → Nat) (h : i < n) :
    loadWord (copyCode bs off dst (32*n) mem) (dst+32*i) = codeWord bs off i := by
  unfold codeWord loadWord
  rw [bytesAt_congr 32 (dst+32*i) (off+32*i)]
  intro k hk
  simp only [copyCode]
  rw [ite_eq_left ⟨by omega,by omega⟩,Nat.mod_mod]
  congr 2; omega

theorem zipped {js ws : List Nat} {i j x : Nat} (h : js[i]? = some j) (k : ws[i]? = some x) :
    (j,x) ∈ js.zip ws :=
  List.mem_of_getElem? (i := i) (by rw [List.getElem?_zip_eq_some]; exact ⟨h,k⟩)

theorem codeCopy_ok {z g w code cd} {ex : Extra} {s a off js t k} (v : Valid g w)
    (h : codeCopy g w code s a off js = some t) (next : Resume w.low code cd ex t (Reach js z) k) :
    Resume w.low code cd ex s z fun e own =>
      withCode cd (value g cd e a) own fun bs =>
        k (assign e js (pick (codeWord bs (value g cd e off)) js.length 0)) own := by
  intro e own m hz he hm
  simp only [codeCopy,opcode_eq] at h
  split at h <;> try contradiction
  rename_i x dst o len ts tags
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨dec,args,rfl,nd⟩,named⟩ := ok
  replace dec := ex.fetch dec
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨a',_,eq,hx,h1⟩ := rel_cons stack
  obtain ⟨_,_,rfl,hd,h2⟩ := rel_cons h1
  obtain ⟨o',_,rfl,ho,h3⟩ := rel_cons h2
  obtain ⟨_,r,rfl,hl,h4⟩ := rel_cons h3
  cases hd; cases hl
  obtain ⟨_,vals,_⟩ := pop v args he (st := [a',o']) ⟨hx,ho,trivial⟩
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at vals
  obtain ⟨rfl,rfl,_⟩ := vals
  have name {j} (hj : j ∈ js) : (bare w.low).node (w.atN j) = some (.wvar j) ∧
      fresh w.low j (w.atN j) ts = true := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp named j hj
  have go (bs : List Nat) : From cd (ex.full code)
      (frame ⟨s.pc+1,r,copyCode bs (value g cd e off) dst (32*js.length) m.mem⟩ own ex.ret)
      (k (assign e js (pick (codeWord bs (value g cd e off)) js.length 0)) own) := by
    have lt : Bounded (assign e js (pick (codeWord bs (value g cd e off)) js.length 0)) :=
      assign_lt _ _ he fun x hx => by obtain ⟨_,rfl⟩ := pick_mem hx; exact codeWord_lt _ _ _
    refine next _ _ ⟨s.pc+1,r,_⟩ ⟨e,hz,same_assign e js _⟩ lt ⟨rfl,rebinds js _ (fun j hj => ⟨_,(name hj).2⟩) h4,
      held _ _ fun i q hq => ?_⟩
    rw [List.getElem?_map] at hq
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hq
    have small : i < js.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [copied _ _ _ _ _ _ small]
    have val := assigned e js _ nd (pick_size _ _ _).symm (j,codeWord bs (value g cd e off) i)
      (zipped hj (by rw [picked _ _ _ _ small,Nat.zero_add]))
    rw [show value w.low cd _ (w.atN j) = _ from
      Kernel.den_wvar _ _ _ _ _ (ctx_node v.low (name (List.mem_of_getElem? hj)).1)]
    exact val.symm
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only at eq
  subst eq
  dsimp only [withCode]
  split
  · rename_i none
    rw [From]
    replace none := List.isEmpty_iff.mp none
    exact ⟨1,_,by simp only [segment,EVM.step,frame,dec,ofStock,EVM.execute,none]; rfl,go⟩
  · rename_i some_
    refine onward (m' := frame ⟨s.pc+1,r,copyCode (cd.chain.codeAt (value g cd e a % 2^160)) (value g cd e off) dst
      (32*js.length) mem⟩ own ex.ret) ?_ (go _)
    simp only [EVM.step,frame,dec,ofStock,EVM.execute]
    cases known : cd.chain.codeAt (value g cd e a % 2^160) with
    | nil => exact absurd (List.isEmpty_iff.mpr known) some_
    | cons => rfl

end Tarn.Tx.DAG

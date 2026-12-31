/- What makes a method one that a facet can have (Split), as passes over its
   steps:

   - `tame`: no way ends in SELFDESTRUCT, and none returns one byte, which is
     how a facet tells of a revert with no data (Marking). Words are 32 bytes
     each. A method that returns all of a reply can return any number of bytes,
     so it is not tame.
   - `free`: nothing is read of the words or the image after the code.
   - `ofRouter`: a read of an immutable word, from the end of the router's code
     with EXTCODECOPY. A facet runs on the router's account and has a code of
     its own, which CODECOPY would read.

   Proofs and what they are about, in no statement. -/
import Tarn.Tx.Asking
import Tarn.Tx.Marking

namespace Tarn.Tx.DAG
open Kernel
open Tarn.Tx.DAG.Asking (Moves)

/-! ### Ways that end as a facet may end -/

/-- What an instruction does that takes bytes with the words `l` before them. -/
def Out.tame (l : Lead) : Out → Bool
  | .ret => !l.xs.isEmpty
  | _ => true

def Grow.tame : Grow → Bool
  | .relay ok => !ok
  | .fork _ a b | .loop _ _ _ a b => a.tame && b.tame
  | .built _ _ _ b l o p => b.tame && o.tame l.lead && p.tame
  | .take l _ o p => o.tame l.lead && p.tame
  | .require _ _ p | .read _ _ p | .look _ _ p | .said _ _ p | .write _ _ _ p | .put _ _ p | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p
  | .reply _ _ _ _ p | .clear _ p => p.tame
  | .done _ | .next _ _ | .leave _ _ => true

def Flow.tame : Flow → Bool
  | .destroys _ => false
  | .relay ok => !ok
  | .branch _ a b p => a.tame && b.tame && p.tame
  | .choose _ a b | .loop _ a b => a.tame && b.tame
  | .built _ _ b l o p => b.tame && o.tame l && p.tame
  | .require _ _ p | .read _ _ p | .write _ _ _ p | .log _ _ p | .method p | .arg _ _ p | .closed _ _ _ p | .ask _ _ _ p | .look _ _ p
  | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .alias _ _ p => p.tame
  | .deploy _ => false
  | .pass | .buffer _ _ | .finish _ | .revert _ | .next _ _ => true

private theorem output_fine {bs : List Nat} (h : bs.length ≠ 1) (s : Own) : Fine (output bs s) := by
  unfold output; split
  · trivial
  · exact h

private theorem ask_fine {cd : TxCall} {v : Nat → Nat} {s : Own} {input : List Nat} {k : List Nat → Nat → Own → Run} :
    ∀ (q : Ask), (∀ d a s, Fine (k d a s)) → Fine (q.eval cd v s input k)
  | .call .., h => by
    simp only [Ask.eval]
    split
    · trivial
    · exact fun r => by cases r <;> exact h _ _ _
  | .callcode .., h | .delegate .., h => fun r => by cases r <;> exact h _ _ _
  | .static .., h => fun r => h _ _ _

private theorem look_fine {v : Nat → Nat} {s : Own} {k : Nat → Run} (q : Look) (h : ∀ n, Fine (k n)) : Fine (q.eval v s k) := by
  cases q <;> exact fun n => h _

private theorem code_fine {cd : TxCall} {a : Nat} {s : Own} {k : List Nat → Run} (h : ∀ bs, Fine (k bs)) : Fine (withCode cd a s k) := by
  unfold withCode
  split
  · exact h
  · exact h _

private theorem creates_fine {cd : TxCall} {s : Own} {x : Nat} {salt : Option Nat} {init : List Nat} {k : List Nat → Nat → Own → Run}
    (h : ∀ d a s, Fine (k d a s)) : Fine (creates cd s x salt init k) := by
  unfold creates
  split
  · trivial
  · exact fun r => by cases r <;> exact h _ _ _

private theorem Lead.long {l : Lead} (h : l.xs.isEmpty = false) (v : Nat → Nat) (more : List Nat) : (l.bytes v ++ more).length ≠ 1 := by
  obtain ⟨sel,xs⟩ := l
  cases xs with
  | nil => cases h
  | cons x xs =>
    -- An audit replays by module where no two make the same equation.
    have is (s ws) : callData s ws = bytesOf 4 s ++ wordsBytes ws := rfl
    cases sel <;> simp only [Lead.bytes,is,List.length_append,wordsBytes_length,List.length_map,List.length_cons] <;> omega

private theorem Out.fine {v cd} {ex : Extra} {l : Lead} {bs : Kernel.Env → List Nat} {k : List Nat → Tail} (o : Out) (t : o.tame l = true)
    (h : ∀ d e s, Fine (k d e s)) (e : Kernel.Env) (s : Own) : Fine (o.eval v cd ex (fun e => l.bytes (v e) ++ bs e) k e s) := by
  cases o with
  | ret => exact output_fine (Lead.long (by simpa [Out.tame] using t) _ _) _
  | revert => trivial
  | log ts => simp only [Out.eval]; split
              · trivial
              · exact h _ _ _
  | hash j => exact h _ _ _
  | ask q j => exact ask_fine q fun _ _ _ => h _ _ _
  | close => exact h _ _ _

private theorem grow_fine {turn : Nat → List Nat → List Nat → (Nat → List Nat) → (List Nat → List Nat → (Nat → List Nat) → Own → Run) → Own → Run}
    {fin : List Nat → List Nat → (Nat → List Nat) → Own → Run} {n : Nat}
    (ht : ∀ m xs bs us k, (∀ xs bs us s, Fine (k xs bs us s)) → ∀ s, Fine (turn m xs bs us k s)) (hf : ∀ xs bs us s, Fine (fin xs bs us s)) :
    ∀ r xs bs us s, Fine (grow turn fin n r xs bs us s)
  | 0,xs,bs,us,s => hf xs bs us s
  | r+1,xs,bs,us,s => ht _ xs bs us _ (grow_fine ht hf r) s
private theorem Grow.fine {v cd} : ∀ (p : Grow) (ex : Extra) (o k : Tail), p.tame = true → (∀ e s, Fine (o e s)) → (∀ e s, Fine (k e s)) →
    ∀ e s, Fine (p.run v cd ex o k e s)
  | .done _,_,_,_,_,_,hk,e,s => hk e s
  | .next _ _,_,_,_,_,_,hk,e,s => hk _ s
  | .leave _ _,_,_,_,_,ho,_,e,s => ho _ s
  | .relay ok,_,_,_,t,_,_,e,s => by cases ok <;> first | trivial | cases t
  | .read _ _ p,ex,o,k,t,ho,hk,e,s | .put _ _ p,ex,o,k,t,ho,hk,e,s | .under _ _ p,ex,o,k,t,ho,hk,e,s | .bytes _ _ _ _ p,ex,o,k,t,ho,hk,e,s
  | .peek _ _ _ _ _ p,ex,o,k,t,ho,hk,e,s | .poke _ _ _ _ _ p,ex,o,k,t,ho,hk,e,s
  | .raw _ _ _ p,ex,o,k,t,ho,hk,e,s | .part _ _ _ _ p,ex,o,k,t,ho,hk,e,s | .clear _ p,ex,o,k,t,ho,hk,e,s =>
    fine p ex o k t ho hk _ s
  | .look q _ p,ex,o,k,t,ho,hk,e,s => look_fine q fun _ => fine p ex o k t ho hk _ s
  | .said _ _ p,ex,o,k,t,ho,hk,e,s | .reply _ _ _ _ p,ex,o,k,t,ho,hk,e,s => by
    simp only [Grow.run]
    split
    · exact fine p ex o k t ho hk _ s
    · trivial
  | .write _ _ _ p,ex,o,k,t,ho,hk,e,s | .require _ _ p,ex,o,k,t,ho,hk,e,s => by
    simp only [Grow.run]
    split
    · trivial
    · exact fine p ex o k t ho hk e _
  | .fork _ a b,ex,o,k,t,ho,hk,e,s => by
    simp only [Grow.tame,Bool.and_eq_true] at t
    simp only [Grow.run]
    split
    · exact fine b ex o k t.2 ho hk e s
    · exact fine a ex o k t.1 ho hk e s
  | .loop h _ _ a b,ex,o,k,t,ho,hk,e,s => by
    simp only [Grow.tame,Bool.and_eq_true] at t
    exact grow_fine (fun m xs bs us k' hk' s => fine a ex _ _ t.1 (fun _ _ => fine b ex o k t.2 ho hk _ _) (fun _ _ => hk' _ _ _ _) _ s)
      (fun _ _ _ _ => fine b ex o k t.2 ho hk _ _) _ _ _ _ s
  | .take _ _ out p,ex,o,k,t,ho,hk,e,s => by
    simp only [Grow.tame,Bool.and_eq_true] at t
    exact out.fine t.1 (fun d _ _ => fine p {ex with ret := d} o k t.2 ho hk _ _) e s
  | .built _ _ _ b _ out p,ex,o,k,t,ho,hk,e,s => by
    simp only [Grow.tame,Bool.and_eq_true] at t
    exact fine b ex (fun _ _ => .halts) _ t.1.1 (fun _ _ => trivial)
      (fun _ _ => out.fine t.1.2 (fun d _ _ => fine p {ex with ret := d} o k t.2 ho hk _ _) _ _) _ s

private theorem iterate_fine {turn : Nat → List Nat → (List Nat → Own → Run) → Own → Run} {fin : List Nat → Own → Run} {n : Nat}
    (ht : ∀ m xs k, (∀ xs s, Fine (k xs s)) → ∀ s, Fine (turn m xs k s)) (hf : ∀ xs s, Fine (fin xs s)) :
    ∀ r xs s, Fine (iterate turn fin n r xs s)
  | 0,xs,s => hf xs s
  | r+1,xs,s => ht _ xs _ (iterate_fine ht hf r) s

/-- What the end of a turn leads to, whether it leaves its loop or not. -/
private theorem Head.back_fine {h : Head} {out on : List Nat → Own → Run} (ho : ∀ ys s, Fine (out ys s)) (hk : ∀ ys s, Fine (on ys s))
    (e : Kernel.Env) (s : Own) : Fine (h.back out on e s) := by
  unfold Head.back
  cases h.left e
  · exact hk _ s
  · exact ho _ s

theorem Flow.fine {v cd} : ∀ (p : Flow) (ex : Extra) (k : Tail), p.tame = true → (∀ e s, Fine (k e s)) → ∀ e s, Fine (p.eval v cd ex k e s)
  | .pass,_,_,_,hk,e,s | .next _ _,_,_,_,hk,e,s => hk _ s
  | .buffer _ _,_,_,_,_,_,_ | .finish _,_,_,_,_,_,_ => trivial
  | .revert _,_,_,_,_,_,_ => trivial
  | .deploy _,_,_,t,_,_,_ => by cases t
  | .relay ok,_,_,t,_,_,_ => by cases ok <;> first | trivial | cases t
  | .read _ _ p,ex,k,t,hk,e,s | .method p,ex,k,t,hk,e,s | .arg _ _ p,ex,k,t,hk,e,s | .alias _ _ p,ex,k,t,hk,e,s =>
    fine p ex k t hk _ s
  | .write _ _ _ p,ex,k,t,hk,e,s | .log _ _ p,ex,k,t,hk,e,s | .reply _ _ p,ex,k,t,hk,e,s => by
    simp only [Flow.eval]
    split <;> first | trivial | exact fine p ex k t hk _ _
  | .require _ d p,ex,k,t,hk,e,s => by
    simp only [Flow.eval]
    split
    · trivial
    · exact fine p ex k t hk e s
  | .branch _ a b p,ex,k,t,hk,e,s => by
    simp only [Flow.tame,Bool.and_eq_true] at t
    simp only [Flow.eval]
    split
    · exact fine b ex _ t.1.2 (fine p ex k t.2 hk) e s
    · exact fine a ex _ t.1.1 (fine p ex k t.2 hk) e s
  | .choose _ a b,ex,k,t,hk,e,s => by
    simp only [Flow.tame,Bool.and_eq_true] at t
    simp only [Flow.eval]
    split
    · exact fine b ex k t.2 hk e s
    · exact fine a ex k t.1 hk e s
  | .closed _ _ _ p,ex,k,t,hk,e,s => by
    simp only [Flow.eval,closedRun,closedCall,recovered]
    repeat' first | split | trivial | exact fine p _ k t hk _ s
  | .ask q _ _ p,ex,k,t,hk,e,s => ask_fine q fun _ _ _ => fine p _ k t hk _ _
  | .look q _ p,ex,k,t,hk,e,s => look_fine q fun _ => fine p ex k t hk _ s
  | .code _ _ _ p,ex,k,t,hk,e,s => code_fine fun _ => fine p ex k t hk _ s
  | .create _ _ _ _ p,ex,k,t,hk,e,s => creates_fine fun _ _ _ => fine p _ k t hk _ _
  | .loop h a p,ex,k,t,hk,e,s => by
    simp only [Flow.tame,Bool.and_eq_true] at t
    have rest := fine (v := v) (cd := cd) p ex k t.2 hk
    exact iterate_fine (fun _ _ _ hk' s => fine a ex _ t.1 (Head.back_fine (fun _ _ => rest _ _) hk') _ s) (fun _ _ => rest _ _) _ _ s
  | .built _ _ b _ o p,ex,k,t,hk,e,s => by
    simp only [Flow.tame,Bool.and_eq_true] at t
    exact Grow.fine b ex (fun _ _ => .halts) _ t.1.1 (fun _ _ => trivial)
      (fun _ _ => o.fine t.1.2 (fun d _ _ => fine p {ex with ret := d} k t.2 hk _ _) _ _) _ s

/-! ### Steps that read nothing after the code -/

def Flow.free : Flow → Bool
  | .arg _ _ _ | .deploy _ => false
  | .create _ _ x _ p => (x matches .plain _) && p.free
  | .branch _ a b p => a.free && b.free && p.free
  | .choose _ a b | .loop _ a b => a.free && b.free
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p | .closed _ _ _ p | .ask _ _ _ p | .look _ _ p
  | .code _ _ _ p | .reply _ _ p | .alias _ _ p | .built _ _ _ _ _ p => p.free
  | _ => true

/-- A buffer reads the last reply alone. -/
private theorem Out.bare {v cd} (ret image args : List Nat) (bs : Kernel.Env → List Nat) (k k' : List Nat → Tail) (o : Out) (h : k = k') :
    o.eval v cd ⟨ret,image,args⟩ bs k = o.eval v cd ⟨ret,[],[]⟩ bs k' := by
  subst h; cases o <;> rfl

private theorem Grow.bare {v cd} (image args : List Nat) : ∀ (p : Grow) (ret : List Nat) (o k : Tail),
    p.run v cd ⟨ret,image,args⟩ o k = p.run v cd ⟨ret,[],[]⟩ o k
  | .done _,_,_,_ | .next _ _,_,_,_ | .leave _ _,_,_,_ | .relay _,_,_,_ => rfl
  | .read q _ p,ret,o,k => by
    funext e s; simp only [Grow.run]
    rw [bare image args p ret o k]
    cases q <;> rfl
  | .write _ _ _ p,ret,o,k | .put _ _ p,ret,o,k | .under _ _ p,ret,o,k | .bytes _ _ _ _ p,ret,o,k | .raw _ _ _ p,ret,o,k | .part _ _ _ _ p,ret,o,k | .clear _ p,ret,o,k
  | .peek _ _ _ _ _ p,ret,o,k | .poke _ _ _ _ _ p,ret,o,k | .look _ _ p,ret,o,k | .said _ _ p,ret,o,k | .reply _ _ _ _ p,ret,o,k | .require _ _ p,ret,o,k => by
    funext e s; simp only [Grow.run]
    rw [bare image args p ret o k]
  | .fork _ a b,ret,o,k => by
    funext e s; simp only [Grow.run]
    rw [bare image args a ret o k,bare image args b ret o k]
  | .loop _ _ _ a b,ret,o,k => by
    simp only [Grow.run]
    rw [bare image args b ret o k,
      show a.run v cd ⟨ret,image,args⟩ = a.run v cd ⟨ret,[],[]⟩ from funext fun o => funext fun k => bare image args a ret o k]
  | .take _ _ out p,ret,o,k => by
    simp only [Grow.run]
    exact out.bare ret image args _ _ _ (funext fun d => bare image args p d o k)
  | .built _ _ _ b _ out p,ret,o,k => by
    funext e s; simp only [Grow.run]
    rw [bare image args b ret _ _]
    refine congrFun (congrFun (congrArg _ (out.bare ret image args _ _ _ ?_)) _) s
    funext d e2
    rw [bare image args p d o k]

theorem Flow.free_eval {v cd} (image args : List Nat) : ∀ (p : Flow) (ret : List Nat) (k : Tail), p.free = true →
    p.eval v cd ⟨ret,image,args⟩ k = p.eval v cd ⟨ret,[],[]⟩ k
  | .pass,_,_,_ | .next _ _,_,_,_ | .buffer _ _,_,_,_ | .finish _,_,_,_ | .relay _,_,_,_ | .revert _,_,_,_ | .destroys _,_,_,_ => rfl
  | .read q _ p,ret,k,h => by
    funext e s; simp only [Flow.eval]
    rw [free_eval image args p ret k h]
    cases q <;> rfl
  | .method p,ret,k,h => free_eval image args p ret k h
  | .alias _ _ p,ret,k,h | .write _ _ _ p,ret,k,h | .log _ _ p,ret,k,h | .reply _ _ p,ret,k,h
  | .require _ _ p,ret,k,h | .look _ _ p,ret,k,h | .code _ _ _ p,ret,k,h => by
    funext e s; simp only [Flow.eval]
    rw [free_eval image args p ret k h]
  | .closed pc xs id p,_,k,h => by
    funext e s
    exact congrArg (fun K : List Nat → Tail => closedRun cd pc (xs.map (v e)) fun d a => K d (bindWord e id a) s)
      (funext fun d => free_eval image args p d k h)
  | .ask q x id p,_,k,h => by
    funext e s
    exact congrArg (fun K : List Nat → Tail => q.eval cd (v e) s (x.bytes cd.toCall (v e)) fun d a s => K d (bindWord e id a) s)
      (funext fun d => free_eval image args p d k h)
  | .create value salt x id p,_,k,h => by
    simp only [Flow.free,Bool.and_eq_true] at h
    funext e s
    cases x with
    | plain x => exact congrArg (fun K : List Nat → Tail => creates cd s (v e value) (salt.map (v e)) (x.bytes cd.toCall (v e))
        fun d a s => K d (bindWord e id a) s) (funext fun d => free_eval image args p d k h.2)
    | image => cases h.1
  | .branch _ a b p,ret,k,h => by
    simp only [Flow.free,Bool.and_eq_true] at h
    funext e s; simp only [Flow.eval]
    rw [free_eval image args p ret k h.2,free_eval image args a ret _ h.1.1,free_eval image args b ret _ h.1.2]
  | .choose _ a b,ret,k,h => by
    simp only [Flow.free,Bool.and_eq_true] at h
    funext e s; simp only [Flow.eval]
    rw [free_eval image args a ret k h.1,free_eval image args b ret k h.2]
  | .loop _ a p,ret,k,h => by
    simp only [Flow.free,Bool.and_eq_true] at h
    simp only [Flow.eval]
    rw [free_eval image args p ret k h.2,
      show a.eval v cd ⟨ret,image,args⟩ = a.eval v cd ⟨ret,[],[]⟩ from funext fun k => free_eval image args a ret k h.1]
  | .built _ _ b _ o p,ret,k,h => by
    funext e s; simp only [Flow.eval,Grow.eval]
    rw [b.bare image args ret _ _]
    refine congrFun (congrFun (congrArg _ (o.bare ret image args _ _ _ ?_)) _) s
    funext d e2
    rw [free_eval image args p d k h]

/-! ### Immutable words from the router's code -/

/-- Node `y` of the other entry is none that `f` moves one to. -/
def spare (f : Moves) (y : Nat) : Bool := f.all fun (_,j,n) => !(Nat.ble j y && Nat.blt y (j+n))

/-- The read of word `i` of `n` after the first `base` bytes of the router's
    code. Three nodes stand before the word `j`: where it lies, the account
    and one that no step names. -/
def ofRouter (c : Ctx) (f : Moves) (base n i j : Nat) (p : Flow) : Flow :=
  cond (Nat.ble 3 j && Nat.blt i n && decide (c.node (j-3) = some (.num (base+32*i))) &&
    decide (c.node (j-2) = some (.wvar (j-2))) && spare f (j-2))
    (.read .address (j-2) (.code (j-2) (j-3) [j] p)) (.arg i j p)

private theorem spare_ok {f : Moves} {y : Nat} (h : spare f y = true) (x : Nat) : f.find x ≠ some y := by
  induction f with
  | nil => nofun
  | cons m ms ih =>
    obtain ⟨i,j,n⟩ := m
    simp only [spare,List.all_cons,Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff] at h
    unfold Moves.find
    cases c : Nat.ble i x && Nat.blt x (i+n)
    · exact ih h.2
    · simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at c
      intro e
      cases e
      rcases h.1 with no | no
      · exact absurd (Nat.ble_eq.mpr (Nat.le_add_right j (x-i))) (by rw [no]; decide)
      · exact absurd (Nat.blt_eq.mpr (by omega : j+(x-i) < j+n)) (by rw [no]; decide)

private theorem after_words {front args : List Nat} {i : Nat} :
    codeWord (front ++ args) (front.length+32*i) 0 = wordAt args i := by
  unfold codeWord wordAt
  rw [Nat.mul_zero,Nat.add_zero]
  unfold loadWord
  refine congrArg (beNat · 0) ?_
  have same : ∀ n o, bytesAt (fun k => (front ++ args).getD k 0) (front.length+o) n = bytesAt (fun k => args.getD k 0) o n := by
    intro n
    induction n with
    | zero => intro o; rfl
    | succ n ih =>
      intro o
      rw [bytesAt,bytesAt,Nat.add_assoc,ih (o+1)]
      refine congrArg (· % 256 :: _) ?_
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact same 32 (32*i)

/-- On an account that holds the router's code and then the words, those are
    the words that the source reads. Without words the account can hold any
    code, as a proxy does that enters the router. -/
theorem ofRouter_swaps {g : Nodes} {c : Ctx} (hc : CtxOk g c) {f : Moves} {cd : TxCall} {front args image : List Nat} {n : Nat}
    (own : n ≠ 0 → cd.chain.codeAt (cd.self % 2^160) = front ++ args) (code : front ≠ []) :
    Swaps f (ofRouter c f front.length n) (value g cd) cd image args := by
  intro i j ret A e s q k _ h
  generalize f.at_ j = y
  unfold ofRouter
  cases ok : Nat.ble 3 y && Nat.blt i n && decide (c.node (y-3) = some (.num (front.length+32*i))) &&
    decide (c.node (y-2) = some (.wvar (y-2))) && spare f (y-2)
  · exact ⟨e,h,rfl⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq,Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨_,lt⟩,num⟩,word⟩,free⟩ := ok
  have own := own (Nat.ne_zero_of_lt lt)
  let e2 := bindWord e (y-2) (cd.self % 2^160)
  refine ⟨e2,fun x z eq => ?_,?_⟩
  · have ne : z ≠ y-2 := fun c => spare_ok free x (c ▸ eq)
    simp only [e2,bindWord_eq,_root_.Tarn.Tx.put,ne,ite_false]
    exact h x z eq
  · have self : value g cd e2 (y-2) = cd.self % 2^160 := by
      rw [show value g cd e2 (y-2) = _ from Kernel.den_wvar _ _ _ _ _ (ctx_node hc word)]
      simp [e2,bindWord_eq,_root_.Tarn.Tx.put]
    have off : value g cd e2 (y-3) = front.length+32*i :=
      Kernel.den_num _ _ _ _ _ (ctx_node hc num)
    simp only [cond,Flow.eval,Read.get]
    change withCode cd (value g cd e2 (y-2)) s _ = _
    unfold withCode
    rw [self,Nat.mod_mod,own,ite_eq_right (by cases front with | nil => exact absurd rfl code | cons => exact Bool.false_ne_true)]
    simp only [List.length_cons,List.length_nil,pick,assign]
    rw [show value g cd (bindWord e (y-2) (cd.self % 2^160)) (y-3) = _ from off,after_words]

end Tarn.Tx.DAG

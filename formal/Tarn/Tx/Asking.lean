/- That an entry whose table is asked in another order does what the entry of
   the source does. `tx_dispatch` reads a table in the order it is written in.
   What it costs to find a method is the build's matter: it can ask for some
   methods first and find the others by halves of their selectors.

   `asked` follows both tables side by side. It keeps what the tests before a
   place say of the selector there, so that a method the new table leaves out on
   some way is one that this way excludes. It gives the pairs of arms that
   have to be alike, and `same` checks one of them: the same steps over the
   same nodes, which only stand somewhere else.

   A `fallback` stands once, after a `branch` around the table (`Follows`).

   Which order is proposed is not decided here, and nothing trusts it. The
   last part puts an entry in the order that it is given. -/
import Tarn.Tx.Fuse
import Tarn.Tx.TidyProof
import Tarn.Tx.Follows
import Tarn.Tx.Parts
import Tarn.Tx.Tidying
import Tarn.Tx.NodeText

namespace Tarn.Tx.DAG
open Kernel

/-! ### Nodes that stand somewhere else -/

/-- `(i,j,n)`: the `n` nodes from `i` on are those from `j` on in the other
    entry. Both go up from one part to the next. -/
abbrev Asking.Moves := List (Nat × Nat × Nat)

open Tarn.Tx.DAG.Asking (Moves)

namespace Asking.Moves

def find (x : Nat) : Moves → Option Nat
  | [] => none
  | (i,j,n)::ms => cond (Nat.ble i x && Nat.blt x (i+n)) (some (j+(x-i))) (find x ms)

def rises : Nat → Nat → Moves → Bool
  | _,_,[] => true
  | lo,to,(i,j,n)::ms => Nat.ble lo i && Nat.ble to j && rises (i+n) (j+n) ms

def at_ (f : Moves) (x : Nat) : Nat := (f.find x).getD 0

def like (f : Moves) (x y : Nat) : Bool := match f.find x with
  | some z => Nat.beq z y
  | none => false

def has (f : Moves) (xs : List Nat) : Bool := xs.all fun x => (f.find x).isSome

/-- Node `j` of the other entry is node `i` of this one. -/
def pair (f : Moves) (m : Match) (i j : Nat) : Bool :=
  match m.a.node i,m.b.node j with
  | some (.num v),some (.num w) | some (.word v),some (.word w) => Nat.beq v w
  | some .size,some .size | some .value,some .value => true
  | some (.wvar x),some (.wvar y) => f.like x y
  | some (.read x),some (.read y) => Nat.blt x i && Nat.blt y j && f.like x y
  | some (.keccak xs),some (.keccak ys) => allBelowB i xs && allBelowB j ys && Kernel.all2 f.like xs ys
  | some (.hash xs a),some (.hash ys b) => decide (a = b) && allBelowB i xs && allBelowB j ys && Kernel.all2 f.like xs ys
  | some (.op o xs),some (.op p ys) => decide (o = p) && allBelowB i xs && allBelowB j ys && Kernel.all2 f.like xs ys
  | _,_ => false

def run (f : Moves) (m : Match) (i j : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f.pair m i j && run f m (i+1) (j+1) n

/-- The nodes that `f` moves are the same, and no two of them are one. -/
def ok (f : Moves) (m : Match) : Bool := f.rises 0 0 && f.all fun (i,j,n) => f.run m i j n

/-- What a buffer needs of it. All of `f` is known, so nothing is learned. -/
def pairing (f : Moves) : Pairing Unit where
  a := bare []
  b := bare []
  has _ x := (f.find x).isSome
  at_ _ := f.at_
  learn st _ _ := st
  both st j q := cond (f.has [j] && Nat.beq q (f.at_ j)) (some st) none
  apart _ _ _ := none

/-- All that `p` names is moved. `on` says whether something may follow. -/
def covers (f : Moves) : Bool → Flow → Bool
  | on,.read q j p => f.has (j::q.args) && covers f on p
  | on,.write _ x y p => f.has [x,y] && covers f on p
  | on,.log d ts p => f.has d && f.has ts && covers f on p
  | on,.branch i a b p => f.has [i] && covers f true a && covers f true b && covers f on p
  | on,.require i _ p => f.has [i] && covers f on p
  | on,.choose i a b => f.has [i] && covers f on a && covers f on b
  | on,.method p => covers f on p
  | on,.arg _ j p => f.has [j] && covers f on p
  | on,.closed _ xs j p => f.has (j::xs) && covers f on p
  | on,.ask q x j p => f.has (j::q.args) && f.has x.args && covers f on p
  | on,.look q j p => f.has (j::q.args) && covers f on p
  | on,.code a off js p => f.has (a::off::js) && covers f on p
  | on,.create a salt x j p => f.has (a::j::salt.toList) && f.has x.args && covers f on p
  | on,.reply off j p => f.has [off,j] && covers f on p
  | on,.alias y j p => f.has [y,j] && covers f on p
  | on,.loop h a p => f.has (h.i::h.count::h.js) && f.has h.xs && covers f true a && covers f on p
  | on,.next js ys => on && f.has js && f.has ys
  | on,.pass => on
  | _,.revert x => f.has x.args
  | _,.buffer _ xs | _,.finish xs | _,.deploy xs => f.has xs
  | _,.destroys x => f.has [x]
  | _,.relay _ => true
  | on,.built _ _ s l o p => f.pairing.built (fun _ => covers f on p) s (s.map f.at_) l (l.map f.at_) o (o.map f.at_) ()

end Asking.Moves

/-- `p` with other steps for each read of a word after the code. -/
def Flow.swap (sw : Nat → Nat → Flow → Flow) : Flow → Flow
  | .arg i j p => sw i j (swap sw p)
  | .read q j p => .read q j (swap sw p)
  | .write t x y p => .write t x y (swap sw p)
  | .log d ts p => .log d ts (swap sw p)
  | .branch i a b p => .branch i (swap sw a) (swap sw b) (swap sw p)
  | .require i d p => .require i d (swap sw p)
  | .choose i a b => .choose i (swap sw a) (swap sw b)
  | .method p => .method (swap sw p)
  | .closed pc xs j p => .closed pc xs j (swap sw p)
  | .ask q x j p => .ask q x j (swap sw p)
  | .look q j p => .look q j (swap sw p)
  | .code a off js p => .code a off js (swap sw p)
  | .create a salt x j p => .create a salt x j (swap sw p)
  | .reply off j p => .reply off j (swap sw p)
  | .alias y j p => .alias y j (swap sw p)
  | .loop h a p => .loop h (swap sw a) (swap sw p)
  | .built b i s l o p => .built b i s l o (swap sw p)
  | p => p

theorem Flow.swap_arg (p : Flow) : p.swap .arg = p := by
  induction p <;> simp_all only [Flow.swap]

/-- Two entries that hold the same values, as far as `f` goes. -/
def Agree (f : Moves) (A B : Nat → Nat) : Prop := ∀ x y, f.find x = some y → A x = B y

section moves
variable {f : Moves} {A B : Nat → Nat}

theorem Agree.like (h : Agree f A B) {x y} (e : f.like x y = true) : A x = B y := by
  unfold Moves.like at e
  split at e
  · rename_i z eq; exact Nat.eq_of_beq_eq_true e ▸ h x z eq
  · cases e

private theorem Agree.has (h : Agree f A B) {xs} (e : f.has xs = true) : ∀ x ∈ xs, A x = B (f.at_ x) := by
  intro x mem
  obtain ⟨y,eq⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp e x mem)
  rw [h x y eq,Moves.at_,eq]
  rfl

private theorem Agree.likes (h : ∀ x y, x < i → f.like x y = true → A x = B y) : ∀ {xs ys : List Nat},
    allBelow i xs → Kernel.all2 f.like xs ys = true → xs.map A = ys.map B
  | [],[],_,_ => rfl
  | x::xs,y::ys,l,e => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    rw [List.map_cons,List.map_cons,h x y l.1 a,likes h l.2 b]
  | [],_::_,_,e | _::_,[],_,e => by cases e

private theorem find_mem {x y} : ∀ {ms : Moves}, ms.find x = some y → ∃ i j n k, (i,j,n) ∈ ms ∧ k < n ∧ x = i+k ∧ y = j+k
  | (i,j,n)::ms,h => by
    unfold Moves.find at h
    cases c : Nat.ble i x && Nat.blt x (i+n) <;> rw [c] at h
    · obtain ⟨i,j,n,k,mem,rest⟩ := find_mem h
      exact ⟨i,j,n,k,List.mem_cons_of_mem _ mem,rest⟩
    · simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at c
      cases h
      exact ⟨i,j,n,x-i,List.mem_cons_self,by omega,by omega,rfl⟩

private theorem run_pair {m : Match} : ∀ {n i j k}, f.run m i j n = true → k < n → f.pair m (i+k) (j+k) = true
  | 0,_,_,_,_,l => by cases l
  | n+1,i,j,0,h,_ => (Bool.and_eq_true_iff.mp h).1
  | n+1,i,j,k+1,h,l => by
    have := run_pair (Bool.and_eq_true_iff.mp h).2 (Nat.lt_of_succ_lt_succ l)
    rwa [Nat.add_right_comm i 1 k,Nat.add_right_comm j 1 k] at this

/-- Two nodes that are moved do not come to stand at one place. -/
private theorem find_above {x y} : ∀ {ms : Moves} {lo to}, ms.rises lo to = true → ms.find x = some y → lo ≤ x ∧ to ≤ y
  | (i,j,n)::ms,lo,to,r,h => by
    simp only [Moves.rises,Bool.and_eq_true,Nat.ble_eq] at r
    unfold Moves.find at h
    cases c : Nat.ble i x && Nat.blt x (i+n) <;> rw [c] at h
    · have := find_above r.2 h
      exact ⟨by omega,by omega⟩
    · simp only [Bool.and_eq_true,Nat.ble_eq] at c
      cases h
      exact ⟨by omega,by omega⟩

private theorem find_inj {x x' y} : ∀ {ms : Moves} {lo to}, ms.rises lo to = true → ms.find x = some y → ms.find x' = some y → x = x'
  | (i,j,n)::ms,lo,to,r,h,h' => by
    simp only [Moves.rises,Bool.and_eq_true,Nat.ble_eq] at r
    unfold Moves.find at h h'
    cases c : Nat.ble i x && Nat.blt x (i+n) <;> cases c' : Nat.ble i x' && Nat.blt x' (i+n) <;> rw [c] at h <;> rw [c'] at h'
    · exact find_inj r.2 h h'
    · simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at c'
      have := find_above r.2 h
      cases h'
      omega
    · simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at c
      have := find_above r.2 h'
      cases h
      omega
    · simp only [Bool.and_eq_true,Nat.ble_eq] at c c'
      cases h
      injection h' with h'
      omega

variable {m : Match} {g g' : Nodes} {cd : TxCall}

theorem agree_values (ha : CtxOk g m.a) (hb : CtxOk g' m.b) (ok : f.ok m = true) {e e' : Kernel.Env}
    (h : Agree f e.word e'.word) : Agree f (value g cd e) (value g' cd e') := by
  have hg := graphs ha hb cd e e'
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y eq
    obtain ⟨i,j,n,k,mem,lt,rfl,rfl⟩ := find_mem eq
    have p := run_pair (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem) lt
    have low : ∀ x y, x < i+k → f.like x y = true → value g cd e x = value g' cd e' y := by
      intro x y l t
      unfold Moves.like at t
      split at t
      · rename_i z eq; exact Nat.eq_of_beq_eq_true t ▸ ih x l z eq
      · cases t
    unfold Moves.pair at p
    split at p <;> (try simp only [Bool.and_eq_true,decide_eq_true_eq] at p)
    · rename_i a b; rw [hg.num a,hg.num' b,Nat.eq_of_beq_eq_true p]
    · rename_i a b; rw [hg.word a,hg.word' b,Nat.eq_of_beq_eq_true p]
    · rename_i a b; rw [hg.size a,hg.size' b]
    · rename_i a b; rw [hg.value a,hg.value' b]
    · rename_i a b
      exact (Kernel.den_wvar _ _ _ _ _ (ctx_node ha a)).trans ((h.like p).trans (Kernel.den_wvar _ _ _ _ _ (ctx_node hb b)).symm)
    · rename_i a b
      rw [hg.read a (Nat.blt_eq.mp p.1.1),hg.read' b (Nat.blt_eq.mp p.1.2),low _ _ (Nat.blt_eq.mp p.1.1) p.2]
    · rename_i a b
      rw [hg.keccak a p.1.1,hg.keccak' b p.1.2,Agree.likes low (allBelowB_sound _ p.1.1) p.2]
    · rename_i a b
      obtain ⟨⟨⟨rfl,l⟩,l'⟩,p⟩ := p
      rw [hg.hash a l,hg.hash' b l',Agree.likes low (allBelowB_sound _ l) p]
    · rename_i a b
      obtain ⟨⟨⟨rfl,l⟩,l'⟩,p⟩ := p
      rw [hg.op a l,hg.op' b l',Agree.likes low (allBelowB_sound _ l) p]
    · cases p

private theorem Agree.bind (r : f.rises 0 0 = true) {e e' : Kernel.Env} (h : Agree f e.word e'.word) {j} (hj : f.has [j] = true) (a : Nat) :
    Agree f (bindWord e j a).word (bindWord e' (f.at_ j) a).word := by
  obtain ⟨q,eq⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hj j List.mem_cons_self)
  have to : f.at_ j = q := by rw [Moves.at_,eq]; rfl
  intro x y hx
  simp only [bindWord_eq,_root_.Tarn.Tx.put,to]
  by_cases c : x = j
  · subst c
    rw [eq] at hx
    cases hx
    simp
  · have : y ≠ q := fun c' => c (find_inj r hx (c' ▸ eq))
    simp only [c,this,ite_false]
    exact h x y hx

private theorem has_cons {x xs} (h : f.has (x::xs) = true) : f.has [x] = true ∧ f.has xs = true := by
  simp only [Moves.has,List.all_cons,Bool.and_eq_true,List.all_nil,and_true] at h ⊢
  exact h

private theorem Agree.assign (r : f.rises 0 0 = true) : ∀ (js xs : List Nat) {e e' : Kernel.Env}, Agree f e.word e'.word →
    f.has js = true → Agree f (assign e js xs).word (assign e' (js.map f.at_) xs).word
  | [],_,_,_,h,_ | _::_,[],_,_,h,_ => h
  | _::js,x::xs,_,_,h,k => assign r js xs (h.bind r (has_cons k).1 x) (has_cons k).2

private theorem Agree.carry (r : f.rises 0 0 = true) : ∀ (js xs : List Nat) {e e' : Kernel.Env}, Agree f e.word e'.word →
    f.has js = true → Agree f (carry e js xs).word (carry e' (js.map f.at_) xs).word
  | [],_,_,_,h,_ => h
  | _::js,xs,_,_,h,k => carry r js xs.tail (h.bind r (has_cons k).1 _) (has_cons k).2

/-- A loop whose turns and rest agree. -/
private theorem loop_moved (r : f.rises 0 0 = true) {v v' : Kernel.Env → Nat → Nat} {h : Head} {test up start : Nat} {body body' : Tail → Tail} {rest rest' : Tail}
    (values : ∀ e e' : Kernel.Env, Agree f e.word e'.word → Agree f (v e) (v' e'))
    (hi : f.has (h.i::h.count::h.js) = true) (hx : f.has h.xs = true)
    (turn : ∀ (k k' : Tail), (∀ e e' s, Agree f e.word e'.word → k e s = k' e' s) →
      ∀ e e' s, Agree f e.word e'.word → body k e s = body' k' e' s)
    (fin : ∀ e e' s, Agree f e.word e'.word → rest e s = rest' e' s)
    {e e' : Kernel.Env} (he : Agree f e.word e'.word) (s : Own) :
    h.eval v body rest e s =
      Head.eval ⟨f.at_ h.i,start,test,up,f.at_ h.count,h.js.map f.at_,h.xs.map f.at_,h.quits⟩ v' body' rest' e' s := by
  obtain ⟨one,more⟩ := has_cons hi
  obtain ⟨two,js⟩ := has_cons more
  have now := values e e' he
  unfold Head.eval
  rw [map_same (now.has hx),← now.has two _ List.mem_cons_self]
  have env (i ys) := (he.bind r one i).carry r h.js ys js
  suffices ∀ n ys s, iterate (fun m ys k => body (h.back (fun ys => rest (h.env e m ys)) k) (h.env e m ys))
      (fun ys => rest (h.env e (v e h.count) ys)) (v e h.count) n ys s = _ from this _ _ s
  intro n
  induction n with
  | zero => intro ys s; exact fin _ _ s (env _ ys)
  | succ n ih =>
    intro ys s
    refine turn _ _ (fun a b s ab => ?_) _ _ s (env _ ys)
    exact Head.back_same (h := h) (h' := ⟨f.at_ h.i,start,test,up,f.at_ h.count,h.js.map f.at_,h.xs.map f.at_,h.quits⟩) rfl (map_same (ab.has js)).symm (fun _ ys => fin _ _ s (env _ ys)) fun ys => ih ys s

/-- The nodes that are moved are enough for the steps of a buffer. A word that
    both flows bind can be any number. -/
private theorem moves_law (r : f.rises 0 0 = true) {v v' : Kernel.Env → Nat → Nat}
    (values : ∀ e e' : Kernel.Env, Agree f e.word e'.word → Agree f (v e) (v' e')) :
    f.pairing.Law v v' (fun _ e e' => Agree f e.word e'.word) fun _ => True where
  has h x := (values _ _ h).has (xs := [_]) (List.all_eq_true.mpr fun _ m => List.mem_singleton.mp m ▸ x) _ List.mem_cons_self
  words _ := trivial
  count _ _ _ := trivial
  learn _ _ h := h
  both {_ _ _ _ j q a} h o _ := by
    change cond (f.has [j] && Nat.beq q (f.at_ j)) _ _ = _ at o
    cases c : f.has [j] && Nat.beq q (f.at_ j) <;> rw [c] at o
    · cases o
    · obtain ⟨has,eq⟩ := Bool.and_eq_true_iff.mp c
      cases Nat.eq_of_beq_eq_true eq
      exact h.bind r has a
  apart _ o := by cases o
  fill _ _ h := h

/-- That the steps of `sw` bind the word that they stand for. They can change
    others that no moved node is. -/
def Swaps (f : Moves) (sw : Nat → Nat → Flow → Flow) (v' : Kernel.Env → Nat → Nat) (cd : TxCall) (image args : List Nat) : Prop :=
  ∀ i j ret (A : Nat → Nat) (e' : Kernel.Env) s q k', f.has [j] = true → Agree f A e'.word → ∃ e'' : Kernel.Env, Agree f A e''.word ∧
    (sw i (f.at_ j) q).eval v' cd ⟨ret,image,args⟩ k' e' s =
      q.eval v' cd ⟨ret,image,args⟩ k' (bindWord e'' (f.at_ j) (wordAt args i)) s

/-- Steps that stand somewhere else do the same. -/
theorem swapped_eval {sw : Nat → Nat → Flow → Flow} {image args : List Nat} (ha : CtxOk g m.a) (hb : CtxOk g' m.b) (ok : f.ok m = true)
    (law : Swaps f sw (value g' cd) cd image args) : ∀ (p : Flow) (on : Bool) (ret : List Nat) (k k' : Tail),
    f.covers on p = true → (on = true → ∀ e e' s, Agree f e.word e'.word → k e s = k' e' s) →
    ∀ e e' s, Agree f e.word e'.word →
      p.eval (value g cd) cd ⟨ret,image,args⟩ k e s =
        ((Tidying.Flow.map f.at_ p).swap sw).eval (value g' cd) cd ⟨ret,image,args⟩ k' e' s := by
  have r := (Bool.and_eq_true_iff.mp ok).1
  have values (e e' : Kernel.Env) (h : Agree f e.word e'.word) : Agree f (value g cd e) (value g' cd e') := agree_values ha hb ok h
  intro p
  induction p with
  | read q j p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    rw [read_map ((values _ _ h).has (has_cons c.1).2)]
    exact ih _ _ _ _ c.2 same _ _ _ (h.bind r (has_cons c.1).1 _)
  | write t x y p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    have v := (values _ _ h).has c.1
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    rw [← v x (by simp),← v y (by simp),ih _ _ _ _ c.2 same _ _ _ h]
  | log d ts p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    rw [map_same ((values _ _ h).has c.1.1),map_same ((values _ _ h).has c.1.2),ih _ _ _ _ c.2 same _ _ _ h]
  | branch i a b p iha ihb ihp =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    have rest := fun (_ : true = true) => ihp on ex k k' c.2 same
    rw [← (values _ _ h).has c.1.1.1 i List.mem_cons_self,iha _ _ _ _ c.1.1.2 rest _ _ _ h,ihb _ _ _ _ c.1.2 rest _ _ _ h]
  | require i d p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    rw [← (values _ _ h).has c.1 i List.mem_cons_self,ih _ _ _ _ c.2 same _ _ _ h]
  | choose i a b iha ihb =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    rw [← (values _ _ h).has c.1.1 i List.mem_cons_self,iha _ _ _ _ c.1.2 same _ _ _ h,ihb _ _ _ _ c.2 same _ _ _ h]
  | method p ih => intro on ex k k' c same e e' s h; exact ih _ _ _ _ c same _ _ _ h
  | arg i j p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    obtain ⟨e2,h2,eq⟩ := law i j ex e.word e' s ((Tidying.Flow.map f.at_ p).swap sw) k' c.1 h
    rw [eq]
    exact ih _ _ _ _ c.2 same _ _ _ (h2.bind (e' := e2) r c.1 _)
  | closed pc xs j p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    rw [map_same ((values _ _ h).has (has_cons c.1).2)]
    exact recovered_same fun d a _ => ih _ _ _ _ c.2 same _ _ _ (h.bind r (has_cons c.1).1 _)
  | ask q x j p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    rw [input_map ((values _ _ h).has c.1.2)]
    exact ask_map ((values _ _ h).has (has_cons c.1.1).2) fun d a s _ => ih _ _ _ _ c.2 same _ _ _ (h.bind r (has_cons c.1.1).1 _)
  | look q j p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    exact look_map ((values _ _ h).has (has_cons c.1).2) fun n _ => ih _ _ _ _ c.2 same _ _ _ (h.bind r (has_cons c.1).1 _)
  | code a off js p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    obtain ⟨hx,rest⟩ := has_cons c.1
    obtain ⟨ho,hj⟩ := has_cons rest
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval,List.length_map]
    rw [← (values _ _ h).has hx a List.mem_cons_self,← (values _ _ h).has ho off List.mem_cons_self]
    congr 1
    funext bs
    exact ih _ _ _ _ c.2 same _ _ _ (h.assign r js _ hj)
  | create a salt x j p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    obtain ⟨hx,rest⟩ := has_cons c.1.1
    obtain ⟨hj,hs⟩ := has_cons rest
    have salts : (salt.map f.at_).map (value g' cd e') = salt.map (value g cd e) := by
      cases salt with
      | none => rfl
      | some x => simp only [Option.map_some]; rw [(values _ _ h).has hs x (by simp)]
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    rw [init_map ((values _ _ h).has c.1.2),salts,← (values _ _ h).has hx a List.mem_cons_self]
    exact creates_same fun d a s _ => ih _ _ _ _ c.2 same _ _ _ (h.bind r hj _)
  | reply off j p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    obtain ⟨ho,hj⟩ := has_cons c.1
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    rw [← (values _ _ h).has ho off List.mem_cons_self,ih _ _ _ _ c.2 same _ _ _ (h.bind r hj _)]
  | «alias» y j p ih =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    obtain ⟨hy,hj⟩ := has_cons c.1
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    rw [← (values _ _ h).has hy y List.mem_cons_self,ih _ _ _ _ c.2 same _ _ _ (h.bind r hj _)]
  | loop h a p iha ihp =>
    intro on ex k k' c same e e' s he
    simp only [Moves.covers,Bool.and_eq_true] at c
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    exact loop_moved r values c.1.1.1 c.1.1.2 (fun k k' same => iha _ _ k k' c.1.2 fun _ => same)
      (ihp _ _ _ _ c.2 same) he s
  | next js ys =>
    intro on ex k k' c same e e' s h
    simp only [Moves.covers,Bool.and_eq_true] at c
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    rw [map_same ((values _ _ h).has c.2)]
    exact same c.1.1 _ _ _ (h.assign r js _ c.1.2)
  | pass => intro on ex k k' c same e e' s h; exact same c _ _ _ h
  | revert x =>
    intro on ex k k' c _ e e' s h
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]; rw [input_map ((values _ _ h).has c)]
  | buffer _ xs | finish xs | deploy xs =>
    intro on ex k k' c _ e e' s h
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]; rw [map_same ((values _ _ h).has c)]
  | destroys x =>
    intro on ex k k' c _ e e' s h
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]; rw [← (values _ _ h).has c x List.mem_cons_self]
  | relay ok => intro on ex k k' _ _ e e' s _; rfl
  | built b i s l o p ih =>
    intro on ex k k' c same e e' s h
    simp only [Tidying.Flow.map,Flow.swap,Flow.eval]
    exact Pairing.built_ok (moves_law r values) _ cd ⟨ex,image,args⟩ s c h fun d _ _ _ _ c h => ih on d k k' c same _ _ _ h

private theorem moved_eval (ha : CtxOk g m.a) (hb : CtxOk g' m.b) (ok : f.ok m = true) (p : Flow) (on : Bool) (ex : Extra) (k k' : Tail)
    (c : f.covers on p = true) (same : on = true → ∀ e e' s, Agree f e.word e'.word → k e s = k' e' s) (e e' : Kernel.Env) (s : Own)
    (h : Agree f e.word e'.word) :
    p.eval (value g cd) cd ex k e s = (Tidying.Flow.map f.at_ p).eval (value g' cd) cd ex k' e' s := by
  have := swapped_eval (cd := cd) (sw := .arg) (image := ex.image) (args := ex.args) ha hb ok
    (fun _ _ _ _ e' _ _ _ _ h => ⟨e',h,rfl⟩) p on ex.ret k k' c same e e' s h
  rwa [Flow.swap_arg] at this

end moves

/-! ### The order of a table -/

/-- What a test before a place says of the selector. -/
inductive Told where
  | is_not (s : Nat)
  | below (p : Nat)
  | from_ (p : Nat)

namespace Asking

def Told.holds (q : Nat) : Told → Prop
  | .is_not s => q ≠ s
  | .below p => q < p
  | .from_ p => p ≤ q

/-- No call that gets here has the selector `s`. -/
def ruled (ts : List Told) (s : Nat) : Bool := ts.any fun
  | .is_not t => Nat.beq s t
  | .below p => Nat.ble p s
  | .from_ p => Nat.blt s p

def number (c : Ctx) (x : Nat) : Option Nat := match c.node x with
  | some (.num v) => some v
  | _ => none

/-- The number that node `x` compares the key `k` with. The reader has a
    comparison with 0 as an `iszero`. -/
def tests (o : Tarn.Op) (c : Ctx) (k x : Nat) : Option Nat := match c.node x with
  | some (.op p [a,b]) => cond (decide (p = o) && Nat.blt a x && Nat.blt b x && twin c 8 a k) (number c b) none
  | some (.op .iszero [a]) => cond (decide (o = .eq) && Nat.blt a x && twin c 8 a k) (some 0) none
  | _ => none

/-- A revert without data. The last test of a table that has no more to say
    is a `require`. -/
def fails : Flow := .revert (.words [])

/-- The arms of a table of `n` methods in the order of the source, each with
    its selector, and what stands after them. -/
def rows (c : Ctx) (k : Nat) : Nat → Flow → Option (List (Nat × Flow) × Flow)
  | n,.method p => rows c k n p
  | n+1,.choose i a p => (tests .eq c k i).bind fun s => (rows c k n p).map fun (rs,q) => ((s,a)::rs,q)
  | _+1,.require i [] p => (tests .eq c k i).map fun s => ([(s,p)],fails)
  | 0,p => some ([],p)
  | _,_ => none

/-- The arms of a table in some order, each beside the one of the source that
    it stands for. A way ends where every method of the source is ruled out. -/
def picks (c : Ctx) (k : Nat) (rs : List (Nat × Flow)) (q p : Flow) (ts : List Told) : Option (List (Flow × Flow)) :=
  cond (rs.all fun r => ruled ts r.1) (some [(q,p)]) (match p with
    | .method p => picks c k rs q p ts
    | .choose i a b => match tests .eq c k i with
      | some s => (rs.lookup s).bind fun p => (picks c k rs q b (.is_not s::ts)).map ((p,a)::·)
      | none => (tests .lt c k i).bind fun p => (picks c k rs q a (.below p::ts)).bind fun xs =>
          (picks c k rs q b (.from_ p::ts)).map (xs ++ ·)
    | .require i [] a => (tests .eq c k i).bind fun s => (rs.lookup s).bind fun p =>
        cond (decide (q = fails) && rs.all fun r => ruled (.is_not s::ts) r.1) (some [(p,a)]) none
    | _ => none)

/-- What `arrange` says of the two tables: whether `receive` stands before
    them, the methods of the source, the node of the selector in each, and
    the nodes up to those. -/
structure Tables where
  first : Bool
  methods : Nat
  key : Nat
  key' : Nat
  front : Moves

/-- What the two entries have to have in common, arm by arm. -/
def Tables.pairs (o : Tables) (m : Match) (p p' : Flow) : Option (List (Flow × Flow)) :=
  let table (p p' : Flow) := (rows m.a o.key o.methods p).bind fun (rs,q) => picks m.b o.key' rs q p' []
  cond (o.front.ok m && o.front.like o.key o.key') (cond o.first (match p,p' with
    | .choose i a b,.choose i' a' b' => cond (o.front.like i i') ((table b b').map ((a,a')::·)) none
    | _,_ => none) (table p p')) none

/-- An arm is the other one, whose nodes stand where `f` says. The marks of
    methods are left out. -/
def same (m : Match) (f : Moves) (x : Flow × Flow) : Bool :=
  f.ok m && x.1.hands true && x.2.hands true && f.covers false (x.1.splice .pass) &&
    decide (Tidying.Flow.map f.at_ (x.1.splice .pass) = x.2.splice .pass)

/-- The arms from the `lo`th on are alike by `fs`. -/
def alikes (m : Match) (xs : List (Flow × Flow)) (lo : Nat) (fs : List Moves) : Bool :=
  fs.zipIdx.all fun (f,i) => (xs[lo+i]?).any (same m f)

section rules
variable {m : Match} {g g' : Nodes} {cd : TxCall} {ex : Extra} {c : Ctx} {e : Kernel.Env} {s : Own}

private theorem ruled_ok {q : Nat} {ts : List Told} (h : ∀ t ∈ ts, Told.holds q t) {x} (r : ruled ts x = true) : q ≠ x := by
  obtain ⟨t,mem,r⟩ := List.any_eq_true.mp r
  have t' := h t mem
  cases t with
  | is_not s => exact Nat.eq_of_beq_eq_true r ▸ t'
  | below p => simp only [Told.holds,Nat.ble_eq] at t' r; omega
  | from_ p => simp only [Told.holds,Nat.blt_eq] at t' r; omega

theorem number_ok (hc : CtxOk g c) {x v} (h : number c x = some v) : value g cd e x = v := by
  unfold number at h
  split at h
  · rename_i eq; cases h; exact Kernel.den_num _ _ _ _ _ (ctx_node hc eq)
  · cases h

private theorem tests_ok (hc : CtxOk g c) {o k x v} (h : tests o c k x = some v) :
    value g cd e x = o.eval [value g cd e k,v] := by
  unfold tests at h
  split at h
  · rename_i p a b eq
    cases t : decide (p = o) && Nat.blt a x && Nat.blt b x && twin c 8 a k <;> rw [t] at h
    · cases h
    · simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.blt_eq] at t
      obtain ⟨⟨⟨rfl,la⟩,lb⟩,t⟩ := t
      refine (Kernel.den_op _ _ _ _ _ (ctx_node hc eq) ⟨la,lb,trivial⟩).trans ?_
      show p.eval [value g cd e a,value g cd e b] = _
      rw [twin_ok hc e 8 a k t,number_ok hc h]
  · rename_i a eq
    cases t : decide (o = .eq) && Nat.blt a x && twin c 8 a k <;> rw [t] at h <;> cases h
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.blt_eq] at t
    obtain ⟨⟨rfl,la⟩,t⟩ := t
    refine (Kernel.den_op _ _ _ _ _ (ctx_node hc eq) ⟨la,trivial⟩).trans ?_
    show Tarn.Op.eval .iszero [value g cd e a] = _
    rw [twin_ok hc e 8 a k t]
    rfl
  · cases h

theorem eq_test (hc : CtxOk g c) {k x v} (h : tests .eq c k x = some v) :
    value g cd e x = 0 ↔ value g cd e k ≠ v := by
  rw [tests_ok hc h]
  show weq _ _ = 0 ↔ _
  unfold weq
  split <;> simp_all

theorem lt_test (hc : CtxOk g c) {k x v} (h : tests .lt c k x = some v) :
    value g cd e x = 0 ↔ v ≤ value g cd e k := by
  rw [tests_ok hc h]
  show wlt _ _ = 0 ↔ _
  unfold wlt
  split <;> simp_all <;> omega

/-- What a table of the source does: the first arm with the selector. -/
theorem rows_eval (hc : CtxOk g c) {k : Nat} {t : Tail} : ∀ (p : Flow) (n : Nat) {rs q}, rows c k n p = some (rs,q) →
    p.eval (value g cd) cd ex t e s = ((rs.lookup (value g cd e k)).getD q).eval (value g cd) cd ex t e s := by
  intro p
  induction p with
  | method p ih => intro n rs q h; unfold rows at h; exact ih n h
  | choose i a b _ ih =>
    intro n rs q h
    cases n with
    | zero => cases h; rfl
    | succ n =>
      unfold rows at h
      obtain ⟨v,t,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨rs',q'⟩,h,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      simp only [Flow.eval,List.lookup]
      by_cases z : value g cd e i = 0
      · have ne := (eq_test hc t).mp z
        rw [ite_eq_left z,ih n h,beq_eq_false_iff_ne.mpr ne]
      · have eq : value g cd e k = v := Decidable.byContradiction fun ne => z ((eq_test hc t).mpr ne)
        rw [ite_eq_right z,beq_iff_eq.mpr eq]
        rfl
  | require i d p _ =>
    intro n rs q h
    cases n with
    | zero => cases d <;> cases h <;> rfl
    | succ n =>
      cases d with
      | cons => cases h
      | nil =>
        unfold rows at h
        obtain ⟨v,t,h⟩ := Option.map_eq_some_iff.mp h
        cases h
        simp only [Flow.eval,List.lookup]
        by_cases z : value g cd e i = 0
        · rw [ite_eq_left z,beq_eq_false_iff_ne.mpr ((eq_test hc t).mp z)]
          rfl
        · have eq : value g cd e k = v := Decidable.byContradiction fun ne => z ((eq_test hc t).mpr ne)
          rw [ite_eq_right z,beq_iff_eq.mpr eq]
          rfl
  | _ =>
    intro n rs q h
    cases n with
    | zero => cases h; rfl
    | succ n => cases h

/-- What each pair of arms has to come to. -/
private def Alike (v v' : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) (t : Tail) (e : Kernel.Env) (s : Own) (x : Flow × Flow) : Prop :=
  ∀ t', x.1.eval v cd ex t e s = x.2.eval v' cd ex t' e s

private theorem picks_eval (hc : CtxOk g' c) {v : Kernel.Env → Nat → Nat} {k : Nat} {rs : List (Nat × Flow)} {q : Flow} {t t' : Tail} :
    ∀ (p : Flow) (ts : List Told) {xs}, picks c k rs q p ts = some xs → (∀ x ∈ ts, Told.holds (value g' cd e k) x) →
    (∀ x ∈ xs, Alike v (value g' cd) cd ex t e s x) →
    ((rs.lookup (value g' cd e k)).getD q).eval v cd ex t e s = p.eval (value g' cd) cd ex t' e s := by
  have last {p ts xs} (all : (rs.all fun r => ruled ts r.1) = true) (h : some [(q,p)] = some xs)
      (hold : ∀ x ∈ ts, Told.holds (value g' cd e k) x) (arms : ∀ x ∈ xs, Alike v (value g' cd) cd ex t e s x) :
      ((rs.lookup (value g' cd e k)).getD q).eval v cd ex t e s = p.eval (value g' cd) cd ex t' e s := by
    cases h
    have none_ : rs.lookup (value g' cd e k) = none := List.lookup_eq_none_iff.mpr fun r mem =>
      bne_iff_ne.mpr (ruled_ok hold (List.all_eq_true.mp all r mem))
    rw [none_,Option.getD_none]
    exact arms _ List.mem_cons_self t'
  intro p
  induction p with
  | method p ih =>
    intro ts xs h hold arms
    unfold picks at h
    cases all : rs.all fun r => ruled ts r.1 <;> rw [all] at h
    · exact ih ts h hold arms
    · exact last all h hold arms
  | choose i a b iha ihb =>
    intro ts xs h hold arms
    unfold picks at h
    cases all : rs.all fun r => ruled ts r.1 <;> rw [all] at h
    case true => exact last all h hold arms
    simp only [Bool.cond_false] at h
    simp only [Flow.eval]
    split at h
    · rename_i x test
      obtain ⟨p,look,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys,h',rfl⟩ := Option.map_eq_some_iff.mp h
      by_cases z : value g' cd e i = 0
      · rw [ite_eq_left z]
        refine ihb _ h' (fun y mem => ?_) fun y mem => arms y (List.mem_cons_of_mem _ mem)
        rcases List.mem_cons.mp mem with rfl | mem
        · exact (eq_test hc test).mp z
        · exact hold y mem
      · have eq : value g' cd e k = x := Decidable.byContradiction fun ne => z ((eq_test hc test).mpr ne)
        rw [ite_eq_right z,eq,look]
        exact arms _ List.mem_cons_self t'
    · obtain ⟨x,test,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨zs,hb,rfl⟩ := Option.map_eq_some_iff.mp h
      by_cases z : value g' cd e i = 0
      · rw [ite_eq_left z]
        refine ihb _ hb (fun y mem => ?_) fun y mem => arms y (List.mem_append_right _ mem)
        rcases List.mem_cons.mp mem with rfl | mem
        · exact (lt_test hc test).mp z
        · exact hold y mem
      · rw [ite_eq_right z]
        refine iha _ ha (fun y mem => ?_) fun y mem => arms y (List.mem_append_left _ mem)
        rcases List.mem_cons.mp mem with rfl | mem
        · exact Nat.lt_of_not_le fun le => z ((lt_test hc test).mpr le)
        · exact hold y mem
  | require i d a _ =>
    intro ts xs h hold arms
    unfold picks at h
    cases all : rs.all fun r => ruled ts r.1 <;> rw [all] at h
    case true => exact last all h hold arms
    cases d with
    | cons => cases h
    | nil =>
      obtain ⟨x,test,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p,look,h⟩ := Option.bind_eq_some_iff.mp h
      cases c : decide (q = fails) && rs.all fun r => ruled (.is_not x::ts) r.1 <;> rw [c] at h
      · cases h
      cases h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at c
      obtain ⟨rfl,all⟩ := c
      simp only [Flow.eval]
      by_cases z : value g' cd e i = 0
      · have none_ : rs.lookup (value g' cd e k) = none := List.lookup_eq_none_iff.mpr fun r mem =>
          bne_iff_ne.mpr (ruled_ok (fun y mem => by
            rcases List.mem_cons.mp mem with rfl | mem
            · exact (eq_test hc test).mp z
            · exact hold y mem) (List.all_eq_true.mp all r mem))
        rw [ite_eq_left z,none_]
        rfl
      · have eq : value g' cd e k = x := Decidable.byContradiction fun ne => z ((eq_test hc test).mpr ne)
        rw [ite_eq_right z,eq,look]
        exact arms _ List.mem_cons_self t'
  | _ =>
    intro ts xs h hold arms
    unfold picks at h
    cases all : rs.all fun r => ruled ts r.1 <;> rw [all] at h
    · cases h
    · exact last all h hold arms

theorem same_alike (ha : CtxOk g m.a) (hb : CtxOk g' m.b) {x : Flow × Flow} {f : Moves} (h : same m f x = true)
    (zero : ∀ x y, e.word x = e.word y) (t : Tail) :
    Alike (value g cd) (value g' cd) cd ex t e s x := by
  intro t'
  simp only [same,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ok,ends⟩,ends'⟩,covers⟩,eq⟩ := h
  rw [show x.1.eval _ cd ex t = _ from (splice_eval _ cd .pass t x.1 ex ends).symm,
    show x.2.eval _ cd ex t' = _ from (splice_eval _ cd .pass t' x.2 ex ends').symm,← eq]
  exact moved_eval ha hb ok _ false ex t t' covers (fun no => by cases no) e e s fun x y _ => zero x y

/-- The first `n` arms are alike. -/
def Alikes (m : Match) (xs : List (Flow × Flow)) (n : Nat) : Prop :=
  ∀ i, i < n → ∀ x, xs[i]? = some x → ∃ f, same m f x = true

theorem alikes_none {xs} : Alikes m xs 0 := fun _ no => by cases no

theorem alikes_more {xs lo fs n} (before : Alikes m xs lo) (more : alikes m xs lo fs = true) (size : lo + fs.length = n) :
    Alikes m xs n := by
  intro i lt x eq
  by_cases low : i < lo
  · exact before i low x eq
  · have lt' : i-lo < fs.length := by omega
    have := List.all_eq_true.mp more (fs[i-lo],i-lo) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt'))
    simp only [show lo+(i-lo) = i by omega,eq,Option.any_some] at this
    exact ⟨_,this⟩

private theorem asked_opened {a b : Entry} {o : Tables} (ha : CtxOk a.nodes m.a) (hb : CtxOk b.nodes m.b) {n : Nat}
    (table : (o.pairs m a.body b.body).any (·.length.ble n) = true)
    (arms : Alikes m ((o.pairs m a.body b.body).getD []) n) : b.Same a := by
  intro image args
  funext cd s
  obtain ⟨xs,h,size⟩ : ∃ xs, o.pairs m a.body b.body = some xs ∧ xs.length.ble n = true := by
    cases h : o.pairs m a.body b.body with
    | none => rw [h] at table; cases table
    | some xs => rw [h] at table; exact ⟨xs,rfl,table⟩
  rw [h,Option.getD_some] at arms
  have arms : ∀ x ∈ xs, Alike (value a.nodes cd) (value b.nodes cd) cd ⟨[],image,args⟩ (fun _ _ => .halts) Kernel.noEnv s x := by
    intro x mem
    obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨f,ok⟩ := arms i (Nat.lt_of_lt_of_le lt (Nat.ble_eq.mp size)) x (eq ▸ List.getElem?_eq_getElem lt)
    exact same_alike ha hb ok (fun _ _ => rfl) _
  unfold Entry.runWith Flow.run
  symm
  unfold Tables.pairs at h
  dsimp only at h
  cases c : o.front.ok m && o.front.like o.key o.key' <;> rw [c] at h
  · cases h
  obtain ⟨ok,key⟩ := Bool.and_eq_true_iff.mp c
  have now := agree_values (cd := cd) ha hb ok (e := Kernel.noEnv) (e' := Kernel.noEnv) fun _ _ _ => rfl
  have whole {p p' ys} (h : ((rows m.a o.key o.methods p).bind fun (rs,q) => picks m.b o.key' rs q p' []) = some ys)
      (arms : ∀ x ∈ ys, Alike (value a.nodes cd) (value b.nodes cd) cd ⟨[],image,args⟩ (fun _ _ => .halts) Kernel.noEnv s x) :
      p.eval (value a.nodes cd) cd ⟨[],image,args⟩ (fun _ _ => .halts) Kernel.noEnv s =
        p'.eval (value b.nodes cd) cd ⟨[],image,args⟩ (fun _ _ => .halts) Kernel.noEnv s := by
    obtain ⟨⟨rs,q⟩,r,h⟩ := Option.bind_eq_some_iff.mp h
    rw [rows_eval ha p _ r,now.like key]
    exact picks_eval hb _ [] h (fun _ mem => by cases mem) arms
  cases f : o.first <;> rw [f] at h
  · exact whole h arms
  · simp only [Bool.cond_true] at h
    split at h
    · rename_i i x y i' x' y' eq eq'
      cases l : o.front.like i i' <;> rw [l] at h
      · cases h
      obtain ⟨ys,h',rfl⟩ := Option.map_eq_some_iff.mp h
      rw [eq,eq']
      simp only [Flow.eval]
      rw [now.like l,whole h' fun x mem => arms x (List.mem_cons_of_mem _ mem)]
      split
      · rfl
      · exact arms _ List.mem_cons_self _
    · cases h

/-- An entry that asks for the methods of another in some order, and does for
    each what that one does. -/
theorem asked_same {a b : Entry} {o : Tables} (ha : CtxOk a.nodes m.a) (hb : CtxOk b.nodes m.b) {n : Nat} (opens : b.body.opens = true)
    (table : (o.pairs m a.body b.body.opened).any (·.length.ble n) = true)
    (arms : Alikes m ((o.pairs m a.body b.body.opened).getD []) n) : b.Same a := fun image args =>
  (Entry.opened_same opens image args).symm.trans (asked_opened (b := b.opened) ha hb table arms image args)

end rules
end Asking

/-! ### Putting an entry in an order

Nothing here is proved: `asked_same` refuses a wrong one. -/

namespace Asking

/-- In what order the methods of a table are asked for, each by its place in
    the source. Below a `fork` those with a selector below the pivot come
    first. -/
inductive Asks where
  | miss
  | first (method : Nat) (rest : Asks)
  | fork (pivot : Nat) (low high : Asks)
deriving Repr, Inhabited

/-- As a witness has it. -/
def Asks.render : Asks → String
  | .miss => ".miss"
  | .first m rest => s!".first {m} ({rest.render})"
  | .fork p low high => s!".fork {p} ({low.render}) ({high.render})"

/-- For the output of a build. -/
def Asks.describe (t : Asks) : String :=
  let rec forks : Asks → Nat
    | .miss => 0
    | .first _ rest => forks rest
    | .fork _ low high => 1 + forks low + forks high
  let rec before : Asks → Nat
    | .first _ rest => 1 + before rest
    | _ => 0
  match before t,forks t with
  | k,0 => s!"{k} methods by weight, one after another"
  | 0,n => s!"by halves of the selectors, {n} forks"
  | k,n => s!"the {k} heaviest methods first, the others by halves of the selectors, {n} forks"

/-- The methods that are asked for one after another, and what follows them. -/
def Asks.chain : Asks → List Nat × Asks
  | .first m rest => let (ms,t) := rest.chain; (m::ms,t)
  | t => ([],t)

/-- What `tarn` answers: an order, or none for that of the source. -/
def Asks.read (said : String) : Except String (Option Asks) := do
  let words := (said.trimAscii.toString.splitOn " ").toArray
  if words == #["source"] then return none
  let rec go : Nat → Nat → Except String (Asks × Nat)
    | 0,_ => throw "an order does not end"
    | n+1,i => do
      let number : Except String Nat := match (words.getD (i+1) "").toNat? with
        | some x => .ok x
        | none => .error s!"no number in the order {said}"
      match words.getD i "" with
      | "miss" => return (.miss,i+1)
      | "first" => do
        let (rest,j) ← go n (i+2)
        return (.first (← number) rest,j)
      | "fork" => do
        let (low,j) ← go n (i+2)
        let (high,j) ← go n j
        return (.fork (← number) low high,j)
      | x => throw s!"{x} in an order"
  let (t,n) ← go words.size 0
  unless n == words.size do throw s!"more than an order: {said}"
  return some t

/-- The methods as they are asked for, by their places in the source. -/
def Asks.order : Asks → List Nat
  | .miss => []
  | .first m rest => m :: rest.order
  | .fork _ low high => low.order ++ high.order

/-- The entry in another order with its graph, and what says that it is the
    same. -/
structure Arranged where
  entry : Entry
  graph : Tarn.Graph
  tables : Tables
  moves : List Moves

/-- A part of a table: its selector, where its arm starts and ends, and the
    arm. -/
structure Row where
  selector : Nat
  body : Nat
  stop : Nat
  arm : Flow

structure Laid where
  nodes : Array Kernel.Node := #[]
  lines : Array String := #[]
  /-- The moves of each arm so far. The fallback has none yet. -/
  moves : Array (Option Moves) := #[]

abbrev Lay := StateT Laid (Except String)

def marked : Flow → Flow × Bool
  | .method p => (p,true)
  | p => (p,false)

def test? : Flow → Option Nat
  | .method p => test? p
  | .choose i .. | .require i .. => some i
  | _ => none

variable (nodes : Array Kernel.Node) (lines : Array String)

/-- The lines `start` to `stop` again. What stood after no effect of them
    stands after `prev`. -/
def copy (front : Moves) (start stop : Nat) (prev : String := "-") : Lay Moves := do
  let here := (← get).nodes.size
  let f := front ++ [(start,here,stop+1-start)]
  let move (x : Nat) : Except String Nat := match f.find x with
    | some y => .ok y
    | none => .error s!"node {x} of another part of the table"
  for i in [start:stop+1] do
    let some n := nodes[i]? | throw s!"no node {i}"
    let own ← move i
    let (n,line) ← match n with
      | .wvar _ => do
        let "effect"::op::before::xs := (lines.getD i "").splitOn " " | throw s!"line {i} is no effect"
        let before ← match before.toNat? with
          | some x => if x < start then pure prev else toString <$> liftM (move x)
          | none => pure prev
        let xs ← xs.mapM fun x => match x.toNat? with
          | some x => toString <$> liftM (move x)
          | none => throw s!"line {i} names {x}"
        pure (Kernel.Node.wvar own,String.intercalate " " ("effect"::op::before::xs))
      | n => do
        let args : List Nat := match n with
          | .op _ xs | .keccak xs | .hash xs _ => xs
          | .read x => [x]
          | _ => []
        for x in args do discard <| liftM (move x)
        let n := Tidying.rename f.at_ n
        pure (n,← liftM (exportKernelNode n))
    modify fun s => {s with nodes := s.nodes.push n, lines := s.lines.push line}
  return f

def effect (op prev : String) (xs : List Nat) : Lay Nat := do
  let i := (← get).nodes.size
  modify fun s => {s with
    nodes := s.nodes.push (.wvar i)
    lines := s.lines.push (" ".intercalate (["effect",op,prev] ++ xs.map toString))}
  return i

/-- What the line `Select` at `out` leads to. -/
def select (out : Nat) : Except String (Nat × Nat × Nat) := do
  let ["effect","Select",_,x,a,b] := (lines.getD out "").splitOn " " | throw s!"line {out} is no choice"
  let (some x,some a,some b) := (x.toNat?,a.toNat?,b.toNat?) | throw s!"line {out} is no choice"
  return (x,a,b)

/-- The key against a number, by nodes of their own, and against 0 as the
    reader has it. -/
def compare (o : Tarn.Op) (key v : Nat) : Lay Nat := do
  let i := (← get).nodes.size
  for n in if o = .eq ∧ v = 0 then [.op .iszero [key]] else [Kernel.Node.num v,.op o [key,i]] do
    let line ← liftM (exportKernelNode n)
    modify fun s => {s with nodes := s.nodes.push n, lines := s.lines.push line}
  return (← get).nodes.size-1

/-- The selector that the test `i` of the source asks for. It does not look at the
    word that is compared: the checker does, by `twin` in `tests`. -/
private def asksFor (i : Nat) : Except String Nat := match nodes[i]? with
  | some (.op .eq [_,x]) => match nodes[x]? with
    | some (.num s) => return s
    | _ => throw "a test of the table names no selector"
  | some (.op .iszero [_]) => return 0
  | _ => throw "a test of the table compares otherwise"

/-- The first `n` parts of a table that starts at `start` and ends at `out`,
    and what is after them. -/
def rowsOf : Nat → (start out : Nat) → Flow → Except String (List Row × Nat × Nat × Flow)
  | 0,start,out,p => .ok ([],start,out,p)
  | n+1,_,out,p => match n,(marked p).1 with
    -- The last method has no mark of its own where it goes two ways: each of
    -- them has one.
    | 0,.require i [] p => do
      unless (lines.getD (i+1) "").startsWith "effect Check " do throw s!"line {i+1} is no check"
      return ([⟨← asksFor nodes i,i+2,out,p⟩],out+1,out,fails)
    | n,.choose i a p => do
      let (x,y,z) ← select lines out
      unless x == i && z+1 == out do throw s!"line {out} is another choice"
      let a := (marked a).1
      let (rows,rest) ← rowsOf n (y+1) z p
      return (⟨← asksFor nodes i,i+1,y,a⟩::rows,rest)
    | _,_ => throw "the table has fewer methods"

/-- The table in the order `t`, and its last line. -/
private def layTable (front : Moves) (key : Nat) (rows : Array Row) (miss : Row) (once : Bool) : Asks → Lay (Flow × Nat)
  | .miss => do
    if once then
      modify fun s => {s with moves := s.moves.push none}
      return (.pass,← effect "Pass" "-" [])
    let f ← copy nodes lines front miss.body miss.stop
    modify fun s => {s with moves := s.moves.push (some f)}
    return (Tidying.Flow.map f.at_ miss.arm,(← get).nodes.size-1)
  | .first m rest => do
    let some r := rows[m]? | throw s!"no method {m}"
    let t ← compare .eq key r.selector
    -- An error is a way out of the arm that it is in.
    let ends := rest matches .miss && miss.arm = fails
    let prev ← if ends then toString <$> effect "Check" "-" [t] else pure "-"
    let f ← copy nodes lines front r.body r.stop prev
    let a := (← get).nodes.size-1
    modify fun s => {s with moves := s.moves.push (some f)}
    let arm := Tidying.Flow.map f.at_ r.arm
    if ends then return (.method (.require t [] arm),a)
    let (p,b) ← layTable front key rows miss once rest
    let out ← effect "Select" "-" [t,a,b]
    return (.choose t (.method arm) p,out)
  | .fork pivot low high => do
    let t ← compare .lt key pivot
    let (p,a) ← layTable front key rows miss once low
    let (q,b) ← layTable front key rows miss once high
    return (.choose t p q,← effect "Select" "-" [t,a,b])

/-- An entry in the order `t`. `methods` is how many the table of the source
    has, and `first` whether `receive` stands before it. -/
def arrange (a : Entry) (g : Tarn.Graph) (first : Bool) (methods : Nat) (t : Asks) : Except String Arranged := do
  let (nodes,lines) := (a.nodes.toArray,g.nodes.toArray)
  let [out] := g.outs | throw "an entry has one end"
  let run : Lay (Flow × Tables) := do
    let (front,door,start,last,p) ← if !first then pure ([],none,0,out,a.body) else do
      let .choose i r p := (marked a.body).1 | throw "no receive"
      let (x,y,z) ← liftM (select lines out)
      unless x == i && z+1 == out do throw "receive is another choice"
      let front ← copy nodes lines [] 0 i
      let r := (marked r).1
      let f ← copy nodes lines front (i+1) y
      modify fun s => {s with moves := s.moves.push (some f)}
      pure (front,some (i,Tidying.Flow.map f.at_ r,(← get).nodes.size-1),y+1,z,p)
    let some (.op _ (k::_)) := (test? p).bind (nodes[·]?) | throw "a test of the table compares nothing"
    let (rows,start',stop,q) ← liftM (rowsOf nodes lines methods start last p)
    -- What is no plain revert is a fallback.
    let once := q != fails
    let miss : Row := ⟨0,start',stop,q⟩
    -- The key of the first test stands before the table, once for all tests.
    let front ← copy nodes lines front start k
    let (p,b) ← layTable nodes lines front (front.at_ k) rows.toArray miss once t
    let tables : Tables := ⟨first,methods,k,front.at_ k,front⟩
    let (p,b) ← if !once then pure (p,b) else do
      let some (x,y,z) := (match (← get).lines[b]!.splitOn " " with
        | [_,_,_,x,y,z] => some (x,y,z)
        | _ => none) | throw "no choice"
      modify fun s => {s with lines := s.lines.set! b s!"effect Join - {x} {y} {z}"}
      let f ← copy nodes lines front miss.body miss.stop (toString b)
      modify fun s => {s with moves := s.moves.map fun | none => some f | f => f}
      let .choose i x y := p | throw "no choice"
      pure (.branch i x y (Tidying.Flow.map f.at_ q),(← get).nodes.size-1)
    let p ← match door with
      | none => pure p
      | some (i,r,a) => do
        discard <| effect "Select" "-" [i,a,b]
        pure (Flow.choose i (.method r) p)
    return (p,tables)
  let ((p,tables),s) ← run.run {}
  return ⟨⟨s.nodes.toList,p⟩,{g with nodes := s.lines.toList, outs := [s.lines.size-1]},tables,s.moves.toList.filterMap id⟩

/-- The selectors of a table of `n` methods, in the order of the source. -/
def selectors (a : Entry) (first : Bool) (n : Nat) : Except String (List Nat) := do
  let p ← if !first then pure a.body else match (marked a.body).1 with
    | .choose _ _ p => pure p
    | _ => throw "no receive"
  let nodes := a.nodes.toArray
  let rec go : Nat → Flow → Except String (List Nat)
    | n,.method p => go n p
    | n+1,.choose i _ p | n+1,.require i _ p => return (← asksFor nodes i) :: (← go n p)
    | 0,_ => return []
    | _,_ => throw "the table has fewer methods"
  go n p

/-- The word that a table compares. The door of `receive` before it asks for
    the size. -/
private def keyOf (c : Ctx) : Flow → Option Nat
  | .method p => keyOf c p
  | .choose i _ p | .branch i _ p _ | .require i _ p =>
    let key := match c.node i with
      | some (.op .eq [k,x]) | some (.op .lt [k,x]) => (number c x).map fun _ => k
      | some (.op .iszero [k]) => some k
      | _ => none
    (key.filter fun k => !(c.node k matches some .size)).orElse fun _ => keyOf c p
  | _ => none

/-- The selector that a test of the table is of, by its node. A method and a
    fallback compare other words. -/
private def routed (a : Entry) : Nat → Option Nat :=
  let c := bare a.nodes
  match keyOf c a.body with
  | some k => tests .eq c k
  | none => fun _ => none

/-- Where the entry has a loop: the selector of each such method, or none where
    no test of the table leads there. -/
partial def looped (a : Entry) : List (Option Nat) := (go (routed a) none a.body).eraseDups
where
  go (of : Nat → Option Nat) (id : Option Nat) : Flow → List (Option Nat)
    | .loop .. => [id]
    | .choose i p q => go of (id.orElse fun _ => of i) p ++ go of id q
    | .require i _ p => go of (id.orElse fun _ => of i) p
    | .branch _ p q r => go of id p ++ go of id q ++ go of id r
    | p => (p.rest?.map (go of id)).getD []

/-- The most steps that one declaration of `Segments` follows, and the method
    that they are of. It cuts at the `choose`s that lead a part of more than
    `limit` steps, and the kernel keeps what it computes until one ends. -/
partial def longest (a : Entry) (limit := 80) : Nat × Option Nat := go (routed a) none a.fuse.body
where
  go (of : Nat → Option Nat) (id : Option Nat) (p : Flow) : Nat × Option Nat := match p with
    | .choose i x y =>
      if p.steps ≤ limit then (p.steps,id) else
        let (x,y) := (go of (id.orElse fun _ => of i) x,go of id y)
        if x.1 < y.1 then y else x
    | .method (.require i _ p) => (p.steps+1,id.orElse fun _ => of i)
    | _ => (p.steps,id)

/-- The arms that have to be alike, with their nodes in lists. -/
def Arranged.pairs (r : Arranged) (a : Entry) : Option (List (Flow × Flow)) :=
  r.tables.pairs ⟨bare a.nodes,bare r.entry.nodes,.nil,.nil⟩ a.body r.entry.body.opened

/-- What `asked_same` checks of an arranged entry, for a build to say before
    any proof what is wrong. -/
def Arranged.holds (r : Arranged) (a : Entry) : Except String Unit := do
  let m : Match := ⟨bare a.nodes,bare r.entry.nodes,.nil,.nil⟩
  let some xs := r.pairs a | throw "the order is not of the same methods"
  unless r.entry.body.opens do throw "the fallback does not follow the table"
  unless xs.length == r.moves.length do throw s!"{xs.length} arms and {r.moves.length} places"
  for x in xs, f in r.moves, i in [0:xs.length] do
    unless same m f x do throw s!"arm {i} is not the same"

end Asking

/-- info: 'Tarn.Tx.DAG.Asking.asked_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Asking.asked_same

end Tarn.Tx.DAG

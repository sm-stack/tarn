/- Proofs about Bundle.lean, in no statement.

   1. What `Runs` says holds of a bundle too (`Runs.bundle`).
   2. A real call sent on whole is the same call (`delegated_self`).
   3. A facet that puts one byte before what it reverts with, behind a router
      that takes it off, does what its source says (`facet_runs`). In a static
      frame a facet that halts and one that reverts with no data give the same
      answer without that byte, and their trees differ. -/
import Tarn.Tx.Bundle
import Tarn.Tx.Calls
import Tarn.Tx.Logs
import Tarn.Proof.Machine
import Tarn.Tx.Image
import Tarn.Tx.Open

namespace Tarn.EVM
open Tx
open Kernel (bytesAt_length bytesAt_lt loadWord_lt)

theorem From.enters {cd : TxCall} {code : List Nat} : ∀ {r : Run} {m : State}, From cd code m r → Enters cd code m r
  | .ask .., _, ⟨n,k,h,next⟩ => .ask n k h fun a => (next a).enters
  | .pure .., _, ⟨n,h⟩ | .raw .., _, ⟨n,h⟩ | .reverts _, _, ⟨n,h⟩ | .halts, _, ⟨n,h⟩
  | .destroys .., _, ⟨n,h⟩ => .done n h

/-- A code that enters nothing is a bundle of one. -/
theorem Runs.bundle {cd : TxCall} {own : Own} {code : List Nat} {r : Run} (h : Runs cd own code r) :
    RunsBundle cd own code r := From.enters h

/-- A closed word region has no authority over the caller's account.
    Both successful and reverting executions implement the lifted source. -/
theorem Runs.closedRegion {cd : TxCall} {own : Own} {code : List Nat}
    (f : Surface.Pure (List Nat))
    (h : Runs cd own code (ended own (Outcome.of (f cd.toCall)))) :
    RunsBundle cd own code ((View.toTx (liftM f)) cd own) := by
  have same : View.toTx (liftM f) cd own = ended own (Outcome.of (f cd.toCall)) := by
    unfold View.toTx
    have read : (liftM f : View (List Nat)) cd own = f cd.toCall := rfl
    rw [read]
    cases f cd.toCall <;> rfl
  rw [same]
  exact h.bundle

/-- Where the code ends without a question, that is its one tree. -/
theorem Enters.ends {cd : TxCall} {code : List Nat} {m : State} {r out : Run} {n : Nat} (h : Enters cd code m r)
    (e : segment cd code n m = some (.done out)) : r = out := by
  have same {k x} (g : segment cd code k m = some x) : x = .done out := by
    have h := segment_more n k cd code _ _ e
    have g := segment_more k n cd code _ _ g
    rw [Nat.add_comm] at g
    exact Option.some.inj (g.symm.trans h)
  cases h with
  | done _ g => exact Boundary.done.inj (same g)
  | ask _ _ g | enter _ _ g => cases same g

/-- Where it asks a DELEGATECALL, the tree has the question, or the call is
    closed and the tree is a graft. It is nothing else. -/
theorem Enters.asks {cd : TxCall} {code : List Nat} {m : State} {r : Run} {n addr gas : Nat} {input : List Nat}
    {s : Own} {k : Reply → State} (h : Enters cd code m r)
    (e : segment cd code n m = some (.ask (.delegate addr gas input) s k)) :
    (∃ f, r = .ask (.delegate addr gas input) s f ∧ ∀ a, Enters cd code (k a) (f a)) ∨
    (gas = W - 1 ∧ Precompile.ofAddr addr = none ∧ cd.chain.codeAt addr ≠ [] ∧ ∃ callee f,
      Enters (cd.delegated input) (cd.chain.codeAt addr) (start s) callee ∧
      (∀ a, Enters cd code (k a) (f a)) ∧ (∀ d, (f (.failed d)).Fails) ∧ callee.Graft s f r) := by
  have same {j x} (g : segment cd code j m = some x) : x = .ask (.delegate addr gas input) s k := by
    have h := segment_more n j cd code _ _ e
    have g := segment_more j n cd code _ _ g
    rw [Nat.add_comm] at g
    exact Option.some.inj (g.symm.trans h)
  cases h with
  | done _ g => cases same g
  | ask _ _ g next => cases same g; exact .inl ⟨_,rfl,next⟩
  | enter _ _ g plain known runs next fails graft =>
    cases same g; exact .inr ⟨rfl,plain,known,_,_,runs,next,fails,graft⟩

/-! ### What a frame can end with -/

/-- The words, bytes and lengths that the machine leaves at an end. -/
def Shaped : Run → Prop
  | .pure ws _ => 32 * ws.length < W ∧ ∀ w ∈ ws, w < W
  | .raw d _ => d.length < W ∧ d.length % 32 ≠ 0 ∧ ∀ b ∈ d, b < 256
  | .reverts d => d.length < W ∧ ∀ b ∈ d, b < 256
  | .halts | .destroys .. => True
  | .ask _ _ k => ∀ a, Shaped (k a)

private def Boundary.Shaped : Boundary → Prop
  | .done r => EVM.Shaped r
  | .ask .. => True

private def Action.Shaped : Action → Prop
  | .exit b => b.Shaped
  | _ => True

private theorem step_shaped (cd : TxCall) (code : List Nat) (m : State) (words : Words m) :
    (step cd code m).Shaped := by
  unfold step
  split
  · unfold execute
    dsimp only
    split
    all_goals repeat' first
      | trivial
      | exact ⟨by decide,fun _ m => nomatch m⟩
      | split
    · rename_i len _ e _ _
      have small : len < W := words len (by rw [e]; simp)
      refine ⟨?_,fun w hw => ?_⟩
      · rw [List.length_map,List.length_range]; omega
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
        exact loadWord_lt _ _
    · rename_i len _ e _ odd
      exact ⟨by rw [bytesAt_length]; exact words len (by rw [e]; simp),by rwa [bytesAt_length],bytesAt_lt _ _ _⟩
    · rename_i len _ e _
      exact ⟨by rw [bytesAt_length]; exact words len (by rw [e]; simp),bytesAt_lt _ _ _⟩
  · trivial

private theorem segment_shaped {cd : TxCall} {code : List Nat} : ∀ (n : Nat) (m : State), Words m →
    ∀ {b : Boundary}, segment cd code n m = some b →
      b.Shaped ∧ Action.words (.exit b)
  | 0, _, _, _, h => by cases h
  | n+1, m, words, b, h => by
    have after := step_words cd code m words
    have ends := step_shaped cd code m words
    rw [segment] at h
    cases s : step cd code m with
    | next m' => rw [s] at h after; exact segment_shaped n m' after h
    | stuck => rw [s] at h; cases h
    | exit b' =>
      rw [s] at h after ends
      cases h
      exact ⟨ends,after⟩
    | invoke cd' code' k =>
      rw [s] at h after
      dsimp only at h
      split at h
      · exact segment_shaped n _ (after _) h
      · cases h

theorem From.shaped {cd : TxCall} {code : List Nat} : ∀ {r : Run} {m : State}, Words m → From cd code m r → Shaped r
  | .ask .., _, w, ⟨n,_,h,next⟩ => fun a => (next a).shaped ((segment_shaped n _ w h).2 a)
  | .pure .., _, w, ⟨n,h⟩ | .raw .., _, w, ⟨n,h⟩ | .reverts _, _, w, ⟨n,h⟩ => (segment_shaped n _ w h).1
  | .halts, _, _, _ | .destroys .., _, _, _ => trivial

end Tarn.EVM

namespace Tarn.Tx
open EVM (Enters Shaped RunsBundle start)
open Kernel (bytesAt_length)

/-! ### A call sent on whole -/

private theorem bytesAt_getD (f : Nat → Nat) : ∀ (n o i : Nat),
    (bytesAt f o n).getD i 0 = if i < n then f (o+i) % 256 else 0
  | 0, _, _ => by simp [bytesAt]
  | n+1, o, 0 => by simp [bytesAt]
  | n+1, o, i+1 => by
    rw [bytesAt,List.getD_cons_succ,bytesAt_getD f n (o+1) i]
    simp only [Nat.add_lt_add_iff_right,Nat.add_assoc,Nat.add_comm 1]

/-- All that a real call has is its calldata and what a delegate keeps. -/
theorem delegated_self {cd : TxCall} (real : cd.Padded) : cd.delegated (bytesAt cd.data 0 cd.size) = cd := by
  obtain ⟨⟨⟩⟩ := cd
  obtain ⟨_,bytes,zero⟩ := real
  simp only [TxCall.delegated,bytesAt_length,TxCall.mk.injEq,Call.mk.injEq,and_true]
  funext i
  rw [bytesAt_getD,Nat.zero_add]
  split
  · exact Nat.mod_eq_of_lt (bytes i)
  · exact (zero i (Nat.le_of_not_lt ‹_›)).symm

/-! ### The byte before a revert -/

/-- The tree of a facet: what the source does, with one byte before the data
    of each revert. -/
def Run.marked (byte : Nat) : Run → Run
  | .reverts d => .reverts (byte :: d)
  | .ask q s k => .ask q s fun a => marked byte (k a)
  | r => r

/-- No path ends in SELFDESTRUCT. -/
def Run.Stays : Run → Prop
  | .destroys .. => False
  | .ask _ _ k => ∀ a, Stays (k a)
  | _ => True

/-- What a router does with the data of a facet that failed: it copies all but
    the first byte. Where there is none, RETURNDATACOPY runs past the end. -/
def unmarked (d : List Nat) : Run :=
  let n := wsub (d.length % W) 1
  if 1 + n ≤ d.length then .reverts (((d.drop 1).take n).map (· % 256)) else .halts

/-- What a router does with the reply of a facet: it returns the data, or
    reverts without the byte. -/
def handed (own : Own) : Reply → Run
  | .failed d => unmarked d
  | .ok d st added => output (replyBytes d) (own.afterCall st added)

/-- It fails after every failed reply, out of gas or past the depth too. -/
theorem handed_fails (own : Own) (d : List Nat) : (handed own (.failed d)).Fails := by
  simp only [handed,unmarked]
  split <;> trivial

private theorem bytes_same {d : List Nat} (h : ∀ b ∈ d, b < 256) : d.map (· % 256) = d :=
  (List.map_congr_left fun b m => Nat.mod_eq_of_lt (h b m)).trans (List.map_id d)

theorem unmarked_nil : unmarked [] = .halts := by
  unfold unmarked
  exact ite_eq_right (by decide)

theorem unmarked_cons {b : Nat} {d : List Nat} (short : d.length + 1 < W) (bytes : ∀ b ∈ d, b < 256) :
    unmarked (b :: d) = .reverts d := by
  have n : wsub ((b :: d).length % W) 1 = d.length := by
    rw [List.length_cons,Nat.mod_eq_of_lt short]
    have short : d.length + 1 < 2^256 := short
    show (2^256 + (d.length + 1) - 1) % 2^256 = d.length
    omega
  unfold unmarked
  dsimp only
  rw [n,ite_eq_left (by simp only [List.length_cons]; omega),List.drop_one,List.tail_cons,List.take_length,
    bytes_same bytes]

theorem replyBytes_same {d : List Nat} (short : d.length < W) (bytes : ∀ b ∈ d, b < 256) :
    replyBytes d = d := by
  rw [replyBytes,Nat.mod_eq_of_lt short,List.take_length,bytes_same bytes]

theorem heard {own s : Own} (h : own.logs <+: s.logs) :
    own.afterCall s.store (s.logs.drop own.logs.length) = s := by
  obtain ⟨more,e⟩ := h
  obtain ⟨st,logs⟩ := s
  cases e
  exact congrArg (Own.mk st) (congrArg (own.logs ++ ·) List.drop_left)

/-- The words that a facet returned are those that its router returns. -/
theorem output_words {ws : List Nat} (small : ∀ w ∈ ws, w < W) (s : Own) : output (wordsBytes ws) s = .pure ws s := by
  unfold output
  rw [wordsBytes_length,ite_eq_left (Nat.mul_mod_right ..),Nat.mul_div_cancel_left _ (by decide),EVM.readWords_eq]
  refine congrArg (RunWith.pure · s) (List.ext_getElem (by rw [List.length_map,List.length_range]) fun i _ lt => ?_)
  have word := wordAt_words [] ws i lt
  rw [List.append_nil,Nat.mod_eq_of_lt (small _ (List.getElem_mem lt))] at word
  rw [List.getElem_map,List.getElem_range,Nat.zero_add]
  exact word

/-- Behind the router the facet's tree is the source's again. -/
theorem graft_marked {own : Own} {byte : Nat} : ∀ {t : Run} {ls : List Log}, own.logs <+: ls → t.Stays →
    Shaped (t.marked byte) → (t.marked byte).KeepsLogs ls → (t.marked byte).Graft own (handed own) t
  | .pure ws s, ls, before, _, ⟨short,small⟩, logs => by
    simp only [Run.marked,Run.Graft,handed]
    rw [heard (before.trans logs),Kernel.flatMap_wordBytes,
      replyBytes_same (by rw [wordsBytes_length]; exact short) (wordsBytes_lt ws),output_words small]
  | .raw d s, ls, before, _, ⟨short,odd,bytes⟩, logs => by
    simp only [Run.marked,Run.Graft,handed]
    rw [heard (before.trans logs),replyBytes_same short bytes,output,ite_eq_right odd]
  | .reverts d, _, _, _, ⟨short,bytes⟩, _ =>
    (unmarked_cons short fun b m => bytes b (.tail _ m)).symm
  | .destroys .., _, _, stays, _, _ => stays.elim
  | .halts, _, _, _, _, _ => unmarked_nil.symm
  | .ask _ _ k, _, before, stays, shaped, logs =>
    ⟨k,rfl,fun a => graft_marked (before.trans logs.1) (stays a) (shaped a) (logs.2 a)⟩

/-- A router that sends a call on whole and hands back what it hears, before
    a facet that puts a byte before each revert: together they do what the
    facet's source says, on every real call. -/
theorem facet_runs {cd : TxCall} {pre : Own} {router facet : List Nat} {addr byte : Nat} {source : Run}
    (real : cd.Padded) (plain : Precompile.ofAddr addr = none)
    (held : cd.chain.codeAt addr = facet) (code : facet ≠ [])
    (enters : Runs cd pre router (.ask (.delegate addr (W-1) (bytesAt cd.data 0 cd.size)) pre (handed pre)))
    (runs : Runs cd pre facet (source.marked byte)) (stays : source.Stays) :
    RunsBundle cd pre router source := by
  obtain ⟨n,k,h,next⟩ := enters
  refine .enter n k h plain (held ▸ code) (callee := source.marked byte) ?_ (fun a => (next a).enters) (handed_fails pre) ?_
  · rw [delegated_self real,held]; exact EVM.From.enters runs
  · exact graft_marked (List.prefix_refl _) stays (EVM.From.shaped (m := start pre) (List.forall_mem_nil _) runs)
      (From.keepsLogs runs _ (List.prefix_refl _))

end Tarn.Tx

/- What the definitions of bytes in `Calls` have in common, for a Spec. It is
   no part of a statement. -/
import Tarn.Tx.Calls
import Tarn.Proof.Sound

namespace Tarn.Tx
open Surface Kernel

theorem relay_eq (d : List Nat) : relay d = returnBytes (replyBytes d) := rfl
theorem logWords_eq (topics data : List Nat) : logWords topics data = logBytes topics (wordsBytes data) := rfl

theorem head_words : ∀ (ws : List Nat) (as : List Arg) n, Arg.head (ws.map .word ++ as) n = ws ++ Arg.head as n
  | [],_,_ => rfl
  | w::ws,as,n => congrArg (w :: ·) (head_words ws as n)
theorem tails_words : ∀ (ws : List Nat) (as : List Arg), Arg.tails (ws.map .word ++ as) = Arg.tails as
  | [],_ => rfl
  | _::ws,as => tails_words ws as
theorem bytes_append (a b : List Nat) : wordsBytes (a ++ b) = wordsBytes a ++ wordsBytes b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append,wordsBytes,ih,List.append_assoc]

/-- `Tx.forward` is the case with one `bytes`, which comes last. -/
theorem forward_eq (sel : Nat) (args : List Nat) (b : CallBytes) :
    Tx.forward sel args b = b.bytes.toTx >>= fun d => pure (bytesOf 4 sel ++ encoded (args.map .word ++ [.ofBytes d])) := by
  funext cd s
  unfold Tx.forward CallArray.bytes Tx.packed View.need Core.req
  by_cases h : b.len < 2^64
  · simp only [h,decide_true,ite_true]
    refine congrArg (RunWith.pure · s) ?_
    unfold encoded Arg.ofBytes callData
    rw [head_words,tails_words]
    simp only [Arg.head,Arg.tails,List.length_append,List.length_map,List.length_cons,List.length_nil,bytes_append,
      bytesAt_length,List.append_nil,List.append_assoc]
    simp only [wordsBytes,List.append_nil,List.append_assoc]
  · simp only [h,decide_false]; rfl

/-- The answer of a method that returns an array of words. -/
theorem array_answer (ws : List Nat) : encoded [.ofWords ws] = wordsBytes (32 :: ws.length :: ws) := by
  simp only [encoded,Arg.ofWords,Arg.head,Arg.tails,List.length_cons,List.length_nil,List.append_nil,wordsBytes]

/-! ### Bytes are below 256 -/

theorem words_lt : ∀ ws, ∀ b ∈ wordsBytes ws, b < 256
  | [],_,h => by cases h
  | w::ws,b,h => by
    rcases List.mem_append.mp h with h | h
    · exact bytesOf_lt _ _ b h
    · exact words_lt ws b h

def Arg.fits : Arg → Prop
  | .word _ => True
  | .tail bs => ∀ b ∈ bs, b < 256

theorem encoded_lt (as : List Arg) (h : ∀ a ∈ as, a.fits) : ∀ b ∈ encoded as, b < 256 := by
  have go : ∀ as : List Arg, (∀ a ∈ as, a.fits) → ∀ b ∈ Arg.tails as, b < 256 := by
    intro as
    induction as with
    | nil => intro _ b h; cases h
    | cons a as ih =>
      intro h b hb
      have rest := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
      cases a with
      | word x => exact rest b hb
      | tail bs =>
        rcases List.mem_append.mp hb with hb | hb
        · exact h _ (List.mem_cons_self ..) b hb
        · exact rest b hb
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact words_lt _ b hb
  · exact go as h b hb

/-- info: 'Tarn.Tx.forward_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms forward_eq
/-- info: 'Tarn.Tx.encoded_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms encoded_lt
end Tarn.Tx

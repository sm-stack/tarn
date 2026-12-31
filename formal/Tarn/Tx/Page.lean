/- Relocate a straight span between ordered control, table and calldata
   operations. Compare decoded instructions so that changing a PUSH width
   does not change which operation is proved. -/
import Tarn.Tx.Transfer

namespace Tarn.Tx.PackedCall
open EVM (From frame)

/-- Instructions independent of the account, input, layout and call value.
    KECCAK uses the chain shared by the caller and all its satellites. -/
def stationary : Instr → Bool
  | .staticcall | .extcodecopy | .codecopy | .cdload | .cdsize | .cdcopy
  | .callvalue | .jump | .jumpi | .ret | .revert => false
  | _ => true

/-- The same fallthrough instructions occur in both images. A transfer
    stub, if needed, comes after the last instruction of the span. -/
def straight (code page : List Nat) (pc p next dest : Nat) (ops : List Instr) : Bool :=
  ops.all stationary && decide (path code pc ops = some next) &&
    (path page p ops).any fun stop => edge page stop dest

private theorem placed {original cd : TxCall} {i : Instr}
    (same : original.chain = cd.chain) (ok : stationary i = true)
    (code page : List Nat) (pc p next q : Nat) (st : List Nat) (mem : Nat → Nat) :
    execI original.toCall code i next ⟨pc,st,mem⟩ = .fail ∨
    ∃ st' mem', execI original.toCall code i next ⟨pc,st,mem⟩ = .next ⟨next,st',mem'⟩ ∧
      execI cd.toCall page i q ⟨p,st,mem⟩ = .next ⟨q,st',mem'⟩ := by
  cases i <;> try contradiction
  all_goals
    simp only [execI,same]
    repeat' first | exact Or.inl rfl | exact Or.inr ⟨_,_,rfl,rfl⟩ | split

/-- A span in the flat execution consumes exactly one unit of fuel for
    each instruction. Its continuation may have a different fuel, account,
    and outcome in the packed execution. -/
theorem straight_ok {original cd : TxCall} {code page own ret out owner buffer result next dest}
    (same : original.chain = cd.chain) (ops : List Instr) {pc p st mem fuel}
    (ok : straight code page pc p next dest ops = true)
    (run : EVM.segment original code fuel (frame ⟨pc,st,mem⟩ owner buffer) = some (.done result))
    (k : ∀ st' mem', EVM.segment original code (fuel-ops.length)
      (frame ⟨next,st',mem'⟩ owner buffer) = some (.done result) →
      From cd page (frame ⟨dest,st',mem'⟩ own ret) out) :
    From cd page (frame ⟨p,st,mem⟩ own ret) out := by
  induction ops generalizing pc p st mem fuel with
  | nil =>
    simp only [straight,path,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq,Option.any_some] at ok
    obtain ⟨⟨_,rfl⟩,go⟩ := ok
    exact edge_ok go (k st mem run)
  | cons i ops ih =>
    simp only [straight,Bool.and_eq_true,List.all_cons,decide_eq_true_eq,Option.any_eq_true] at ok
    obtain ⟨⟨⟨plain,rest⟩,src⟩,stop,dst,go⟩ := ok
    obtain ⟨a,here,src⟩ := PackedCall.cons src
    obtain ⟨b,there,dst⟩ := PackedCall.cons dst
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      have closed : i ≠ .staticcall ∧ i ≠ .extcodecopy := by
        constructor <;> intro eq <;> subst i <;> contradiction
      rw [EVM.segment,EVM.step,show EVM.fetch code (frame ⟨pc,st,mem⟩ owner buffer).pc = _ from here] at run
      dsimp only at run
      rcases placed same plain code page pc p a b st mem with fail | ⟨st',mem',left,right⟩
      · have stuck := EVM.base_step original code (frame ⟨pc,st,mem⟩ owner buffer) a i (by
          unfold EVM.Opens
          split
          · exact absurd rfl closed.1
          · exact absurd rfl closed.2
          · exact id)
        change EVM.Agrees owner _ (execI original.toCall code i a ⟨pc,st,mem⟩) _ at stuck
        rw [fail] at stuck
        rw [show EVM.execute _ _ _ _ _ = .stuck from stuck] at run
        contradiction
      · rw [stock_next left owner buffer closed] at run
        refine onward (step_next there right closed) (ih ?_ run ?_)
        · simp only [straight,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true]
          exact ⟨⟨rest,src⟩,stop,dst,go⟩
        · simpa only [List.length_cons,Nat.succ_sub_succ_eq_sub] using k

end Tarn.Tx.PackedCall

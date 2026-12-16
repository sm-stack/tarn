/- A fixed response buffer can encode a variable number of result words.
The first word counts the payload and is never part of the response.
An oversized count cannot expose memory past the end of the buffer. -/
import Adder.Proof.Rom

namespace Adder.Kernel.CountedReturn

def program (slots : Nat) : List Instr :=
  [.push 0, .mload, .dup 1, .push slots, .swap 1, .lt, .mul, .push 5, .shl, .push 32]

def count (slots n : Nat) := if n < slots then n else 0

theorem setup (cd : Call) (code s : List Nat) (m : Nat → Nat) (slots : Nat)
    (fit : 32 * slots < W) :
    Rom.Block cd code (program slots) s m (32 :: (32 * count slots (loadWord m 0)) :: s) m := by
  let n := loadWord m 0
  let b := if n < slots then 1 else 0
  let l := count slots n
  have bound : 32 * l < W := by unfold l count; split <;> omega
  have mul : b*n % W = l := by
    rw [show b*n = l by unfold b l count; split <;> simp, Nat.mod_eq_of_lt (by omega)]
  unfold program
  refine .cons (t := 0::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := n::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := slots::n::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := n::slots::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := b::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := l::s) (n := m) (fun _ _ => ?_) <|
    .cons (t := 5::l::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := (32*l)::s) (n := m) (fun _ _ => ?_) <|
    .cons (fun _ _ => rfl) .nil
  · simp only [execI, mul]
  · simp only [execI, ite_eq_left (by decide : 5 < 256), show 2^5 = 32 by decide,
      Nat.mul_comm l 32, Nat.mod_eq_of_lt bound]

theorem takeWords (m : Nat → Nat) (o l n : Nat) (h : n ≤ l) :
    (readWords m o l).take n = readWords m o n := by
  induction n generalizing l o with
  | zero => simp [readWords]
  | succ n ih =>
    cases l with
    | zero => omega
    | succ l => simp only [readWords,List.take_succ_cons,ih (o+32) l (by omega)]

theorem finish {g : List Node} {c : Ctx} {pc last slots : Nat}
    (hc : CtxOk g c) (cd : Call) (s : List Nat) (m : Nat → Nat)
    (fit : 32 * (slots+1) < W)
    (h : Rom.trace c (program (slots+1)) pc = some last)
    (ret : c.instr last = some (.ret,1)) :
    Reaches cd c.code ⟨pc,s,m⟩ (.returns
      ((readWords m 32 slots).take (count (slots+1) (loadWord m 0)))) := by
  have le : count (slots+1) (loadWord m 0) ≤ slots := by unfold count; split <;> omega
  rw [takeWords _ _ _ _ le]
  apply Rom.Block.back hc (back_reaches cd c.code _) (setup cd _ s m _ fit) h
  apply reaches_done
  simp [step, instr_decode hc ret, execI]

end Adder.Kernel.CountedReturn

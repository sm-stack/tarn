/- Compare the same code and outcome with duplicated and shared tails.
   PUSH1 offsets suffice for the measured range of one to eight forks. -/
import Tarn.TxProto.Programs
import Tarn.TxProto.Sound

namespace Tarn.TxProto.Diamonds

-- Repeated diamonds with unequal path lengths. Each tests a different
-- calldata word. The arms restore the incoming stack before the join.
def code : Nat → Nat → List Nat
  | 0, _ => [0x5b,0x5f,0x5f,0xf3]
  | n+1, pc =>
    [0x5b,0x60,32*n,0x35,0x60,pc+12,0x57,0x5f,0x50,0x60,pc+15,0x56,0x5b,0x33,0x50]
      ++ code n (pc+15)

def path : Nat → Nat → Segments
  | 0, pc => .last {pc} 4 (.ret .init none)
  | n+1, pc => .link {pc} 9 (.branch (.arg (32*n)) .join .join) (path n (pc+15))

def tree : Nat → Plan
  | 0 => .ret .init none
  | n+1 => .branch (.arg (32*n)) (tree n) (tree n)

def splitCheck (n : Nat) := checkSegments (code n 0) (path n 0)
def wholeCheck (n : Nat) := check (code n 0) (9*n+4) entry (tree n)

-- Count inspected branch nodes in the two certificate representations.
def forks : Plan → Nat
  | .branch _ f j => 1 + forks f + forks j
  | .calls _ _ _ _ f j | .asks _ _ _ f j => forks f + forks j
  | .write p | .bounds _ _ p => forks p
  | _ => 0

def pathForks : Segments → Nat
  | .last _ _ p => forks p
  | .link _ _ p rest => forks p + pathForks rest

theorem fork_counts (n pc : Nat) :
    pathForks (path n pc) = n ∧ forks (tree n) + 1 = 2^n := by
  induction n generalizing pc with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := ih (pc+15)
    simp only [path, pathForks, tree, forks, Nat.pow_succ, h.1]
    constructor
    · exact Nat.add_comm 1 n
    · rw [Nat.mul_two, ← h.2, Nat.add_assoc (1 + forks (tree n)), Nat.add_comm 1]

-- An arbitrary number of shared tails has the same meaning and no
-- external obligations. The induction never expands both subtrees.
theorem meaning (n pc : Nat) (e : Env) (tail : Tail) (bytes : List Nat) :
    (path n pc).Ready bytes tail e ∧
    (path n pc).den tail e = .pure [] (e.worlds 0) ∧
    (tree n).den tail e = .pure [] (e.worlds 0) := by
  induction n generalizing pc with
  | zero => exact ⟨trivial, rfl, rfl⟩
  | succ n ih =>
    have h := ih (pc+15)
    simp only [path, tree, Segments.Ready, Segments.den, Plan.Needs, Plan.den,
      Plan.eval, ite_self]
    exact h

theorem eight_checked : splitCheck 8 = true := by decide +kernel

end Tarn.TxProto.Diamonds

import Adder.KernelProps

namespace Adder.Kernel

private theorem holdsAppend (t : Trie Node) (xs ys : List Node) (i : Nat)
    (l : t.holds xs i = true) (r : t.holds ys (i + xs.length) = true) :
    t.holds (xs ++ ys) i = true := by
  induction xs generalizing i with
  | nil => simpa using r
  | cons x xs ih =>
    simp only [Trie.holds, Bool.and_eq_true] at l
    simp only [List.cons_append, Trie.holds, Bool.and_eq_true]
    exact ⟨l.1, ih (i+1) l.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using r)⟩

/-- Check the two ranges independently, with the original length obligation. -/
theorem graphSplit (g : List Node) (t : Trie Node) (n k : Nat)
    (a : t.holds (g.take k) 0 = true)
    (b : t.holds (g.drop k) (g.take k).length = true)
    (h : g.length = n) : graphOk g t n = true := by
  have ok := holdsAppend t (g.take k) (g.drop k) 0 a (by simpa using b)
  simp only [List.take_append_drop] at ok
  simp only [graphOk, ok, h, decide_true, Bool.and_self]

end Adder.Kernel

/-
The kernel language: a list of nodes, each naming earlier nodes by position.
`eval` is its meaning and the reference every bytecode theorem is stated against.

A node list may also be the body of a region, such as one turn of a loop. Then
`var` nodes name the region's parameters, whose values come from an `Env`. A
whole kernel has no parameters and is evaluated with `noEnv`.
-/

namespace Adder

/-- BN254 scalar field modulus. -/
def P : Nat := 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001

inductive Node where
  /-- The calldata word at byte offset `off`, read as its residue. -/
  | input (off : Nat)
  | const (c : Nat)
  | add (x y : Nat)
  | mul (x y : Nat)
  /-- Parameter `j` of the region this list is the body of, read as its residue. -/
  | var (j : Nat)
  deriving DecidableEq, Repr

/-- Calldata, as the 32-byte word found at each byte offset. -/
abbrev Calldata := Nat → Nat

/-- The values of a region's parameters. -/
abbrev Env := Nat → Nat

/-- For a node list with no parameters. -/
def noEnv : Env := fun _ => 0

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth l i

def nodeAt : List Node → Nat → Option Node
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => nodeAt l i

/-- Value of one node, given the values of the nodes before it. -/
def evalNode (cd : Calldata) (env : Env) (vals : List Nat) : Node → Nat
  | .input off => cd off % P
  | .const c => c % P
  | .add x y => (nth vals x + nth vals y) % P
  | .mul x y => (nth vals x * nth vals y) % P
  | .var j => env j % P

def evalFrom (cd : Calldata) (env : Env) : List Node → List Nat → List Nat
  | [], acc => acc
  | n :: ns, acc => evalFrom cd env ns (acc ++ [evalNode cd env acc n])

/-- Values of all nodes, in order. -/
def eval (cd : Calldata) (env : Env) (g : List Node) : List Nat := evalFrom cd env g []

/-- Value of node `i`. -/
def den (cd : Calldata) (env : Env) (g : List Node) (i : Nat) : Nat := nth (eval cd env g) i

/-- A node reads only positions below `k`. -/
def ReadsBelow (k : Nat) : Node → Prop
  | .input _ => True
  | .const _ => True
  | .add x y => x < k ∧ y < k
  | .mul x y => x < k ∧ y < k
  | .var _ => True

theorem nth_append_left : ∀ (l r : List Nat) (i : Nat), i < l.length → nth (l ++ r) i = nth l i
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: l, r, i + 1, h => by
      have h' : i < l.length := by simpa using h
      simpa [nth] using nth_append_left l r i h'

theorem nth_append_length : ∀ (l : List Nat) (v : Nat), nth (l ++ [v]) l.length = v
  | [], _ => rfl
  | _ :: l, v => by simpa [nth] using nth_append_length l v

theorem evalFrom_prefix (cd : Calldata) (env : Env) :
    ∀ (ns : List Node) (acc : List Nat) (i : Nat), i < acc.length → nth (evalFrom cd env ns acc) i = nth acc i
  | [], _, _, _ => rfl
  | n :: ns, acc, i, h => by
      have h' : i < (acc ++ [evalNode cd env acc n]).length := by simp; omega
      rw [evalFrom, evalFrom_prefix cd env ns _ i h', nth_append_left _ _ _ h]

theorem evalNode_congr (cd : Calldata) (env : Env) {l l' : List Nat} {k : Nat} (h : ∀ i, i < k → nth l i = nth l' i) :
    ∀ n : Node, ReadsBelow k n → evalNode cd env l n = evalNode cd env l' n
  | .input _, _ => rfl
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .add x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .mul x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]

theorem evalFrom_at (cd : Calldata) (env : Env) :
    ∀ (ns : List Node) (acc : List Nat) (j : Nat) (n : Node),
      nodeAt ns j = some n → ReadsBelow (acc.length + j) n →
      nth (evalFrom cd env ns acc) (acc.length + j) = evalNode cd env (evalFrom cd env ns acc) n
  | [], _, _, _, h, _ => by simp [nodeAt] at h
  | m :: ms, acc, 0, n, h, hr => by
      have hm : m = n := by simpa [nodeAt] using h
      subst hm
      have hlen : acc.length < (acc ++ [evalNode cd env acc m]).length := by simp
      have hpre : ∀ i, i < acc.length → nth acc i = nth (evalFrom cd env (m :: ms) acc) i := by
        intro i hi
        have hi' : i < (acc ++ [evalNode cd env acc m]).length := by simp; omega
        rw [evalFrom, evalFrom_prefix cd env ms _ i hi', nth_append_left _ _ _ hi]
      rw [← evalNode_congr cd env hpre m (by simpa using hr)]
      rw [evalFrom, Nat.add_zero, evalFrom_prefix cd env ms _ _ hlen, nth_append_length]
  | m :: ms, acc, j + 1, n, h, hr => by
      have h' : nodeAt ms j = some n := by simpa [nodeAt] using h
      have hl : (acc ++ [evalNode cd env acc m]).length + j = acc.length + (j + 1) := by simp; omega
      have := evalFrom_at cd env ms (acc ++ [evalNode cd env acc m]) j n h' (by rw [hl]; exact hr)
      rw [hl] at this
      simpa [evalFrom] using this

/-- A node's value is its operation applied to the values it names. -/
theorem den_eq (cd : Calldata) (env : Env) (g : List Node) (r : Nat) (n : Node)
    (h : nodeAt g r = some n) (hr : ReadsBelow r n) : den cd env g r = evalNode cd env (eval cd env g) n := by
  have := evalFrom_at cd env g [] r n h (by simpa using hr)
  simpa [den, eval] using this

theorem den_add (cd : Calldata) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.add x y)) (hx : x < r) (hy : y < r) :
    den cd env g r = (den cd env g x + den cd env g y) % P := by
  rw [den_eq cd env g r _ h ⟨hx, hy⟩]; rfl

theorem den_mul (cd : Calldata) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.mul x y)) (hx : x < r) (hy : y < r) :
    den cd env g r = (den cd env g x * den cd env g y) % P := by
  rw [den_eq cd env g r _ h ⟨hx, hy⟩]; rfl

theorem den_const (cd : Calldata) (env : Env) (g : List Node) {r c : Nat} (h : nodeAt g r = some (.const c)) :
    den cd env g r = c % P := by
  rw [den_eq cd env g r _ h trivial]; rfl

theorem den_input (cd : Calldata) (env : Env) (g : List Node) {r off : Nat} (h : nodeAt g r = some (.input off)) :
    den cd env g r = cd off % P := by
  rw [den_eq cd env g r _ h trivial]; rfl

theorem den_var (cd : Calldata) (env : Env) (g : List Node) {r j : Nat} (h : nodeAt g r = some (.var j)) :
    den cd env g r = env j % P := by
  rw [den_eq cd env g r _ h trivial]; rfl

end Adder

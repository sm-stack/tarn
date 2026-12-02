/-
The kernel language: a list of nodes, each naming earlier nodes by position.
`eval` is its meaning and the reference every bytecode theorem is stated against.

A node is a number. Most are field elements: `add`, `mul` and the like give a
residue mod p. Some are words, kept as they are: a calldata word, a comparison,
a shift. What tells them apart is only what a node's operation does; a word
used in field arithmetic is first read as its residue with `ofWord`, and a
field element is already a word below p.

A kernel may also require some of its nodes to be nonzero. It is made of total
operations, so everything in it has a value whether or not a requirement
holds: `outcomeOf` says the call reverts if one fails, with the data of the
first that does, and returns the outputs if none does. When a requirement is
tested is not part of the meaning.

A node list may also be the body of a loop. Then `var` nodes name the body's
parameters, whose values come from an `Env`: the state carried from turn to
turn, and the number of turns left. A `pick` node is an entry of a table of
constants, chosen by a parameter. A `loop` node of the kernel is one
component of the state its loop ends in; `turns` says what that state is.
Loops do not nest: a body is evaluated with `noLoops`.
-/

namespace Adder

/-- BN254 scalar field modulus. -/
def P : Nat := 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001

/-- Words are the numbers below this. -/
def W : Nat := 2 ^ 256

/-! A word read as a signed number is in two's complement: negative from
    2^255 up, where it stands for itself minus 2^256. -/

def isNeg (x : Nat) : Bool := decide (2 ^ 255 ≤ x)

/-- The magnitude of a word read as a signed number. -/
def mag (x : Nat) : Nat := if 2 ^ 255 ≤ x then W - x else x

/-- The word for a magnitude and a sign. -/
def signed (negative : Bool) (m : Nat) : Nat := if negative then (W - m % W) % W else m % W

/-- Signed quotient, rounded toward zero; 0 where `y` is zero. -/
def sdivW (x y : Nat) : Nat := if y = 0 then 0 else signed (isNeg x != isNeg y) (mag x / mag y)

/-- Signed remainder, with the sign of `x`; 0 where `y` is zero. -/
def smodW (x y : Nat) : Nat := if y = 0 then 0 else signed (isNeg x) (mag x % mag y)

/-- 1 where `x` is below `y` as signed numbers, 0 where it is not. -/
def sltW (x y : Nat) : Nat :=
  if isNeg x = isNeg y then (if x < y then 1 else 0) else (if isNeg x = true then 1 else 0)

/-- `x` shifted right by `s` bits as a signed number: the sign fills in. -/
def sarW (s x : Nat) : Nat :=
  if 2 ^ 255 ≤ x then (if s < 256 then W - 1 - (W - 1 - x) / 2 ^ s else W - 1)
  else (if s < 256 then x / 2 ^ s else 0)

inductive Node where
  /-- The calldata word at byte offset `off`, read as its residue. -/
  | input (off : Nat)
  | const (c : Nat)
  | add (x y : Nat)
  | mul (x y : Nat)
  /-- `x` where `c` is not zero, `y` where it is. -/
  | ite (c x y : Nat)
  /-- The field element `-x`. -/
  | neg (x : Nat)
  /-- The calldata word at byte offset `off`, as it is. -/
  | word (off : Nat)
  /-- This number, as it is. -/
  | num (c : Nat)
  /-- A word read as a field element: its residue. -/
  | ofWord (x : Nat)
  /-- `x` shifted right by `k` bits. -/
  | shr (k x : Nat)
  /-- 1 where the two are equal, 0 where they are not. -/
  | eq (x y : Nat)
  /-- 1 where `x` is below `y`, 0 where it is not. -/
  | lt (x y : Nat)
  /-- 1 where `x` is zero, 0 where it is not. -/
  | isZero (x : Nat)
  /-- Bitwise and. -/
  | and (x y : Nat)
  /-- Sum, difference and product of words, wrapping at 2^256 as the EVM's do. -/
  | wadd (x y : Nat)
  | wsub (x y : Nat)
  | wmul (x y : Nat)
  /-- Quotient and remainder of words; 0 where `y` is zero. -/
  | wdiv (x y : Nat)
  | wmod (x y : Nat)
  /-- Bitwise or and exclusive or. -/
  | or (x y : Nat)
  | xor (x y : Nat)
  /-- Every bit of a word flipped. -/
  | not (x : Nat)
  /-- `x` shifted left by `k` bits, within 2^256. -/
  | shl (k x : Nat)
  /-- `x + y` and `x * y` modulo `n`, taken before any wrapping; 0 where `n` is zero. -/
  | waddmod (x y n : Nat)
  | wmulmod (x y n : Nat)
  /-- `x` shifted left or right by as many bits as the word `s` says: 0 from 256 on. -/
  | shlBy (s x : Nat)
  | shrBy (s x : Nat)
  /-- The same to the right for a signed number: `sarW`. -/
  | sar (s x : Nat)
  /-- Quotient, remainder and comparison of signed numbers: `sdivW`, `smodW`, `sltW`. -/
  | sdiv (x y : Nat)
  | smod (x y : Nat)
  | slt (x y : Nat)
  /-- `x` to the power `y`, within 2^256. -/
  | wexp (x y : Nat)
  /-- Parameter `j` of the loop this list is the body of, read as its residue. -/
  | var (j : Nat)
  /-- The entry of `table` at the bits of parameter `j` that `mask` keeps, read
      as its residue; 0 past the table's end. -/
  | pick (table : List Nat) (mask j : Nat)
  /-- Component `j` of the state a loop ends in. The loop starts from the
      values of nodes `init` and runs body number `body` as many times as the
      calldata word at byte offset `count` says. -/
  | loop (body count : Nat) (init : List Nat) (j : Nat)
  deriving DecidableEq, Repr

/-- Calldata, as the 32-byte word found at each byte offset. -/
abbrev Calldata := Nat → Nat

/-- The values of a region's parameters. -/
abbrev Env := Nat → Nat

/-- For a node list with no parameters. -/
def noEnv : Env := fun _ => 0

/-- What the loop bodies compute: the state body `b` reaches in `r` turns from `σ`. -/
abbrev Loops := Nat → Nat → List Nat → List Nat

/-- For a node list with no loop in it. -/
def noLoops : Loops := fun _ _ σ => σ

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth l i

def nodeAt : List Node → Nat → Option Node
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => nodeAt l i

/-- Value of one node, given the values of the nodes before it. -/
def evalNode (cd : Calldata) (L : Loops) (env : Env) (vals : List Nat) : Node → Nat
  | .input off => cd off % P
  | .const c => c % P
  | .add x y => (nth vals x + nth vals y) % P
  | .mul x y => (nth vals x * nth vals y) % P
  | .ite c x y => if nth vals c = 0 then nth vals y else nth vals x
  | .neg x => (P - nth vals x % P) % P
  | .word off => cd off
  | .num c => c
  | .ofWord x => nth vals x % P
  | .shr k x => nth vals x / 2 ^ k
  | .eq x y => if nth vals x = nth vals y then 1 else 0
  | .lt x y => if nth vals x < nth vals y then 1 else 0
  | .isZero x => if nth vals x = 0 then 1 else 0
  | .and x y => Nat.land (nth vals x) (nth vals y)
  | .wadd x y => (nth vals x + nth vals y) % W
  | .wsub x y => (nth vals x + W - nth vals y) % W
  | .wmul x y => (nth vals x * nth vals y) % W
  | .wdiv x y => if nth vals y = 0 then 0 else nth vals x / nth vals y
  | .wmod x y => if nth vals y = 0 then 0 else nth vals x % nth vals y
  | .or x y => Nat.lor (nth vals x) (nth vals y)
  | .xor x y => Nat.xor (nth vals x) (nth vals y)
  | .not x => W - 1 - nth vals x
  | .shl k x => (nth vals x * 2 ^ k) % W
  | .waddmod x y n => if nth vals n = 0 then 0 else (nth vals x + nth vals y) % nth vals n
  | .wmulmod x y n => if nth vals n = 0 then 0 else (nth vals x * nth vals y) % nth vals n
  | .shlBy s x => if nth vals s < 256 then (nth vals x * 2 ^ nth vals s) % W else 0
  | .shrBy s x => if nth vals s < 256 then nth vals x / 2 ^ nth vals s else 0
  | .sar s x => sarW (nth vals s) (nth vals x)
  | .sdiv x y => sdivW (nth vals x) (nth vals y)
  | .smod x y => smodW (nth vals x) (nth vals y)
  | .slt x y => sltW (nth vals x) (nth vals y)
  | .wexp x y => (nth vals x ^ nth vals y) % W
  | .var j => env j % P
  | .pick table mask j => nth table (Nat.land (env j) mask) % P
  | .loop b count init j => nth (L b (cd count) (init.map (nth vals))) j % P

def evalFrom (cd : Calldata) (L : Loops) (env : Env) : List Node → List Nat → List Nat
  | [], acc => acc
  | n :: ns, acc => evalFrom cd L env ns (acc ++ [evalNode cd L env acc n])

/-- Values of all nodes, in order. -/
def eval (cd : Calldata) (L : Loops) (env : Env) (g : List Node) : List Nat := evalFrom cd L env g []

/-- Value of node `i`. -/
def den (cd : Calldata) (L : Loops) (env : Env) (g : List Node) (i : Nat) : Nat := nth (eval cd L env g) i

/-- A loop body: its nodes, and for each component of the state the node that
    is its next value. The state has as many components as `next` has entries. -/
structure Body where
  nodes : List Node
  next : List Nat
  deriving DecidableEq

/-- A body's parameters when the state is `σ` and `r` turns are left:
    parameter `size` is `r`, the ones below it are the state. -/
def loopEnv (size : Nat) (σ : List Nat) (r : Nat) : Env :=
  fun j => if j = size then r else nth σ j

/-- One turn: the next state is the values of nodes `next` of the body. -/
def turn (cd : Calldata) (body : List Node) (next : List Nat) (size r : Nat) (σ : List Nat) : List Nat :=
  next.map (den cd noLoops (loopEnv size σ r) body)

/-- `r` turns, counting down to zero. -/
def turns (cd : Calldata) (body : List Node) (next : List Nat) (size : Nat) : Nat → List Nat → List Nat
  | 0, σ => σ
  | r + 1, σ => turns cd body next size r (turn cd body next size (r + 1) σ)

def bodyAt : List Body → Nat → Option Body
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => bodyAt l i

/-- The loops of a kernel with these bodies. -/
def loopsOf (cd : Calldata) (bodies : List Body) : Loops := fun b r σ =>
  match bodyAt bodies b with
  | some B => turns cd B.nodes B.next B.next.length r σ
  | none => σ

/-- What a call does: it returns words, or it reverts with some bytes of data. -/
inductive Outcome where
  | returns (out : List Nat)
  | reverts (data : List Nat)

/-- A kernel with requirements, each a node and the data to revert with. It
    reverts with the data of the first whose node is zero, and returns the
    nodes `outs` if none is. -/
def outcomeOf (cd : Calldata) (L : Loops) (env : Env) (g : List Node) (outs : List Nat) :
    List (Nat × List Nat) → Outcome
  | [] => .returns (outs.map (den cd L env g))
  | (r, data) :: reqs => if den cd L env g r = 0 then .reverts data else outcomeOf cd L env g outs reqs

/-- Every position in the list is below `k`. -/
def allBelow (k : Nat) : List Nat → Prop
  | [] => True
  | x :: l => x < k ∧ allBelow k l

/-- A node reads only positions below `k`. -/
def ReadsBelow (k : Nat) : Node → Prop
  | .input _ => True
  | .const _ => True
  | .add x y => x < k ∧ y < k
  | .mul x y => x < k ∧ y < k
  | .ite c x y => c < k ∧ x < k ∧ y < k
  | .neg x => x < k
  | .word _ => True
  | .num _ => True
  | .ofWord x => x < k
  | .shr _ x => x < k
  | .eq x y => x < k ∧ y < k
  | .lt x y => x < k ∧ y < k
  | .isZero x => x < k
  | .and x y => x < k ∧ y < k
  | .wadd x y => x < k ∧ y < k
  | .wsub x y => x < k ∧ y < k
  | .wmul x y => x < k ∧ y < k
  | .wdiv x y => x < k ∧ y < k
  | .wmod x y => x < k ∧ y < k
  | .or x y => x < k ∧ y < k
  | .xor x y => x < k ∧ y < k
  | .not x => x < k
  | .shl _ x => x < k
  | .waddmod x y n => x < k ∧ y < k ∧ n < k
  | .wmulmod x y n => x < k ∧ y < k ∧ n < k
  | .shlBy s x => s < k ∧ x < k
  | .shrBy s x => s < k ∧ x < k
  | .sar s x => s < k ∧ x < k
  | .sdiv x y => x < k ∧ y < k
  | .smod x y => x < k ∧ y < k
  | .slt x y => x < k ∧ y < k
  | .wexp x y => x < k ∧ y < k
  | .var _ => True
  | .pick _ _ _ => True
  | .loop _ _ init _ => allBelow k init

theorem nth_append_left : ∀ (l r : List Nat) (i : Nat), i < l.length → nth (l ++ r) i = nth l i
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: l, r, i + 1, h => by
      have h' : i < l.length := by simpa using h
      simpa [nth] using nth_append_left l r i h'

theorem nth_append_length : ∀ (l : List Nat) (v : Nat), nth (l ++ [v]) l.length = v
  | [], _ => rfl
  | _ :: l, v => by simpa [nth] using nth_append_length l v

theorem evalFrom_prefix (cd : Calldata) (L : Loops) (env : Env) :
    ∀ (ns : List Node) (acc : List Nat) (i : Nat), i < acc.length → nth (evalFrom cd L env ns acc) i = nth acc i
  | [], _, _, _ => rfl
  | n :: ns, acc, i, h => by
      have h' : i < (acc ++ [evalNode cd L env acc n]).length := by simp; omega
      rw [evalFrom, evalFrom_prefix cd L env ns _ i h', nth_append_left _ _ _ h]

theorem map_nth_congr {l l' : List Nat} {k : Nat} (h : ∀ i, i < k → nth l i = nth l' i) :
    ∀ init : List Nat, allBelow k init → init.map (nth l) = init.map (nth l')
  | [], _ => rfl
  | x :: xs, ⟨hx, hxs⟩ => by simp [List.map, h x hx, map_nth_congr h xs hxs]

theorem evalNode_congr (cd : Calldata) (L : Loops) (env : Env) {l l' : List Nat} {k : Nat} (h : ∀ i, i < k → nth l i = nth l' i) :
    ∀ n : Node, ReadsBelow k n → evalNode cd L env l n = evalNode cd L env l' n
  | .input _, _ => rfl
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .pick _ _ _, _ => rfl
  | .loop _ _ init _, hr => by simp [evalNode, map_nth_congr h init hr]
  | .ite c x y, ⟨hc, hx, hy⟩ => by simp [evalNode, h c hc, h x hx, h y hy]
  | .neg x, hx => by simp [evalNode, h x hx]
  | .word _, _ => rfl
  | .num _, _ => rfl
  | .ofWord x, hx => by simp [evalNode, h x hx]
  | .shr _ x, hx => by simp [evalNode, h x hx]
  | .eq x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .lt x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .isZero x, hx => by simp [evalNode, h x hx]
  | .and x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .wadd x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .wsub x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .wmul x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .wdiv x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .wmod x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .or x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .xor x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .not x, hx => by simp [evalNode, h x hx]
  | .shl _ x, hx => by simp [evalNode, h x hx]
  | .waddmod x y n, ⟨hx, hy, hn⟩ => by simp [evalNode, h x hx, h y hy, h n hn]
  | .wmulmod x y n, ⟨hx, hy, hn⟩ => by simp [evalNode, h x hx, h y hy, h n hn]
  | .shlBy s x, ⟨hs, hx⟩ => by simp [evalNode, h s hs, h x hx]
  | .shrBy s x, ⟨hs, hx⟩ => by simp [evalNode, h s hs, h x hx]
  | .sar s x, ⟨hs, hx⟩ => by simp [evalNode, h s hs, h x hx]
  | .sdiv x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .smod x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .slt x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .wexp x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .add x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .mul x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]

theorem evalFrom_at (cd : Calldata) (L : Loops) (env : Env) :
    ∀ (ns : List Node) (acc : List Nat) (j : Nat) (n : Node),
      nodeAt ns j = some n → ReadsBelow (acc.length + j) n →
      nth (evalFrom cd L env ns acc) (acc.length + j) = evalNode cd L env (evalFrom cd L env ns acc) n
  | [], _, _, _, h, _ => by simp [nodeAt] at h
  | m :: ms, acc, 0, n, h, hr => by
      have hm : m = n := by simpa [nodeAt] using h
      subst hm
      have hlen : acc.length < (acc ++ [evalNode cd L env acc m]).length := by simp
      have hpre : ∀ i, i < acc.length → nth acc i = nth (evalFrom cd L env (m :: ms) acc) i := by
        intro i hi
        have hi' : i < (acc ++ [evalNode cd L env acc m]).length := by simp; omega
        rw [evalFrom, evalFrom_prefix cd L env ms _ i hi', nth_append_left _ _ _ hi]
      rw [← evalNode_congr cd L env hpre m (by simpa using hr)]
      rw [evalFrom, Nat.add_zero, evalFrom_prefix cd L env ms _ _ hlen, nth_append_length]
  | m :: ms, acc, j + 1, n, h, hr => by
      have h' : nodeAt ms j = some n := by simpa [nodeAt] using h
      have hl : (acc ++ [evalNode cd L env acc m]).length + j = acc.length + (j + 1) := by simp; omega
      have := evalFrom_at cd L env ms (acc ++ [evalNode cd L env acc m]) j n h' (by rw [hl]; exact hr)
      rw [hl] at this
      simpa [evalFrom] using this

/-- A node's value is its operation applied to the values it names. -/
theorem den_eq (cd : Calldata) (L : Loops) (env : Env) (g : List Node) (r : Nat) (n : Node)
    (h : nodeAt g r = some n) (hr : ReadsBelow r n) :
    den cd L env g r = evalNode cd L env (eval cd L env g) n := by
  have := evalFrom_at cd L env g [] r n h (by simpa using hr)
  simpa [den, eval] using this

theorem den_add (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.add x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = (den cd L env g x + den cd L env g y) % P := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_mul (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.mul x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = (den cd L env g x * den cd L env g y) % P := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_const (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r c : Nat}
    (h : nodeAt g r = some (.const c)) : den cd L env g r = c % P := by
  rw [den_eq cd L env g r _ h trivial]; rfl

theorem den_input (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r off : Nat}
    (h : nodeAt g r = some (.input off)) : den cd L env g r = cd off % P := by
  rw [den_eq cd L env g r _ h trivial]; rfl

theorem den_ite (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r c x y : Nat}
    (h : nodeAt g r = some (.ite c x y)) (hc : c < r) (hx : x < r) (hy : y < r) :
    den cd L env g r = if den cd L env g c = 0 then den cd L env g y else den cd L env g x := by
  rw [den_eq cd L env g r _ h ⟨hc, hx, hy⟩]; rfl

theorem den_neg (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x : Nat}
    (h : nodeAt g r = some (.neg x)) (hx : x < r) : den cd L env g r = (P - den cd L env g x % P) % P := by
  rw [den_eq cd L env g r _ h hx]; rfl

theorem den_word (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r off : Nat}
    (h : nodeAt g r = some (.word off)) : den cd L env g r = cd off := by
  rw [den_eq cd L env g r _ h trivial]; rfl

theorem den_num (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r c : Nat}
    (h : nodeAt g r = some (.num c)) : den cd L env g r = c := by
  rw [den_eq cd L env g r _ h trivial]; rfl

theorem den_ofWord (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x : Nat}
    (h : nodeAt g r = some (.ofWord x)) (hx : x < r) : den cd L env g r = den cd L env g x % P := by
  rw [den_eq cd L env g r _ h hx]; rfl

theorem den_shr (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r k x : Nat}
    (h : nodeAt g r = some (.shr k x)) (hx : x < r) : den cd L env g r = den cd L env g x / 2 ^ k := by
  rw [den_eq cd L env g r _ h hx]; rfl

theorem den_eqNode (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.eq x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = if den cd L env g x = den cd L env g y then 1 else 0 := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_lt (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.lt x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = if den cd L env g x < den cd L env g y then 1 else 0 := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_isZero (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x : Nat}
    (h : nodeAt g r = some (.isZero x)) (hx : x < r) :
    den cd L env g r = if den cd L env g x = 0 then 1 else 0 := by
  rw [den_eq cd L env g r _ h hx]; rfl

theorem den_and (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.and x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = Nat.land (den cd L env g x) (den cd L env g y) := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_var (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r j : Nat}
    (h : nodeAt g r = some (.var j)) : den cd L env g r = env j % P := by
  rw [den_eq cd L env g r _ h trivial]; rfl

theorem den_wadd (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.wadd x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = (den cd L env g x + den cd L env g y) % W := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_wsub (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.wsub x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = (den cd L env g x + W - den cd L env g y) % W := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_wmul (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.wmul x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = (den cd L env g x * den cd L env g y) % W := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_wdiv (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.wdiv x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = if den cd L env g y = 0 then 0 else den cd L env g x / den cd L env g y := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_wmod (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.wmod x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = if den cd L env g y = 0 then 0 else den cd L env g x % den cd L env g y := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_or (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.or x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = Nat.lor (den cd L env g x) (den cd L env g y) := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_xor (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.xor x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = Nat.xor (den cd L env g x) (den cd L env g y) := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_not (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x : Nat}
    (h : nodeAt g r = some (.not x)) (hx : x < r) : den cd L env g r = W - 1 - den cd L env g x := by
  rw [den_eq cd L env g r _ h hx]; rfl

theorem den_shl (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r k x : Nat}
    (h : nodeAt g r = some (.shl k x)) (hx : x < r) : den cd L env g r = (den cd L env g x * 2 ^ k) % W := by
  rw [den_eq cd L env g r _ h hx]; rfl

theorem den_waddmod (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y n : Nat}
    (h : nodeAt g r = some (.waddmod x y n)) (hx : x < r) (hy : y < r) (hn : n < r) :
    den cd L env g r =
      if den cd L env g n = 0 then 0 else (den cd L env g x + den cd L env g y) % den cd L env g n := by
  rw [den_eq cd L env g r _ h ⟨hx, hy, hn⟩]; rfl

theorem den_wmulmod (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y n : Nat}
    (h : nodeAt g r = some (.wmulmod x y n)) (hx : x < r) (hy : y < r) (hn : n < r) :
    den cd L env g r =
      if den cd L env g n = 0 then 0 else (den cd L env g x * den cd L env g y) % den cd L env g n := by
  rw [den_eq cd L env g r _ h ⟨hx, hy, hn⟩]; rfl

theorem den_shlBy (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r s x : Nat}
    (h : nodeAt g r = some (.shlBy s x)) (hs : s < r) (hx : x < r) :
    den cd L env g r = if den cd L env g s < 256 then (den cd L env g x * 2 ^ den cd L env g s) % W else 0 := by
  rw [den_eq cd L env g r _ h ⟨hs, hx⟩]; rfl

theorem den_shrBy (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r s x : Nat}
    (h : nodeAt g r = some (.shrBy s x)) (hs : s < r) (hx : x < r) :
    den cd L env g r = if den cd L env g s < 256 then den cd L env g x / 2 ^ den cd L env g s else 0 := by
  rw [den_eq cd L env g r _ h ⟨hs, hx⟩]; rfl

theorem den_sar (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r s x : Nat}
    (h : nodeAt g r = some (.sar s x)) (hs : s < r) (hx : x < r) :
    den cd L env g r = sarW (den cd L env g s) (den cd L env g x) := by
  rw [den_eq cd L env g r _ h ⟨hs, hx⟩]; rfl

theorem den_sdiv (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.sdiv x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = sdivW (den cd L env g x) (den cd L env g y) := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_smod (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.smod x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = smodW (den cd L env g x) (den cd L env g y) := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_slt (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.slt x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = sltW (den cd L env g x) (den cd L env g y) := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_wexp (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.wexp x y)) (hx : x < r) (hy : y < r) :
    den cd L env g r = (den cd L env g x ^ den cd L env g y) % W := by
  rw [den_eq cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_pick (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r mask j : Nat} {table : List Nat}
    (h : nodeAt g r = some (.pick table mask j)) :
    den cd L env g r = nth table (Nat.land (env j) mask) % P := by
  rw [den_eq cd L env g r _ h trivial]; rfl

theorem den_loop (cd : Calldata) (L : Loops) (env : Env) (g : List Node) {r b count j : Nat} {init : List Nat}
    (h : nodeAt g r = some (.loop b count init j)) (hinit : allBelow r init) :
    den cd L env g r = nth (L b (cd count) (init.map (den cd L env g))) j % P := by
  rw [den_eq cd L env g r _ h hinit]; rfl

theorem loopsOf_at (cd : Calldata) {bodies : List Body} {b : Nat} {B : Body} (h : bodyAt bodies b = some B)
    (r : Nat) (σ : List Nat) : loopsOf cd bodies b r σ = turns cd B.nodes B.next B.next.length r σ := by
  simp [loopsOf, h]

end Adder

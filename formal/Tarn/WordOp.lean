import Tarn.Lang

namespace Tarn

/-- The EVM's instructions that take words from the stack and leave one word,
    with nothing else read or changed. -/
inductive Op where
  | add | mul | sub | div | sdiv | mod | smod | addmod | mulmod | exp
  | lt | slt | eq | iszero | and | or | xor | not | shl | shr | sar | byte | clz
  deriving DecidableEq, Repr

/-- How many words the instruction takes. -/
def Op.arity : Op → Nat
  | .iszero => 1
  | .not | .clz => 1
  | .addmod => 3
  | .mulmod => 3
  | _ => 2

/-- The word the instruction leaves, from the words it takes, the top of the
    stack first. Sums, differences, products and powers wrap at 2^256; a
    division or a remainder by zero is 0; a shift takes its amount first and
    gives 0 from 256 bits on; BYTE takes first which byte, the most
    significant being byte 0, and gives 0 from byte 32 on. Zero if the words
    are not as many as it takes. -/
def Op.eval : Op → List Nat → Nat
  | .add, [a, b] => (a + b) % W
  | .mul, [a, b] => (a * b) % W
  | .sub, [a, b] => (a + W - b) % W
  | .div, [a, b] => if b = 0 then 0 else a / b
  | .sdiv, [a, b] => sdivW a b
  | .mod, [a, b] => if b = 0 then 0 else a % b
  | .smod, [a, b] => smodW a b
  | .addmod, [a, b, n] => if n = 0 then 0 else (a + b) % n
  | .mulmod, [a, b, n] => if n = 0 then 0 else (a * b) % n
  | .exp, [a, b] => (a ^ b) % W
  | .lt, [a, b] => if a < b then 1 else 0
  | .slt, [a, b] => sltW a b
  | .eq, [a, b] => if a = b then 1 else 0
  | .iszero, [a] => if a = 0 then 1 else 0
  | .and, [a, b] => Nat.land a b
  | .or, [a, b] => Nat.lor a b
  | .xor, [a, b] => Nat.xor a b
  | .clz, [a] => clzW a
  | .not, [a] => W - 1 - a
  | .shl, [shift, a] => if shift < 256 then (a * 2 ^ shift) % W else 0
  | .shr, [shift, a] => if shift < 256 then a / 2 ^ shift else 0
  | .sar, [shift, a] => sarW shift a
  | .byte, [i, a] => if i < 32 then a / 256 ^ (31 - i) % 256 else 0
  | _, _ => 0

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth l i

def allBelow (k : Nat) : List Nat → Prop
  | [] => True
  | x :: l => x < k ∧ allBelow k l

theorem nth_append_left : ∀ (l r : List Nat) (i : Nat), i < l.length → nth (l ++ r) i = nth l i
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: l, r, i + 1, h => by
      have h' : i < l.length := by simpa using h
      simpa [nth] using nth_append_left l r i h'

theorem nth_append_length : ∀ (l : List Nat) (v : Nat), nth (l ++ [v]) l.length = v
  | [], _ => rfl
  | _ :: l, v => by simpa [nth] using nth_append_length l v

theorem map_nth_congr {l l' : List Nat} {k : Nat} (h : ∀ i, i < k → nth l i = nth l' i) :
    ∀ init : List Nat, allBelow k init → init.map (nth l) = init.map (nth l')
  | [], _ => rfl
  | x :: xs, ⟨hx, hxs⟩ => by simp [List.map, h x hx, map_nth_congr h xs hxs]

end Tarn

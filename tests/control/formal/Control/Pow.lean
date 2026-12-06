/-
A kernel that loops as many times as an argument says: `pow(x, n)` starts from
1 and multiplies by `x`, `n` times. `n` is the calldata word itself, so the
compiled code may loop up to 2^256 - 1 times.

`denote_pow` says what the kernel computes without the language: `x ^ n mod p`.
-/
import Adder.Build

open Adder

namespace Control

/-- `x` rides along in the state because a body sees only its state. -/
def pow : K (List V) := do
  let x ← arg 0
  let one ← const 1
  let n ← argWord 1
  let out ← loop n [one, x] fun s =>
    match s with
    | [acc, x] => do
      let acc' ← acc * x
      return [acc', x]
    | _ => pure s
  return out.take 1

/-- The loop body `pow` builds: parameters `acc` and `x`, then `acc * x`. -/
def powBody : List Node := [.var 0, .var 1, .mul 0 1]

/-- The next state is (`acc * x`, `x`). -/
def powNext : List Nat := [2, 1]

theorem pow_bodies : (compile pow).bodies = [⟨powBody, powNext⟩] := by decide +kernel

/-- One turn multiplies `acc` by `x`. -/
theorem pow_turn (cd : Call) (r a x : Nat) :
    turn P cd noLoops powBody powNext 2 r [a, x] = [(a % P * (x % P)) % P, x % P] := by
  have h0 : den P cd noLoops (loopEnv 2 [a, x] r) powBody 0 = a % P := den_var P cd _ _ powBody (r := 0) (j := 0) rfl
  have h1 : den P cd noLoops (loopEnv 2 [a, x] r) powBody 1 = x % P := den_var P cd _ _ powBody (r := 1) (j := 1) rfl
  have h2 : den P cd noLoops (loopEnv 2 [a, x] r) powBody 2 = (a % P * (x % P)) % P := by
    rw [den_mul P cd _ _ powBody (r := 2) (x := 0) (y := 1) rfl (by decide) (by decide), h0, h1]
  simp [turn, powNext, h1, h2]

theorem mul_mod_left (u v : Nat) : (u % P * v) % P = (u * v) % P := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- After `r` turns from (`a`, `x`), `acc` is `a * x ^ r`. -/
theorem pow_turns (cd : Call) :
    ∀ (r a x : Nat), nth (turns P cd noLoops powBody powNext 2 r [a, x]) 0 % P = (a * x ^ r) % P
  | 0, a, x => by simp [turns, nth]
  | r + 1, a, x => by
      rw [turns, pow_turn, pow_turns cd r, mul_mod_left, Nat.mul_assoc, mul_mod_left, ← Nat.pow_succ',
        Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

/-- `pow` denotes `x ^ n mod p`, where `x` and `n` are the two argument words. -/
theorem denote_pow (cd : Call) : denote pow cd = [cd 4 ^ cd 36 % P] := by
  have hn0 : nodeAt (compile pow).nodes 0 = some (.input 4) := by decide +kernel
  have hn1 : nodeAt (compile pow).nodes 1 = some (.const 1) := by decide +kernel
  have hn2 : nodeAt (compile pow).nodes 2 = some (.word 36) := by decide +kernel
  have hn3 : nodeAt (compile pow).nodes 3 = some (.loop 0 2 [1, 0] 0) := by decide +kernel
  have houts : (compile pow).outs = [3] := by decide +kernel
  have hloop : ∀ r σ, (loopsOf P cd (compile pow).bodies).turned 0 r σ = turns P cd noLoops powBody powNext 2 r σ := by
    intro r σ
    rw [pow_bodies]
    rfl
  unfold denote
  rw [show (compile pow).modulus = P from rfl, houts]
  simp only [List.map]
  rw [den_loop P cd _ noEnv _ hn3 (by decide) ⟨by decide, by decide, trivial⟩]
  simp only [List.map]
  rw [den_const P cd _ noEnv _ hn1, den_input P cd _ noEnv _ hn0, den_word P cd _ noEnv _ hn2, hloop, pow_turns,
    mul_mod_left, Nat.one_mul,
    ← Nat.pow_mod]

end Control

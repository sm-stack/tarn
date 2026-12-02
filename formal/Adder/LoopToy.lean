/-
A loop whose number of turns is an input, proved for every number of turns.

`pow` is written in the kernel language. The bytecode is assembled by hand and
so are the checker states: the optimizer does not produce such loops yet. The
contract answers `pow(uint256 x, uint256 n)`; `n` is the calldata word itself,
so the code loops up to 2^256 - 1 times, and the checker runs the body once.
-/
import Adder.Loop
import Adder.Gen

namespace Adder.LoopToy

/-- Start from 1 and multiply by `x`, `n` times. `x` rides along in the state
    because a body sees only its state. -/
def pow : K (List V) := do
  let x ← arg 0
  let one ← const 1
  let out ← loop (argCount 1) [one, x] fun s =>
    match s with
    | [acc, x] => do
      let acc' ← acc * x
      return [acc', x]
    | _ => pure s
  return out.take 1

/-- The loop body `pow` builds: parameters `acc` and `x`, then `acc * x`. -/
def body : List Node := [.var 0, .var 1, .mul 0 1]

/-- The next state is (`acc * x`, `x`). -/
def next : List Nat := [2, 1]

/-- The state starts as nodes 1 and 0 of the kernel: the constant 1 and `x`. -/
def init : List Nat := [1, 0]

/-- The number of turns is the calldata word at byte 36. -/
def count : Nat := 36

theorem bodies_eq : (compile pow).bodies = [⟨body, next⟩] := by decide +kernel

/--
       0  PUSH32 p
      33  PUSH1 4, CALLDATALOAD          x
      36  PUSH1 1                        acc
      38  PUSH1 36, CALLDATALOAD         the counter
      41  JUMPDEST                       head: counter, acc, x, p
      42  DUP1, PUSH1 49, JUMPI          to the body while the counter is not zero
      46  PUSH1 93, JUMP
      49  JUMPDEST
      50  SWAP1, DUP4, SWAP1, DUP4, MULMOD acc * x mod p
      55  SWAP1, PUSH32 2^256 - 1, ADD   counter - 1
      90  PUSH1 41, JUMP
      93  JUMPDEST
      94  POP, PUSH0, MSTORE, PUSH1 32, PUSH0, RETURN
-/
def code : List Nat := bytesOf 101 0x7f30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f000000160043560016024355b80603157605d565b9083908309907fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff016029565b505f5260205ff3

def table : Trie (Instr × Nat) := (Gen.tableOf code).1

def stop : Nat := (Gen.tableOf code).2

/-- The code seen against the kernel's nodes; node 2 is what is returned. -/
abbrev outside : Ctx := ⟨Gen.ofList (compile pow).nodes, 4, table, stop, code, [2]⟩

/-- The same code seen against the loop body. -/
abbrev inside : Ctx := ⟨Gen.ofList body, 3, table, stop, code, []⟩

theorem outside_ok : CtxOk (compile pow).nodes outside := ⟨by decide +kernel, by decide +kernel⟩

theorem inside_ok : CtxOk body inside := ⟨by decide +kernel, by decide +kernel⟩

/-! The checker states. Each lists the stack from the top. -/

/-- At the head, as the code before the loop leaves it. -/
def arrive : CState := ⟨41, [.word 36, .lit 1, .word 4, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-- At the head, as the invariant: turns left, `acc`, `x`, p. -/
def head : CState := ⟨41, [.exact 2, .val 0 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000, .val 1 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-- In the body: the counter is known not to be zero. -/
def taken : CState := ⟨49, [.pos 2, .val 0 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000, .val 1 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-- Back at the head after one turn: one turn fewer, the next `acc`, the same `x`. -/
def back : CState := ⟨41, [.pred 2, .val 2 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000, .val 1 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-- Past the loop, still in the body's terms: the counter is zero. -/
def done : CState := ⟨46, [.lit 0, .val 0 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000, .val 1 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-- The same place in the kernel's terms: nodes 2 and 3 are the loop's results. -/
def after : CState := ⟨46, [.lit 0, .val 2 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000, .val 3 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-! Seven checks, each run once. None depends on the number of turns. -/

theorem to_head : segOk outside 6 ⟨0, [], []⟩ arrive [] = true := by decide +kernel

theorem enters : entryOk outside inside init 2 count arrive head = true := by decide +kernel

theorem forks : forkOk inside 3 head 2 taken done [] = true := by decide +kernel

theorem one_turn : segOk inside 11 taken back [2] = true := by decide +kernel

theorem steps : stepOk inside next 2 head back = true := by decide +kernel

theorem exits : exitOk outside inside 0 count init 2 done after = true := by decide +kernel

theorem leaves : lastOk outside 9 after [] = true := by decide +kernel

/-- The kernel's loop number 0 is `turns` of this body. -/
theorem loop_is (cd : Calldata) (r : Nat) (σ : List Nat) :
    loopsOf cd (compile pow).bodies 0 r σ = turns cd body next 2 r σ := by
  rw [bodies_eq]
  rfl

/-- On every calldata, however many turns it asks for, the code returns what `pow` denotes. -/
theorem pow_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) : Returns cd code (denote pow cd) := by
  have h : Reaches cd outside.code ⟨0, [], []⟩
      (outside.outs.map (den cd (loopsOf cd (compile pow).bodies) noEnv (compile pow).nodes)) :=
    seg_sound outside_ok hcd to_head (start_ok cd _ noEnv _) fun m hm =>
      loop_sound inside_ok hcd forks one_turn steps (cd count) _ m
        (entry_transfer outside_ok inside_ok hcd enters hm) fun _ hdone =>
          last_sound outside_ok hcd leaves
            (exit_transfer outside_ok inside_ok (loop_is cd) exits hdone)
  have e : outside.outs = (compile pow).outs := by decide +kernel
  rw [e] at h
  exact h

/-! What `pow` denotes, so that the theorem can be read without the language. -/

/-- One turn multiplies `acc` by `x`. -/
theorem turn_eq (cd : Calldata) (r a x : Nat) :
    turn cd body next 2 r [a, x] = [(a % P * (x % P)) % P, x % P] := by
  have h0 : den cd noLoops (loopEnv 2 [a, x] r) body 0 = a % P := den_var cd _ _ body (r := 0) (j := 0) rfl
  have h1 : den cd noLoops (loopEnv 2 [a, x] r) body 1 = x % P := den_var cd _ _ body (r := 1) (j := 1) rfl
  have h2 : den cd noLoops (loopEnv 2 [a, x] r) body 2 = (a % P * (x % P)) % P := by
    rw [den_mul cd _ _ body (r := 2) (x := 0) (y := 1) rfl (by decide) (by decide), h0, h1]
  simp [turn, next, h1, h2]

theorem mul_mod_left (u v : Nat) : (u % P * v) % P = (u * v) % P := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- After `r` turns from (`a`, `x`), `acc` is `a * x ^ r`. -/
theorem turns_eq (cd : Calldata) : ∀ (r a x : Nat), nth (turns cd body next 2 r [a, x]) 0 % P = (a * x ^ r) % P
  | 0, a, x => by simp [turns, nth]
  | r + 1, a, x => by
      rw [turns, turn_eq, turns_eq cd r, mul_mod_left, Nat.mul_assoc, mul_mod_left, ← Nat.pow_succ',
        Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem denote_pow (cd : Calldata) : denote pow cd = [cd 4 ^ cd 36 % P] := by
  have hn0 : nodeAt (compile pow).nodes 0 = some (.input 4) := by decide +kernel
  have hn1 : nodeAt (compile pow).nodes 1 = some (.const 1) := by decide +kernel
  have hn2 : nodeAt (compile pow).nodes 2 = some (.loop 0 36 [1, 0] 0) := by decide +kernel
  have houts : (compile pow).outs = [2] := by decide +kernel
  unfold denote
  rw [houts]
  simp only [List.map]
  rw [den_loop cd _ noEnv _ hn2 ⟨by decide, by decide, trivial⟩]
  simp only [List.map]
  rw [den_const cd _ noEnv _ hn1, den_input cd _ noEnv _ hn0, loop_is, turns_eq, mul_mod_left, Nat.one_mul,
    ← Nat.pow_mod]

/-- `pow(x, n)`: on every calldata the code returns `x ^ n mod p`, where `x` and
    `n` are the two argument words. It loops `n` times, whatever `n` is. -/
theorem pow_spec (cd : Calldata) (hcd : ∀ o, cd o < W) : Returns cd code [cd 4 ^ cd 36 % P] := by
  have h := pow_bytecode cd hcd
  rw [denote_pow] at h
  exact h

end Adder.LoopToy

/-- info: 'Adder.loop_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.loop_sound

/-- info: 'Adder.LoopToy.pow_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.LoopToy.pow_bytecode

/-- info: 'Adder.LoopToy.pow_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.LoopToy.pow_spec

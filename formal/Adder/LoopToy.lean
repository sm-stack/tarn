/-
A loop whose number of turns is an input, proved for every number of turns.

The contract answers `pow(uint256 x, uint256 n)`: it starts from 1 and
multiplies by `x`, `n` times, mod p. `n` is the calldata word itself, so the
bytecode loops up to 2^256 - 1 times, and the checker runs the body once.

The loop is not yet something the language can say: its body, initial values
and next-state nodes are spelled out below, and `turns` is its meaning.
-/
import Adder.Loop
import Adder.Gen

namespace Adder.LoopToy

/-- Before the loop: `x` and the constant 1. -/
def outer : List Node := [.input 4, .const 1]

/-- The body. Parameters 0 and 1 are the state, `acc` and `x`; node 2 is the next `acc`. -/
def body : List Node := [.var 0, .var 1, .mul 0 1]

/-- The state starts as (1, x), the nodes of `outer`. -/
def init : List Nat := [1, 0]

/-- After a turn it is (`acc * x`, `x`), the nodes of `body`. -/
def next : List Nat := [2, 1]

/-- The number of turns is the calldata word at byte 36. -/
def count : Nat := 36

/--
       0  PUSH32 p
      33  PUSH1 4, CALLDATALOAD          x
      36  PUSH1 1                        acc
      38  PUSH1 36, CALLDATALOAD         the counter
    41  JUMPDEST                       head: counter, acc, x, p
      42  DUP1, PUSH1 49, JUMPI        to the body while the counter is not zero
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

/-- The code seen against the nodes before the loop. -/
abbrev before : Ctx := ⟨Gen.ofList outer, 2, table, stop, code, []⟩

/-- The same code seen against the body, whose node 0 is what is returned. -/
abbrev inside : Ctx := ⟨Gen.ofList body, 3, table, stop, code, [0]⟩

theorem before_ok : CtxOk outer before := ⟨by decide +kernel, by decide +kernel⟩

theorem inside_ok : CtxOk body inside := ⟨by decide +kernel, by decide +kernel⟩

/-! The checker states. Each lists the stack from the top. -/

/-- At the head, as the code before the loop leaves it. -/
def arrive : CState := ⟨41, [.word 36, .lit 1, .word 4, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-- At the head, as the invariant: turns left, `acc`, `x`, p. -/
def head : CState := ⟨41, [.exact 2, .val 0 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000, .val 1 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-- In the body: the counter is known not to be zero. -/
def taken : CState := ⟨49, [.pos 2, .val 0 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000, .val 1 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-- Past the loop: the counter is zero. -/
def done : CState := ⟨46, [.lit 0, .val 0 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000, .val 1 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-- Back at the head after one turn: one turn fewer, the next `acc`, the same `x`. -/
def back : CState := ⟨41, [.pred 2, .val 2 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000, .val 1 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001], []⟩

/-! Six checks, each run once. None depends on the number of turns. -/

theorem to_head : segOk before 6 ⟨0, [], []⟩ arrive [] = true := by decide +kernel

theorem enters : entryOk before inside init 2 count arrive head = true := by decide +kernel

theorem forks : forkOk inside 3 head 2 taken done [] = true := by decide +kernel

theorem one_turn : segOk inside 11 taken back [2] = true := by decide +kernel

theorem steps : stepOk inside next 2 head back = true := by decide +kernel

theorem leaves : lastOk inside 9 done [] = true := by decide +kernel

/-- The state after all the turns the calldata asks for. -/
def final (cd : Calldata) : List Nat :=
  turns cd body next 2 (cd count) (init.map (den cd noEnv outer))

/-- On every calldata, however many turns it asks for, the code returns the
    first component of the state those turns produce. -/
theorem pow_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Returns cd code (inside.outs.map (den cd (loopEnv 2 (final cd) 0) body)) :=
  seg_sound before_ok hcd to_head (start_ok cd noEnv outer) fun m hm =>
    loop_sound inside_ok hcd forks one_turn steps (cd count) _ m
      (entry_transfer before_ok inside_ok hcd enters hm) fun _ hdone =>
        last_sound inside_ok hcd leaves hdone

/-! What the turns compute, so that the theorem can be read without `turns`. -/

/-- One turn multiplies `acc` by `x`. -/
theorem turn_eq (cd : Calldata) (r a x : Nat) :
    turn cd body next 2 r [a, x] = [(a % P * (x % P)) % P, x % P] := by
  have h0 : den cd (loopEnv 2 [a, x] r) body 0 = a % P := den_var cd _ body (r := 0) (j := 0) rfl
  have h1 : den cd (loopEnv 2 [a, x] r) body 1 = x % P := den_var cd _ body (r := 1) (j := 1) rfl
  have h2 : den cd (loopEnv 2 [a, x] r) body 2 = (a % P * (x % P)) % P := by
    rw [den_mul cd _ body (r := 2) (x := 0) (y := 1) rfl (by decide) (by decide), h0, h1]
  simp [turn, next, h1, h2]

theorem mul_mod_left (u v : Nat) : (u % P * v) % P = (u * v) % P := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- After `r` turns from (`a`, `x`), `acc` is `a * x ^ r`. -/
theorem turns_eq (cd : Calldata) : ∀ (r a x : Nat), nth (turns cd body next 2 r [a, x]) 0 % P = (a * x ^ r) % P
  | 0, a, x => by simp [turns, nth]
  | r + 1, a, x => by
      rw [turns, turn_eq, turns_eq cd r, mul_mod_left, Nat.mul_assoc, mul_mod_left, ← Nat.pow_succ',
        Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

/-- `pow(x, n)`: on every calldata the code returns `x ^ n mod p`, where `x` and
    `n` are the two argument words. It loops `n` times, whatever `n` is. -/
theorem pow_spec (cd : Calldata) (hcd : ∀ o, cd o < W) : Returns cd code [cd 4 ^ cd 36 % P] := by
  have h := pow_bytecode cd hcd
  have h0 : den cd (loopEnv 2 (final cd) 0) body 0 = nth (final cd) 0 % P :=
    den_var cd _ body (r := 0) (j := 0) rfl
  have hinit : init.map (den cd noEnv outer) = [1 % P, cd 4 % P] := by
    simp [init, den_const cd noEnv outer (r := 1) (c := 1) rfl, den_input cd noEnv outer (r := 0) (off := 4) rfl]
  have e : inside.outs.map (den cd (loopEnv 2 (final cd) 0) body) = [cd 4 ^ cd 36 % P] := by
    show [den cd (loopEnv 2 (final cd) 0) body 0] = _
    rw [h0, final, hinit, turns_eq, mul_mod_left, Nat.one_mul, ← Nat.pow_mod]
    rfl
  rw [e] at h
  exact h

end Adder.LoopToy

/-- info: 'Adder.loop_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.loop_sound

/-- info: 'Adder.LoopToy.pow_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.LoopToy.pow_spec

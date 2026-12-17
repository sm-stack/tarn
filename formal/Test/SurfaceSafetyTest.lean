import Adder.Prelude

open Adder.Surface
namespace SurfaceSafetyTest

set_option maxRecDepth 4096

private def call : Call := ⟨fun _ => 0, 0, 0, {hash := fun _ => 7}⟩

@[internal] def combine [ChainCtx] (x : U256) : Bytes32 := hashTwo (keccakWords [x]) 0
def digest : View Bytes32 := adder_do
  let x ← View.wordAt 4
  View.withChain (combine x)
plain_kernel digest
example : digest call = .ok 7 := by rfl'

def chained (a b c : U256) : View U256 := checked! (a + b) * c
plain_kernel chained
example : chained 2 3 4 call = .ok 20 := rfl
example : chained U256.max 1 0 call = .error (panicPayload 0x11) := rfl
example : chained U256.max 0 2 call = .error (panicPayload 0x11) := rfl
example : ((0 : U256) - 1 : May U256) = .error (panicPayload 0x11) := rfl
example : ((9 : U256) / 0 : May U256) = .error (panicPayload 0x12) := rfl
example : ((9 : U256) % 0 : May U256) = .error (panicPayload 0x12) := rfl
example : ((127 : IntN 8) + 1 : May (IntN 8)) = .error (panicPayload 0x11) := rfl
example : ((Adder.IntN.ofWord (Adder.W - 128) : IntN 8) - 1 : May (IntN 8)) = .error (panicPayload 0x11) := rfl
example : ((64 : IntN 8) * 2 : May (IntN 8)) = .error (panicPayload 0x11) := rfl
example : ((Adder.IntN.ofWord (Adder.W - 7) : I128) / 0 : May I128) = .error (panicPayload 0x12) := rfl
example : ((Adder.IntN.ofWord (Adder.W - 7) : I256) % 0 : May I256) = .error (panicPayload 0x12) := rfl
example : ((Adder.IntN.ofWord (2^255) : I256) / (Adder.IntN.ofWord (Adder.W - 1) : I256) : May I256) = .error (panicPayload 0x11) := rfl
example : ((Adder.IntN.ofWord (Adder.W - 1) : I256) * Adder.IntN.ofWord (2^255) : May I256) = .error (panicPayload 0x11) := rfl

def wrap (x y : U256) : View U256 := unchecked do return (x + 1) / y
plain_kernel wrap
example : wrap U256.max 1 call = .ok 0 := rfl
example : wrap 9 0 call = .ok 0 := rfl

def mix (x y : Word) : Word := (((x + y - 2) * x / y % x &&& y) ||| x) ^^^ (x <<< 2 >>> 1)
plain_kernel mix
example : ((0 : Word) - 1 + 1).val = 0 := rfl
example : ((7 : Word) / 0).val = 0 := rfl
example : (0 : Nat) - 1 = 0 := rfl
example : (2^256 : Nat) + 1 > 2^256 := by decide

example : (Checked.get #[1,2] 2 : May Nat) = .error (panicPayload 0x32) := rfl
example : (Checked.set #[1,2] 2 3 : May (Array Nat)) = .error (panicPayload 0x32) := rfl
example : (Checked.set #[1,2] 1 3 : May (Array Nat)) = .ok #[1,3] := rfl

-- A long scalar loop with a break and a kept iterate uses the counted reader.
@[internal] def product (n x : Nat) : Nat × Nat :=
  Adder.iterate n (x, 0) fun i (p, last) => (Adder.wmul p x, Adder.wadd i last)

def converge (x : Nat) : May (List Nat) := kernel_do
  let mut p := x
  for _ in [0:255] do
    let (next, _) := product 3 p
    if next = p then break
    p := next
  return [p]
plain_kernel converge

packedLayout! Packet [a : u16, b : u8] exact
@[external] def verify (p : Packet) : View Bool := adder_do return p.a == p.b
run_cmd do discard <| Adder.Prelude.exportContract `SurfaceSafetyTest.router
plain_kernel router.entry
example : router.entry call = .error [] := rfl

end SurfaceSafetyTest

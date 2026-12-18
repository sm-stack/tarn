import Tarn.Prelude
import Tarn.Precompiles
import Tarn.Spec

/-!
Compile-checked mirror of the Lean snippets published in:
- `skills/tarn/SKILL.md`
- `skills/tarn/references/tarn-do-and-abi.md`
- `skills/tarn/references/verification-and-spec.md`
- `website/docs/pages/getting-started/quickstart.mdx`
- `website/docs/pages/guide/types.mdx`
- `website/docs/pages/guide/arrays-and-tables.mdx`

Keeping these in `Test` ensures `make lean` fails immediately if any
documented surface type, macro, attribute, or `Tarn.Spec` API drifts.
-/

namespace Tarn.DocSnippets

open Tarn.Surface

-- Quickstart & SKILL.md entry snippet
@[external]
def add (a b : U256) : View U256 := tarn_do
  require! b != 0, stringPayload "zero increment"
  let sum ← a + b
  return sum

-- Guide: types.mdx snippets
@[external]
def scale (a b c : U256) : View U256 := tarn_do
  require! c != 0, stringPayload "empty group"
  let product ← (a + b) * c
  return product

def difference (x y : U256) : May U256 := x - y

def next (x : U256) : View U256 := tarn_do
  unchecked do return x + 1

def negate (x : I128) : View I128 := tarn_do
  let y ← Checked.Arithmetic.sub 0 x
  return y

def fill (seed : Nat) : View Nat := tarn_do
  let mut xs := Array.replicate 8 seed
  for i in [0:xs.size] do
    let x ← xs[i]
    xs[i] := Tarn.wadd x i
  return ← xs[3]

-- Skill reference: tarn-do-and-abi.md surface types & CallArray.get
def surfaceTypesCheck
    (_u : U256) (_w : Surface.Word) (_i128 : I128) (_i256 : I256) (_i8 : IntN 8)
    (_addr : Address) (_b : Bool) (_b32 : Bytes32) (_b4 : BytesN 4) (_fp : Fp 17)
    : Unit := ()

def readCallAt (xs : CallArray U256) (i : Nat) : View U256 := tarn_do
  let x ← xs.get i
  return x

-- Skill reference: packedLayout! & buffer!
packedLayout! Header [n : u8, group keys : 2 * 4, group rows : n max 3 * 16, tag : le32] exact

buffer! State [valid : 1, point : 4, cache : 128]

-- Skill reference: Tarn.Spec predicates & lifts exist with documented names
section SpecApi
open Tarn Tarn.Spec

example := @OnSuccess
example := @Succeeds
example := @Succeeds.onSuccess
example := @Succeeds.runs
example := @OnSuccess.returns
example := @Refines
example := @RefinesTotal
example := @RevertsWhen
example := @RevertsWhen.runs

end SpecApi

end Tarn.DocSnippets

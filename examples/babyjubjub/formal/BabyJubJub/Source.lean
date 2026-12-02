/-
Whether (x, y) is a usable BabyJubJub public key: both coordinates canonical,
the point on the twisted Edwards curve -x² + y² = 1 + d·x²·y² over the BN254
scalar field, and 8·(x, y) not the identity. It follows
`LibBabyJubJub.isValidPublicKey`, which the bytecode is compared with.

Three kernels on the same test. `isValidPublicKey` has no branch: it computes
every part and combines them. `isValidPublicKeyEarly` multiplies the point by
8 only when it is on the curve, as the Solidity does. `requireValidPublicKey`
returns nothing and reverts unless the key is usable. `contract` holds two of
them behind their Solidity selectors. Nothing here proves that the kernels
agree, or that any is the curve's group law.
-/
import Adder.Build

open Adder

namespace BabyJubJub

/-- The curve's d. Its a is -1. -/
def d : Nat := 12181644023421730124874158521699555681764249180949974110617291017600649128846

/-- A point in projective coordinates: (X/Z, Y/Z). -/
structure Point where
  x : V
  y : V
  z : V

/-- Doubling (EFD "dbl-2008-bbjlp" with a = -1), given X², Y² and 2·Z². -/
def doubleFrom (p : Point) (a b c : V) : K Point := do
  let minusA ← neg a
  let minusB ← neg b
  let sum ← p.x + p.y
  let e ← (← (← sum * sum) + minusA) + minusB
  let g ← minusA + b
  let f ← g + (← neg c)
  let h ← minusA + minusB
  return ⟨← e * f, ← g * h, ← f * g⟩

def double (p : Point) : K Point := do
  let z2 ← p.z * p.z
  doubleFrom p (← p.x * p.x) (← p.y * p.y) (← z2 + z2)

/-- The coordinates as field elements, their squares, and whether both words
    are canonical and the point is on the curve. -/
def onCurve : K (V × V × V × V × Word) := do
  let xWord ← argWord 0
  let yWord ← argWord 1
  let p ← num P
  let canonical ← both (← below xWord p) (← below yWord p)
  let x ← xWord.toField
  let y ← yWord.toField
  let x2 ← x * x
  let y2 ← y * y
  let lhs ← (← neg x2) + y2
  let rhs ← (← const 1) + (← (← const d) * (← x2 * y2))
  return (x, y, x2, y2, ← both canonical (← equal lhs.asWord rhs.asWord))

/-- Whether 8·(x, y) is the identity: its X is zero and its Y equals its Z.
    The first doubling starts from Z = 1 and from the squares already taken. -/
def clearsToIdentity (x y x2 y2 : V) : K Word := do
  let p2 ← doubleFrom ⟨x, y, ← const 1⟩ x2 y2 (← const 2)
  let p8 ← double (← double p2)
  both (← isZero p8.x.asWord) (← equal p8.y.asWord p8.z.asWord)

/-- `isValidPublicKey(uint256 x, uint256 y)`: 1 or 0, without a branch. -/
def isValidPublicKey : K (List V) := do
  let (x, y, x2, y2, curve) ← onCurve
  let valid ← both curve (← isZero (← clearsToIdentity x y x2 y2))
  return [valid.asOutput]

/-- The same answer, multiplying by 8 only for a point on the curve. -/
def isValidPublicKeyEarly : K (List V) := do
  let (x, y, x2, y2, curve) ← onCurve
  let valid ← iteWord curve (← isZero (← clearsToIdentity x y x2 y2)) (← num 0)
  return [valid.asOutput]

/-- `requireValidPublicKey(uint256 x, uint256 y)`: reverts unless the key is usable. -/
def requireValidPublicKey : K (List V) := do
  let (x, y, x2, y2, curve) ← onCurve
  require curve
  require (← isZero (← clearsToIdentity x y x2 y2))
  return []

/-- One contract with both of the library's uses: the answer as a word, and
    the requirement. -/
def contract : Contract :=
  [(0x3e99c395, isValidPublicKeyEarly), (0xa91e37a2, requireValidPublicKey)]

end BabyJubJub

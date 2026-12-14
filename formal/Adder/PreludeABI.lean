/- Executable Keccak for selector expansion and the project fuzz oracle.
   It is never lowered into a contract. Proofs remain parametric in Chain. -/
import Lean

namespace Adder.ABI

private def rounds : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

private def rotations : Array UInt64 := #[
  0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39,
  41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

private def rot (w n : UInt64) := (w <<< n) ||| (w >>> (64 - n))

-- Keccak-f[1600], lane (x,y) at x + 5*y.
private def permute (state : Array UInt64) : Array UInt64 := Id.run do
  let mut a := state
  let mut b := Array.replicate 25 (0 : UInt64)
  let mut c := Array.replicate 5 (0 : UInt64)
  for rc in rounds do
    for x in [:5] do
      c := c.set! x (a[x]! ^^^ a[x+5]! ^^^ a[x+10]! ^^^ a[x+15]! ^^^ a[x+20]!)
    for x in [:5] do
      let d := c[(x+4)%5]! ^^^ rot c[(x+1)%5]! 1
      for y in [:5] do
        let i := x + 5*y
        b := b.set! (y + 5*((2*x + 3*y)%5)) (rot (a[i]! ^^^ d) rotations[i]!)
    for y in [:5] do
      for x in [:5] do
        let i := x + 5*y
        a := a.set! i (b[i]! ^^^ ((~~~b[5*y+(x+1)%5]!) &&& b[5*y+(x+2)%5]!))
    a := a.set! 0 (a[0]! ^^^ rc)
  return a

def keccak256 (input : List Nat) : Nat := Id.run do
  let bytes := input.toArray
  let size := (bytes.size / 136 + 1) * 136
  let mut a := Array.replicate 25 (0 : UInt64)
  for i in [:size] do
    let byte := bytes[i]?.getD (if i == bytes.size then 1 else 0)
    let byte := if i + 1 == size then byte ||| 128 else byte
    let lane := (i % 136) / 8
    a := a.set! lane (a[lane]! ^^^ (byte.toUInt64 <<< (8*(i%8)).toUInt64))
    if i % 136 == 135 then a := permute a
  let mut digest := 0
  for i in [:32] do
    digest := digest * 256 + (a[i/8]! >>> (8*(i%8)).toUInt64).toNat % 256
  return digest

/-- Strip parameter names and the result list before hashing. The project
    driver independently checks the ABI types, selector and head width. -/
def route (signature : String) : Except String (Nat × Nat × Array Nat) := do
  if signature.contains '\n' || signature.contains '\r' then throw "write the ABI signature on one line"
  let name :: rest :: _ := signature.splitOn "(" | throw "expected name(types)(results)"
  let inputs :: _ :: _ := rest.splitOn ")" | throw "expected ')' after input types"
  let mut types := #[]
  let mut words := 0
  let mut offsets := #[]
  unless inputs.trimAscii.isEmpty do
    for param in inputs.splitOn "," do
      let some ty := (param.split Char.isWhitespace).find? (!·.isEmpty)
        | throw "empty ABI parameter"
      let ty := ty.toString
      types := types.push ty
      let mut width := 1
      let base :: dims := ty.splitOn "[" | throw "empty ABI type"
      let mut dynamic := base == "bytes" || base == "string"
      for dim in dims do
        if dim == "]" then dynamic := true
        else
          let some n := (dim.dropEnd 1).toString.toNat? | throw "invalid ABI array length"
          width := width * n
          if n == 0 || width > 4294967295 then throw "invalid ABI array width"
      if dynamic then offsets := offsets.push words
      words := words + (if dynamic then 1 else width)
  let canonical := name.trimAscii.toString ++ "(" ++ String.intercalate "," types.toList ++ ")"
  return (keccak256 (canonical.toUTF8.data.toList.map UInt8.toNat) >>> 224, words, offsets)

/-- Parameter types in source order, without optional argument names. -/
def types (signature : String) : Except String (Array String × Array String) := do
  let [_, inputs, results] := signature.splitOn "(" | throw "expected name(types)(results)"
  let parse (s : String) : Except String (Array String) := do
    let s := s.trimAscii
    unless s.endsWith ")" do throw "missing ')' in ABI signature"
    let s := (s.dropEnd 1).trimAscii
    if s.isEmpty then return #[]
    (s.toString.splitOn ",").toArray.mapM fun p => do
      let some t := (p.split Char.isWhitespace).find? (!·.isEmpty) | throw "empty ABI parameter"
      return t.toString
  return (← parse inputs, ← parse results)

open Lean

syntax (name := abi) &"abi " str : attr

/-- Keep declared order within each module, including imported project sources. -/
initialize routes : SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := Array.flatten
  }

initialize registerBuiltinAttribute {
  name := `abi
  descr := "Expose a typed Adder function through a Solidity ABI route"
  add := fun decl stx kind => do
    unless kind == .global do throwError "abi must be global"
    let sig := stx[1].isStrLit?.getD ""
    if let .error e := route sig then throwErrorAt stx e
    if let .error e := types sig then throwErrorAt stx e
    modifyEnv fun env => routes.addEntry env (decl, sig)
}

end Adder.ABI

namespace Adder.Library
open Lean Elab

-- Register the equation after both functions exist. Record the names so
-- imported implementations participate in exactly the same portfolio.
syntax (name := impl) &"impl " ident ident : attr

initialize implementations : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := Array.flatten
  }

initialize registerBuiltinAttribute {
  name := `impl
  descr := "Verified implementation equation, spec args = fast args"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    unless kind == .global do throwError "impl must be global"
    let target ← realizeGlobalConstNoOverloadWithInfo stx[1]
    let fast ← realizeGlobalConstNoOverloadWithInfo stx[2]
    let info ← getConstInfo decl
    unless info.isTheorem do throwError "impl belongs on an equality theorem"
    let some (_, lhs, rhs) := info.type.getForallBody.eq? |
      throwError "expected a proof of {target} … = {fast} …"
    unless lhs.isAppOf target && rhs.isAppOf fast && target != fast do
      throwError "expected {target} on the left and {fast} on the right"
    modifyEnv fun env => implementations.addEntry env (target,decl)
}

end Adder.Library

import Adder.Precompiles
import Adder.Surface.Read
import Adder.Proof.Precompile
import Adder.Surface.Export

namespace Adder
open Kernel

example : opInstr 0x5a = none := by decide +kernel
example : opInstr 0xfa = some .staticcall := by decide +kernel

example (μ : Nat) (c : Ctx) (pc : Nat) (s : CState) (w : List Nat) :
    cexec μ c .staticcall pc s w = .fail := rfl

example (p : Precompile) : Precompile.ofAddr p.addr = some p := by
  cases p <;> decide +kernel

example (cd : Call) (g a : Nat) (h : g ≠ W - 1) :
    execI cd [] .staticcall 1 ⟨0,[g,a,0,0,0,32],fun _ => 0⟩ = .fail := by
  simp [execI,h]

example (cd : Call) (a : Nat) (h : Precompile.ofAddr a = none) (empty : cd.chain.codeAt a = []) :
    execI cd [] .staticcall 1 ⟨0,[W-1,a,0,0,0,32],fun _ => 0⟩ = .fail := by
  simp [execI,h,empty]

example : [0,18,255,257,W-1].all (fun a => (Precompile.ofAddr a).isNone) = true := by
  decide +kernel

example : (List.range 5).map (copyBytes [257,2] 1 3 (fun _ => 9)) = [9,1,2,9,9] := by
  decide +kernel

example : (List.range 5).map (copyBytes [257,2] 1 1 (fun _ => 9)) = [9,1,9,9,9] := by
  decide +kernel

/-- info: 'Adder.Kernel.PureCall.call_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PureCall.call_to
end Adder

namespace Adder
set_option adder.provenance false

def failOpen (cd : Call) (x : Nat) : May (List Nat) := kernel_do
  match precompileWord cd .bn254Pairing (wordBytes x) with
  | none => return [0]
  | some v => return [v]

/-- error: the reader cannot read precompileWord _ Precompile.bn254Pairing (wordBytes _):
precompile failure (none) must revert with throw [].
EIP-150 forwards at most 63/64 of available gas, so a caller can force subcall OOG.
To accept this risk, match Precompiles.tryWord explicitly. -/
#guard_msgs (whitespace := lax) in
plain_kernel failOpen

-- An opt-in for one result cannot authorize a later, unmarked lane read.
def mixedCalls (cd : Call) (x : Nat) : May (List Nat) := kernel_do
  match Precompiles.tryWord cd .sha256 (wordBytes x) with
  | none => return [0]
  | some _ =>
    match Kernel.preAt cd .bn254Add (dataBytes cd 0 128) 1 with
    | none => return [0]
    | some w => return [w]

/-- error: the reader cannot read Kernel.preAt _ Precompile.bn254Add (dataBytes _ 0 128) 1:
precompile failure (none) must revert with throw [].
EIP-150 forwards at most 63/64 of available gas, so a caller can force subcall OOG.
To accept this risk, match Precompiles.tryWord explicitly. -/
#guard_msgs (whitespace := lax) in
plain_kernel mixedCalls

def catchWrapper (cd : Call) : May (List Nat) := kernel_do
  match Precompiles.slice cd .bn254Pairing 4 32 with
  | .error _ => return [0]
  | .ok w => return [w]

/-- error: the reader cannot read Precompiles.slice _ Precompile.bn254Pairing 4 32:
precompile failure (none) must revert with throw [].
EIP-150 forwards at most 63/64 of available gas, so a caller can force subcall OOG.
To accept this risk, match Precompiles.tryWord explicitly. -/
#guard_msgs (whitespace := lax) in
plain_kernel catchWrapper

def fallbackZero (cd : Call) (x : Nat) : May (List Nat) := kernel_do
  return [(modexpWord cd x x x).getD 0]

/-- error: the reader cannot read Option.getD (modexpWord _ _ _ _) 0: match the precompile directly. precompile failure (none) must revert with throw [].
EIP-150 forwards at most 63/64 of available gas, so a caller can force subcall OOG.
To accept this risk, match Precompiles.tryWord explicitly. -/
#guard_msgs (whitespace := lax) in
plain_kernel fallbackZero
end Adder

namespace Adder.Surface
private abbrev mock (out : Option (List Nat)) : CallCtx :=
  ⟨⟨fun _ => 0, 0, 0, { hash := fun _ => 0, precompile := fun _ _ => out }⟩⟩

private def verifyMock (out : Option (List Nat)) : May Bool :=
  letI := mock out
  p256Verify 0 0 0 0 0

example : verifyMock none = .error [] := by rfl
example : verifyMock (some []) = .ok false := by rfl
example : verifyMock (some (wordBytes 2)) = .ok false := by rfl
example : verifyMock (some (wordBytes 1)) = .ok true := by rfl
example : (letI := mock (some []); ecrecover 0 0 0 0) = .error [] := by rfl
end Adder.Surface

namespace Adder
set_option adder.provenance false

def falseOnFailure (cd : Call) (x : Nat) : May Bool := kernel_do
  match precompileWord cd .bn254Pairing (wordBytes x) with
  | none => return false
  | some w => return w == 1

/-- error: the reader cannot read precompileWord _ Precompile.bn254Pairing (wordBytes _):
precompile failure (none) must revert with throw [].
EIP-150 forwards at most 63/64 of available gas, so a caller can force subcall OOG.
To accept this risk, match Precompiles.tryWord explicitly. -/
#guard_msgs (whitespace := lax) in
plain_kernel falseOnFailure
end Adder

namespace Adder
def prefixHash (cd : Call) (x n : Nat) : May (List Nat) := kernel_do
  return [← Precompiles.arrayBytes cd .sha256 #[x] n]

plain_kernel prefixHash

private def echoBytes : Call :=
  ⟨fun _ => 0, 0, 0, { hash := fun _ => 0, precompile := fun
    | .sha256, bs | .identity, bs => some bs
    | _, _ => none }⟩

def tryPair (cd : Call) (x : Nat) : May (List Nat) := kernel_do
  match Precompiles.tryWord cd .bn254Pairing (wordBytes x) with
  | none => return [0]
  | some w => return [w]

plain_kernel tryPair

example : tryPair echoBytes 42 = .ok [0] := by rfl
example : prefixHash echoBytes (0x616263ff * 2^224) 3 = .ok [0x616263 * 2^232] := by rfl
example : prefixHash echoBytes 42 33 = .ok [42] := by rfl
example : prefixHash echoBytes 42 0 = .ok [0] := by rfl
example : Precompiles.limbBytes echoBytes .identity #[42, 0xabcd * 2^240] 33 2 =
    .ok (0xab * 2^248) := by rfl
example : Precompiles.arrayBytes echoBytes .modexp #[42] 3 [7] = .error [7] := by rfl
end Adder

namespace Adder.Surface
set_option maxRecDepth 4096
set_option adder.provenance false

private def addMock (n : Nat) : May G1 :=
  letI := mock (some (List.replicate n 0))
  bn254Add (0,0) (0,0)

-- Abstract successful results use EVM right padding, including the empty list.
example : addMock 0 = .ok (0,0) := rfl
example : addMock 64 = .ok (0,0) := rfl
example : (letI := mock none; bn254Add (0,0) (0,0)) = .error [] := rfl
example : (letI := mock (some [1]); bn254Mul (0,0) 1) = .ok ((1 : U256) <<< 248,0) := rfl
example : (letI := mock (some (wordBytes 4)); modexpBytes #[] 0) = .ok (4,0) := rfl

def checkedPoint [CallCtx] (x : U256) := bn254Mul (x, x) 1
plain_kernel checkedPoint

def checkedG1 [CallCtx] (x : U256) := bls12MapFpToG1 (x,x)
plain_kernel checkedG1

def checkedG2 [CallCtx] (x : U256) := bls12MapFp2ToG2 ((x,x),(x,x))
plain_kernel checkedG2

def checkedSlicePair [CallCtx] (n : Nat) := kzgPointEval ⟨4,n⟩
plain_kernel checkedSlicePair

def checkedPairBytes [CallCtx] (x : U256) := blake2fBytes #[x,0,0,0,0,0,0]
plain_kernel checkedPairBytes


def variablePair [CallCtx] (x y m : U256) : May G1 :=
  modexpBytes #[32,32,32,x,y,m] 192
plain_kernel variablePair

def variableLimbs [CallCtx] (x : U256) : May G1 := modexpLimbs #[x]
plain_kernel variableLimbs

def variableSlice [CallCtx] (n : Nat) : May G1 := modexp512 ⟨4,n⟩
plain_kernel variableSlice
end Adder.Surface

namespace Adder
example : Precompiles.limb echoBytes .identity #[1] 0 = .error [] := rfl
example : Precompiles.limbBytes echoBytes .identity #[] 0 9 [7] = .error [7] := rfl
example : Precompiles.sliceLimb echoBytes .identity 0 0 9 = .error [] := rfl
example : Precompiles.preWordAt echoBytes .identity [] 8 = some 0 := rfl
end Adder

import Tarn.Surface.SurfaceAbi

namespace Tarn.Precompiles

/-- One-based lanes in a pre-zeroed STATICCALL output buffer. On Osaka,
    successful fixed-width BN254, BLS12-381, KZG and BLAKE2F calls always
    return their specified nonempty output. The abstract Chain.precompile
    oracle has no RETURNDATASIZE constraint. A short successful result is
    right-padded with zeros, even for some []. All-zero points are valid.
    Use precompileWord for the separate single-word interface. -/
def preWordAt (cd : Call) (p : Precompile) (input : List Nat) (lane : Nat) : Option Nat :=
  if 1 ≤ lane ∧ lane ≤ 8 then
    (precompileBytes cd p input).map fun bs => loadWord (fun i => bs.getD i 0) (32 * (lane - 1))
  else none

/-- Explicitly allow a non-reverting failure arm at this call site.
    EIP-150 caps forwarded gas at 63/64. A caller can cause subcall OOG
    and still leave gas to run the `none` arm. Use only when that arm
    is acceptable for both invalid input and insufficient gas. -/
def tryWord (cd : Call) (p : Precompile) (input : List Nat) : Option Nat :=
  precompileWord cd p input

def slice (cd : Call) (p : Precompile) (off len : Nat) : May Nat := do
  match precompileWord cd p (dataBytes cd off len) with
  | none => throw []
  | some w => return w

def recover (cd : Call) (h v r s : Nat) : May Nat := do
  match precompileWord cd .ecRecover ([h,v,r,s].flatMap wordBytes) with
  | none => throw []
  | some w => return w

def verify (cd : Call) (h r s x y : Nat) : May Nat := do
  match precompileWord cd .p256Verify ([h,r,s,x,y].flatMap wordBytes) with
  | none => throw []
  | some w => return w

def power (cd : Call) (b e m : Nat) : May Nat := do
  match modexpWord cd b e m with
  | none => throw []
  | some w => return w

/-- Read a live array in place. Each element contributes a big-endian word. -/
def array (cd : Call) (p : Precompile) (xs : Array Nat) : May Nat := do
  match precompileWord cd p (arrBytes xs 0 xs.size 32) with
  | none => throw []
  | some w => return w

def limb (cd : Call) (p : Precompile) (xs : Array Nat) (i : Nat) : May Nat := do
  match preWordAt cd p (arrBytes xs 0 xs.size 32) i with
  | none => throw []
  | some w => return w

/-- Read output word i (1 through 8) after sending the first byteLen bytes
    of big-endian words. As with List.take, a longer request stops at the
    end of the buffer. Short output is zero-padded on the right. -/
def limbBytes (cd : Call) (p : Precompile) (xs : Array Nat) (byteLen i : Nat)
    (failure : List Nat := []) : May Nat := do
  match preWordAt cd p (prefixBytes xs byteLen) i with
  | none => throw failure
  | some w => return w

def arrayBytes (cd : Call) (p : Precompile) (xs : Array Nat) (byteLen : Nat)
    (failure : List Nat := []) : May Nat :=
  limbBytes cd p xs byteLen 1 failure

def sliceLimb (cd : Call) (p : Precompile) (off len i : Nat) : May Nat := do
  match preWordAt cd p (dataBytes cd off len) i with
  | none => throw []
  | some w => return w

end Tarn.Precompiles

namespace Tarn.Surface

def sha256 [CallCtx] (input : (CallArray (Tarn.Fp 256))) : May Bytes32 := do
  let w ← Precompiles.slice currentCall .sha256 input.off input.len
  return ⟨wadd w 0, Nat.mod_lt _ (by decide)⟩

def ripemd160 [CallCtx] (input : (CallArray (Tarn.Fp 256))) : May U256 := do
  let w ← Precompiles.slice currentCall .ripemd160 input.off input.len
  return ⟨wadd w 0, Nat.mod_lt _ (by decide)⟩

def ecrecover [ChainCtx] (digest : Bytes32) (v r s : U256) : May Address := do
  let w ← Precompiles.recover oracleCall digest.val v.val r.val s.val
  let signer := Address.ofWord w
  if signer.val = 0 then throw []
  return signer

def p256Verify [ChainCtx] (digest : Bytes32) (r s x y : U256) : May Bool := do
  let w ← Precompiles.verify oracleCall digest.val r.val s.val x.val y.val
  return w == 1

def modexp [ChainCtx] (base exponent modulus : U256) : May U256 := do
  let w ← Precompiles.power oracleCall base.val exponent.val modulus.val
  return ⟨wadd w 0, Nat.mod_lt _ (by decide)⟩

def bn254Pairing [CallCtx] (input : (CallArray (Tarn.Fp 256))) : May Bool := do
  let w ← Precompiles.slice currentCall .bn254Pairing input.off input.len
  return w == 1

def bls12Pairing [CallCtx] (input : (CallArray (Tarn.Fp 256))) : May Bool := do
  let w ← Precompiles.slice currentCall .bls12Pairing input.off input.len
  return w == 1

/-- Check identity precompile success, then expose the complete input as
    a calldata slice. The ABI exit copies even a partial final word. -/
def datacopy [CallCtx] (input : (CallArray (Tarn.Fp 256))) : May (CallArray (Tarn.Fp 256)) := do
  let _ ← Precompiles.slice currentCall .identity input.off input.len
  return input

abbrev G1 := U256 × U256
abbrev BlsG1 := G1 × G1
abbrev BlsG2 := BlsG1 × BlsG1

private def word (x : Nat) : U256 := ⟨wadd x 0, Nat.mod_lt _ (by decide)⟩

private def point [ChainCtx] (p : Precompile) (xs : Array Nat) : May G1 := do
  let x ← Precompiles.limb oracleCall p xs 1
  let y ← Precompiles.limb oracleCall p xs 2
  return (word x, word y)

private def slicePair [CallCtx] (p : Precompile) (input : (CallArray (Tarn.Fp 256))) : May G1 := do
  let x ← Precompiles.sliceLimb currentCall p input.off input.len 1
  let y ← Precompiles.sliceLimb currentCall p input.off input.len 2
  return (word x, word y)

private def pointG1 [ChainCtx] (p : Precompile) (xs : Array Nat) : May BlsG1 := do
  let a ← point p xs
  let b ← Precompiles.limb oracleCall p xs 3
  let c ← Precompiles.limb oracleCall p xs 4
  return (a, word b, word c)

private def pointG2 [ChainCtx] (p : Precompile) (xs : Array Nat) : May BlsG2 := do
  let a ← pointG1 p xs
  let b ← Precompiles.limb oracleCall p xs 5
  let c ← Precompiles.limb oracleCall p xs 6
  let d ← Precompiles.limb oracleCall p xs 7
  let e ← Precompiles.limb oracleCall p xs 8
  return (a, (word b, word c), word d, word e)

namespace Pure

/-- Raw word buffers for WordOps code with protocol-specific revert data. -/
def sha256Bytes (xs : Array Nat) (byteLen : Nat) (failure : List Nat := []) : Pure Nat :=
  fun cd => Precompiles.arrayBytes cd .sha256 xs byteLen failure

def bls12PairingWords (xs : Array Nat) (failure : List Nat := []) : Pure Nat := fun cd => do
  match precompileWord cd .bls12Pairing (arrBytes xs 0 xs.size 32) with
  | none => throw failure
  | some w => return w

end Pure

def sha256Bytes [ChainCtx] (xs : Array U256) (byteLen : Nat) : May Bytes32 := do
  let w ← Pure.sha256Bytes (xs.map Word256.val) byteLen [] oracleCall
  return ⟨wadd w 0, Nat.mod_lt _ (by decide)⟩

def ripemd160Bytes [ChainCtx] (xs : Array U256) (byteLen : Nat) : May U256 := do
  return word (← Precompiles.arrayBytes oracleCall .ripemd160 (xs.map Word256.val) byteLen)

private def pairBytes [ChainCtx] (p : Precompile) (xs : Array Nat) (byteLen : Nat) : May G1 := do
  let x ← Precompiles.limbBytes oracleCall p xs byteLen 1
  let y ← Precompiles.limbBytes oracleCall p xs byteLen 2
  return (word x, word y)

/-- EIP-152 ignores the last eleven padding bytes of the seventh word. -/
def blake2fBytes [ChainCtx] (xs : Array U256) : May G1 := do
  let words := xs.map Word256.val
  if words.size < 7 then throw []
  pairBytes .blake2f words 213

/-- EIP-198 wire format. Return the first two output words as in modexpLimbs. -/
def modexpBytes [ChainCtx] (xs : Array U256) (byteLen : Nat) : May G1 :=
  pairBytes .modexp (xs.map Word256.val) byteLen

def bls12PairingWords [ChainCtx] (xs : Array U256) : May Bool := do
  let w ← Pure.bls12PairingWords (xs.map Word256.val) [] oracleCall
  return w == 1

def kzgPointEvalWords [ChainCtx] (xs : Array U256) : May G1 := do
  let words := xs.map Word256.val
  if words.size ≠ 6 then throw []
  point .kzgPointEval words

namespace Pure
def ripemd160Bytes (xs : Array U256) (byteLen : Nat) : Pure U256 :=
  fun cd => @Surface.ripemd160Bytes ⟨cd.chain⟩ xs byteLen
def blake2fBytes (xs : Array U256) : Pure G1 :=
  fun cd => @Surface.blake2fBytes ⟨cd.chain⟩ xs
def modexpBytes (xs : Array U256) (byteLen : Nat) : Pure G1 :=
  fun cd => @Surface.modexpBytes ⟨cd.chain⟩ xs byteLen
def kzgPointEvalWords (xs : Array U256) : Pure G1 :=
  fun cd => @Surface.kzgPointEvalWords ⟨cd.chain⟩ xs
end Pure

def sha256Words [ChainCtx] (xs : Array U256) : May Bytes32 := do
  let w ← Precompiles.array oracleCall .sha256 (xs.map Word256.val)
  return ⟨wadd w 0, Nat.mod_lt _ (by decide)⟩

def bn254Add [ChainCtx] (a b : G1) : May G1 := do
  point .bn254Add #[a.1.val, a.2.val, b.1.val, b.2.val]

def bn254Mul [ChainCtx] (a : G1) (scalar : U256) : May G1 := do
  point .bn254Mul #[a.1.val, a.2.val, scalar.val]

def bn254PairingWords [ChainCtx] (xs : Array U256) : May Bool := do
  let w ← Precompiles.array oracleCall .bn254Pairing (xs.map Word256.val)
  return w == 1

def blake2f [CallCtx] (input : (CallArray (Tarn.Fp 256))) : May (U256 × U256) := do
  if input.len ≠ 213 then throw []
  slicePair .blake2f input

def kzgPointEval [CallCtx] (input : (CallArray (Tarn.Fp 256))) : May (U256 × U256) := do
  if input.len ≠ 192 then throw []
  slicePair .kzgPointEval input

def bls12G1Add [ChainCtx] (a b : BlsG1) : May BlsG1 := do
  pointG1 .bls12G1Add #[a.1.1.val, a.1.2.val, a.2.1.val, a.2.2.val, b.1.1.val, b.1.2.val, b.2.1.val, b.2.2.val]

def bls12G1MSM [ChainCtx] (xs : Array U256) : May BlsG1 := do
  pointG1 .bls12G1Msm (xs.map Word256.val)

def bls12G2Add [ChainCtx] (a b : BlsG2) : May BlsG2 := do
  pointG2 .bls12G2Add #[a.1.1.1.val, a.1.1.2.val, a.1.2.1.val, a.1.2.2.val, a.2.1.1.val, a.2.1.2.val, a.2.2.1.val, a.2.2.2.val, b.1.1.1.val, b.1.1.2.val, b.1.2.1.val, b.1.2.2.val, b.2.1.1.val, b.2.1.2.val, b.2.2.1.val, b.2.2.2.val]

def bls12G2MSM [ChainCtx] (xs : Array U256) : May BlsG2 := do
  pointG2 .bls12G2Msm (xs.map Word256.val)

def bls12MapFpToG1 [ChainCtx] (fp : U256 × U256) : May BlsG1 := do
  pointG1 .bls12MapFpToG1 #[fp.1.val, fp.2.val]

def bls12MapFp2ToG2 [ChainCtx] (fp : G1 × G1) : May BlsG2 := do
  pointG2 .bls12MapFp2ToG2 #[fp.1.1.val, fp.1.2.val, fp.2.1.val, fp.2.2.val]

/-- EIP-198 wire format (three length fields, then big-endian operands).
    The result buffer holds two limbs. -/
def modexpLimbs [ChainCtx] (input : Array U256) : May G1 := do
  point .modexp (input.map Word256.val)

/-- Byte-length operands, including sub-word exponents. -/
def modexp512 [CallCtx] (input : (CallArray (Tarn.Fp 256))) : May G1 := do
  slicePair .modexp input

/-- The first 32 bytes of the copy, zero padded on the right. -/
def identityWord [CallCtx] (input : (CallArray (Tarn.Fp 256))) : May Bytes32 := do
  let w ← Precompiles.slice currentCall .identity input.off input.len
  return ⟨wadd w 0, Nat.mod_lt _ (by decide)⟩

end Tarn.Surface

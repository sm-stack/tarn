import Constants
set_option adder.coreOnly true
open Adder.Core hiding call
open Adder.Surface Adder.Surface.View Vk
open scoped Adder.Surface.WordOps

@[adder_pure] def add (a b : Nat) := Adder.waddmod a b modulus
@[adder_pure] def mul (a b : Nat) := Adder.wmulmod a b modulus
@[adder_pure] def neg (a : Nat) := modulus - a

-- gnark serializes G1 in three words. Split the middle word at the
-- coordinate boundary to get the four padded EIP-2537 words.
structure Packed where
  a : Nat
  b : Nat
  c : Nat

def Point.pack (p : Point) : Packed :=
  ⟨(p.xh <<< limbBits) ||| (p.xl >>> limbBits), (p.xl <<< limbBits) ||| p.yh, p.yl⟩

def packedAt (pos : Nat) : View Packed :=
  seq (View.loadWord pos) fun a =>
  seq (View.loadWord (pos + wordSize)) fun b =>
  seq (View.loadWord (pos + 2*wordSize)) fun c =>
  ret ⟨a,b,c⟩

def pointAt (pos : Nat) : View Point :=
  seq (packedAt pos) fun t =>
  ret ⟨t.a >>> limbBits, (t.a <<< limbBits) ||| (t.b >>> limbBits),
    (t.b <<< limbBits) >>> limbBits, t.c⟩

-- Carry the last four or five bytes across each word boundary. The
-- precompile takes exactly the tagged length, excluding trailing zeros.
@[adder_pure] def join5 (x y : Nat) := (x <<< (wordBits - longTagBits)) ||| (y >>> longTagBits)
@[adder_pure] def join4 (x y : Nat) := (x <<< (wordBits - shortTagBits)) ||| (y >>> shortTagBits)

def hashTranscript (xs : Array Nat) (n : Nat) : View Nat :=
  seq (m := View) (prePrefix .sha256 xs n 1) fun result =>
    expect result (stringPayload "error verify")

def powerFr (x e : Nat) : View Nat := powerMod x e modulus

-- Fiat-Shamir chains the unreduced digest, even when it exceeds r.
def deriveGamma (proof input : Nat) : View Nat :=
  seq (packedAt proof) fun l =>
  seq (packedAt (proof + right)) fun r =>
  seq (packedAt (proof + output)) fun o =>
  hashTranscript #[
    join5 gammaTag s1.pack.a, join5 s1.pack.a s1.pack.b, join5 s1.pack.b s1.pack.c,
    join5 s1.pack.c s2.pack.a, join5 s2.pack.a s2.pack.b, join5 s2.pack.b s2.pack.c,
    join5 s2.pack.c s3.pack.a, join5 s3.pack.a s3.pack.b, join5 s3.pack.b s3.pack.c,
    join5 s3.pack.c ql.pack.a, join5 ql.pack.a ql.pack.b, join5 ql.pack.b ql.pack.c,
    join5 ql.pack.c qr.pack.a, join5 qr.pack.a qr.pack.b, join5 qr.pack.b qr.pack.c,
    join5 qr.pack.c qm.pack.a, join5 qm.pack.a qm.pack.b, join5 qm.pack.b qm.pack.c,
    join5 qm.pack.c qo.pack.a, join5 qo.pack.a qo.pack.b, join5 qo.pack.b qo.pack.c,
    join5 qo.pack.c qk.pack.a, join5 qk.pack.a qk.pack.b, join5 qk.pack.b qk.pack.c,
    join5 qk.pack.c qcp.pack.a, join5 qcp.pack.a qcp.pack.b, join5 qcp.pack.b qcp.pack.c,
    join5 qcp.pack.c input, join5 input l.a, join5 l.a l.b, join5 l.b l.c,
    join5 l.c r.a, join5 r.a r.b, join5 r.b r.c,
    join5 r.c o.a, join5 o.a o.b, join5 o.b o.c, join5 o.c 0] gammaSize

def deriveAlpha (proof beta : Nat) : View Nat :=
  seq (packedAt (proof + bsb)) fun c =>
  seq (packedAt (proof + grand)) fun z =>
  hashTranscript #[join5 alphaTag beta, join5 beta c.a, join5 c.a c.b, join5 c.b c.c,
    join5 c.c z.a, join5 z.a z.b, join5 z.b z.c, join5 z.c 0] alphaSize

def deriveZeta (proof alpha : Nat) : View Nat :=
  seq (packedAt (proof + h0)) fun a =>
  seq (packedAt (proof + h1)) fun b =>
  seq (packedAt (proof + h2)) fun c =>
  hashTranscript #[join4 zetaTag alpha, join4 alpha a.a, join4 a.a a.b, join4 a.b a.c,
    join4 a.c b.a, join4 b.a b.b, join4 b.b b.c,
    join4 b.c c.a, join4 c.a c.b, join4 c.b c.c, join4 c.c 0] zetaSize

-- BSB22-Plonk expand_message_xmd. Reduce the first 48 output bytes.
def hashFr (proof : Nat) : View Nat :=
  seq (packedAt (proof + bsb)) fun p =>
  seq (hashTranscript #[0,0,p.a,p.b,p.c,hashFrInit] xmdInitSize) fun b0 =>
  seq (hashTranscript #[b0,hashFrFirst] xmdStepSize) fun b1 =>
  seq (hashTranscript #[b0 ^^^ b1,hashFrSecond] xmdStepSize) fun b2 =>
  ret (add (mul b1 (1 <<< limbBits)) (b2 >>> limbBits))

structure Challenges where
  gamma : Nat
  beta : Nat
  alpha : Nat
  zeta : Nat

def challenges (proof input : Nat) : View Challenges :=
  seq (deriveGamma proof input) fun gamma =>
  seq (hashTranscript #[join4 betaTag gamma, join4 gamma 0] betaSize) fun beta =>
  seq (deriveAlpha proof beta) fun alpha =>
  seq (deriveZeta proof alpha) fun zeta =>
  ret ⟨gamma % modulus, beta % modulus, alpha % modulus, zeta % modulus⟩

structure Evaluations where
  l : Nat
  r : Nat
  o : Nat
  sigma1 : Nat
  sigma2 : Nat
  zShift : Nat
  q : Nat

def openings (p : Nat) : View Evaluations :=
  seq (View.loadWord (p + evalL)) fun l =>
  seq (View.loadWord (p + evalR)) fun r =>
  seq (View.loadWord (p + evalO)) fun o =>
  seq (View.loadWord (p + evalS1)) fun a =>
  seq (View.loadWord (p + evalS2)) fun b =>
  seq (View.loadWord (p + evalZ)) fun z =>
  seq (View.loadWord (p + evalQ)) fun q =>
  seq (m := View) (req (l < modulus && r < modulus && o < modulus && a < modulus &&
    b < modulus && z < modulus && q < modulus) (stringPayload "openings bigger than r")) fun _ =>
  ret ⟨l,r,o,a,b,z,q⟩

-- L_i(z) = (z^n - 1) * omega^i / (n * (z - omega^i)).
-- Share L_0 between the public input and the permutation constraint.
def lagrange (z vanishing root : Nat) : View Nat :=
  seq (powerFr (add z (neg root)) (modulus - 2)) fun inv =>
  ret (mul (mul vanishing inv) (mul root invDomain))

structure Coefficients where
  sigma3 : Nat
  grandProduct : Nat
  quotient : Nat
  stride : Nat
  value : Nat

def coefficients (proof input : Nat) (c : Challenges) (e : Evaluations) : View Coefficients :=
  seq (powerFr c.zeta domainSize) fun zn =>
  let vanishing := add zn (neg 1)
  seq (lagrange c.zeta vanishing 1) fun l0 =>
  seq (powerFr omega (inputCount + commitIndex)) fun root =>
  seq (lagrange c.zeta vanishing root) fun li =>
  seq (hashFr proof) fun hashed =>
  let pi := add (mul input l0) (mul hashed li)
  let boundary := mul (mul c.alpha c.alpha) l0
  let l := add e.l c.gamma
  let r := add e.r c.gamma
  let o := add e.o c.gamma
  let perm := mul (mul c.alpha e.zShift)
    (mul (add l (mul c.beta e.sigma1)) (add r (mul c.beta e.sigma2)))
  let bz := mul c.beta c.zeta
  let product := mul (add l bz)
    (mul (add r (mul bz coset)) (add o (mul bz (mul coset coset))))
  let coeffZ := add boundary (neg (mul c.alpha product))
  -- Preserve gnark's r - 0 = r encoding in the next transcript.
  let value := neg (add (add (mul perm o) pi) (neg boundary))
  ret ⟨mul perm c.beta, coeffZ, neg vanishing, mul zn (mul c.zeta c.zeta), value⟩

-- Name the four EIP-2537 result limbs before packing the next transcript.
def msm (xs : Array Nat) : View Point :=
  seq (m := View) (ret xs) fun words =>
  seq (msmWords words) fun t =>
  ret ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

-- Linearized commitment, including all three quotient chunks and BSB22.
def linearize (proof : Nat) (e : Evaluations) (k : Coefficients) : View Point :=
  seq (pointAt (proof + grand)) fun z =>
  seq (pointAt (proof + h0)) fun a =>
  seq (pointAt (proof + h1)) fun b =>
  seq (pointAt (proof + h2)) fun c =>
  seq (pointAt (proof + bsb)) fun d =>
  let h := k.quotient
  msm #[
    ql.xh, ql.xl, ql.yh, ql.yl, e.l,
    qr.xh, qr.xl, qr.yh, qr.yl, e.r,
    qm.xh, qm.xl, qm.yh, qm.yl, mul e.l e.r,
    qo.xh, qo.xl, qo.yh, qo.yl, e.o,
    qk.xh, qk.xl, qk.yh, qk.yl, 1,
    s3.xh, s3.xl, s3.yh, s3.yl, k.sigma3,
    z.xh, z.xl, z.yh, z.yl, k.grandProduct,
    a.xh, a.xl, a.yh, a.yl, h,
    b.xh, b.xl, b.yh, b.yl, mul h k.stride,
    c.xh, c.xl, c.yh, c.yl, mul h (mul k.stride k.stride),
    d.xh, d.xl, d.yh, d.yl, e.q]

-- Bind all seven digests, their evaluations and the shifted Z opening.
def deriveKzg (proof zeta value : Nat) (linear : Point) (e : Evaluations) : View Nat :=
  let t := linear.pack
  seq (packedAt proof) fun l =>
  seq (packedAt (proof + right)) fun r =>
  seq (packedAt (proof + output)) fun o =>
  seq (hashTranscript #[
    join5 gammaTag zeta, join5 zeta t.a, join5 t.a t.b, join5 t.b t.c,
    join5 t.c l.a, join5 l.a l.b, join5 l.b l.c,
    join5 l.c r.a, join5 r.a r.b, join5 r.b r.c,
    join5 r.c o.a, join5 o.a o.b, join5 o.b o.c,
    join5 o.c s1.pack.a, join5 s1.pack.a s1.pack.b, join5 s1.pack.b s1.pack.c,
    join5 s1.pack.c s2.pack.a, join5 s2.pack.a s2.pack.b, join5 s2.pack.b s2.pack.c,
    join5 s2.pack.c qcp.pack.a, join5 qcp.pack.a qcp.pack.b, join5 qcp.pack.b qcp.pack.c,
    join5 qcp.pack.c value, join5 value e.l, join5 e.l e.r, join5 e.r e.o,
    join5 e.o e.sigma1, join5 e.sigma1 e.sigma2, join5 e.sigma2 e.q,
    join5 e.q e.zShift, join5 e.zShift 0] kzgSize) fun g =>
  ret (g % modulus)

-- Fold the claims and commitments with the same successive powers.
@[adder_pure] def foldValue (value g : Nat) (e : Evaluations) :=
  let acc := add e.sigma2 (mul g e.q)
  let acc := add e.sigma1 (mul g acc)
  let acc := add e.o (mul g acc)
  let acc := add e.r (mul g acc)
  add value (mul g (add e.l (mul g acc)))

def foldDigests (proof g : Nat) (t : Point) : View Point :=
  seq (pointAt proof) fun l =>
  seq (pointAt (proof + right)) fun r =>
  seq (pointAt (proof + output)) fun o =>
  let g2 := mul g g
  let g3 := mul g2 g
  let g4 := mul g3 g
  let g5 := mul g4 g
  msm #[
    t.xh, t.xl, t.yh, t.yl, 1,
    l.xh, l.xl, l.yh, l.yl, g,
    r.xh, r.xl, r.yh, r.yl, g2,
    o.xh, o.xl, o.yh, o.yl, g3,
    s1.xh, s1.xl, s1.yh, s1.yl, g4,
    s2.xh, s2.xl, s2.yh, s2.yl, g5,
    qcp.xh, qcp.xl, qcp.yh, qcp.yl, mul g5 g]

-- Upstream copies 128 bytes then overwrites the last 32 at offset
-- 0x60. Hash the first three padded limbs, not the packed point.
def randomizer (proof zeta g : Nat) (t : Point) : View Nat :=
  seq (packedAt (proof + opening)) fun a =>
  seq (packedAt (proof + grand)) fun z =>
  seq (packedAt (proof + shifted)) fun b =>
  seq (batchHash [t.xh,t.xl,t.yh, a.a,a.b,a.c, z.a,z.b,z.c, b.a,b.b,b.c, zeta,g]) fun digest =>
  ret (digest % modulus)

-- Batch the two KZG openings at zeta and zeta * omega.
def batchDigest (proof zeta rho value : Nat) (t : Point) : View Point :=
  seq (pointAt (proof + grand)) fun z =>
  seq (pointAt (proof + opening)) fun a =>
  seq (pointAt (proof + shifted)) fun b =>
  let gen := generator
  msm #[
    t.xh, t.xl, t.yh, t.yl, 1,
    z.xh, z.xl, z.yh, z.yl, rho,
    gen.xh, gen.xl, gen.yh, gen.yl, neg value,
    a.xh, a.xl, a.yh, a.yl, zeta,
    b.xh, b.xl, b.yh, b.yl, mul rho (mul zeta omega)]

def batchQuotient (proof rho : Nat) : View Point :=
  seq (pointAt (proof + opening)) fun a =>
  seq (pointAt (proof + shifted)) fun b =>
  msm #[a.xh, a.xl, a.yh, a.yl, neg 1, b.xh, b.xl, b.yh, b.yl, neg rho]

-- EIP-2537 checks e(D, G2) * e(-Q, [tau]G2) = 1.
def pairCheck (d q : Point) : View Nat :=
  let pairs := #[
    d.xh, d.xl, d.yh, d.yl,
    srs0X.xh, srs0X.xl, srs0X.yh, srs0X.yl,
    srs0Y.xh, srs0Y.xl, srs0Y.yh, srs0Y.yl,
    q.xh, q.xl, q.yh, q.yl,
    srs1X.xh, srs1X.xl, srs1X.yh, srs1X.yl,
    srs1Y.xh, srs1Y.xl, srs1Y.yh, srs1Y.yl]
  seq (m := View) (preArray .bls12Pairing pairs 0 pairs.size 0) fun result =>
    expect result (stringPayload "error pairing")

-- Verify(bytes,uint256[]) returns (bool). Mirror solc 0.8.25's
-- bounds checks, which allow unaligned, aliased and unpadded tails.
def Verify : View (List Nat) := adder_do
  let size ← View.calldataLength
  let first ← View.loadWord 0
  require! (← View.callValue) == 0 && Adder.wshr 224 first == selector && size >= selectorSize + 2*wordSize
  let po ← View.loadWord selectorSize
  let io ← View.loadWord (Adder.wadd selectorSize wordSize)
  let proof := selectorSize + po + wordSize
  let inputs := selectorSize + io + wordSize
  require! po < offsetLimit && io < offsetLimit && proof <= size && inputs <= size
  let len ← View.loadWord (Adder.wadd selectorSize po)
  let count ← View.loadWord (Adder.wadd selectorSize io)
  require! len < offsetLimit && count < offsetLimit &&
    proof + len <= size && inputs + count*wordSize <= size
  require! count == inputCount, stringPayload "wrong number of public inputs"
  let input ← View.loadWord inputs
  require! input < modulus, stringPayload "inputs are bigger than r"
  require! len == proofSize, stringPayload "wrong proof size"
  let e ← openings proof
  let c ← challenges proof input
  let k ← coefficients proof input c e
  let t ← linearize proof e k
  let g ← deriveKzg proof c.zeta k.value t e
  let folded ← foldDigests proof g t
  let rho ← randomizer proof c.zeta g folded
  let value := add (foldValue k.value g e) (mul rho e.zShift)
  let d ← batchDigest proof c.zeta rho value folded
  let q ← batchQuotient proof rho
  return [← pairCheck d q]

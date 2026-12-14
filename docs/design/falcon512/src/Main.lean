/- Falcon-512 verification with ZKNOX Keccak-CTR and a prepared public key.
   The caller must authenticate the key and bind the message. -/
import Adder.Swar
open Adder.Surface Adder.Swar
open Adder (currentCall wclz wmulmod keccakOf)
open scoped Adder.Surface.WordOps

-- For each pair of stages store the parent and its two children
-- together. The last stage only needs one factor per butterfly.
def pairs : Array Nat := #[
  0x2a3a00010001, 0xfcb1be72a3a, 0x2d22ae81be7, 0x1fdb16680fcb,
  0x22510dd62ae8, 0xe25261002d2, 0x4bc29931668, 0x16e40c7b1fdb,
  0xa4f1d2c0dd6, 0x2c4c25c02251, 0x24622dce2610, 0x254924430e25,
  0x1e1216602993, 0x16c4139f04bc, 0x197023010c7b, 0x5471c8f16e4,
  0x2b6f090f1d2c, 0x2ceb2c460a4f, 0xbc6238025c0, 0x2ad313de2c4c,
  0x254612ee2dce, 0xe8023c22462, 0x222012c52443, 0x270b2bdb2549,
  0x2fb00c131660, 0x2c191f211e12, 0x1ce1246e139f, 0x93e241616c4,
  0x1f622b682301, 0x2531299e1970, 0x28c42f751c8f, 0x2d2b1dfe0547,
  0x112404ec090f, 0x198612182b6f, 0x14e097a2c46, 0x6a005942ceb,
  0x232807dd2380, 0xca902d90bc6, 0xcd40b4113de, 0x27d81c1d2ad3,
  0x1bc6219312ee, 0x218629222546, 0x2e9e0d3623c2, 0x1f7a260d0e80,
  0xd830e3512c5, 0x1a5b00912220, 0x20a525562bdb, 0x18ea1ce7270b,
  0x1e024e70c13, 0x903fe2fb0, 0x153265d1f21, 0x220169f2c19,
  0x10b62978246e, 0x1c841b2e1ce1, 0x22011fb02416, 0x26240565093e,
  0x215d2c482b68, 0x1687033b1f62, 0x7609ac299e, 0x1c3608952531,
  0x23210f6d2f75, 0x95c116428c4, 0x821eff1dfe, 0x1b030b152d2b,
  0x1ba096104ec, 0x2bd61c141124, 0x30501861218, 0xec221081986,
  0x12fd0162097a, 0x164224a1014e, 0x265013940594, 0x2bec0b2b06a0,
  0x1cec03f907dd, 0x1c2506602328, 0x2407001b02d9, 0x2a61214e0ca9,
  0xf206010b41, 0x1fd2126a0cd4, 0xe78258b1c1d, 0x2de0139b27d8,
  0x139303ea2193, 0x1f4513e01bc6, 0x29ba1c912922, 0x2c96213d2186,
  0xe3e267c0d36, 0xbab17862e9e, 0x277625fb260d, 0x268b186a1f7a,
  0x85f2bd80e35, 0x1ddc2e6d0d83, 0x149d04900091, 0xcb02b4a1a5b,
  0x200101ed2556, 0x94d1abd20a5, 0x2e4e1f101ce7, 0x778056218ea,
  0xf4b087624e7, 0x1cca2f9001e0, 0xc4d2f6103fe, 0x11552ffe0009,
  0x134a0e34265d, 0xa9014ab0153, 0x1dd32a6f169f, 0x2910067f0220,
  0x6990d242978, 0x233a0fd910b6, 0x1ec324e21b2e, 0x1114087e1c84,
  0x27001c4f1fb0, 0xa550fd52201, 0x2525144b0565, 0x5cc1ce22624,
  0x258323522c48, 0x24682077215d, 0xb3126bf033b, 0xdb614d41687,
  0x27b3065e09ac, 0xc72151f0076, 0x24bd2b800895, 0x203127381c36,
  0x22b926a20f6d, 0x23c11bba2321, 0x29f24491164, 0xf30bc8095c,
  0x1a41a4a1eff, 0x608277f0082, 0x13290f910b15, 0x1dc0dcb1b03]

def lastStage : Array Nat := #[
  0x2b1b0031, 0x3cd04ef, 0x1ac6171b, 0x2ab205cb,
  0x782263d, 0xf272a30, 0x206329d2, 0x281018cb,
  0x2e8305e8, 0x13c015e, 0x206d28ea, 0x1d41507,
  0x17cd14f9, 0xe7e27f8, 0x1546237f, 0x14db118d,
  0x2941254f, 0x1901915, 0x1808199a, 0x13540a5f,
  0x21c62440, 0x1ada069d, 0x191b00ae, 0x17f802d3,
  0x2fc9284a, 0xc7f2154, 0x1456015b, 0x1a680b6d,
  0x7c3230e, 0x6a62e57, 0xded0742, 0x28e1292,
  0x2c070bd6, 0x17251013, 0x2bf00939, 0x224728ce,
  0x1a3b0b5c, 0x7b500da, 0x26d90d6a, 0x2b032238,
  0x14c30f7b, 0x20160240, 0x133417fe, 0x1f1d2672,
  0x2df707a2, 0x87927fe, 0x234324bf, 0x13d728f4,
  0x2be70f97, 0x1e492080, 0x15452532, 0xf14009c,
  0x258608e9, 0x4a616f4, 0x21172812, 0x17e614d5,
  0x21340ebc, 0x2f6e01a2, 0x1ab11714, 0x11612e3c,
  0x128d1535, 0x1a601d5b, 0x1d4c1d80, 0x1e8e050d,
  0x1df10127, 0x17bd17d3, 0xcbf1686, 0x21f1028c,
  0x17b42051, 0xe120fed, 0x2011214f, 0x2e5c249a,
  0x2da40145, 0x8fe2a85, 0x1f82b87, 0x1f8c2c4d,
  0x16fe1766, 0x12ae0487, 0x1a272171, 0x242c2030,
  0x10740d01, 0x2c3210ca, 0xd6e2f59, 0x24e50a84,
  0x2bb01749, 0x8e1c0f, 0x19d02857, 0xd95063a,
  0x18891817, 0x2c8c2606, 0x1c701bc1, 0x7a42b51,
  0x2c160550, 0xdcc0f74, 0x2f10181a, 0x2fc714b1,
  0x27b22012, 0x972bdf, 0x24ea039a, 0xf7501b9,
  0x171207a6, 0x263810e2, 0x2e520458, 0x62b081e,
  0xc660fce, 0x2fcd02c5, 0x253323b3, 0x52b0527,
  0x22f91090, 0x185a220f, 0x190f1850, 0x2a52cbe,
  0x2800099b, 0x133002ab, 0x5290e48, 0x2f412fc1,
  0x228c29e3, 0x12ac1696, 0x125a247d, 0x13c1263a,
  0x31323ce, 0x2267292e, 0x3f22413, 0x1aa51a93,
  0x23ca1eb0, 0x1fb818e2, 0x24990efa, 0x1b881b78,
  0x1b781b88, 0xefa2499, 0x18e21fb8, 0x1eb023ca,
  0x1a931aa5, 0x241303f2, 0x292e2267, 0x23ce0313,
  0x263a13c1, 0x247d125a, 0x169612ac, 0x29e3228c,
  0x2fc12f41, 0xe480529, 0x2ab1330, 0x99b2800,
  0x2cbe02a5, 0x1850190f, 0x220f185a, 0x109022f9,
  0x527052b, 0x23b32533, 0x2c52fcd, 0xfce0c66,
  0x81e062b, 0x4582e52, 0x10e22638, 0x7a61712,
  0x1b90f75, 0x39a24ea, 0x2bdf0097, 0x201227b2,
  0x14b12fc7, 0x181a2f10, 0xf740dcc, 0x5502c16,
  0x2b5107a4, 0x1bc11c70, 0x26062c8c, 0x18171889,
  0x63a0d95, 0x285719d0, 0x1c0f008e, 0x17492bb0,
  0xa8424e5, 0x2f590d6e, 0x10ca2c32, 0xd011074,
  0x2030242c, 0x21711a27, 0x48712ae, 0x176616fe,
  0x2c4d1f8c, 0x2b8701f8, 0x2a8508fe, 0x1452da4,
  0x249a2e5c, 0x214f2011, 0xfed0e12, 0x205117b4,
  0x28c21f1, 0x16860cbf, 0x17d317bd, 0x1271df1,
  0x50d1e8e, 0x1d801d4c, 0x1d5b1a60, 0x1535128d,
  0x2e3c1161, 0x17141ab1, 0x1a22f6e, 0xebc2134,
  0x14d517e6, 0x28122117, 0x16f404a6, 0x8e92586,
  0x9c0f14, 0x25321545, 0x20801e49, 0xf972be7,
  0x28f413d7, 0x24bf2343, 0x27fe0879, 0x7a22df7,
  0x26721f1d, 0x17fe1334, 0x2402016, 0xf7b14c3,
  0x22382b03, 0xd6a26d9, 0xda07b5, 0xb5c1a3b,
  0x28ce2247, 0x9392bf0, 0x10131725, 0xbd62c07,
  0x1292028e, 0x7420ded, 0x2e5706a6, 0x230e07c3,
  0xb6d1a68, 0x15b1456, 0x21540c7f, 0x284a2fc9,
  0x2d317f8, 0xae191b, 0x69d1ada, 0x244021c6,
  0xa5f1354, 0x199a1808, 0x19150190, 0x254f2941,
  0x118d14db, 0x237f1546, 0x27f80e7e, 0x14f917cd,
  0x150701d4, 0x28ea206d, 0x15e013c, 0x5e82e83,
  0x18cb2810, 0x29d22063, 0x2a300f27, 0x263d0782,
  0x5cb2ab2, 0x171b1ac6, 0x4ef03cd, 0x312b1b]

/-- u32 message length, 512 big-endian NTT residues, 40 bytes of salt,
    raw message, then the minimal Falcon compressed coefficient stream. -/
def verify [CallCtx] : May (List Nat) := do
  let len := (wordAt 0).val >>> 224
  let key := 4
  require! callValue.val == 0
  require! len < 65536
  let salt := key + 1024
  let payload := salt + 40 + len
  require! payload < calldataSize.val
  -- Check each packed group before decoding.
  let mut validGroups := 0
  for i in [0:32] do
    if inRange16 Falcon (currentCall (key + 32*i)) != 0 then
      validGroups := validGroups + 1
  require! validGroups == 32

  -- One sign bit, seven low bits, then unary high bits, MSB first.
  let mut a := Array.replicate 512 0
  let mut bit := payload * 8
  let mut norm := 0
  for i in [0:512] do
    let x := currentCall (bit >>> 3) <<< (bit &&& 7)
    let hi := wclz (x <<< 8)
    require! hi < 16
    let mag := (hi <<< 7) + ((x >>> 248) &&& 127)
    let negative := (x >>> 255) != 0
    require! !(negative && mag == 0)
    bit := bit + 9 + hi
    norm := norm + mag * mag
    a := a.set! (i) (if negative then Falcon - mag else mag)
  require! ((bit + 7) >>> 3) == calldataSize.val
  require! (currentCall (bit >>> 3) <<< (bit &&& 7)) == 0
  require! norm <= 34034726

  -- Two Cooley-Tukey stages per pass. Insert two zero bits at
  -- shift in j. The four addresses differ only in these two bits.
  -- Masks make the 512-slot bound visible to the optimizer.
  for stage in [0:4] do
    let shift := 7 - 2*stage
    let d := 1 <<< shift
    for j in [0:128] do
      let g := j >>> shift
      let t := pairs[((128 >>> shift)+g) &&& 127]!
      let z := t &&& 65535
      let l := (t >>> 16) &&& 65535
      let r := t >>> 32
      let i := (j + 3*(g <<< shift)) &&& 511
      let b := (i+d) &&& 511
      let c := (b+d) &&& 511
      let e := (c+d) &&& 511
      let u := a[i]!
      let v := a[b]!
      let w := wmulmod a[c]! z Falcon
      let x := wmulmod a[e]! z Falcon
      let p := wmulmod (v+x) l Falcon
      let q := wmulmod (v+Falcon-x) r Falcon
      a := a.set! (i) ((u+w+p) % Falcon)
      a := a.set! (b) ((u+w+Falcon-p) % Falcon)
      a := a.set! (c) ((u+Falcon-w+q) % Falcon)
      a := a.set! (e) ((u+2*Falcon-w-q) % Falcon)

  -- Fuse the ninth stage with h multiplication and the first inverse
  -- stage. The high halfword is the negated inverse twiddle.
  for j in [0:256] do
    let i := j*2
    let t := lastStage[j]!
    let u := a[i]!
    let v := wmulmod a[i+1]! (t &&& 65535) Falcon
    let p := wmulmod (u+v) (currentCall (key+2*i) >>> 240) Falcon
    let q := wmulmod (u+Falcon-v) (currentCall (key+2*i+2) >>> 240) Falcon
    a := a.set! (i) ((p+q) % Falcon)
    a := a.set! (i+1) (wmulmod (q+Falcon-p) (t >>> 16) Falcon)

  -- Paired Gentleman-Sande stages in reverse order. Mirror each
  -- stage (exponents sum to 512), swap children and reverse each
  -- difference to absorb the minus sign in the reciprocal.
  for stage in [0:4] do
    let shift := 1 + 2*stage
    let d := 1 <<< shift
    for j in [0:128] do
      let g := j >>> shift
      let t := pairs[((256 >>> shift)-1-g) &&& 127]!
      let z := t &&& 65535
      let l := t >>> 32
      let r := (t >>> 16) &&& 65535
      let i := (j + 3*(g <<< shift)) &&& 511
      let b := (i+d) &&& 511
      let c := (b+d) &&& 511
      let e := (c+d) &&& 511
      let u := a[i]!
      let v := a[b]!
      let w := a[c]!
      let x := a[e]!
      let p := wmulmod (v+Falcon-u) l Falcon
      let q := wmulmod (x+Falcon-w) r Falcon
      a := a.set! (i) ((u+v+w+x) % Falcon)
      a := a.set! (b) ((p+q) % Falcon)
      a := a.set! (c) (wmulmod (w+x+2*Falcon-u-v) z Falcon)
      a := a.set! (e) (wmulmod (q+Falcon-p) z Falcon)

  -- Consume accepted samples in order, folding inverse scaling into s1.
  let seed := (keccakBytes salt (40 + len)).val
  let mut used := 0
  for counter in [0:64] do
    let digest := keccakOf currentCall [(seed,0,32), (counter,24,8)]
    for j in [0:16] do
      if used == 512 then break
      let x := (digest >>> (240 - 16*j)) &&& 65535
      if x < 61445 then
        let prod := wmulmod a[used &&& 511]! 12265 Falcon
        let r := (x + Falcon - prod) % Falcon
        let s := if r > 6144 then Falcon-r else r
        norm := norm + s*s
        used := used + 1
    if used == 512 then break
  require! used == 512
  if norm > 34034726 then return [0]
  return [1]

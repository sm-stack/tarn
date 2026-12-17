/- Hash the fixed transcript prefix, both copies of the public values,
   the root converted to KoalaBear, the chip metadata and the witness. -/
import Draw
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open Adder (choose wiszero wmod)
open E4 FS
set_option maxRecDepth 32000

@[adder_pure] def felt (v i : Nat) := wmod ((v >>> (32*i)) &&& 0xffffffff) prime
@[plain_fn] def rootHalf (v : Nat) :=
  let t := reverseField v
  reverseField (felt t 0 + (felt t 1 <<< 32) + (felt t 2 <<< 64) + (felt t 3 <<< 96))

def absorb : View Nat := adder_do
  unchecked do
    let top ← View.keccakPacked [(0x7a6972656e2d6b656363616b2d726f6f742d66656c74732d7631000000000000,0,26),((← View.loadWord traceRoot),0,32)]
    let root := (rootHalf (top >>> 128) <<< 128) + rootHalf (top &&& wide)
    let mut h ← View.keccakPacked [(0xaab045590d8f17d8b08601933d4a2e2c8bea0d11d115b9fd7d283c13135070ad,0,32),(programRoot,0,32),(0x000000002bb1ff257dc3125f620c1877aab94f0432b3364812c80d316804835a,0,32),(0x29ce9d5f9a0164054344750ff8675f081e3c444504101f385f2a6c3f00000000,0,32),((← View.loadWord fieldsStart),0,4)]
    for i in [0:9] do
      let p := 142+100*i
      h ← View.keccakPacked [(h,0,32),((← View.loadWord p),0,32),((← View.loadWord (p+32)),0,32),((← View.loadWord (p+64)),0,32),((← View.loadWord (p+96)),0,4)]
    h ← View.keccakPacked [(h,0,32),((← View.loadWord 1042),0,20),((← View.loadWord fieldsStart),0,32),((← View.loadWord 170),0,32),((← View.loadWord 202),0,16)]
    for i in [0:8] do
      let p := 218+100*i
      h ← View.keccakPacked [(h,0,32),((← View.loadWord p),0,32),((← View.loadWord (p+32)),0,32),((← View.loadWord (p+64)),0,32),((← View.loadWord (p+96)),0,4)]
    h ← View.keccakPacked [(h,0,32),((← View.loadWord 1018),0,32),((← View.loadWord 1050),0,12),(root,0,32),(0x07000000a0940000070000004200000061000000730000000000000000000000,0,24)]
    let t0 : Array Nat := #[0x65000000410000006c00000075000000401e0100060000004500000078000000,0x60b30000090000004d000000650000006d0000006f0000007200000079000000,0x6500000044000000650000006700000033000000100000000c00000050000000]
    let t1 : Array Nat := #[0x74000000410000006c00000075000000e00000000b0000004d00000065000000,0x560000006100000072000000601f000011000000500000006f00000073000000,0x75000000620000006c000000690000006300000056000000610000006c000000]
    let t2 : Array Nat := #[0x6d0000006f0000007200000079000000430000006f0000006e00000073000000,0x6500000069000000640000006f0000006e000000320000005700000069000000,0x750000006500000073000000606a00000600000053000000650000006c000000]
    let ends : Array Nat := #[0x74000000,0x64000000,0x65000000]
    for i in [0:3] do
      h ← View.keccakPacked [(h,0,32),(t0[i],0,32),(t1[i],0,32),(t2[i],0,32),(ends[i],28,4)]
    h ← View.keccakPacked [(h,0,32),(0x6300000074000000000000000000000000000000000000000000000000000000,0,8),((← View.loadWord 44518),0,4)]
    return h

@[plain_fn] def weights (first second : Nat) :=
  let x := first &&& wide
  let y := second &&& wide
  let z := first >>> 128
  let w := second >>> 128
  let a := minus 1 y
  let b := mul z a
  let c := mul y z
  let e := minus a b
  let f := minus y c
  let g := mul w e
  let k := mul w f
  (x,minus f k,minus c (mul w c),minus e g,minus b (mul w b),g,k)

@[plain_fn] def interpolate (a b x : Nat) := E4.add a (mul x (E4.sub b a))

@[plain_fn] def foldPair (v x : Nat) :=
  let (a,b) := reversePair v
  interpolate a b x

@[adder_pure] def block4 (cd : Call) (p : Array Nat) (pos : Nat) :=
  interpolate (foldPair (cd pos) p[Layer.line]!) (foldPair (cd (pos+32)) p[Layer.line]!) p[Layer.coords 0]!

@[adder_pure] def term (p : Array Nat) (i j : Nat) :=
  let x := p[Layer.coords 2+j]!
  choose ((i >>> j) &&& 1) x (minus 1 x)

@[adder_pure] def weighted (p : Array Nat) (i value : Nat) :=
  let a := mul (term p i 0) (term p i 1)
  let b := mul (term p i 2) (term p i 3)
  mul (mul a b) (mul value (term p i 4))

def mle (p : Array Nat) (start : Nat) : View Nat := adder_do
  unchecked do
    let cd ← context
    let v := E4.read cd (start+4080)
    let last := (← View.loadWord (start+4080)) >>> 128
    let repeated := last + (last <<< 128)
    let mut sum := v
    for i in [0:32] do
      let pos := start + 128*i
      let diff := ((← View.loadWord pos) ^^^ repeated) ||| ((← View.loadWord (pos+32)) ^^^ repeated) |||
        ((← View.loadWord (pos+64)) ^^^ repeated) ||| ((← View.loadWord (pos+96)) ^^^ repeated)
      if wiszero diff == 0 then
        let y := interpolate (block4 cd p pos) (block4 cd p (pos+64)) p[Layer.coords 1]
        let prod := weighted p i (minus y v)
        sum := plus sum prod
    return sum

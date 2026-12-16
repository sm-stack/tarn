import Params
open Adder.Surface
open Adder.Surface.View hiding foldRange mapRange
open S160

-- Check each frame against its source before composing the calls.
set_option adder.closedFrames true

def node (x : Nat) : BytesN 20 := ⟨x⟩
def header (a : S160.Address) (tag : Nat) : BytesN 14 := ⟨a.base ||| (tag <<< 176)⟩

def climbPath (cd : Call) (a : S160.Address)
    (tag levels index : Nat) (pos leaf : Nat) : Nat :=
  foldRange (lo := 0) (hi := levels) (init := leaf) (step := fun i h =>
    let sibling := cd (pos + n*i)
    let right := (index &&& (1 <<< i)) != 0
    let leftChild := if right then sibling else h
    let rightChild := if right then h else sibling
    digest cd (node a.seed, header a tag, Bytes8.tree (i+1) index,
      node leftChild, node rightChild))

def fors (cd : Call) (seed base : Nat)
    (index pos : Nat) : Nat :=
  let a : S160.Address := ⟨seed, base⟩
  let leaf := digest cd (node a.seed, header a 3, Bytes8.ofU32 index, node (cd pos))
  climbPath (cd := cd) (a := a) (tag := 3) (levels := 10)
    (index := index) (pos := pos + n) (leaf := leaf)

def forest (cd : Call) (seed base : Nat)
    (d pos : Nat) : Nat :=
  let a : S160.Address := ⟨seed, base⟩
  let pkHeader := header a 4
  let roots := mapRange trees fun i =>
    let index := (i <<< 10) ||| ((d >>> (246 - 10*i)) &&& 1023)
    node (fors (cd := cd) (seed := seed) (base := base) (index := index) (pos := pos + (n + opening*i)))
  digest cd (node a.seed, pkHeader, Bytes8.zero, roots)

-- Add adjacent nibbles, then adjacent bytes, then ten 16-bit lanes.
def checksum (digits : Nat) : Nat :=
  let d := digits >>> 96
  let b := (d &&& nibbleMask) + ((d >>> 4) &&& nibbleMask)
  let c := (b &&& byteMask) + ((b >>> 8) &&& byteMask)
  ((c * laneSum) >>> 144) &&& 65535

-- The all-ones digit takes zero steps. Each remaining case shares its
-- tail with the preceding case, down to the last hash at step 14.
def endpoint (cd : Call) (seed address : Nat)
    (pos counts shift : Nat) : Nat :=
  let start := cd pos
  let steps := (counts >>> shift) &&& 15
  let step := fun j h => digest cd (node seed, (⟨address⟩ : BytesN 21),
    Adder.Surface.UInt8.ofNat j, node h)
  let finish14 := fun x => step 14 x
  let finish13 := fun x => finish14 (step 13 x)
  let finish12 := fun x => finish13 (step 12 x)
  let finish11 := fun x => finish12 (step 11 x)
  let finish10 := fun x => finish11 (step 10 x)
  let finish9 := fun x => finish10 (step 9 x)
  let finish8 := fun x => finish9 (step 8 x)
  let finish7 := fun x => finish8 (step 7 x)
  let finish6 := fun x => finish7 (step 6 x)
  let finish5 := fun x => finish6 (step 5 x)
  let finish4 := fun x => finish5 (step 4 x)
  let finish3 := fun x => finish4 (step 3 x)
  let finish2 := fun x => finish3 (step 2 x)
  let finish1 := fun x => finish2 (step 1 x)
  let finish0 := fun x => finish1 (step 0 x)
  if steps = 0 then start else
  if steps = 1 then finish14 start else
  if steps = 2 then finish13 start else
  if steps = 3 then finish12 start else
  if steps = 4 then finish11 start else
  if steps = 5 then finish10 start else
  if steps = 6 then finish9 start else
  if steps = 7 then finish8 start else
  if steps = 8 then finish7 start else
  if steps = 9 then finish6 start else
  if steps = 10 then finish5 start else
  if steps = 11 then finish4 start else
  if steps = 12 then finish3 start else
  if steps = 13 then finish2 start else
  if steps = 14 then finish1 start else
  finish0 start

def chainPair (cd : Call) (seed a1 : Nat)
    (counts pos a0 s0 s1 : Nat) : Nat × Nat :=
  (endpoint cd seed a0 pos counts s0, endpoint cd seed a1 (pos + n) counts s1)

def wotsLeaf (cd : Call) (seed base : Nat)
    (d pos : Nat) : Nat :=
  let pkHeader := header ⟨seed,base⟩ 1
  let counts := Adder.wnot d
  -- The high eight bytes are zero. This shift witnesses the last stride.
  let suffix : Bytes8 := ⟨counts >>> 92⟩
  -- Each pair starts just past the counter and the preceding k nodes.
  let pair := fun k =>
    chainPair (cd := cd) (seed := seed) (a1 := base ||| ((k+1) <<< 112))
      (counts := counts) (s0 := 252 - 4*k) (s1 := 248 - 4*k)
      (pos := (4 + n*k) + pos) (a0 := base ||| (k <<< 112))
  let p0 := pair 0
  let p2 := pair 2
  let p4 := pair 4
  let p6 := pair 6
  let p8 := pair 8
  let p10 := pair 10
  let p12 := pair 12
  let p14 := pair 14
  let p16 := pair 16
  let p18 := pair 18
  let p20 := pair 20
  let p22 := pair 22
  let p24 := pair 24
  let p26 := pair 26
  let p28 := pair 28
  let p30 := pair 30
  let p32 := pair 32
  let p34 := pair 34
  let p36 := pair 36
  let p38 := pair 38
  digest cd (node seed, pkHeader, suffix,
    node p0.1, node p0.2, node p2.1, node p2.2,
    node p4.1, node p4.2, node p6.1, node p6.2,
    node p8.1, node p8.2, node p10.1, node p10.2,
    node p12.1, node p12.2, node p14.1, node p14.2,
    node p16.1, node p16.2, node p18.1, node p18.2,
    node p20.1, node p20.2, node p22.1, node p22.2,
    node p24.1, node p24.2, node p26.1, node p26.2,
    node p28.1, node p28.2, node p30.1, node p30.2,
    node p32.1, node p32.2, node p34.1, node p34.2,
    node p36.1, node p36.2, node p38.1, node p38.2)

def wots (cd : Call) (seed base : Nat)
    (msg pos : Nat) : Nat × Nat :=
  let a : S160.Address := ⟨seed, base⟩
  let d := digest cd (node a.seed, header a 7, Bytes8.zero, node msg, high4 (cd pos))
  (wotsLeaf (cd := cd) (seed := seed) (base := base) (d := d) (pos := pos), checksum d)

def layer (cd : Call) (a : S160.Address)
    (levels index : Nat) (msg pos : Nat) : Nat × Nat :=
  let key := { a with base := a.base ||| (index <<< 144) }
  let r := wots (cd := cd) (seed := key.seed) (base := key.base) (msg := msg) (pos := pos)
  (climbPath (cd := cd) (a := a) (tag := 2) (levels := levels)
    (index := index) (pos := wotsBytes + pos) (leaf := r.1), r.2)

def layer5 (cd : Call) (seed base : Nat)
    (index msg pos : Nat) : Nat × Nat :=
  layer (cd := cd) (a := ⟨seed, base⟩) (levels := 5)
    (index := index) (msg := msg) (pos := pos)

def layer20 (cd : Call) (seed base : Nat)
    (index msg pos : Nat) : Nat × Nat :=
  layer (cd := cd) (a := ⟨seed, base⟩) (levels := 20)
    (index := index) (msg := msg) (pos := pos)

def accepts (cd : Call) (seed root : Nat)
    (m0 m1 pos : Nat) : Nat :=
  let pk : Key := ⟨seed, root⟩
  let m : Message := ⟨m0, m1⟩
  let d := digest cd (node (cd pos), node pk.seed, node pk.root, node frame,
    m.head, (⟨m.tail⟩ : Bytes8))
  let tree := (d >>> 48) &&& 0x1ffffff
  let index := (d >>> 40) &&& 31
  let bottom : S160.Address := ⟨pk.seed, tree <<< 184⟩
  let key := { bottom with base := bottom.base ||| (index <<< 144) }
  let msg := forest (cd := cd) (seed := key.seed) (base := key.base) (d := d) (pos := pos)
  let (r0, s0) := layer5 (cd := cd) (seed := pk.seed) (base := bottom.base)
    (index := index) (msg := msg) (pos := firstWots + pos)
  let topIndex := tree >>> 5
  let middle : S160.Address := ⟨pk.seed, (1 <<< 248) ||| (topIndex <<< 184)⟩
  let (r1, s1) := layer5 (cd := cd) (seed := pk.seed) (base := middle.base)
    (index := tree &&& 31) (msg := r0) (pos := secondWots + pos)
  let top : S160.Address := ⟨pk.seed, 2 <<< 248⟩
  let (r2, s2) := layer20 (cd := cd) (seed := pk.seed) (base := top.base)
    (index := topIndex) (msg := r1) (pos := thirdWots + pos)
  (s0 == target && s1 == target && s2 == target && ((r2 >>> 96) <<< 96) == pk.root).toNat

def verify (seed root : Nat) (m0 m1 : Nat)
    (offset : Nat) : View (List Nat) := do
  let size ← calldataLength
  require! (← callValue) == 0
  require! (← readU32 0) == selector
  require! size >= 164
  require! offset < 2^64
  require! offset + 35 < size
  let len ← loadWord (offset + 4)
  require! len < 2^64
  require! offset + len + 36 <= size
  let valid := len == sigBytes && (seed <<< 160) == 0 && (m1 <<< 64) == 0
  let cd ← context
  return [if valid then accepts (cd := cd) (seed := seed) (root := root)
    (m0 := m0) (m1 := m1) (pos := offset + 36) else 0]

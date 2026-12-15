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
    (pos digits i : Nat) : Nat :=
  let start := cd (pos + (4 + n*i))
  let k := nibbleAt digits i
  if k < 15 then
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
    if k = 14 then finish14 start else
    if k = 13 then finish13 start else
    if k = 12 then finish12 start else
    if k = 11 then finish11 start else
    if k = 10 then finish10 start else
    if k = 9 then finish9 start else
    if k = 8 then finish8 start else
    if k = 7 then finish7 start else
    if k = 6 then finish6 start else
    if k = 5 then finish5 start else
    if k = 4 then finish4 start else
    if k = 3 then finish3 start else
    if k = 2 then finish2 start else
    if k = 1 then finish1 start else
    finish0 start
  else start

-- A pair of inlined cascades share a seed, signature cursor and digit word.
-- The frame receives prepacked addresses in stack order.
def chainPair (cd : Call) (seed a1 : Nat)
    (digits pos a0 : Nat) : Nat × Nat :=
  let run := fun i address => endpoint (cd := cd) (seed := seed) (address := address)
    (pos := pos) (digits := digits) (i := i)
  (run 0 a0, run 1 a1)

def wotsLeaf (cd : Call) (seed base : Nat)
    (d pos : Nat) : Nat :=
  let pkHeader := header ⟨seed,base⟩ 1
  let p0 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (1 <<< 112))
    (digits := d <<< (4*0)) (pos := n*0 + pos) (a0 := base ||| (0 <<< 112))
  let p2 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (3 <<< 112))
    (digits := d <<< (4*2)) (pos := n*2 + pos) (a0 := base ||| (2 <<< 112))
  let p4 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (5 <<< 112))
    (digits := d <<< (4*4)) (pos := n*4 + pos) (a0 := base ||| (4 <<< 112))
  let p6 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (7 <<< 112))
    (digits := d <<< (4*6)) (pos := n*6 + pos) (a0 := base ||| (6 <<< 112))
  let p8 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (9 <<< 112))
    (digits := d <<< (4*8)) (pos := n*8 + pos) (a0 := base ||| (8 <<< 112))
  let p10 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (11 <<< 112))
    (digits := d <<< (4*10)) (pos := n*10 + pos) (a0 := base ||| (10 <<< 112))
  let p12 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (13 <<< 112))
    (digits := d <<< (4*12)) (pos := n*12 + pos) (a0 := base ||| (12 <<< 112))
  let p14 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (15 <<< 112))
    (digits := d <<< (4*14)) (pos := n*14 + pos) (a0 := base ||| (14 <<< 112))
  let p16 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (17 <<< 112))
    (digits := d <<< (4*16)) (pos := n*16 + pos) (a0 := base ||| (16 <<< 112))
  let p18 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (19 <<< 112))
    (digits := d <<< (4*18)) (pos := n*18 + pos) (a0 := base ||| (18 <<< 112))
  let p20 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (21 <<< 112))
    (digits := d <<< (4*20)) (pos := n*20 + pos) (a0 := base ||| (20 <<< 112))
  let p22 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (23 <<< 112))
    (digits := d <<< (4*22)) (pos := n*22 + pos) (a0 := base ||| (22 <<< 112))
  let p24 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (25 <<< 112))
    (digits := d <<< (4*24)) (pos := n*24 + pos) (a0 := base ||| (24 <<< 112))
  let p26 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (27 <<< 112))
    (digits := d <<< (4*26)) (pos := n*26 + pos) (a0 := base ||| (26 <<< 112))
  let p28 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (29 <<< 112))
    (digits := d <<< (4*28)) (pos := n*28 + pos) (a0 := base ||| (28 <<< 112))
  let p30 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (31 <<< 112))
    (digits := d <<< (4*30)) (pos := n*30 + pos) (a0 := base ||| (30 <<< 112))
  let p32 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (33 <<< 112))
    (digits := d <<< (4*32)) (pos := n*32 + pos) (a0 := base ||| (32 <<< 112))
  let p34 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (35 <<< 112))
    (digits := d <<< (4*34)) (pos := n*34 + pos) (a0 := base ||| (34 <<< 112))
  let p36 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (37 <<< 112))
    (digits := d <<< (4*36)) (pos := n*36 + pos) (a0 := base ||| (36 <<< 112))
  let p38 := chainPair (cd := cd) (seed := seed) (a1 := base ||| (39 <<< 112))
    (digits := d <<< (4*38)) (pos := n*38 + pos) (a0 := base ||| (38 <<< 112))
  digest cd (node seed, pkHeader, Bytes8.zero,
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
  let (leaf, sum) := wots (cd := cd) (seed := key.seed) (base := key.base) (msg := msg) (pos := pos)
  (climbPath (cd := cd) (a := a) (tag := 2) (levels := levels)
    (index := index) (pos := wotsBytes + pos) (leaf := leaf), sum)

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

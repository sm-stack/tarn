/-
The upper check of a kernel that keeps arrays: the kernel the lower check
ran against (`Region.lean`, `ArrLoop.lean`) computes the source kernel.

The two are kernels of `Kernel.lean` over the same bodies by number. The
optimizer lowers a copy of the source with equal nodes shared, and the
certificate is a map: for each source node that the copy kept, the node of
the copy it is. A source node passes where the copy's node is the same node
under the map (`sentOk`), so two source nodes that are written alike are one
node of the copy. Beyond that:

- an array that a loop of the copy takes and every turn leaves as it was is,
  after the loop, the array before it (`rootOf`, `keepOkA`): the source
  reads it by the name it had, the copy as what the loop left;
- a choice whose other side is a choice that ends in the same array is one
  choice under both tests (`mergeOk`): `aite c a (aite d b a)` is
  `aite (and (iszero c) d) b a`;
- a choice with its sides exchanged under the test that is zero where the
  source's is not is the source's (`swapOk`): the copy stores on the side
  its test holds, which is where the checker of the code follows a store;
- a loop that fills an array just made with words of the call's data,
  one after another from an offset, is the copy's `acopy` of that array
  (`copyOk`), where its body is one that copies (`copyOkB`): the
  certificate names each such body with its offset, and a loop is read
  so only by a body checked before it (`Keeps.level`).

A body is checked like the kernel, and a turn or a call of the copy's is
then the source's on every state (`EntryA`), so the two kernels have the
same loops (`loopsOf_same`) and the same outcome (`arr_refine`).

What it does not do: residues read as words within bounds, sums, numbers
added at once (`Refine.lean` has those, for a kernel of words); a body
that asks; a body of the copy with more arrays than the source's; an array
kept through a function.
-/
import Adder.Sound

namespace Adder.Kernel

variable {μ : Nat}

/-! ### A node under other names -/

/-- A part with each word it names sent by `fw`, each array by `fa`. -/
def Part.sent (fw fa : Nat → Nat) : Part → Part
  | .word x start len => .word (fw x) start len
  | .data off len => .data (fw off) (fw len)
  | .arr a start count width => .arr (fa a) (fw start) (fw count) width

/-- A node with each word it names sent by `fw`, each array by `fa`. -/
def Node.sent (fw fa : Nat → Nat) : Node → Node
  | .input off => .input off
  | .const c => .const c
  | .add x y => .add (fw x) (fw y)
  | .mul x y => .mul (fw x) (fw y)
  | .ite c x y => .ite (fw c) (fw x) (fw y)
  | .neg x => .neg (fw x)
  | .word off => .word off
  | .read x => .read (fw x)
  | .size => .size
  | .value => .value
  | .keccak args => .keccak (args.map fw)
  | .hash args cuts => .hash (args.map fw) cuts
  | .num c => .num c
  | .ofWord x => .ofWord (fw x)
  | .op o args => .op o (args.map fw)
  | .var j => .var j
  | .pick table mask j => .pick table mask j
  | .wvar j => .wvar j
  | .loop b count init ainit out => .loop b (fw count) (init.map fw) (ainit.map fa) out
  | .call f args aargs out => .call f (args.map fw) (aargs.map fa) out
  | .anew n v => .anew (fw n) (fw v)
  | .alit table => .alit table
  | .amk xs => .amk (xs.map fw)
  | .aset a i v => .aset (fa a) (fw i) (fw v)
  | .apush a v => .apush (fa a) (fw v)
  | .aite c x y => .aite (fw c) (fa x) (fa y)
  | .avar j => .avar j
  | .acopy a off => .acopy (fa a) (fw off)
  | .aget a i => .aget (fa a) (fw i)
  | .alen a => .alen (fa a)
  | .pre p status parts => .pre p status (parts.map (Part.sent fw fa))
  | .hashOf parts => .hashOf (parts.map (Part.sent fw fa))

def Part.wrefs : Part → List Nat
  | .word x _ _ => [x]
  | .data off len => [off, len]
  | .arr _ start count _ => [start, count]

def Part.arefs : Part → List Nat
  | .word _ _ _ => []
  | .data _ _ => []
  | .arr a _ _ _ => [a]

/-- The nodes a node reads as words. -/
def Node.wrefs : Node → List Nat
  | .input _ => []
  | .const _ => []
  | .add x y => [x, y]
  | .mul x y => [x, y]
  | .ite c x y => [c, x, y]
  | .neg x => [x]
  | .word _ => []
  | .read x => [x]
  | .size => []
  | .value => []
  | .keccak args => args
  | .hash args _ => args
  | .num _ => []
  | .ofWord x => [x]
  | .op _ args => args
  | .var _ => []
  | .pick _ _ _ => []
  | .wvar _ => []
  | .loop _ count init _ _ => count :: init
  | .call _ args _ _ => args
  | .anew n v => [n, v]
  | .alit _ => []
  | .amk xs => xs
  | .aset _ i v => [i, v]
  | .apush _ v => [v]
  | .aite c _ _ => [c]
  | .avar _ => []
  | .acopy _ off => [off]
  | .aget _ i => [i]
  | .alen _ => []
  | .pre _ _ parts | .hashOf parts => parts.flatMap Part.wrefs

/-- The nodes a node reads as arrays. -/
def Node.arefs : Node → List Nat
  | .input _ => []
  | .const _ => []
  | .add _ _ => []
  | .mul _ _ => []
  | .ite _ _ _ => []
  | .neg _ => []
  | .word _ => []
  | .read _ => []
  | .size => []
  | .value => []
  | .keccak _ => []
  | .hash _ _ => []
  | .num _ => []
  | .ofWord _ => []
  | .op _ _ => []
  | .var _ => []
  | .pick _ _ _ => []
  | .wvar _ => []
  | .loop _ _ _ ainit _ => ainit
  | .call _ _ aargs _ => aargs
  | .anew _ _ => []
  | .alit _ => []
  | .amk _ => []
  | .aset a _ _ => [a]
  | .apush a _ => [a]
  | .aite _ x y => [x, y]
  | .avar _ => []
  | .acopy a _ => [a]
  | .aget a _ => [a]
  | .alen a => [a]
  | .pre _ _ parts | .hashOf parts => parts.flatMap Part.arefs

theorem map_sent {v v' : List Nat} {f : Nat → Nat} :
    ∀ (l : List Nat), (∀ x, x ∈ l → nth v (f x) = nth v' x) → (l.map f).map (nth v) = l.map (nth v')
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.map]
      rw [h x (by simp), map_sent l (fun y hy => h y (by simp [hy]))]

theorem amap_sent {a a' : List (List Nat)} {f : Nat → Nat} :
    ∀ (l : List Nat), (∀ x, x ∈ l → anth a (f x) = anth a' x) → (l.map f).map (anth a) = l.map (anth a')
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.map]
      rw [h x (by simp), amap_sent l (fun y hy => h y (by simp [hy]))]

theorem part_sent (cd : Call) {v v' : List Nat} {a a' : List (List Nat)} {fw fa : Nat → Nat} (p : Part)
    (hw : ∀ x, x ∈ p.wrefs → nth v (fw x) = nth v' x) (ha : ∀ x, x ∈ p.arefs → anth a (fa x) = anth a' x) :
    partBytes cd v a (p.sent fw fa) = partBytes cd v' a' p := by
  cases p with
  | word x s l =>
    simp only [Part.sent, partBytes]
    rw [hw x (by simp [Part.wrefs])]
  | data o l =>
    simp only [Part.sent, partBytes]
    rw [hw o (by simp [Part.wrefs]), hw l (by simp [Part.wrefs])]
  | arr a0 s c w =>
    simp only [Part.sent, partBytes]
    rw [ha a0 (by simp [Part.arefs]), hw s (by simp [Part.wrefs]), hw c (by simp [Part.wrefs])]

theorem parts_sent (cd : Call) {v v' : List Nat} {a a' : List (List Nat)} {fw fa : Nat → Nat} :
    ∀ (parts : List Part), (∀ x, x ∈ parts.flatMap Part.wrefs → nth v (fw x) = nth v' x) →
      (∀ x, x ∈ parts.flatMap Part.arefs → anth a (fa x) = anth a' x) →
      (parts.map (Part.sent fw fa)).flatMap (partBytes cd v a) = parts.flatMap (partBytes cd v' a')
  | [], _, _ => rfl
  | p :: ps, hw, ha => by
      simp only [List.map, List.flatMap_cons]
      rw [part_sent cd p (fun x hx => hw x (by simp [List.flatMap_cons, hx]))
          (fun x hx => ha x (by simp [List.flatMap_cons, hx])),
        parts_sent cd ps (fun x hx => hw x (by simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hx))
          (fun x hx => ha x (by simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hx))]

/-- A node under other names is the node, where each name it reads has
    the value the node's own has. -/
theorem evalNode_sent (μ : Nat) (cd : Call) (L : Loops) (env : Env) {v v' : List Nat} {a a' : List (List Nat)}
    {fw fa : Nat → Nat} (n : Node) (hw : ∀ x, x ∈ n.wrefs → nth v (fw x) = nth v' x)
    (ha : ∀ x, x ∈ n.arefs → anth a (fa x) = anth a' x) :
    evalNode μ cd L env v a (n.sent fw fa) = evalNode μ cd L env v' a' n := by
  cases n with
  | input off => rfl
  | const c => rfl
  | add x y =>
    simp only [Node.sent, evalNode]
    rw [hw x (by simp [Node.wrefs]), hw y (by simp [Node.wrefs])]
  | mul x y =>
    simp only [Node.sent, evalNode]
    rw [hw x (by simp [Node.wrefs]), hw y (by simp [Node.wrefs])]
  | ite c x y =>
    simp only [Node.sent, evalNode]
    rw [hw x (by simp [Node.wrefs]), hw y (by simp [Node.wrefs]), hw c (by simp [Node.wrefs])]
  | neg x =>
    simp only [Node.sent, evalNode]
    rw [hw x (by simp [Node.wrefs])]
  | word off => rfl
  | read x =>
    simp only [Node.sent, evalNode]
    rw [hw x (by simp [Node.wrefs])]
  | size => rfl
  | value => rfl
  | keccak args =>
    simp only [Node.sent, evalNode]
    rw [map_sent args hw]
  | hash args cuts =>
    simp only [Node.sent, evalNode]
    rw [map_sent args hw]
  | num c => rfl
  | ofWord x =>
    simp only [Node.sent, evalNode]
    rw [hw x (by simp [Node.wrefs])]
  | op o args =>
    simp only [Node.sent, evalNode]
    rw [map_sent args hw]
  | var j => rfl
  | pick table mask j => rfl
  | wvar j => rfl
  | loop b count init ainit out =>
    simp only [Node.sent, evalNode, stOf]
    rw [hw count (by simp [Node.wrefs]), map_sent init (fun x hx => hw x (by simp [Node.wrefs, hx])), amap_sent ainit ha]
  | call f args aargs out =>
    simp only [Node.sent, evalNode, stOf]
    rw [map_sent args hw, amap_sent aargs ha]
  | anew n v =>
    simp only [Node.sent, evalNode]
    rw [hw n (by simp [Node.wrefs]), hw v (by simp [Node.wrefs])]
  | alit table => rfl
  | amk xs =>
    simp only [Node.sent, evalNode]
    rw [map_sent xs hw]
  | aset a0 i v =>
    simp only [Node.sent, evalNode]
    rw [ha a0 (by simp [Node.arefs]), hw i (by simp [Node.wrefs]), hw v (by simp [Node.wrefs])]
  | apush a0 v =>
    simp only [Node.sent, evalNode]
    rw [ha a0 (by simp [Node.arefs]), hw v (by simp [Node.wrefs])]
  | aite c x y =>
    simp only [Node.sent, evalNode]
    rw [ha x (by simp [Node.arefs]), ha y (by simp [Node.arefs]), hw c (by simp [Node.wrefs])]
  | avar j => rfl
  | acopy a0 off =>
    simp only [Node.sent, evalNode]
    rw [ha a0 (by simp [Node.arefs]), hw off (by simp [Node.wrefs])]
  | aget a0 i =>
    simp only [Node.sent, evalNode]
    rw [ha a0 (by simp [Node.arefs]), hw i (by simp [Node.wrefs])]
  | alen a0 =>
    simp only [Node.sent, evalNode]
    rw [ha a0 (by simp [Node.arefs])]
  | pre _ _ parts | hashOf parts =>
    simp only [Node.sent, evalNode]
    rw [parts_sent cd parts hw ha]

/-! ### What a node reads comes before it -/

theorem allBelowB_append {k : Nat} : ∀ (l r : List Nat), allBelowB k (l ++ r) = (allBelowB k l && allBelowB k r)
  | [], r => by simp [allBelowB]
  | x :: l, r => by simp [allBelowB, allBelowB_append l r, Bool.and_assoc]

theorem allBelowB_mem {k : Nat} : ∀ (l : List Nat), allBelowB k l = true → ∀ x, x ∈ l → x < k
  | [], _, _, hx => by simp at hx
  | a :: l, h, x, hx => by
      simp only [allBelowB, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · exact allBelowB_mem l h.2 x hx

/-- Every node a node reads is below `k`. -/
def Node.readsB (k : Nat) (n : Node) : Bool := allBelowB k n.wrefs && allBelowB k n.arefs

theorem partsBelow_of {k : Nat} : ∀ (parts : List Part), allBelowB k (parts.flatMap Part.wrefs) = true →
    allBelowB k (parts.flatMap Part.arefs) = true → partsBelow k parts
  | [], _, _ => trivial
  | p :: ps, hw, ha => by
      simp only [List.flatMap_cons, allBelowB_append, Bool.and_eq_true] at hw ha
      refine ⟨?_, partsBelow_of ps hw.2 ha.2⟩
      cases p with
      | word x s l => simpa [Part.wrefs, allBelowB, PartBelow] using hw.1
      | data o l => simpa [Part.wrefs, allBelowB, PartBelow] using hw.1
      | arr a s c w =>
        have h1 : a < k := by simpa [Part.arefs, allBelowB] using ha.1
        have h2 : s < k ∧ c < k := by simpa [Part.wrefs, allBelowB] using hw.1
        exact ⟨h1, h2.1, h2.2⟩

theorem readsB_sound {k : Nat} (n : Node) (h : n.readsB k = true) : ReadsBelow k n := by
  simp only [Node.readsB, Bool.and_eq_true] at h
  obtain ⟨hw, ha⟩ := h
  cases n with
  | input off => trivial
  | const c => trivial
  | add x y => simpa [Node.wrefs, allBelowB, ReadsBelow] using hw
  | mul x y => simpa [Node.wrefs, allBelowB, ReadsBelow] using hw
  | ite c x y => simpa [Node.wrefs, allBelowB, ReadsBelow] using hw
  | neg x => simpa [Node.wrefs, allBelowB, ReadsBelow] using hw
  | word off => trivial
  | read x => simpa [Node.wrefs, allBelowB, ReadsBelow] using hw
  | size => trivial
  | value => trivial
  | keccak args => exact allBelowB_sound _ hw
  | hash args cuts => exact allBelowB_sound _ hw
  | num c => trivial
  | ofWord x => simpa [Node.wrefs, allBelowB, ReadsBelow] using hw
  | op o args => exact allBelowB_sound _ hw
  | var j => trivial
  | pick table mask j => trivial
  | wvar j => trivial
  | loop b count init ainit out =>
    simp only [Node.wrefs, allBelowB, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨hw.1, allBelowB_sound _ hw.2, allBelowB_sound _ ha⟩
  | call f args aargs out => exact ⟨allBelowB_sound _ hw, allBelowB_sound _ ha⟩
  | anew n v => simpa [Node.wrefs, allBelowB, ReadsBelow] using hw
  | alit table => trivial
  | amk xs => exact allBelowB_sound _ hw
  | aset a i v =>
    have h1 : a < k := by simpa [Node.arefs, allBelowB] using ha
    have h2 : i < k ∧ v < k := by simpa [Node.wrefs, allBelowB] using hw
    exact ⟨h1, h2.1, h2.2⟩
  | apush a v =>
    have h1 : a < k := by simpa [Node.arefs, allBelowB] using ha
    have h2 : v < k := by simpa [Node.wrefs, allBelowB] using hw
    exact ⟨h1, h2⟩
  | aite c x y =>
    have h1 : x < k ∧ y < k := by simpa [Node.arefs, allBelowB] using ha
    have h2 : c < k := by simpa [Node.wrefs, allBelowB] using hw
    exact ⟨h2, h1.1, h1.2⟩
  | avar j => trivial
  | acopy a off =>
    have h1 : a < k := by simpa [Node.arefs, allBelowB] using ha
    have h2 : off < k := by simpa [Node.wrefs, allBelowB] using hw
    exact ⟨h1, h2⟩
  | aget a i =>
    have h1 : a < k := by simpa [Node.arefs, allBelowB] using ha
    have h2 : i < k := by simpa [Node.wrefs, allBelowB] using hw
    exact ⟨h1, h2⟩
  | alen a => simpa [Node.arefs, allBelowB, ReadsBelow] using ha
  | pre _ _ parts | hashOf parts => exact partsBelow_of parts hw ha

/-! ### An array a loop leaves as it was -/

def hasN : List Nat → Nat → Bool
  | [], _ => false
  | a :: l, j => Nat.beq a j || hasN l j

/-- The certificate of the loops: for each body the arrays of its state
    it leaves as they were; and each body that copies the call's data,
    with the offset it copies from. A copy is said only of the bodies
    below `level`: a body is checked against the ones before it. -/
structure Keeps where
  kept : List (List Nat)
  copies : List (Nat × Nat) := []
  level : Nat := 0

/-- The certificate, for what sees the first `n` bodies alone. -/
def Keeps.upTo (K : Keeps) (n : Nat) : Keeps := ⟨K.kept, K.copies, n⟩

/-- The arrays of its state that body `b` leaves as they were, by the
    certificate. -/
def keptOf (K : Keeps) (b : Nat) : List Nat :=
  match nth? K.kept b with
  | some ks => ks
  | none => []

def keepsAt (K : Keeps) (b j : Nat) : Bool := hasN (keptOf K b) j

/-- The array a node of the copy is, read back through the loops that
    took it and left it as it was. `fuel` bounds the loops followed. -/
def rootOf (K : Keeps) (ic : Ctx) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    match ic.node x with
    | some (.loop b c init ainit (.arr j)) =>
      if keepsAt K b j = true ∧ (Node.loop b c init ainit (.arr j)).readsB x = true then
        match nth? ainit j with
        | some a => rootOf K ic fuel a
        | none => x
      else x
    | _ => x

def copyOf : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (b', o) :: l, b => cond (Nat.beq b' b) (some o) (copyOf l b)

/-- The offset body `b` copies the call's data from, by the certificate. -/
def copyAt (K : Keeps) (b : Nat) : Option Nat := cond (Nat.blt b K.level) (copyOf K.copies b) none

theorem copyAt_upTo {K : Keeps} {n b o : Nat} :
    copyAt (K.upTo n) b = some o ↔ b < n ∧ copyOf K.copies b = some o := by
  unfold copyAt Keeps.upTo
  cases h : Nat.blt b n
  · have : ¬ b < n := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h
    simp [this]
  · have : b < n := Nat.blt_eq.mp h
    simp [this]

/-- The `n` words of the call's data from offset `o` on, each offset
    taken as the code takes it. -/
def copied (cd : Call) (o n : Nat) : List Nat := (List.range n).map fun i => cd ((o + 32 * i % W) % W)

/-- The loops leave the arrays the certificate says as they were, and do
    not fail; and a loop the certificate says copies, run once for each
    entry of its array, leaves the words of the call's data. -/
def LoopsKeep (cd : Call) (K : Keeps) (L : Loops) : Prop :=
  (∀ b j, keepsAt K b j = true → ∀ r σ, anth (L.turned b r σ).arrs j = anth σ.arrs j) ∧
  ∀ b o, copyAt K b = some o → ∀ m A, m < W → A.length = m →
    L.turned b m ⟨[m], [A]⟩ = .done ⟨[m], [copied cd o m]⟩

theorem anth_map_at {f : Nat → List Nat} : ∀ (l : List Nat) (j a : Nat), nth? l j = some a → anth (l.map f) j = f a
  | [], _, _, h => by simp [nth?] at h
  | x :: _, 0, a, h => by
      have : x = a := by simpa [nth?] using h
      subst this
      rfl
  | _ :: l, j + 1, a, h => by
      have h' : nth? l j = some a := by simpa [nth?] using h
      simpa [anth] using anth_map_at l j a h'

theorem rootOf_sound {cd : Call} {L : Loops} {env : Env} {ir : List Node} {ic : Ctx} (hi : CtxOk ir ic)
    {K : Keeps} (hK : LoopsKeep cd K L) :
    ∀ (fuel x : Nat), aden μ cd L env ir (rootOf K ic fuel x) = aden μ cd L env ir x
  | 0, _ => rfl
  | fuel + 1, x => by
      unfold rootOf
      split
      · rename_i b c init ainit j hn
        split
        · rename_i hk
          split
          · rename_i a ha
            rw [rootOf_sound hi hK fuel a, aden_eq μ cd L env ir x _ (ctx_node hi hn) (readsB_sound _ hk.2)]
            show _ = anth (L.turned b _ (stOf _ _ init ainit)).arrs j
            rw [hK.1 b j hk.1]
            exact (anth_map_at ainit j a ha).symm
          · rfl
        · rfl
      · rfl

/-- The first failure in a particular view. -/
def askedAt (μ : Nat) (cd : Call) (L : Loops) (e : Env) (g : List Node) (qs : List Req) :=
  firstFailure L g (eval μ cd L e g).1 (eval μ cd L e g).2 qs

/-- A projection and the tested projection must name the very same invocation. -/
def testedRun (g : List Node) (b k : Nat) (ws as : List Nat) : List Req → Bool
  | [] => false
  | q :: qs =>
    (match q with
     | .ran r => match nodeAt g r with
       | some (.loop b' k' ws' as' _) => decide (b = b' ∧ k = k' ∧ ws = ws' ∧ as = as')
       | _ => false
     | _ => false) || testedRun g b k ws as qs

theorem testedRun_ok {L : Loops} {g : List Node} {b k : Nat} {ws as : List Nat} {v : List Nat}
    {a : List (List Nat)} : ∀ qs, testedRun g b k ws as qs = true → firstFailure L g v a qs = none →
    (L.turned b (nth v k) (stOf v a ws as)).failure = none
  | [], h, _ => by cases h
  | q :: qs, h, hf => by
    simp only [testedRun, Bool.or_eq_true] at h
    rcases h with h | h
    · cases q <;> simp only at h <;> try cases h
      split at h
      · rename_i hn
        simp only [decide_eq_true_eq] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        simp only [firstFailure, hn, Option.bind_some, failureAt] at hf
        split at hf
        · cases hf
        · assumption
      · cases h
    · apply testedRun_ok qs h
      cases q <;> simp only [firstFailure] at hf <;> split at hf <;> first | assumption | cases hf | split at hf <;> simp_all

/-- A successful loop retains a component if every successful turn does.
    No preservation is required of the failed state. -/
theorem retain_turns (μ : Nat) (cd : Call) (L : Loops) (B : Body) {j o : Nat}
    (ho : nth? B.anext j = some o)
    (he : ∀ e, askedAt μ cd L e B.nodes B.requires = none → aden μ cd L e B.nodes o = e.arr j) :
    ∀ r σ, (turns μ cd L B r σ).failure = none → anth (turns μ cd L B r σ).arrs j = anth σ.arrs j
  | 0, _, _ => rfl
  | r+1, σ, hf => by
    rw [turns] at hf ⊢
    let e := loopEnv B.next.length σ (r+1)
    let v := eval μ cd L e B.nodes
    let st : St := ⟨B.next.map (nth v.1), B.anext.map (anth v.2)⟩
    cases hq : askedAt μ cd L e B.nodes B.requires with
    | some d =>
      have ht : turn μ cd L B (r+1) σ = .fail d := by
        unfold askedAt at hq
        unfold turn
        dsimp only
        rw [show firstFailure L B.nodes v.1 v.2 B.requires = some d from hq]
      rw [ht] at hf
      cases hf
    | none =>
      have eq : anth st.arrs j = anth σ.arrs j :=
        (anth_map_at B.anext j o ho).trans (he e hq)
      have ht : turn μ cd L B (r+1) σ = .go st ∨ turn μ cd L B (r+1) σ = .stop st := by
        unfold turn
        dsimp only
        change firstFailure L B.nodes v.1 v.2 B.requires = none at hq
        dsimp [v,e] at hq
        simp only [hq]
        split
        · exact .inl rfl
        · split
          · exact .inl rfl
          · exact .inr rfl
      rcases ht with ht | ht
      · rw [ht] at hf ⊢
        exact (retain_turns μ cd L B ho he r st hf).trans eq
      · rw [ht]; exact eq

/-- Carry a bound through any number of turns. Only successful turns
    owe preservation. A failed loop has no array results. -/
theorem turns_length_le (μ : Nat) (cd : Call) (L : Loops) {B : Body}
    {j o : Nat} (idx : nth? B.anext j = some o)
    (preserve : ∀ e, askedAt μ cd L e B.nodes B.requires = none →
      (aden μ cd L e B.nodes o).length ≤ (e.arr j).length) (r : Nat) (σ : St) :
    (anth (turns μ cd L B r σ).arrs j).length ≤ (anth σ.arrs j).length := by
  induction r generalizing σ with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    let e := loopEnv B.next.length σ (r+1)
    let next : St := ⟨B.next.map (den μ cd L e B.nodes), B.anext.map (aden μ cd L e B.nodes)⟩
    rw [turns]
    cases hf : askedAt μ cd L e B.nodes B.requires with
    | some d =>
      have h : turn μ cd L B (r+1) σ = .fail d := by
        unfold askedAt at hf
        unfold turn
        dsimp only
        unfold e at hf
        rw [hf]
      rw [h]
      cases j <;> exact Nat.zero_le _
    | none =>
      have len : (anth next.arrs j).length ≤ (anth σ.arrs j).length := by
        dsimp only [next]
        rw [anth_map_at _ _ _ idx]
        exact preserve e hf
      have h : turn μ cd L B (r+1) σ = .go next ∨ turn μ cd L B (r+1) σ = .stop next := by
        unfold turn
        dsimp only
        unfold askedAt e at hf
        rw [hf]
        dsimp only
        split
        · exact .inl rfl
        · split
          · exact .inl rfl
          · exact .inr rfl
      rcases h with h|h
      · rw [h]; exact Nat.le_trans (ih next) len
      · rw [h]; exact len

theorem total_turns (μ : Nat) (cd : Call) (L : Loops) (B : Body) (h : B.requires = []) :
    ∀ r σ, (turns μ cd L B r σ).failure = none
  | 0, _ => rfl
  | r+1, σ => by
    rw [turns]
    cases t : turn μ cd L B (r+1) σ with
    | go u => exact total_turns μ cd L B h r u
    | stop => rfl
    | fail =>
      simp only [turn,h,firstFailure] at t
      split at t <;> first | cases t | split at t <;> cases t

/-- Chase a non-increasing length to its input array. Both arms of a join
    must lead to the same bound. A loop may discard its output on failure. -/
def lengthSource (bs : List Body) : Nat → Nat → List Node → Nat → Nat
  | 0, _, _, x => x
  | fuel+1, level, g, x =>
    match nodeAt g x with
    | some (.aset a i v) =>
      if a < x ∧ i < x ∧ v < x then lengthSource bs fuel level g a else x
    | some (.anew n v) =>
      match nodeAt g n with
      | some (.alen a) =>
        if a < n ∧ n < x ∧ v < x then lengthSource bs fuel level g a else x
      | _ => x
    | some (.aite t a b) =>
      if t < x ∧ a < x ∧ b < x ∧ lengthSource bs fuel level g a = lengthSource bs fuel level g b
      then lengthSource bs fuel level g a else x
    | some (.loop b k ws as (.arr j)) =>
      if b < level ∧ (Node.loop b k ws as (.arr j)).readsB x = true then
        match bodyAt bs b, nth? as j with
        | some B, some a =>
          match nth? B.anext j with
          | some o => if nodeAt B.nodes (lengthSource bs fuel b B.nodes o) = some (.avar j) then
              lengthSource bs fuel level g a else x
          | _ => x
        | _, _ => x
      else x
    | _ => x

theorem lengthSource_ok (μ : Nat) (cd : Call) (bs : List Body) :
    ∀ fuel level g x e,
    (aden μ cd (loopsBelow μ cd bs level) e g x).length ≤
    (aden μ cd (loopsBelow μ cd bs level) e g (lengthSource bs fuel level g x)).length
  | 0, _, _, _, _ => Nat.le_refl _
  | fuel+1, level, g, x, e => by
    unfold lengthSource
    split
    · rename_i a i v hn
      split
      · rename_i h
        rw [aden_aset _ _ _ _ _ hn h.1 h.2.1 h.2.2, setAt_length]
        exact lengthSource_ok μ cd bs fuel level g a e
      · exact Nat.le_refl _
    · rename_i n v hn
      split
      · rename_i a ha
        split
        · rename_i h
          rw [aden_anew _ _ _ _ _ hn h.2.1 h.2.2, List.length_replicate, den_alen _ _ _ _ _ ha h.1]
          exact Nat.le_trans (Nat.mod_le _ _) (lengthSource_ok μ cd bs fuel level g a e)
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    · rename_i t a b hn
      split
      · rename_i h
        rw [aden_aite _ _ _ _ _ hn h.1 h.2.1 h.2.2.1]
        split
        · rw [h.2.2.2]
          exact lengthSource_ok μ cd bs fuel level g b e
        · exact lengthSource_ok μ cd bs fuel level g a e
      · exact Nat.le_refl _
    · rename_i b k ws as j hn
      split
      · rename_i h
        split
        · rename_i B a hb ha
          split
          · rename_i o ho
            split
            · rename_i hv
              have he : ∀ e', askedAt μ cd (loopsBelow μ cd bs b) e' B.nodes B.requires = none →
                  (aden μ cd (loopsBelow μ cd bs b) e' B.nodes o).length ≤ (e'.arr j).length := by
                intro e' _
                have hh := lengthSource_ok μ cd bs fuel b B.nodes o e'
                rwa [aden_avar _ _ _ _ _ hv] at hh
              let v := eval μ cd (loopsBelow μ cd bs level) e g
              rw [aden_eq μ cd _ e g x _ hn (readsB_sound _ h.2)]
              change (anth ((loopsBelow μ cd bs level).turned b (nth v.1 k) (stOf v.1 v.2 ws as)).arrs j).length ≤ _
              rw [turnedBelow_at μ cd hb level h.1]
              refine Nat.le_trans (turns_length_le μ cd _ ho he _ _) ?_
              exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (anth_map_at (f := anth v.2) as j a ha)))
                (lengthSource_ok μ cd bs fuel level g a e)
            · exact Nat.le_refl _
          · exact Nat.le_refl _
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    · exact Nat.le_refl _

/-- Trace a projection through checked, possibly nested, loops. -/
def retained (bs : List Body) : Nat → Nat → List Node → List Req → Nat → Nat
  | 0, _, _, _, x => x
  | fuel+1, level, g, qs, x =>
    match nodeAt g x with
    | some (.loop b k ws as (.arr j)) =>
      if b < level ∧ (Node.loop b k ws as (.arr j)).readsB x = true then
        match bodyAt bs b, nth? as j with
        | some B, some a =>
          match nth? B.anext j with
          | some o => if (B.requires = [] ∨ testedRun g b k ws as qs = true) ∧
              nodeAt B.nodes (retained bs fuel b B.nodes B.requires o) = some (.avar j) then
                retained bs fuel level g qs a else x
          | _ => x
        | _, _ => x
      else x
    | _ => x

theorem retained_ok (μ : Nat) (cd : Call) (bs : List Body) :
    ∀ fuel level g qs x e, askedAt μ cd (loopsBelow μ cd bs level) e g qs = none →
    aden μ cd (loopsBelow μ cd bs level) e g (retained bs fuel level g qs x) =
      aden μ cd (loopsBelow μ cd bs level) e g x
  | 0, _, _, _, _, _, _ => rfl
  | fuel+1, level, g, qs, x, e, hf => by
    unfold retained
    split
    · rename_i b k ws as j hn
      split
      · rename_i h
        split
        · rename_i B a hb ha
          split
          · rename_i o ho
            split
            · rename_i hv
              have he : ∀ e', askedAt μ cd (loopsBelow μ cd bs b) e' B.nodes B.requires = none →
                  aden μ cd (loopsBelow μ cd bs b) e' B.nodes o = e'.arr j := by
                intro e' hf'
                rw [← retained_ok μ cd bs fuel b B.nodes B.requires o e' hf', aden_avar _ _ _ _ _ hv.2]
              let v := eval μ cd (loopsBelow μ cd bs level) e g
              have ht : (turns μ cd (loopsBelow μ cd bs b) B (nth v.1 k) (stOf v.1 v.2 ws as)).failure = none := by
                rcases hv.1 with emp | test
                · exact total_turns μ cd _ B emp _ _
                · rw [← turnedBelow_at μ cd hb level h.1]
                  exact testedRun_ok qs test hf
              rw [retained_ok μ cd bs fuel level g qs a e hf]
              rw [aden_eq μ cd _ e g x _ hn (readsB_sound _ h.2)]
              change _ = anth ((loopsBelow μ cd bs level).turned b (nth v.1 k) (stOf v.1 v.2 ws as)).arrs j
              rw [turnedBelow_at μ cd hb level h.1]
              rw [retain_turns μ cd _ B ho he _ _ ht]
              exact (anth_map_at as j a ha).symm
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl

/-- Array names valid for this evaluation only. -/
def Rooted (μ : Nat) (cd : Call) (L : Loops) (env : Env) (ir : List Node) (ic : Ctx)
    (K : Keeps) (fuel : Nat) : Prop :=
  (∀ x, aden μ cd L env ir (rootOf K ic fuel x) = aden μ cd L env ir x) ∧
  ∀ b o, copyAt K b = some o → ∀ m A, m < W → A.length = m →
    L.turned b m ⟨[m], [A]⟩ = .done ⟨[m], [copied cd o m]⟩

theorem LoopsKeep.rooted {cd : Call} {L : Loops} {env : Env} {ir : List Node} {ic : Ctx}
    {K : Keeps} {fuel : Nat} (hK : LoopsKeep cd K L) (hi : CtxOk ir ic) :
    Rooted μ cd L env ir ic K fuel := ⟨rootOf_sound hi hK fuel,hK.2⟩

def rootsOk (bs : List Body) (ir : List Node) (ic : Ctx) (K R : Keeps) (fuel : Nat) (qs : List Req) : Bool :=
  decide (K.copies = R.copies ∧ K.level = R.level) &&
  (List.range ic.nodes).all fun x =>
    rootOf R ic fuel x == rootOf K ic fuel x ||
      retained bs K.level K.level ir qs (rootOf R ic fuel x) == retained bs K.level K.level ir qs x

theorem roots_ok {cd : Call} {bs : List Body} {env : Env} {ir : List Node} {ic : Ctx}
    {K R : Keeps} {fuel : Nat} {qs : List Req} (hi : CtxOk ir ic)
    (hK : LoopsKeep cd K (loopsBelow μ cd bs K.level)) (h : rootsOk bs ir ic K R fuel qs = true)
    (hf : askedAt μ cd (loopsBelow μ cd bs K.level) env ir qs = none) :
    Rooted μ cd (loopsBelow μ cd bs K.level) env ir ic R fuel := by
  simp only [rootsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  constructor
  · intro x
    by_cases hx : x < ic.nodes
    · rcases h.2 x hx with he | he
      · rw [he, rootOf_sound hi hK]
      · rw [← retained_ok μ cd bs K.level K.level ir qs (rootOf R ic fuel x) env hf,
          he, retained_ok μ cd bs _ _ _ _ _ _ hf]
    · cases fuel <;> simp [rootOf, Ctx.node, hx]
  · intro b o ho
    apply hK.2 b o
    rwa [copyAt,h.1.1,h.1.2]

/-! ### The check of a node -/

/-- The node of the copy a source node is, by the certificate. -/
def mw (M : Trie Nat) (x : Nat) : Nat :=
  match M.get x with
  | some w => w
  | none => 0

def mappedAll (M : Trie Nat) : List Nat → Bool
  | [] => true
  | x :: l => (M.get x).isSome && mappedAll M l

theorem mappedAll_mem {M : Trie Nat} : ∀ (l : List Nat), mappedAll M l = true → ∀ x, x ∈ l → M.get x = some (mw M x)
  | [], _, _, hx => by simp at hx
  | a :: l, h, x, hx => by
      simp only [mappedAll, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · unfold mw
        cases hm : M.get x with
        | some w => rfl
        | none => rw [hm] at h; simp at h
      · exact mappedAll_mem l h.2 x hx

/-- SAME. The copy's node `w` is the source's node `n` under the map,
    an array read through the loops that left it as it was. -/
def sentOk (K : Keeps) (ic : Ctx) (M : Trie Nat) (fuel : Nat) (n : Node) (w : Nat) : Bool :=
  mappedAll M n.wrefs && mappedAll M n.arefs &&
    match ic.node w with
    | some n' =>
      n'.readsB w &&
        decide (n'.sent id (rootOf K ic fuel) = n.sent (mw M) (fun x => rootOf K ic fuel (mw M x)))
    | none => false

/-- Node `p` of the copy is the ISZERO of what source node `c` is. -/
def notOf (ic : Ctx) (M : Trie Nat) (p c : Nat) : Bool :=
  match ic.node p, M.get c with
  | some (.op .iszero [pc]), some c' => decide (pc < p) && pc == c'
  | _, _ => false

/-- Node `q` of the copy is 0 or 1, and 0 where source node `c` is: the
    node itself where it is a bit, or the ISZERO of its ISZERO. -/
def bitFor (ic : Ctx) (M : Trie Nat) (q c : Nat) : Bool :=
  match M.get c with
  | some c' =>
    (q == c' && isBit ic q) ||
      (match ic.node q with
        | some (.op .iszero [z]) =>
          decide (z < q) &&
            (match ic.node z with
              | some (.op .iszero [u]) => decide (u < z) && u == c'
              | _ => false)
        | _ => false)
  | none => false

/-- MERGE. `aite c x (aite c2 x2 y2)`, where `y2` is the array `x` is, is
    one choice in the copy: `x2` where `c` is zero and `c2` is not, under
    the AND of the two tests, and `x` elsewhere. -/
def mergeOk (K : Keeps) (src ic : Ctx) (M : Trie Nat) (fuel : Nat) (s : Nat) (n : Node) (w : Nat) : Bool :=
  match n, ic.node w with
  | .aite c x y, some (.aite t x' y') =>
    (match src.node y, ic.node t with
      | some (.aite c2 x2 y2), some (.op .and [p, q]) =>
        decide (y < s ∧ c2 < y ∧ x2 < y ∧ y2 < y ∧ t < w ∧ x' < w ∧ y' < w ∧ p < t ∧ q < t) &&
          ((notOf ic M p c && bitFor ic M q c2) || (notOf ic M q c && bitFor ic M p c2)) &&
          (match M.get x, M.get x2, M.get y2 with
            | some mx, some mx2, some my2 =>
              rootOf K ic fuel x' == rootOf K ic fuel mx2 && rootOf K ic fuel y' == rootOf K ic fuel mx &&
                rootOf K ic fuel my2 == rootOf K ic fuel mx
            | _, _, _ => false)
      | _, _ => false)
  | _, _ => false

/-- SWAP. `aite c x y` is the choice of the copy with its sides
    exchanged, under the ISZERO of the test: what a store on the side
    where the test is zero is. -/
def swapOk (K : Keeps) (ic : Ctx) (M : Trie Nat) (fuel : Nat) (n : Node) (w : Nat) : Bool :=
  match n, ic.node w with
  | .aite c x y, some (.aite t x' y') =>
    decide (t < w ∧ x' < w ∧ y' < w) && notOf ic M t c &&
      (match M.get x, M.get y with
        | some mx, some my =>
          rootOf K ic fuel x' == rootOf K ic fuel my && rootOf K ic fuel y' == rootOf K ic fuel mx
        | _, _ => false)
  | _, _ => false

/-- Node `x` is a word below 2^256 on every call. -/
def isWordNode (ic : Ctx) (x : Nat) : Bool :=
  match ic.node x with
  | some (.word _) => true
  | some (.read y) => decide (y < x)
  | some (.alen a) => decide (a < x)
  | some (.num c) => decide (c < W)
  | _ => false

/-- COPY. A loop over a body that copies the call's data, run once for
    each entry of an array just made, is the copy's `acopy` of that
    array: the count, the word of the state and the array's length are
    one node of the copy, a word. -/
def copyOk (K : Keeps) (ic : Ctx) (M : Trie Nat) (n : Node) (w : Nat) : Bool :=
  match n, ic.node w with
  | .loop b cnt [x] [a] (.arr 0), some (.acopy a' on) =>
    (match copyAt K b, M.get cnt, M.get x, M.get a, ic.node a' with
      | some o, some cnt', some x', some ma, some (.anew n' z) =>
        decide (a' < w ∧ on < w ∧ n' < a' ∧ z < a') && Nat.beq ma a' && Nat.beq cnt' n' && Nat.beq x' n' &&
          isNum ic on o && isWordNode ic n'
      | _, _, _, _, _ => false)
  | _, _ => false

/-- Source node `s` passes: the certificate says nothing of it, or the
    node of the copy it names is it by one of the rules. -/
def nodeOkA (K : Keeps) (src ic : Ctx) (M : Trie Nat) (fuel : Nat) (s : Nat) : Bool :=
  match M.get s with
  | none => true
  | some w =>
    match src.node s with
    | some n =>
      n.readsB s &&
        (sentOk K ic M fuel n w || mergeOk K src ic M fuel s n w || swapOk K ic M fuel n w || copyOk K ic M n w)
    | none => false

/-- The same for the `n` source nodes from `lo`. -/
def nodesOkA (K : Keeps) (src ic : Ctx) (M : Trie Nat) (fuel : Nat) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => nodeOkA K src ic M fuel (lo + n) && nodesOkA K src ic M fuel lo n

/-- Every source node from `lo` up to `hi` is checked. -/
def CovA (K : Keeps) (src ic : Ctx) (M : Trie Nat) (fuel : Nat) (lo hi : Nat) : Prop :=
  ∀ s, lo ≤ s → s < hi → nodeOkA K src ic M fuel s = true

theorem covA_of {K : Keeps} {src ic : Ctx} {M : Trie Nat} {fuel lo : Nat} :
    ∀ {n : Nat}, nodesOkA K src ic M fuel lo n = true → CovA K src ic M fuel lo (lo + n)
  | 0, _ => fun s h1 h2 => absurd h2 (by omega)
  | n + 1, h => by
      simp only [nodesOkA, Bool.and_eq_true] at h
      intro s h1 h2
      by_cases hs : s = lo + n
      · rw [hs]; exact h.1
      · exact covA_of h.2 s h1 (by omega)

theorem CovA.append {K : Keeps} {src ic : Ctx} {M : Trie Nat} {fuel a b c : Nat}
    (h1 : CovA K src ic M fuel a b) (h2 : CovA K src ic M fuel b c) : CovA K src ic M fuel a c := by
  intro s hs1 hs2
  by_cases hb : s < b
  · exact h1 s hs1 hb
  · exact h2 s (by omega) hs2

/-! ### Checked nodes are the source's -/

/-- What the certificate says of source node `s` holds: the node of the
    copy it names is the same word and the same array. -/
def Same (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g ir : List Node) (M : Trie Nat) (s : Nat) : Prop :=
  ∀ w, M.get s = some w →
    den μ cd L env ir w = den μ cd L env g s ∧ aden μ cd L env ir w = aden μ cd L env g s

theorem notOf_sound {cd : Call} {L : Loops} {env : Env} {ir : List Node} {ic : Ctx} (hi : CtxOk ir ic)
    {M : Trie Nat} {p c : Nat} (h : notOf ic M p c = true) :
    ∃ c', M.get c = some c' ∧ den μ cd L env ir p = if den μ cd L env ir c' = 0 then 1 else 0 := by
  unfold notOf at h
  split at h
  · rename_i pc c' hp hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine ⟨c', hc, ?_⟩
    rw [den_op μ cd L env ir (ctx_node hi hp) ⟨h.1, trivial⟩, ← h.2]
    rfl
  · cases h

theorem bitFor_sound {cd : Call} {L : Loops} {env : Env} {ir : List Node} {ic : Ctx} (hi : CtxOk ir ic)
    {M : Trie Nat} {q c : Nat} (h : bitFor ic M q c = true) :
    ∃ c', M.get c = some c' ∧ (den μ cd L env ir q = 0 ∨ den μ cd L env ir q = 1) ∧
      (den μ cd L env ir q = 0 ↔ den μ cd L env ir c' = 0) := by
  unfold bitFor at h
  split at h
  · rename_i c' hc
    refine ⟨c', hc, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hq, hb⟩ | h
    · subst hq
      exact ⟨isBit_sound hi hb, Iff.rfl⟩
    · split at h
      · rename_i z hqn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hz, h⟩ := h
        split at h
        · rename_i u hzn
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          obtain ⟨hu, he⟩ := h
          subst he
          have eq : den μ cd L env ir q = if den μ cd L env ir z = 0 then 1 else 0 := by
            rw [den_op μ cd L env ir (ctx_node hi hqn) ⟨hz, trivial⟩]; rfl
          have ez : den μ cd L env ir z = if den μ cd L env ir u = 0 then 1 else 0 := by
            rw [den_op μ cd L env ir (ctx_node hi hzn) ⟨hu, trivial⟩]; rfl
          by_cases h0 : den μ cd L env ir u = 0
          · rw [eq, ez, h0]; simp
          · rw [eq, ez, if_neg h0]; simp [h0]
        · cases h
      · cases h
  · cases h

theorem land_bits {a b : Nat} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (Nat.land a b = 0 ↔ a = 0 ∨ b = 0) ∧ (Nat.land b a = 0 ↔ a = 0 ∨ b = 0) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

section
variable {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {src ic : Ctx} {K : Keeps}
  {M : Trie Nat} {fuel : Nat}

/-- An array of the copy that the map gives for a source array, read
    through its root. -/
theorem root_same (_hi : CtxOk ir ic) (hK : Rooted μ cd L env ir ic K fuel) {x x' : Nat} (hx : M.get x = some x')
    (h : Same μ cd L env g ir M x) :
    aden μ cd L env ir (rootOf K ic fuel x') = aden μ cd L env g x := by
  rw [hK.1]
  exact (h x' hx).2

theorem sent_sound (hg : CtxOk g src) (hi : CtxOk ir ic) (hK : Rooted μ cd L env ir ic K fuel) {s w : Nat} {n : Node}
    (hn : src.node s = some n) (hr : n.readsB s = true) (hih : ∀ x, x < s → Same μ cd L env g ir M x)
    (h : sentOk K ic M fuel n w = true) :
    den μ cd L env ir w = den μ cd L env g s ∧ aden μ cd L env ir w = aden μ cd L env g s := by
  simp only [sentOk, Bool.and_eq_true] at h
  obtain ⟨⟨hmw, hma⟩, h⟩ := h
  split at h
  · rename_i n' hn'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hr', heq⟩ := h
    have hr2 := hr
    simp only [Node.readsB, Bool.and_eq_true] at hr2
    have e1 : evalNode μ cd L env (eval μ cd L env ir).1 (eval μ cd L env ir).2 (n'.sent id (rootOf K ic fuel)) =
        evalNode μ cd L env (eval μ cd L env ir).1 (eval μ cd L env ir).2 n' :=
      evalNode_sent μ cd L env n' (fun _ _ => rfl) (fun x _ => hK.1 x)
    have e2 : evalNode μ cd L env (eval μ cd L env ir).1 (eval μ cd L env ir).2
          (n.sent (mw M) (fun x => rootOf K ic fuel (mw M x))) =
        evalNode μ cd L env (eval μ cd L env g).1 (eval μ cd L env g).2 n :=
      evalNode_sent μ cd L env n
        (fun x hx => (hih x (allBelowB_mem _ hr2.1 x hx) _ (mappedAll_mem _ hmw x hx)).1)
        (fun x hx => root_same hi hK (mappedAll_mem _ hma x hx) (hih x (allBelowB_mem _ hr2.2 x hx)))
    have e : evalNode μ cd L env (eval μ cd L env ir).1 (eval μ cd L env ir).2 n' =
        evalNode μ cd L env (eval μ cd L env g).1 (eval μ cd L env g).2 n := by
      rw [← e1, heq, e2]
    rw [den_eq μ cd L env ir w _ (ctx_node hi hn') (readsB_sound _ hr'),
      aden_eq μ cd L env ir w _ (ctx_node hi hn') (readsB_sound _ hr'),
      den_eq μ cd L env g s _ (ctx_node hg hn) (readsB_sound _ hr),
      aden_eq μ cd L env g s _ (ctx_node hg hn) (readsB_sound _ hr), e]
    exact ⟨rfl, rfl⟩
  · cases h

/-- A source choice of arrays: what it reads comes before it, and its
    word and its array. -/
theorem aite_src (hg : CtxOk g src) {s c x y : Nat} (hn : src.node s = some (.aite c x y))
    (hr : (Node.aite c x y).readsB s = true) :
    (c < s ∧ x < s ∧ y < s) ∧ den μ cd L env g s = 0 ∧
      aden μ cd L env g s = if den μ cd L env g c = 0 then aden μ cd L env g y else aden μ cd L env g x := by
  have hb := readsB_sound _ hr
  refine ⟨hb, ?_, aden_aite μ cd L env g (ctx_node hg hn) hb.1 hb.2.1 hb.2.2⟩
  rw [den_eq μ cd L env g s _ (ctx_node hg hn) hb]
  rfl

/-- A choice of arrays in the copy. -/
theorem aite_low (hi : CtxOk ir ic) {w t x' y' : Nat} (hn : ic.node w = some (.aite t x' y'))
    (hlt : t < w ∧ x' < w ∧ y' < w) :
    den μ cd L env ir w = 0 ∧
      aden μ cd L env ir w = if den μ cd L env ir t = 0 then aden μ cd L env ir y' else aden μ cd L env ir x' := by
  refine ⟨?_, aden_aite μ cd L env ir (ctx_node hi hn) hlt.1 hlt.2.1 hlt.2.2⟩
  rw [den_eq μ cd L env ir w _ (ctx_node hi hn) hlt]
  rfl

theorem merge_sound (hg : CtxOk g src) (hi : CtxOk ir ic) (hK : Rooted μ cd L env ir ic K fuel) {s w : Nat} {n : Node}
    (hn : src.node s = some n) (hr : n.readsB s = true) (hih : ∀ x, x < s → Same μ cd L env g ir M x)
    (h : mergeOk K src ic M fuel s n w = true) :
    den μ cd L env ir w = den μ cd L env g s ∧ aden μ cd L env ir w = aden μ cd L env g s := by
  unfold mergeOk at h
  split at h
  · rename_i c x y t x' y' hn'
    obtain ⟨hlt, hd, ha⟩ := aite_src (μ := μ) (cd := cd) (L := L) (env := env) hg hn hr
    split at h
    · rename_i c2 x2 y2 p q hy ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hlts, htest⟩, h⟩ := h
      obtain ⟨hys, hc2, hx2, hy2, htw, hx'w, hy'w, hpt, hqt⟩ := hlts
      obtain ⟨hd', ha'⟩ := aite_low (μ := μ) (cd := cd) (L := L) (env := env) hi hn' ⟨htw, hx'w, hy'w⟩
      have hay := aden_aite μ cd L env g (ctx_node hg hy) hc2 hx2 hy2
      have et : den μ cd L env ir t = Nat.land (den μ cd L env ir p) (den μ cd L env ir q) := by
        rw [den_op μ cd L env ir (ctx_node hi ht) ⟨hpt, hqt, trivial⟩]; rfl
      -- The test of the copy is zero but where `c` is zero and `c2` is not.
      have htest' : den μ cd L env ir t = 0 ↔ ¬(den μ cd L env g c = 0 ∧ den μ cd L env g c2 ≠ 0) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true] at htest
        rcases htest with ⟨hnot, hbit⟩ | ⟨hnot, hbit⟩
        · obtain ⟨c', hc, hp⟩ := notOf_sound (μ := μ) (cd := cd) (L := L) (env := env) hi hnot
          obtain ⟨c2', hc2', hq01, hq0⟩ := bitFor_sound (μ := μ) (cd := cd) (L := L) (env := env) hi hbit
          have ec := (hih c hlt.1 c' hc).1
          have ec2 := (hih c2 (Nat.lt_trans hc2 hys) c2' hc2').1
          rw [ec] at hp
          rw [ec2] at hq0
          have hp01 : den μ cd L env ir p = 0 ∨ den μ cd L env ir p = 1 := by
            rw [hp]; by_cases h0 : den μ cd L env g c = 0 <;> simp [h0]
          rw [et, (land_bits hp01 hq01).1, hq0, hp]
          by_cases h0 : den μ cd L env g c = 0 <;> simp [h0]
        · obtain ⟨c', hc, hp⟩ := notOf_sound (μ := μ) (cd := cd) (L := L) (env := env) hi hnot
          obtain ⟨c2', hc2', hq01, hq0⟩ := bitFor_sound (μ := μ) (cd := cd) (L := L) (env := env) hi hbit
          have ec := (hih c hlt.1 c' hc).1
          have ec2 := (hih c2 (Nat.lt_trans hc2 hys) c2' hc2').1
          rw [ec] at hp
          rw [ec2] at hq0
          have hp01 : den μ cd L env ir q = 0 ∨ den μ cd L env ir q = 1 := by
            rw [hp]; by_cases h0 : den μ cd L env g c = 0 <;> simp [h0]
          rw [et, (land_bits hp01 hq01).2, hq0, hp]
          by_cases h0 : den μ cd L env g c = 0 <;> simp [h0]
      split at h
      · rename_i mx mx2 my2 hx hmx2 hmy2
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        have ex := root_same (fuel := fuel) hi hK hx (hih x hlt.2.1)
        have ex2 := root_same (fuel := fuel) hi hK hmx2 (hih x2 (Nat.lt_trans hx2 hys))
        have ey2 := root_same (fuel := fuel) hi hK hmy2 (hih y2 (Nat.lt_trans hy2 hys))
        have e1 : aden μ cd L env ir x' = aden μ cd L env g x2 := by rw [← hK.1 x', h1, ex2]
        have e2 : aden μ cd L env ir y' = aden μ cd L env g x := by rw [← hK.1 y', h2, ex]
        have e3 : aden μ cd L env g y2 = aden μ cd L env g x := by rw [← ey2, h3, ex]
        refine ⟨by rw [hd, hd'], ?_⟩
        rw [ha, ha', hay, e1, e2, e3]
        by_cases h0 : den μ cd L env g c = 0
        · by_cases h2' : den μ cd L env g c2 = 0
          · have : den μ cd L env ir t = 0 := htest'.2 (fun hh => hh.2 h2')
            simp [h0, h2', this]
          · have : ¬ den μ cd L env ir t = 0 := fun hh => htest'.1 hh ⟨h0, h2'⟩
            simp [h0, h2', this]
        · have : den μ cd L env ir t = 0 := htest'.2 (fun hh => h0 hh.1)
          simp [h0, this]
      · cases h
    · cases h
  · cases h

theorem swap_sound (hg : CtxOk g src) (hi : CtxOk ir ic) (hK : Rooted μ cd L env ir ic K fuel) {s w : Nat} {n : Node}
    (hn : src.node s = some n) (hr : n.readsB s = true) (hih : ∀ x, x < s → Same μ cd L env g ir M x)
    (h : swapOk K ic M fuel n w = true) :
    den μ cd L env ir w = den μ cd L env g s ∧ aden μ cd L env ir w = aden μ cd L env g s := by
  unfold swapOk at h
  split at h
  · rename_i c x y t x' y' hn'
    obtain ⟨hlt, hd, ha⟩ := aite_src (μ := μ) (cd := cd) (L := L) (env := env) hg hn hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlts, hnot⟩, h⟩ := h
    obtain ⟨hd', ha'⟩ := aite_low (μ := μ) (cd := cd) (L := L) (env := env) hi hn' hlts
    obtain ⟨c', hc, hp⟩ := notOf_sound (μ := μ) (cd := cd) (L := L) (env := env) hi hnot
    rw [(hih c hlt.1 c' hc).1] at hp
    split at h
    · rename_i mx my hx hy
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ex := root_same (fuel := fuel) hi hK hx (hih x hlt.2.1)
      have ey := root_same (fuel := fuel) hi hK hy (hih y hlt.2.2)
      have e1 : aden μ cd L env ir x' = aden μ cd L env g y := by rw [← hK.1 x', h.1, ey]
      have e2 : aden μ cd L env ir y' = aden μ cd L env g x := by rw [← hK.1 y', h.2, ex]
      refine ⟨by rw [hd, hd'], ?_⟩
      rw [ha, ha', e1, e2, hp]
      by_cases h0 : den μ cd L env g c = 0 <;> simp [h0]
    · cases h
  · cases h

/-- Checked nodes are the source's: each node of the copy that the map
    gives for a source node is the same word and the same array. -/
theorem isWordNode_sound (hi : CtxOk ir ic) {x : Nat} (h : isWordNode ic x = true) : den μ cd L env ir x < W := by
  unfold isWordNode at h
  split at h
  · rename_i off hn
    rw [den_word μ cd L env ir (ctx_node hi hn)]
    exact cd.word_lt _
  · rename_i y hn
    rw [den_read μ cd L env ir (ctx_node hi hn) (of_decide_eq_true h)]
    exact cd.word_lt _
  · rename_i a hn
    rw [den_alen μ cd L env ir (ctx_node hi hn) (of_decide_eq_true h)]
    exact Nat.mod_lt _ (by decide)
  · rename_i c hn
    rw [den_num μ cd L env ir (ctx_node hi hn)]
    exact of_decide_eq_true h
  · cases h

theorem copy_sound (hg : CtxOk g src) (hi : CtxOk ir ic) (hK : Rooted μ cd L env ir ic K fuel) {s w : Nat} {n : Node}
    (hn : src.node s = some n) (hr : n.readsB s = true) (hih : ∀ x, x < s → Same μ cd L env g ir M x)
    (h : copyOk K ic M n w = true) :
    den μ cd L env ir w = den μ cd L env g s ∧ aden μ cd L env ir w = aden μ cd L env g s := by
  unfold copyOk at h
  split at h
  · rename_i b cnt x a a' on hw
    split at h
    · rename_i o cnt' x' ma n' z hcp hmc hmx hma hna
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hlt, e1⟩, e2⟩, e3⟩, hnum⟩, hword⟩ := h
      have e1 := Nat.eq_of_beq_eq_true e1
      have e2 := Nat.eq_of_beq_eq_true e2
      have e3 := Nat.eq_of_beq_eq_true e3
      subst e1 e2 e3
      have hrb := readsB_sound _ hr
      obtain ⟨hc, hinit, hainit⟩ := hrb
      have hx : x < s := hinit.1
      have ha : a < s := hainit.1
      have dcnt := (hih cnt hc _ hmc).1
      have dx := (hih x hx _ hmx).1
      have da := (hih a ha _ hma).2
      have hm := isWordNode_sound (μ := μ) (cd := cd) (L := L) (env := env) hi hword
      have hA : aden μ cd L env ir ma = List.replicate (den μ cd L env ir x') (den μ cd L env ir z) :=
        aden_anew μ cd L env ir (ctx_node hi hna) hlt.2.2.1 hlt.2.2.2
      have hlen : (aden μ cd L env ir ma).length = den μ cd L env ir x' := by
        rw [hA, List.length_replicate]
      have hrun := hK.2 b o hcp _ _ hm hlen
      rw [den_eq μ cd L env ir w _ (ctx_node hi hw) ⟨hlt.1, hlt.2.1⟩,
        aden_acopy μ cd L env ir (ctx_node hi hw) hlt.1 hlt.2.1,
        den_eq μ cd L env g s _ (ctx_node hg hn) ⟨hc, hinit, hainit⟩,
        aden_eq μ cd L env g s _ (ctx_node hg hn) ⟨hc, hinit, hainit⟩]
      have hst : stOf (eval μ cd L env g).1 (eval μ cd L env g).2 [x] [a] =
          ⟨[den μ cd L env ir x'], [aden μ cd L env ir ma]⟩ := by
        show St.mk [den μ cd L env g x] [aden μ cd L env g a] = _
        rw [dx, da]
      have hcn : nth (eval μ cd L env g).1 cnt = den μ cd L env ir x' := dcnt.symm
      simp only [evalNode, hst, hcn, hrun, outOf, Ended.arrs, anth]
      rw [hlen, isNum_sound hi hnum]
      exact ⟨trivial, rfl⟩
    · cases h
  · cases h

theorem nodes_same (hg : CtxOk g src) (hi : CtxOk ir ic) (hK : Rooted μ cd L env ir ic K fuel) {n : Nat}
    (h : CovA K src ic M fuel 0 n) : ∀ s, s < n → Same μ cd L env g ir M s := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    intro hs w hw
    have hih : ∀ x, x < s → Same μ cd L env g ir M x := fun x hx => ih x hx (by omega)
    have hok := h s (Nat.zero_le s) hs
    unfold nodeOkA at hok
    rw [hw] at hok
    simp only at hok
    split at hok
    · rename_i nd hnd
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
      obtain ⟨hr, hrule⟩ := hok
      rcases hrule with ((h1 | h4) | h5) | h6
      · exact sent_sound hg hi hK hnd hr hih h1
      · exact merge_sound hg hi hK hnd hr hih h4
      · exact swap_sound hg hi hK hnd hr hih h5
      · exact copy_sound hg hi hK hnd hr hih h6
    · cases hok

end

/-! ### What a body leaves, what a kernel returns and asks -/

/-- The copy's nodes `ws` are the source's `os`, one for one. -/
def wordsOkA (M : Trie Nat) (n : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | o :: os, w :: ws => decide (o < n) && decide (M.get o = some w) && wordsOkA M n os ws
  | _, _ => false

/-- The copy's nodes `ws` are the arrays the source's `os` are. -/
def arrsOkA (K : Keeps) (ic : Ctx) (M : Trie Nat) (fuel : Nat) (n : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | o :: os, w :: ws =>
    decide (o < n) &&
      (match M.get o with
        | some o' => rootOf K ic fuel o' == rootOf K ic fuel w
        | none => false) && arrsOkA K ic M fuel n os ws
  | _, _ => false

/-- Each thing the copy asks is what the source asks at the same place:
    that a node is not zero, with the same bytes. -/
def reqsOkA (M : Trie Nat) (n : Nat) : List Req → List Req → Bool
  | [], [] => true
  | .nonzero r d [] :: rs, .nonzero w d' [] :: ws =>
    decide (d = d') && decide (r < n) && decide (M.get r = some w) && reqsOkA M n rs ws
  | _, _ => false

/-- The copy's node `w` is the source's loop or call `r` under the map
    (`sentOk`). -/
def ranOkA (K : Keeps) (src ic : Ctx) (M : Trie Nat) (fuel : Nat) (r w : Nat) : Bool :=
  match src.node r with
  | some nd => nd.readsB r && sentOk K ic M fuel nd w
  | none => false

/-- The same where the source also asks that a loop or a call did not
    fail: the copy asks it of the node that is that one. A requirement
    asked only where a node is not zero (`ranIf`) is not read. -/
def reqsRanOkA (K : Keeps) (src ic : Ctx) (M : Trie Nat) (fuel : Nat) (n : Nat) : List Req → List Req → Bool
  | [], [] => true
  | .nonzero r d [] :: rs, .nonzero w d' [] :: ws =>
    decide (d = d') && decide (r < n) && decide (M.get r = some w) && reqsRanOkA K src ic M fuel n rs ws
  | .ran r :: rs, .ran w :: ws =>
    decide (r < n) && ranOkA K src ic M fuel r w && reqsRanOkA K src ic M fuel n rs ws
  | _, _ => false

/-- Where a node under other names fails, the node does. -/
theorem failureAt_sent (L : Loops) {v v' : List Nat} {a a' : List (List Nat)} {fw fa : Nat → Nat} (n : Node)
    (hw : ∀ x, x ∈ n.wrefs → nth v (fw x) = nth v' x) (ha : ∀ x, x ∈ n.arefs → anth a (fa x) = anth a' x) :
    failureAt L v a (n.sent fw fa) = failureAt L v' a' n := by
  cases n with
  | loop b count init ainit out =>
    simp only [Node.sent, failureAt, stOf]
    rw [hw count (by simp [Node.wrefs]), map_sent init (fun x hx => hw x (by simp [Node.wrefs, hx])), amap_sent ainit ha]
  | call f args aargs out =>
    simp only [Node.sent, failureAt, stOf]
    rw [map_sent args hw, amap_sent aargs ha]
  | _ => first | rfl | simp only [Node.sent, failureAt]

section
variable {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {src ic : Ctx} {K : Keeps}
  {M : Trie Nat} {fuel n : Nat}

/-- The first thing the copy asks that fails is the source's. -/
theorem fails_same (hs : ∀ s, s < n → Same μ cd L env g ir M s) :
    ∀ (reqs irReqs : List Req), reqsOkA M n reqs irReqs = true →
      firstFailure L ir (eval μ cd L env ir).1 (eval μ cd L env ir).2 irReqs =
        firstFailure L g (eval μ cd L env g).1 (eval μ cd L env g).2 reqs
  | [], [], _ => rfl
  | .nonzero r d [] :: rs, .nonzero w d' [] :: ws, hr => by
      simp only [reqsOkA, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨hd, hrn⟩, hm⟩, hrest⟩ := hr
      subst hd
      have e : nth (eval μ cd L env ir).1 w = nth (eval μ cd L env g).1 r := (hs r hrn w hm).1
      simp only [firstFailure, List.flatMap_nil, e, fails_same hs rs ws hrest]
  | [], _ :: _, hr => by simp [reqsOkA] at hr
  | .nonzero _ _ [] :: _, [], hr => by simp [reqsOkA] at hr
  | .nonzero _ _ (_ :: _) :: _, _, hr => by simp [reqsOkA] at hr
  | .ran _ :: _, _, hr => by simp [reqsOkA] at hr
  | .ranIf _ _ :: _, _, hr => by simp [reqsOkA] at hr
  | .nonzero _ _ [] :: _, .nonzero _ _ (_ :: _) :: _, hr => by simp [reqsOkA] at hr
  | .nonzero _ _ [] :: _, .ran _ :: _, hr => by simp [reqsOkA] at hr
  | .nonzero _ _ [] :: _, .ranIf _ _ :: _, hr => by simp [reqsOkA] at hr

/-- The copy's loop or call fails where the source's does, with the same
    bytes. -/
theorem ranOkA_sound (hg : CtxOk g src) (hi : CtxOk ir ic) (hK : Rooted μ cd L env ir ic K fuel) {r w : Nat}
    (hih : ∀ x, x < r → Same μ cd L env g ir M x) (h : ranOkA K src ic M fuel r w = true) :
    (nodeAt ir w).bind (failureAt L (eval μ cd L env ir).1 (eval μ cd L env ir).2) =
      (nodeAt g r).bind (failureAt L (eval μ cd L env g).1 (eval μ cd L env g).2) := by
  unfold ranOkA at h
  split at h
  · rename_i nd hnd
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, h⟩ := h
    simp only [sentOk, Bool.and_eq_true] at h
    obtain ⟨⟨hmw, hma⟩, h⟩ := h
    split at h
    · rename_i n' hn'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, heq⟩ := h
      have hr2 := hr
      simp only [Node.readsB, Bool.and_eq_true] at hr2
      have e1 : failureAt L (eval μ cd L env ir).1 (eval μ cd L env ir).2 (n'.sent id (rootOf K ic fuel)) =
          failureAt L (eval μ cd L env ir).1 (eval μ cd L env ir).2 n' :=
        failureAt_sent L n' (fun _ _ => rfl) (fun x _ => hK.1 x)
      have e2 : failureAt L (eval μ cd L env ir).1 (eval μ cd L env ir).2
            (nd.sent (mw M) (fun x => rootOf K ic fuel (mw M x))) =
          failureAt L (eval μ cd L env g).1 (eval μ cd L env g).2 nd :=
        failureAt_sent L nd
          (fun x hx => (hih x (allBelowB_mem _ hr2.1 x hx) _ (mappedAll_mem _ hmw x hx)).1)
          (fun x hx => root_same hi hK (mappedAll_mem _ hma x hx) (hih x (allBelowB_mem _ hr2.2 x hx)))
      rw [ctx_node hi hn', ctx_node hg hnd]
      show failureAt L (eval μ cd L env ir).1 (eval μ cd L env ir).2 n' =
        failureAt L (eval μ cd L env g).1 (eval μ cd L env g).2 nd
      rw [← e1, heq, e2]
    · cases h
  · cases h

/-- The same, of a kernel that asks that its loops did not fail. -/
theorem fails_ran (hg : CtxOk g src) (hi : CtxOk ir ic) (hK : Rooted μ cd L env ir ic K fuel)
    (hs : ∀ s, s < n → Same μ cd L env g ir M s) :
    ∀ (reqs irReqs : List Req), reqsRanOkA K src ic M fuel n reqs irReqs = true →
      firstFailure L ir (eval μ cd L env ir).1 (eval μ cd L env ir).2 irReqs =
        firstFailure L g (eval μ cd L env g).1 (eval μ cd L env g).2 reqs
  | [], [], _ => rfl
  | .nonzero r d [] :: rs, .nonzero w d' [] :: ws, hr => by
      simp only [reqsRanOkA, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨hd, hrn⟩, hm⟩, hrest⟩ := hr
      subst hd
      have e : nth (eval μ cd L env ir).1 w = nth (eval μ cd L env g).1 r := (hs r hrn w hm).1
      simp only [firstFailure, List.flatMap_nil, e, fails_ran hg hi hK hs rs ws hrest]
  | .ran r :: rs, .ran w :: ws, hr => by
      simp only [reqsRanOkA, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨hrn, hran⟩, hrest⟩ := hr
      have e := ranOkA_sound hg hi hK (fun x hx => hs x (Nat.lt_trans hx hrn)) hran
      simp only [firstFailure, e, fails_ran hg hi hK hs rs ws hrest]
  | [], _ :: _, hr => by simp [reqsRanOkA] at hr
  | .nonzero _ _ [] :: _, [], hr => by simp [reqsRanOkA] at hr
  | .nonzero _ _ (_ :: _) :: _, _, hr => by simp [reqsRanOkA] at hr
  | .ranIf _ _ :: _, _, hr => by simp [reqsRanOkA] at hr
  | .nonzero _ _ [] :: _, .nonzero _ _ (_ :: _) :: _, hr => by simp [reqsRanOkA] at hr
  | .nonzero _ _ [] :: _, .ran _ :: _, hr => by simp [reqsRanOkA] at hr
  | .nonzero _ _ [] :: _, .ranIf _ _ :: _, hr => by simp [reqsRanOkA] at hr
  | .ran _ :: _, [], hr => by simp [reqsRanOkA] at hr
  | .ran _ :: _, .nonzero _ _ _ :: _, hr => by simp [reqsRanOkA] at hr
  | .ran _ :: _, .ranIf _ _ :: _, hr => by simp [reqsRanOkA] at hr

theorem words_same (hs : ∀ s, s < n → Same μ cd L env g ir M s) :
    ∀ (os ws : List Nat), wordsOkA M n os ws = true →
      ws.map (nth (eval μ cd L env ir).1) = os.map (nth (eval μ cd L env g).1) ∧ ws.length = os.length
  | [], [], _ => ⟨rfl, rfl⟩
  | o :: os, w :: ws, h => by
      simp only [wordsOkA, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ho, hm⟩, hrest⟩ := h
      obtain ⟨ih, il⟩ := words_same hs os ws hrest
      have e : nth (eval μ cd L env ir).1 w = nth (eval μ cd L env g).1 o := (hs o ho w hm).1
      simp [List.map, e, ih, il]
  | [], _ :: _, h => by simp [wordsOkA] at h
  | _ :: _, [], h => by simp [wordsOkA] at h

theorem arrs_same (hi : CtxOk ir ic) (hK : Rooted μ cd L env ir ic K fuel) (hs : ∀ s, s < n → Same μ cd L env g ir M s) :
    ∀ (os ws : List Nat), arrsOkA K ic M fuel n os ws = true →
      ws.map (anth (eval μ cd L env ir).2) = os.map (anth (eval μ cd L env g).2)
  | [], [], _ => rfl
  | o :: os, w :: ws, h => by
      simp only [arrsOkA, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ho, hm⟩, hrest⟩ := h
      have ih := arrs_same hi hK hs os ws hrest
      split at hm
      · rename_i o' ho'
        simp only [beq_iff_eq] at hm
        have e : anth (eval μ cd L env ir).2 w = anth (eval μ cd L env g).2 o := by
          have h1 := root_same (fuel := fuel) hi hK ho' (hs o ho)
          have h2 := hK.1 w
          rw [hm, h2] at h1
          exact h1
        simp only [List.map, e, ih]
      · cases hm
  | [], _ :: _, h => by simp [arrsOkA] at h
  | _ :: _, [], h => by simp [arrsOkA] at h

end

/-- What the copy's body asks, what it leaves and where it stops are the
    source's. A body that asks is said to leave no array as it was: a
    loop that fails leaves none, and `K.level` is this body's place. -/
def endsOkA (K : Keeps) (ic : Ctx) (M : Trie Nat) (fuel : Nat) (n : Nat) (B B' : Body)
    (src : Ctx := ic) (R : Keeps := K) : Bool :=
  reqsRanOkA K src ic M fuel n B.requires B'.requires && (B'.requires.isEmpty || (keptOf K K.level).isEmpty) &&
    wordsOkA M n B.next B'.next &&
    arrsOkA R ic M fuel n B.anext B'.anext &&
    (match B.stop, B'.stop with
      | none, none => true
      | some s, some s' => decide (s < n) && decide (M.get s = some s')
      | _, _ => false)

theorem isEmpty_nil {α : Type} : ∀ {l : List α}, l.isEmpty = true → l = []
  | [], _ => rfl
  | _ :: _, h => by simp at h

section
variable {cd : Call} {L : Loops} {sb ib : List Node} {src ic : Ctx} {K : Keeps}
  {M : Trie Nat} {fuel n : Nat}

/-- A turn of the copy's body is the source's, on every state. -/
theorem turn_same (hg : CtxOk sb src) (hi : CtxOk ib ic) (hK : LoopsKeep cd K L)
    (h : CovA K src ic M fuel 0 n) {B B' : Body} (hB : B.nodes = sb) (hB' : B'.nodes = ib)
    {R : Keeps} (he : endsOkA K ic M fuel n B B' src R = true)
    (hr : ∀ e, askedAt μ cd L e ib B'.requires = none → Rooted μ cd L e ib ic R fuel) (r : Nat) (σ : St) :
    turn μ cd L B' r σ = turn μ cd L B r σ := by
  obtain ⟨nodes, next, anext, reqs, stop⟩ := B
  obtain ⟨nodes', next', anext', reqs', stop'⟩ := B'
  simp only at hB hB'
  subst hB hB'
  simp only [endsOkA, Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨hq, _⟩, hnext⟩, hanext⟩, hstop⟩ := he
  have hlen : next'.length = next.length :=
    (words_same (μ := μ) (cd := cd) (L := L) (env := loopEnv next.length σ r)
      (nodes_same hg hi (hK.rooted hi) h) next next' hnext).2
  have hs := nodes_same (μ := μ) (cd := cd) (L := L) (env := loopEnv next.length σ r) hg hi (hK.rooted hi) h
  have hw := (words_same hs next next' hnext).1
  have hf := fails_ran hg hi (hK.rooted hi) hs reqs reqs' hq
  simp only [turn, hlen, hw, hf]
  cases hpass : firstFailure L nodes (eval μ cd L (loopEnv next.length σ r) nodes).1
      (eval μ cd L (loopEnv next.length σ r) nodes).2 reqs with
  | some d => rfl
  | none =>
    have ha := arrs_same hi (hr _ (hf.trans hpass)) hs anext anext' hanext
    simp only [ha]
    split at hstop
    · rfl
    · rename_i s s'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hstop
      have e : nth (eval μ cd L (loopEnv next.length σ r) nodes').1 s' =
          nth (eval μ cd L (loopEnv next.length σ r) nodes).1 s := (hs s hstop.1 s' hstop.2).1
      simp only [e]
    · cases hstop

/-- A call of the copy's body is the source's, on every arguments. -/
theorem applied_same (hg : CtxOk sb src) (hi : CtxOk ib ic) (hK : LoopsKeep cd K L)
    (h : CovA K src ic M fuel 0 n) {B B' : Body} (hB : B.nodes = sb) (hB' : B'.nodes = ib)
    {R : Keeps} (he : endsOkA K ic M fuel n B B' src R = true)
    (hr : ∀ e, askedAt μ cd L e ib B'.requires = none → Rooted μ cd L e ib ic R fuel) (args : St) :
    applied μ cd L B' args = applied μ cd L B args := by
  obtain ⟨nodes, next, anext, reqs, stop⟩ := B
  obtain ⟨nodes', next', anext', reqs', stop'⟩ := B'
  simp only at hB hB'
  subst hB hB'
  simp only [endsOkA, Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨hq, _⟩, hnext⟩, hanext⟩, _⟩ := he
  have hs := nodes_same (μ := μ) (cd := cd) (L := L) (env := callEnv args) hg hi (hK.rooted hi) h
  have hw := (words_same hs next next' hnext).1
  have hf := fails_ran hg hi (hK.rooted hi) hs reqs reqs' hq
  simp only [applied, hw, hf]
  split
  · rfl
  · rename_i hpass
    rw [arrs_same hi (hr _ (hf.trans hpass)) hs anext anext' hanext]

end

/-! ### A body that leaves an array as it was -/

/-- Each array `ks` names is, at the end of a turn of the copy's body,
    the parameter it was. -/
def keepOkA (K : Keeps) (ic : Ctx) (fuel : Nat) (anext : List Nat) : List Nat → Bool
  | [] => true
  | j :: ks =>
    (match nth? anext j with
      | some o =>
        (match ic.node (rootOf K ic fuel o) with
          | some (.avar j') => j' == j
          | _ => false)
      | none => false) && keepOkA K ic fuel anext ks

/-- A turn that goes on or stops with array `j` as it was. -/
def Step.keeps (j : Nat) (σ : St) : Step → Prop
  | .go σ' => anth σ'.arrs j = anth σ.arrs j
  | .stop σ' => anth σ'.arrs j = anth σ.arrs j
  | .fail _ => False

theorem keepOkA_at {K : Keeps} {ic : Ctx} {fuel : Nat} {anext : List Nat} :
    ∀ (ks : List Nat), keepOkA K ic fuel anext ks = true → ∀ j, hasN ks j = true →
      ∃ o, nth? anext j = some o ∧ ic.node (rootOf K ic fuel o) = some (.avar j)
  | [], _, _, hj => by simp [hasN] at hj
  | k :: ks, h, j, hj => by
      simp only [keepOkA, Bool.and_eq_true] at h
      simp only [hasN, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · have hkj : k = j := Nat.eq_of_beq_eq_true hj
        subst hkj
        have h1 := h.1
        split at h1
        · rename_i o ho
          split at h1
          · rename_i j' hn
            simp only [beq_iff_eq] at h1
            subst h1
            exact ⟨o, ho, hn⟩
          · cases h1
        · cases h1
      · exact keepOkA_at ks h.2 j hj

theorem turn_keeps {cd : Call} {L : Loops} {ib : List Node} {ic : Ctx} (hi : CtxOk ib ic) {K : Keeps}
    (hK : LoopsKeep cd K L) {fuel : Nat} {B' : Body} (hB' : B'.nodes = ib) {ks : List Nat}
    (hq : (B'.requires.isEmpty || ks.isEmpty) = true)
    (hk : keepOkA K ic fuel B'.anext ks = true) {j : Nat} (hj : hasN ks j = true) (r : Nat) (σ : St) :
    (turn μ cd L B' r σ).keeps j σ := by
  obtain ⟨nodes', next', anext', reqs', stop'⟩ := B'
  simp only at hB' hq hk
  subst hB'
  have hq : reqs' = [] := by
    cases hq' : reqs'.isEmpty with
    | true => exact isEmpty_nil hq'
    | false =>
      rw [hq', Bool.false_or] at hq
      rw [isEmpty_nil hq] at hj
      simp [hasN] at hj
  subst hq
  obtain ⟨o, ho, hn⟩ := keepOkA_at ks hk j hj
  have e : anth (anext'.map (anth (eval μ cd L (loopEnv next'.length σ r) nodes').2)) j = anth σ.arrs j := by
    rw [anth_map_at anext' j o ho]
    have h1 := rootOf_sound (μ := μ) (cd := cd) (env := loopEnv next'.length σ r) hi hK fuel o
    have h2 := aden_avar μ cd L (loopEnv next'.length σ r) nodes' (ctx_node hi hn)
    rw [h2] at h1
    exact h1.symm
  simp only [turn, firstFailure]
  cases stop' with
  | none => exact e
  | some s =>
    simp only
    split
    · exact e
    · exact e

theorem turns_keep {cd : Call} {L : Loops} {B : Body} {j : Nat} (h : ∀ r σ, (turn μ cd L B r σ).keeps j σ) :
    ∀ (r : Nat) (σ : St), anth (turns μ cd L B r σ).arrs j = anth σ.arrs j
  | 0, _ => rfl
  | r + 1, σ => by
      have ht := h (r + 1) σ
      simp only [turns]
      generalize turn μ cd L B (r + 1) σ = t at ht
      cases t with
      | go σ' => exact (turns_keep h r σ').trans ht
      | stop σ' => exact ht
      | fail d => cases ht

theorem turns_same {cd : Call} {L : Loops} {B B' : Body} (h : ∀ r σ, turn μ cd L B' r σ = turn μ cd L B r σ) :
    ∀ (r : Nat) (σ : St), turns μ cd L B' r σ = turns μ cd L B r σ
  | 0, _ => rfl
  | r + 1, σ => by
      simp only [turns, h]
      cases turn μ cd L B (r + 1) σ with
      | go σ' => exact turns_same h r σ'
      | stop σ' => rfl
      | fail d => rfl

/-! ### A body that copies the call's data -/

/-- Node `i` of a body is the place a turn of it is at: the first word
    of its state less the turns left, the state being one word. -/
def isPlace (ic : Ctx) (i : Nat) : Bool :=
  match ic.node i with
  | some (.op .sub [p, q]) =>
    decide (p < i ∧ q < i) &&
      (match ic.node p, ic.node q with
        | some (.wvar 0), some (.wvar 1) => true
        | _, _ => false)
  | _ => false

/-- Body `B` copies from offset `o`: its state is one word and one
    array, it asks nothing and does not stop, and a turn keeps the word
    and sets the entry at its place to the word of the call's data at
    `o` plus 32 times the place. -/
def copyBodyOk (ic : Ctx) (B : Body) (o : Nat) : Bool :=
  B.requires.isEmpty && B.stop.isNone &&
  match B.next, B.anext with
  | [x0], [s] =>
    (match ic.node x0, ic.node s with
      | some (.wvar 0), some (.aset av i v) =>
        decide (av < s ∧ i < s ∧ v < s) && isPlace ic i &&
        (match ic.node av, ic.node v with
          | some (.avar 0), some (.read t) =>
            decide (t < v) &&
            (match ic.node t with
              | some (.op .add [k, u]) =>
                decide (k < t ∧ u < t) && isNum ic k o &&
                (match ic.node u with
                  | some (.op .mul [k2, i2]) => decide (k2 < u ∧ i2 < u) && isNum ic k2 32 && Nat.beq i2 i
                  | _ => false)
              | _ => false)
          | _, _ => false)
      | _, _ => false)
  | _, _ => false

/-- What the certificate says of body `b` as a copy holds of it. -/
def copyOkB (K : Keeps) (ic : Ctx) (b : Nat) (B : Body) : Bool :=
  match copyOf K.copies b with
  | some o => copyBodyOk ic B o
  | none => true

theorem isPlace_sound {cd : Call} {L : Loops} {env : Env} {ib : List Node} {ic : Ctx} (hi : CtxOk ib ic) {i : Nat}
    (h : isPlace ic i = true) : den μ cd L env ib i = (env.word 0 + W - env.word 1) % W := by
  unfold isPlace at h
  split at h
  · rename_i p q hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlt, h⟩ := h
    split at h
    · rename_i hp hq
      rw [den_op μ cd L env ib (ctx_node hi hn) ⟨hlt.1, hlt.2, trivial⟩]
      show Op.sub.eval [den μ cd L env ib p, den μ cd L env ib q] = _
      rw [den_wvar μ cd L env ib (ctx_node hi hp), den_wvar μ cd L env ib (ctx_node hi hq)]
      rfl
    · cases h
  · cases h

/-- A turn of a body that copies, with `r` turns left of a state of one
    word `m`: it goes on, the entry at `m - r` set. -/
theorem copy_turn {cd : Call} {L : Loops} {ic : Ctx} {B : Body} (hi : CtxOk B.nodes ic) {o : Nat}
    (h : copyBodyOk ic B o = true) (r m : Nat) (A : List Nat) :
    turn μ cd L B r ⟨[m], [A]⟩ =
      .go ⟨[m], [setAt A ((m + W - r) % W) (cd ((o + 32 * ((m + W - r) % W) % W) % W))]⟩ := by
  obtain ⟨nodes, next, anext, reqs, stop⟩ := B
  simp only at hi
  simp only [copyBodyOk, Bool.and_eq_true] at h
  obtain ⟨⟨hq, hs⟩, h⟩ := h
  have hq := isEmpty_nil hq
  subst hq
  cases stop with
  | some _ => simp at hs
  | none =>
    split at h
    · rename_i x0 s
      split at h
      · rename_i av i v hx0 hs'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hlt, hpl⟩, h⟩ := h
        split at h
        · rename_i t hav hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨hlt2, h⟩ := h
          split at h
          · rename_i k u ht
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨hlt3, hk⟩, h⟩ := h
            split at h
            · rename_i k2 i2 hu
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨hlt4, hk2⟩, hi2⟩ := h
              have hi2 := Nat.eq_of_beq_eq_true hi2
              subst hi2
              let env := loopEnv 1 ⟨[m], [A]⟩ r
              have e0 : den μ cd L env nodes x0 = m := by
                rw [den_wvar μ cd L env nodes (ctx_node hi hx0)]
                rfl
              have ei : den μ cd L env nodes i2 = (m + W - r) % W := by
                rw [isPlace_sound hi hpl]
                rfl
              have eu : den μ cd L env nodes u = 32 * ((m + W - r) % W) % W := by
                rw [den_op μ cd L env nodes (ctx_node hi hu) ⟨hlt4.1, hlt4.2, trivial⟩]
                show Op.mul.eval [den μ cd L env nodes k2, den μ cd L env nodes i2] = _
                rw [isNum_sound hi hk2, ei]
                rfl
              have et : den μ cd L env nodes t = (o + 32 * ((m + W - r) % W) % W) % W := by
                rw [den_op μ cd L env nodes (ctx_node hi ht) ⟨hlt3.1, hlt3.2, trivial⟩]
                show Op.add.eval [den μ cd L env nodes k, den μ cd L env nodes u] = _
                rw [isNum_sound hi hk, eu]
                rfl
              have ev : den μ cd L env nodes v = cd ((o + 32 * ((m + W - r) % W) % W) % W) := by
                rw [den_read μ cd L env nodes (ctx_node hi hv) hlt2, et]
              have es : aden μ cd L env nodes s =
                  setAt A ((m + W - r) % W) (cd ((o + 32 * ((m + W - r) % W) % W) % W)) := by
                rw [aden_aset μ cd L env nodes (ctx_node hi hs') hlt.1 hlt.2.1 hlt.2.2,
                  aden_avar μ cd L env nodes (ctx_node hi hav), ei, ev]
                rfl
              show Step.go ⟨[den μ cd L env nodes x0], [aden μ cd L env nodes s]⟩ = _
              rw [e0, es]
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

/-- The turns of a body that copies: with `r` left of `m`, the entries
    from `m - r` on are the call's. -/
theorem copy_turns {cd : Call} {L : Loops} {ic : Ctx} {B : Body} (hi : CtxOk B.nodes ic) {o : Nat}
    (h : copyBodyOk ic B o = true) {m : Nat} (hm : m < W) :
    ∀ (r : Nat) (A : List Nat), r ≤ m → A.length = m →
      ∃ R, turns μ cd L B r ⟨[m], [A]⟩ = .done ⟨[m], [R]⟩ ∧ R.length = m ∧
        ∀ i, i < m → nth R i = if i + r < m then nth A i else cd ((o + 32 * i % W) % W)
  | 0, A, _, hA => ⟨A, rfl, hA, fun i hi => by rw [if_pos (by omega)]⟩
  | r + 1, A, hr, hA => by
      have e : (m + W - (r + 1)) % W = m - (r + 1) := by
        have : m + W - (r + 1) = W + (m - (r + 1)) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨R, hR, hlen, hent⟩ := copy_turns hi h hm r
        (setAt A (m - (r + 1)) (cd ((o + 32 * (m - (r + 1)) % W) % W))) (by omega) (by rw [setAt_length, hA])
      refine ⟨R, ?_, hlen, fun i hi' => ?_⟩
      · simp only [turns, copy_turn hi h, e]
        exact hR
      · rw [hent i hi']
        by_cases h1 : i + (r + 1) < m
        · rw [if_pos (by omega), if_pos h1, nth_setAt_other _ _ _ _ (by omega)]
        · rw [if_neg h1]
          by_cases h2 : i + r < m
          · have e2 : i = m - (r + 1) := by omega
            rw [if_pos h2, e2, nth_setAt_same _ _ _ (by omega)]
          · rw [if_neg h2]

/-- Run once for each entry of its array, a body that copies leaves the
    words of the call's data. -/
theorem copy_all {cd : Call} {L : Loops} {ic : Ctx} {B : Body} (hi : CtxOk B.nodes ic) {o : Nat}
    (h : copyBodyOk ic B o = true) {m : Nat} (hm : m < W) (A : List Nat) (hA : A.length = m) :
    turns μ cd L B m ⟨[m], [A]⟩ = .done ⟨[m], [copied cd o m]⟩ := by
  obtain ⟨R, hR, hlen, hent⟩ := copy_turns (μ := μ) (cd := cd) (L := L) hi h hm m A (Nat.le_refl m) hA
  rw [hR]
  have e : R = copied cd o m := by
    apply list_eq_of_nth
    · rw [hlen, copied, List.length_map, List.length_range]
    · intro i hi'
      rw [hlen] at hi'
      rw [hent i hi', if_neg (by omega), copied, nth_map_range _ _ _ hi']
  rw [e]

/-! ### The bodies, one after another -/

/-- Body `b` of the copy is the source's body `b`: under loops that keep
    what the certificate says, a turn and a call of one are the other's,
    and its own turns keep what the certificate says of it. -/
def EntryA (μ : Nat) (cd : Call) (K : Keeps) (Bs Ba : List Body) (b : Nat) : Prop :=
  ∃ B B', bodyAt Bs b = some B ∧ bodyAt Ba b = some B' ∧ ∀ L, L = loopsBelow μ cd Ba b → LoopsKeep cd (K.upTo b) L →
    (∀ r σ, turn μ cd L B' r σ = turn μ cd L B r σ) ∧ (∀ σ, applied μ cd L B' σ = applied μ cd L B σ) ∧
    (∀ j, keepsAt K b j = true → ∀ r σ, (turn μ cd L B' r σ).keeps j σ) ∧
    (∀ o, copyOf K.copies b = some o → ∀ m A, m < W → A.length = m →
      turns μ cd L B' m ⟨[m], [A]⟩ = .done ⟨[m], [copied cd o m]⟩)

/-- A body, checked. -/
theorem EntryA.ofRoots {cd : Call} {K : Keeps} {Bs Ba : List Body} {b : Nat} {B B' : Body}
    {sb ib : List Node} {src ic : Ctx} {M : Trie Nat} {fuel n : Nat}
    (hBs : bodyAt Bs b = some B) (hBa : bodyAt Ba b = some B') (hg : CtxOk sb src) (hi : CtxOk ib ic)
    (hB : B.nodes = sb) (hB' : B'.nodes = ib) (h : CovA (K.upTo b) src ic M fuel 0 n)
    {R : Keeps} (he : endsOkA (K.upTo b) ic M fuel n B B' src R = true)
    (hk : keepOkA (K.upTo b) ic fuel B'.anext (keptOf K b) = true) (hcp : copyOkB K ic b B' = true)
    (hr : ∀ L, L = loopsBelow μ cd Ba b → LoopsKeep cd (K.upTo b) L →
      ∀ e, askedAt μ cd L e ib B'.requires = none → Rooted μ cd L e ib ic R fuel) :
    EntryA μ cd K Bs Ba b := by
  refine ⟨B, B', hBs, hBa, fun L hL hK =>
    ⟨turn_same hg hi hK h hB hB' he (hr L hL hK), applied_same hg hi hK h hB hB' he (hr L hL hK), ?_, ?_⟩⟩
  · intro j hj r σ
    have hq : (B'.requires.isEmpty || (keptOf K b).isEmpty) = true := by
      simp only [endsOkA, Bool.and_eq_true] at he
      exact he.1.1.1.2
    exact turn_keeps hi hK hB' hq hk (K := K.upTo b) hj r σ
  · intro o ho m A hm hA
    unfold copyOkB at hcp
    rw [ho] at hcp
    subst hB'
    exact copy_all hi hcp hm A hA

/-- The ordered tests have been checked prefix by prefix. Only on
    success may the final state use all their retained projections. -/
theorem EntryA.after {cd : Call} {K R : Keeps} {Bs Ba : List Body} {b : Nat} {B B' : Body}
    {sb ib : List Node} {src ic : Ctx} {M : Trie Nat} {fuel n : Nat}
    (hBs : bodyAt Bs b = some B) (hBa : bodyAt Ba b = some B') (hg : CtxOk sb src) (hi : CtxOk ib ic)
    (hB : B.nodes = sb) (hB' : B'.nodes = ib)
    (asks : LoopsKeep cd (K.upTo b) (loopsBelow μ cd Ba b) → ∀ e,
      askedAt μ cd (loopsBelow μ cd Ba b) e ib B'.requires = askedAt μ cd (loopsBelow μ cd Ba b) e sb B.requires)
    (roots : rootsOk Ba ib ic (K.upTo b) R fuel B'.requires = true)
    (post : CovA R src ic M fuel 0 n)
    (he : endsOkA R ic M fuel n {B with requires := []} {B' with requires := []} src R = true)
    (empty : (B'.requires.isEmpty || (keptOf K b).isEmpty) = true)
    (hlen : B'.next.length = B.next.length)
    (hk : keepOkA (K.upTo b) ic fuel B'.anext (keptOf K b) = true) (hcp : copyOkB K ic b B' = true) :
    EntryA μ cd K Bs Ba b := by
  refine ⟨B,B',hBs,hBa,?_⟩
  intro L hL hK
  subst L
  let L := loopsBelow μ cd Ba b
  have fail := asks hK
  have good (e : Env) (h : askedAt μ cd L e ib B'.requires = none) :
      Rooted μ cd L e ib ic R fuel := roots_ok (K := K.upTo b) hi hK roots h
  simp only [endsOkA,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨_,_⟩,nw⟩,na⟩,stop⟩ := he
  refine ⟨?_,?_,fun j hj => turn_keeps hi hK hB' empty hk (K := K.upTo b) hj,?_⟩
  · intro r σ
    let e := loopEnv B.next.length σ r
    have hf := fail e
    simp only [askedAt,e] at hf
    simp only [turn,hB,hB',hlen,← hf]
    cases passed : firstFailure L ib (eval μ cd L e ib).1 (eval μ cd L e ib).2 B'.requires with
    | some => rfl
    | none =>
      have root := good e passed
      have same := nodes_same hg hi root post
      rw [(words_same same _ _ nw).1,arrs_same hi root same _ _ na]
      cases hb : B.stop <;> cases hc : B'.stop <;> simp only [hb,hc] at stop ⊢
      · rfl
      · cases stop
      · cases stop
      · rename_i s t
        simp only [Bool.and_eq_true,decide_eq_true_eq] at stop
        have eq : nth (eval μ cd L e ib).1 t = nth (eval μ cd L e sb).1 s :=
          (same s stop.1 t stop.2).1
        simp only [L,e] at eq
        simp only [eq,L,e]
  · intro σ
    have hf := fail (callEnv σ)
    simp only [askedAt] at hf
    simp only [applied,hB,hB',← hf]
    split
    · rfl
    · rename_i passed
      have root := good _ passed
      have same := nodes_same hg hi root post
      rw [(words_same same _ _ nw).1,arrs_same hi root same _ _ na]
  · intro o ho m A hm hA
    unfold copyOkB at hcp
    rw [ho] at hcp
    subst hB'
    exact copy_all hi hcp hm A hA

theorem EntryA.of {cd : Call} {K : Keeps} {Bs Ba : List Body} {b : Nat} {B B' : Body}
    {sb ib : List Node} {src ic : Ctx} {M : Trie Nat} {fuel n : Nat}
    (hBs : bodyAt Bs b = some B) (hBa : bodyAt Ba b = some B') (hg : CtxOk sb src) (hi : CtxOk ib ic)
    (hB : B.nodes = sb) (hB' : B'.nodes = ib) (h : CovA (K.upTo b) src ic M fuel 0 n)
    (he : endsOkA (K.upTo b) ic M fuel n B B' src = true)
    (hk : keepOkA (K.upTo b) ic fuel B'.anext (keptOf K b) = true) (hcp : copyOkB K ic b B' = true)
    : EntryA μ cd K Bs Ba b :=
  EntryA.ofRoots hBs hBa hg hi hB hB' h he hk hcp (fun _ _ h _ _ => h.rooted hi)

/-- The first `n` bodies are checked. -/
def EntriesA (μ : Nat) (cd : Call) (K : Keeps) (Bs Ba : List Body) (n : Nat) : Prop :=
  ∀ b, b < n → EntryA μ cd K Bs Ba b

theorem EntriesA.zero (μ : Nat) (cd : Call) (K : Keeps) (Bs Ba : List Body) : EntriesA μ cd K Bs Ba 0 :=
  fun b hb => absurd hb (Nat.not_lt_zero b)

theorem EntriesA.succ {cd : Call} {K : Keeps} {Bs Ba : List Body} {n : Nat}
    (h : EntriesA μ cd K Bs Ba n) (he : EntryA μ cd K Bs Ba n) : EntriesA μ cd K Bs Ba (n + 1) := by
  intro b hb
  rcases Nat.lt_or_ge b n with h' | h'
  · exact h b h'
  · have : b = n := by omega
    subst this
    exact he

theorem loopsKeep_none (cd : Call) (K : Keeps) : LoopsKeep cd (K.upTo 0) noLoops :=
  ⟨fun _ _ _ _ _ => rfl, fun b _ ho => absurd (copyAt_upTo.mp ho).1 (Nat.not_lt_zero b)⟩

/-- With the first `n` bodies checked, the first `n` bodies of the two
    kernels compute the same, and the copy's keep what the certificate
    says. -/
theorem loopsBelow_same {cd : Call} {K : Keeps} {Bs Ba : List Body} :
    ∀ (n : Nat), EntriesA μ cd K Bs Ba n →
      loopsBelow μ cd Ba n = loopsBelow μ cd Bs n ∧ LoopsKeep cd (K.upTo n) (loopsBelow μ cd Ba n)
  | 0, _ => ⟨rfl, loopsKeep_none cd K⟩
  | n + 1, h => by
      obtain ⟨ih, ihK⟩ := loopsBelow_same n (fun b hb => h b (by omega))
      obtain ⟨B, B', hBs, hBa, hrel⟩ := h n (by omega)
      obtain ⟨hturn, happ, hkeep, hcopy⟩ := hrel _ rfl ihK
      have hturns : ∀ r σ, turns μ cd (loopsBelow μ cd Ba n) B' r σ = turns μ cd (loopsBelow μ cd Bs n) B r σ := by
        intro r σ
        rw [turns_same hturn r σ, ih]
      have happ' : ∀ σ, applied μ cd (loopsBelow μ cd Ba n) B' σ = applied μ cd (loopsBelow μ cd Bs n) B σ := by
        intro σ
        rw [happ σ, ih]
      constructor
      · show Loops.mk _ _ = Loops.mk _ _
        congr 1
        · funext b r σ
          by_cases hb : b = n
          · simp only [hb, if_true, hBa, hBs]
            exact hturns r σ
          · simp only [hb, if_false, ih]
        · funext f σ
          by_cases hf : f = n
          · simp only [hf, if_true, hBa, hBs]
            exact happ' σ
          · simp only [hf, if_false, ih]
      refine ⟨fun b j hj r σ => ?_, fun b o ho m A hm hA => ?_⟩
      · show anth ((if b = n then _ else _ : Ended)).arrs j = _
        by_cases hb : b = n
        · subst hb
          rw [if_pos rfl, hBa]
          exact turns_keep (hkeep j hj) r σ
        · rw [if_neg hb]
          exact ihK.1 b j hj r σ
      · obtain ⟨hlt, hof⟩ := copyAt_upTo.mp ho
        show (if b = n then _ else _ : Ended) = _
        by_cases hb : b = n
        · subst hb
          rw [if_pos rfl, hBa]
          exact hcopy o hof m A hm hA
        · rw [if_neg hb]
          exact ihK.2 b o (copyAt_upTo.mpr ⟨by omega, hof⟩) m A hm hA

/-- With every body checked, the two kernels have the same loops. -/
theorem loopsOf_same {cd : Call} {K : Keeps} {Bs Ba : List Body} (hlen : Ba.length = Bs.length)
    (h : EntriesA μ cd K Bs Ba Ba.length) :
    loopsOf μ cd Ba = loopsOf μ cd Bs ∧ LoopsKeep cd (K.upTo Ba.length) (loopsOf μ cd Ba) := by
  have := loopsBelow_same Ba.length h
  unfold loopsOf
  rw [← hlen]
  exact this

/-! ### The kernel -/

/-- REFINEMENT, of a kernel that keeps arrays: with every node checked
    and the outputs and the requirements paired, the copy reverts where
    the source does, with the same bytes, and returns what it returns. -/
theorem arr_refine {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {src ic : Ctx} {K : Keeps}
    {M : Trie Nat} {fuel n : Nat} (hg : CtxOk g src) (hi : CtxOk ir ic) (hK : LoopsKeep cd K L)
    (h : CovA K src ic M fuel 0 n) {outs irOuts : List Nat} (ho : wordsOkA M n outs irOuts = true) :
    ∀ (reqs irReqs : List Req), reqsOkA M n reqs irReqs = true →
      outcomeOf μ cd L env ir irOuts irReqs = outcomeOf μ cd L env g outs reqs
  | [], [], _ => by
      have hs := nodes_same (μ := μ) (cd := cd) (L := L) (env := env) hg hi (hK.rooted hi) h
      simp only [outcomeOf, firstFailure, (words_same hs outs irOuts ho).1]
  | .nonzero r d [] :: rs, .nonzero w d' [] :: ws, hr => by
      simp only [reqsOkA, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨hd, hrn⟩, hm⟩, hrest⟩ := hr
      subst hd
      have hs := nodes_same (μ := μ) (cd := cd) (L := L) (env := env) hg hi (hK.rooted hi) h
      rw [outcomeOf_nonzero, outcomeOf_nonzero, (hs r hrn w hm).1, arr_refine hg hi hK h ho rs ws hrest]
  | [], _ :: _, hr => by simp [reqsOkA] at hr
  | .nonzero _ _ [] :: _, [], hr => by simp [reqsOkA] at hr
  | .nonzero _ _ (_ :: _) :: _, _, hr => by simp [reqsOkA] at hr
  | .ran _ :: _, _, hr => by simp [reqsOkA] at hr
  | .ranIf _ _ :: _, _, hr => by simp [reqsOkA] at hr
  | .nonzero _ _ [] :: _, .nonzero _ _ (_ :: _) :: _, hr => by simp [reqsOkA] at hr
  | .nonzero _ _ [] :: _, .ran _ :: _, hr => by simp [reqsOkA] at hr
  | .nonzero _ _ [] :: _, .ranIf _ _ :: _, hr => by simp [reqsOkA] at hr

/-- Prefixes of requirements are discharged in order. The next set
    of aliases may depend on the success of the preceding prefix. -/
theorem askedAt_append (μ : Nat) (cd : Call) (L : Loops) (e : Env) (g : List Node)
    (qs rs : List Req) : askedAt μ cd L e g (qs ++ rs) =
    match askedAt μ cd L e g qs with
    | none => askedAt μ cd L e g rs
    | some d => some d := by
  unfold askedAt
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q <;> simp only [List.cons_append,firstFailure,ih] <;> split <;> try rfl
    split <;> rfl

theorem askedAt_prefix {μ : Nat} {cd : Call} {L : Loops} {e : Env} {g : List Node} {qs rs : List Req}
    (h : askedAt μ cd L e g (qs ++ rs) = none) : askedAt μ cd L e g qs = none := by
  rw [askedAt_append] at h
  split at h
  · assumption
  · cases h

theorem prefix_agree {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {src ic : Ctx} {R : Keeps}
    {M : Trie Nat} {fuel n : Nat} {qs ws rs us : List Req}
    (hg : CtxOk g src) (hi : CtxOk ir ic)
    (hp : askedAt μ cd L env ir ws = askedAt μ cd L env g qs)
    (hr : askedAt μ cd L env ir ws = none → Rooted μ cd L env ir ic R fuel)
    (h : CovA R src ic M fuel 0 n) (hq : reqsRanOkA R src ic M fuel n rs us = true) :
    askedAt μ cd L env ir (ws ++ us) = askedAt μ cd L env g (qs ++ rs) := by
  rw [askedAt_append, askedAt_append, ← hp]
  cases ht : askedAt μ cd L env ir ws with
  | some _ => rfl
  | none => exact fails_ran hg hi (hr ht) (nodes_same hg hi (hr ht) h) rs us hq

theorem outputs_agree {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {src ic : Ctx} {R : Keeps}
    {M : Trie Nat} {fuel n : Nat} {qs ws : List Req} {os us : List Nat}
    (hg : CtxOk g src) (hi : CtxOk ir ic)
    (hp : askedAt μ cd L env ir ws = askedAt μ cd L env g qs)
    (hr : askedAt μ cd L env ir ws = none → Rooted μ cd L env ir ic R fuel)
    (h : CovA R src ic M fuel 0 n) (ho : wordsOkA M n os us = true) :
    outcomeOf μ cd L env ir us ws = outcomeOf μ cd L env g os qs := by
  unfold askedAt at hp
  simp only [outcomeOf, ← hp]
  split
  · rfl
  · rename_i ht
    rw [(words_same (nodes_same hg hi (hr ht) h) os us ho).1]

/-- REFINEMENT, of a kernel that keeps arrays and asks that its loops
    did not fail: the same, a loop of the copy failing where the
    source's does. -/
theorem arr_refine_ran {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {src ic : Ctx} {K : Keeps}
    {M : Trie Nat} {fuel n : Nat} (hg : CtxOk g src) (hi : CtxOk ir ic) (hK : LoopsKeep cd K L)
    (h : CovA K src ic M fuel 0 n) {outs irOuts : List Nat} (ho : wordsOkA M n outs irOuts = true)
    {reqs irReqs : List Req} (hr : reqsRanOkA K src ic M fuel n reqs irReqs = true) :
    outcomeOf μ cd L env ir irOuts irReqs = outcomeOf μ cd L env g outs reqs := by
  have hs := nodes_same (μ := μ) (cd := cd) (L := L) (env := env) hg hi (hK.rooted hi) h
  simp only [outcomeOf, fails_ran hg hi (hK.rooted hi) hs reqs irReqs hr, (words_same hs outs irOuts ho).1]

end Adder.Kernel

/-- info: 'Adder.Kernel.arr_refine_ran' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.arr_refine_ran

/-- info: 'Adder.Kernel.arr_refine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.arr_refine

/-- info: 'Adder.Kernel.loopsOf_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.loopsOf_same

/-- info: 'Adder.Kernel.EntryA.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.EntryA.of
/-- info: 'Adder.Kernel.copy_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.copy_sound

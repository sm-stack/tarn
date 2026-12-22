/- Each cut proves its body for every incoming environment and store.
   Only previously checked cuts can discharge a nested method edge. -/
import Tarn.Tx.Reader
import Tarn.Tx.TidyProof
import Lean

namespace Tarn.Tx.DAG
open Lean Elab Command

def Flow.methods : Flow → List Flow
  | .method p => p :: p.methods
  | .choose _ a b => a.methods ++ b.methods
  | .branch _ a b p => a.methods ++ b.methods ++ p.methods
  | .require _ _ p | .read _ _ p | .write _ _ _ p | .log _ _ p | .arg _ _ p | .recover _ _ p | .ask _ _ _ p | .look _ _ p
  | .create _ _ _ _ p
  | .code _ _ _ p | .reply _ _ p | .alias _ _ p => p.methods
  | .loop _ a p => a.methods ++ p.methods
  | _ => []

def armAt (a : Entry) (states : List Tarn.Kernel.CState) (i : Nat) : Arm :=
  (a.body.methods.getD i .pass, states.getD i (cut 0 []))

def Checked (g : Nodes) (w : Witness) (code : List Nat) (image : Nat) (arms : List Arm) : Prop :=
  Valid g w → ∀ cd (ex : Extra), ex.image.length = image →
    ∀ a ∈ arms, ∀ z k, Resume w.low code cd ex a.2 z (a.1.run g cd ex k)

theorem addArm {g w l code a} {as : List Arm}
    (h : checkWith (some as) g w l code (Prod.fst a) (Prod.snd a) none = true)
    (hs : Checked g w code l.image as) : Checked g w code l.image (a :: as) := by
  intro v cd ex size b hb
  rcases List.mem_cons.mp hb with rfl | mem
  · intro z k
    exact checkWith_ok v cd ex size (by rintro _ ⟨⟩ a ha d; exact hs v cd {ex with ret := d} size a ha)
      _ _ none z k h (by simp)
  · exact hs v cd ex size b mem

/-- The checked instructions run with any image of the given length and any
    arguments after them. The check is of `b`, a simpler entry
    that runs as `a` does. -/
theorem segmentedWith {a b : Entry} {w l code arms} (same : b.Same a)
    (u : upper b.nodes w = true) (hs : Checked b.nodes w code l.image arms)
    (h : checkWith (some arms) b.nodes w l code b.body (cut 0 []) none = true)
    (image args : List Nat) (size : image.length = l.image) (cd pre) :
    Runs cd pre (code ++ (image ++ args)) (a.runWith image args cd pre) := by
  rw [← same]
  exact checkWith_ok (upper_ok u) cd ⟨[],image,args⟩ size
    (by rintro _ ⟨⟩ a ha d; exact hs (upper_ok u) cd ⟨d,image,args⟩ size a ha)
    _ _ none (fun _ => True) (fun _ _ => .halts) h (by simp) Tarn.Kernel.noEnv pre
    ⟨0,[],fun _ => 0⟩ trivial (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,Tarn.Kernel.memOk_nil' _⟩

theorem segmented {a b : Entry} {src w l code arms} (eq : src = a.run)
    (same : b.Same a) (u : upper b.nodes w = true) (hs : Checked b.nodes w code l.image arms)
    (size : l.image = 0)
    (h : checkWith (some arms) b.nodes w l code b.body (cut 0 []) none = true)
    (cd pre) : Runs cd pre code (src cd pre) := by
  subst src
  have run := segmentedWith same u hs h [] [] size.symm cd pre
  rwa [List.append_nil,List.append_nil] at run

/-- With immutable words after the code. The account's own code is what
    the source reads them from. -/
theorem segmentedData {a b : Entry} {src w l code arms n} (eq : src = a.runData n)
    (same : b.Same a) (u : upper b.nodes w = true) (hs : Checked b.nodes w code l.image arms)
    (size : l.image = 0)
    (h : checkWith (some arms) b.nodes w l code b.body (cut 0 []) none = true)
    (data : List Nat) (words : data.length = 32*n) (cd pre)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ data) :
    Runs cd pre (code ++ data) (src cd pre) := by
  subst src
  have run := segmentedWith same u hs h [] data size.symm cd pre
  unfold Entry.runData
  rwa [ownData_eq words own]

/-- With the image that the entry's creations run after the code. -/
theorem segmentedImage {a b : Entry} {src w l code arms image} (eq : src = a.runWith image [])
    (same : b.Same a) (u : upper b.nodes w = true) (hs : Checked b.nodes w code l.image arms)
    (size : image.length = l.image)
    (h : checkWith (some arms) b.nodes w l code b.body (cut 0 []) none = true)
    (cd pre) : Runs cd pre (code ++ image) (src cd pre) := by
  subst src
  have run := segmentedWith same u hs h image [] size cd pre
  rwa [List.append_nil] at run

/-- With both: the image and then the immutable words. -/
theorem segmentedBoth {a b : Entry} {src w l code arms image n} (eq : src = a.runBoth image n)
    (same : b.Same a) (u : upper b.nodes w = true) (hs : Checked b.nodes w code l.image arms)
    (size : image.length = l.image)
    (h : checkWith (some arms) b.nodes w l code b.body (cut 0 []) none = true)
    (data : List Nat) (words : data.length = 32*n) (cd pre)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ image ++ data) :
    Runs cd pre (code ++ image ++ data) (src cd pre) := by
  subst src
  have run := segmentedWith same u hs h image data size cd pre
  unfold Entry.runBoth
  rwa [ownData_eq words own,List.append_assoc]

/-- The flow that `fuse` leaves of an entry, written out. -/
elab "fused_body% " f:ident : term => do
  let a ← unsafe Term.evalTerm Entry (mkConst ``Entry) f
  return ShareCommon.shareCommon (toExpr a.fuse.body)

deriving instance ToExpr for Plan
deriving instance ToExpr for Tidy

/-- The entry that is checked in place of `read`, and that it runs as `read`
    does. `fused` is what `fuse` leaves. `tidied` is the simpler one that is
    compared with it, where there is one. -/
def addFused (read : Ident) : CommandElabM (Ident × Ident) := do
  let (fused,fuses) := (mkIdent `fused,mkIdent `fuses)
  elabCommand (← `(def $fused : Entry := ⟨($read).nodes,fused_body% $read⟩))
  elabCommand (← `(theorem $fuses : ($fused).Same $read :=
    fused_same (fuse_of_body (p := ($fused).body) (by decide +kernel))))
  let a ← liftTermElabM do unsafe Term.evalTerm Entry (mkConst ``Entry) read
  let .ok r := Tidying.find a | return (fused,fuses)
  let (tidied,tidies,tidy) := (mkIdent `tidied,mkIdent `tidies,mkIdent `tidy)
  liftTermElabM do
    let add (id : Ident) (type : Name) (x : Expr) : TermElabM Unit := do
      let name := (← getCurrNamespace) ++ id.getId
      addAndCompile (.defnDecl {name, levelParams := [], type := mkConst type, value := ShareCommon.shareCommon x,
                                hints := .regular 0, safety := .safe})
    add tidied ``Entry (toExpr r.entry)
    add tidy ``Tidy (toExpr r.tidy)
  elabCommand (← `(theorem $tidies : ($tidied).Same $read :=
    tidy_same $fuses (t := $tidy) (by decide +kernel)))
  return (tidied,tidies)

/-- The simpler entry alone: `tidied`, or `fused`, with why it runs the same. -/
elab "tx_tidied " read:ident : command => discard (addFused read)

/-- How many nodes or facts one declaration checks. -/
private def stretch := 512

/-- `upperCheck`, whole or from stretches. -/
private def addUpper (body w : Ident) : CommandElabM Unit := do
  let upperProof := mkIdent `upperCheck
  let count (t : Term) : CommandElabM Nat := liftTermElabM do
    unsafe Term.evalTerm Nat (mkConst ``Nat) (← `(term| $t))
  let nodes ← count (← `(($body).nodes.length))
  let facts ← count (← `(($w).facts.length))
  if max nodes facts ≤ stretch then
    return ← elabCommand (← `(theorem $upperProof : upper ($body).nodes $w = true := by decide +kernel))
  let whole (kind : Name) (size : Nat) : CommandElabM Term := do
    let mut proof : Option Term := none
    for i in [0:(size + stretch - 1) / stretch] do
      let name := mkIdent (.mkSimple s!"{kind}Check{i}")
      let lo := i*stretch
      let n := min stretch (size-lo)
      elabCommand (← `(theorem $name : Stretch.ok ($body).nodes $w $(mkIdent (``Stretch ++ kind))
          $(quote lo) $(quote n) = true := by decide +kernel))
      proof := some (← match proof with
        | none => `($name)
        | some p => `(Stretch.join (lo := 0) (m := $(quote lo)) (n := $(quote n)) _ $p $name))
    return proof.getD (← `(rfl))
  let rewrite ← whole `rewrite nodes
  let ofFacts ← whole `facts facts
  let paired ← whole `pairs nodes
  elabCommand (← `(theorem $upperProof : upper ($body).nodes $w = true :=
    upper_of (n := $(quote nodes)) (m := $(quote facts)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      $rewrite $ofFacts $paired))

elab "tx_segments " source:ident runtime:ident w:ident l:ident states:ident "[" names:ident,* "]" : command => do
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let (body,fuses) ← addFused (mkIdent (`_root_ ++ src ++ `read))
  let eq := mkIdent (`_root_ ++ src ++ `stdCore)
  let upperProof := mkIdent `upperCheck
  addUpper body w
  let labels := names.getElems
  elabCommand (← `(example : ($body).body.methods.length = $(quote labels.size) ∧
      ($states).length = $(quote labels.size) := by decide +kernel))
  let mut ids := #[]
  let mut proofs ← `(term| (show Checked ($body).nodes $w $runtime ($l).image [] by simp [Checked]))
  for label in labels.reverse do
    let i := quote (labels.size - ids.size - 1)
    let id := mkIdent (label.getId.appendAfter "Arm")
    let proof := mkIdent (label.getId.appendAfter "Check")
    elabCommand (← `(def $id : Arm := armAt $body $states $i))
    elabCommand (← `(theorem $proof : checkWith (some [$ids,*]) ($body).nodes $w $l $runtime
        ($id).1 ($id).2 none = true := by decide +kernel))
    ids := #[id] ++ ids
    proofs ← `(term| addArm (a := $id) $proof $proofs)
  let all := mkIdent `arms
  let checked := mkIdent `checked
  let bytecode := mkIdent `bytecode
  elabCommand (← `(def $all : List Arm := [$ids,*]))
  elabCommand (← `(theorem $checked : checkWith (some $all) ($body).nodes $w $l $runtime
      ($body).body (cut 0 []) none = true := by decide +kernel))
  let words ← liftTermElabM <| runWords (src ++ `stdCore)
  let some c ← liftTermElabM <| runImage (src ++ `stdCore) | do
    if let some n := words then
      elabCommand (← `(theorem $bytecode (data : List Nat) (size : data.length = 32*$(quote n))
          (cd : TxCall) (pre : Own) (own : cd.chain.codeAt (cd.self % 2^160) = $runtime ++ data) :
          Runs cd pre ($runtime ++ data) ($source cd pre) :=
        segmentedData (arms := $all) $eq $fuses $upperProof $proofs rfl $checked data size cd pre own))
    else
      elabCommand (← `(theorem $bytecode (cd : TxCall) (pre : Own) :
          Runs cd pre $runtime ($source cd pre) :=
        segmented (arms := $all) $eq $fuses $upperProof $proofs rfl $checked cd pre))
  let image := mkIdent (`_root_ ++ c)
  let size := mkIdent `imageSize
  elabCommand (← `(theorem $size : ($image).length = ($l).image := by decide +kernel))
  if let some n := words then
    elabCommand (← `(theorem $bytecode (data : List Nat) (size : data.length = 32*$(quote n))
        (cd : TxCall) (pre : Own) (own : cd.chain.codeAt (cd.self % 2^160) = $runtime ++ $image ++ data) :
        Runs cd pre ($runtime ++ $image ++ data) ($source cd pre) :=
      segmentedBoth (arms := $all) $eq $fuses $upperProof $proofs $size $checked data size cd pre own))
  else
    elabCommand (← `(theorem $bytecode (cd : TxCall) (pre : Own) :
        Runs cd pre ($runtime ++ $image) ($source cd pre) :=
      segmentedImage (arms := $all) $eq $fuses $upperProof $proofs $size $checked cd pre))

end Tarn.Tx.DAG

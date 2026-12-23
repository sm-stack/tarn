/- Changed codes and changed proposals for the negative tests of a project. A
   change of a code names the bytes it expects, so a test cannot pass because
   nothing was changed. -/
import Tarn.Tx.Flow
import Tarn.Tx.Tidy

namespace Tarn.Tx.DAG

/-- Where `old` first stands at or after byte `n`. -/
def find (old : List Nat) : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | b :: bs, at_, n =>
    match Nat.ble n at_ && (b :: bs).take old.length == old with
    | true => some at_
    | false => find old bs (at_+1) n

/-- The code with the first `old` from `n` on replaced, if there is one. -/
def patch (code : List Nat) (n : Nat) (old new : List Nat) : Option (List Nat) :=
  match find old code 0 n, old.length == new.length with
  | some i, true => some (code.take i ++ new ++ code.drop (i+old.length))
  | _, _ => none

/-- The patch applies to the arm, and the check of the arm refuses it. -/
def refuses (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (a : Arm)
    (old new : List Nat) : Bool :=
  match patch code a.2.pc old new with
  | some bs => !check g w l bs a.1 a.2 none
  | none => false

/-- The same patch point with nothing changed is accepted. -/
def stands (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (a : Arm)
    (old : List Nat) : Bool :=
  (find old code 0 a.2.pc).isSome && check g w l code a.1 a.2 none

/-- The conditions of the checks. -/
def conditions : Flow → List Nat
  | .require i _ p => i :: conditions p
  | .choose _ p q | .loop _ p q => conditions p ++ conditions q
  | .branch _ p q r => conditions p ++ conditions q ++ conditions r
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .method p | .arg _ _ p | .recover _ _ p | .ask _ _ _ p
  | .look _ _ p | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .alias _ _ p => conditions p
  | _ => []

/-- An entry with the checks of condition `x` taken out too, and the plan
    that says that they hold. -/
def without (x : Nat) : Plan → Flow → Flow × Plan
  | .done, b => (b,.done)
  | .step lo hi s p q, b =>
    let on (f : Flow → Flow) (r : Flow) := let (r,p) := without x p r; (f r,.step lo hi s p q)
    if s then on id b else match b with
    | .require i d r => match i == x with
      | true => let (r,p) := without x p r; (r,.step lo hi true p q)
      | false => on (.require i d) r
    | .choose i a c => let (a,p) := without x p a; let (c,q) := without x q c; (.choose i a c,.step lo hi s p q)
    | .loop h a c => let (a,p) := without x p a; let (c,q) := without x q c; (.loop h a c,.step lo hi s p q)
    | .branch i a c r => match q with
      | .step l t s' q o => let (a,p) := without x p a; let (c,q) := without x q c; let (r,o) := without x o r
        (.branch i a c r,.step lo hi s p (.step l t s' q o))
      | .done => (.branch i a c r,.step lo hi s p q)
    | .read k j r => on (.read k j) r
    | .write t k v r => on (.write t k v) r
    | .log d ts r => on (.log d ts) r
    | .method r => on .method r
    | .arg i j r => on (.arg i j) r
    | .recover xs j r => on (.recover xs j) r
    | .ask k v j r => on (.ask k v j) r
    | .look k j r => on (.look k j) r
    | .code k off js r => on (.code k off js) r
    | .create v salt c j r => on (.create v salt c j) r
    | .reply off j r => on (.reply off j) r
    | .alias y j r => on (.alias y j) r
    | b => (b,.step lo hi s p q)

/-- The proposal `t` holds, and with any check that it leaves taken out of
    the second entry as well it does not. -/
def allNeeded (a b : Entry) (t : Tidy) : Bool :=
  tidyOk a b t && (conditions b.body).all fun x =>
    let (p,q) := without x t.plan b.body
    !tidyOk a ⟨b.nodes,p⟩ {t with plan := q}

end Tarn.Tx.DAG

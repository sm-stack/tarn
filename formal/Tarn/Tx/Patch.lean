/- Changed codes and changed proposals for the negative tests of a project. A
   change of a code names the bytes it expects, so a test cannot pass because
   nothing was changed. The same for the order that a table is asked in. -/
import Tarn.Tx.Asking
import Tarn.Tx.Cfg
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

/-- `blockOk` for the block `b` with `i` proposed for it, where `info` is what
    the witness proposes for the others. It stands right before the blocks
    that it leads to. -/
def blockHolds (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (info : Trie Info) (b : Block) (i : Info) : Bool :=
  let n := b.exit.targets.foldl (fun n t => max n (t+1)) 0
  blockOk g w l code (info.put (n+1) n i) n b

/-- The patch applies to the block, and the check of the block refuses it. -/
def refuses (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (info : Trie Info) (b : Block) (i : Info)
    (old new : List Nat) : Bool :=
  match patch code i.entry.pc old new with
  | some bs => !blockHolds g w l bs info b i
  | none => false

/-- The same patch point with nothing changed is accepted. -/
def stands (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (info : Trie Info) (b : Block) (i : Info)
    (old : List Nat) : Bool :=
  (find old code 0 i.entry.pc).isSome && blockHolds g w l code info b i

/-- All that `asked_same` asks of `b`, an entry that asks for the methods of
    `a` in another order, where `m` is what looks the nodes of `a` up. -/
def orders (m : Match) (o : Asking.Tables) (fs : List Asking.Moves) (a b : Entry) : Bool :=
  let m : Match := ⟨m.a,bare b.nodes,.nil,.nil⟩
  match b.body.opens,o.pairs m a.body b.body.opened with
  | true,some xs => xs.length == fs.length && Asking.alikes m xs 0 fs
  | _,_ => false

/-- The table `p` with `f` done to what its `n`th test leads to. The first
    test is the outermost one, and those on the way of a true test come before
    those on the other. -/
def atTest (f : Flow → Flow) : Nat → Flow → Flow
  | n,.method p => .method (atTest f n p)
  | 0,p => f p
  | n+1,.choose i (.method a) b => .choose i (.method a) (atTest f n b)
  | n+1,.choose i a b => .choose i (atTest f n a) b
  | n+1,.branch i (.method a) b q => .branch i (.method a) (atTest f n b) q
  | n+1,.branch i a b q => .branch i (atTest f n a) b q
  | _,p => p

/-- The nodes with each number that `f` changes changed. -/
def renumbered (f : Nat → Nat) (g : Nodes) : Nodes :=
  g.map fun | .num v => .num (f v) | n => n

/-- The conditions of the checks. -/
def conditions : Flow → List Nat
  | .require i _ p => i :: conditions p
  | .choose _ p q | .loop _ p q => conditions p ++ conditions q
  | .branch _ p q r => conditions p ++ conditions q ++ conditions r
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .method p | .arg _ _ p | .closed _ _ _ p | .ask _ _ _ p
  | .look _ _ p | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .alias _ _ p
  | .built _ _ _ _ _ p => conditions p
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
    | .closed pc xs j r => on (.closed pc xs j) r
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

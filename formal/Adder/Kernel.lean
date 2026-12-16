/-
The kernel language the checker's proofs are to be about: `Lang.lean`'s,
with a value that may be an array of words, a loop that may stop early, a
loop and a function that may fail, a requirement inside a body, and a hash
of parts whose place and length are values of the run.

This file is not trusted by an example: no final theorem of `examples/`
is stated with a definition of it. A kernel written with `Build` means
what `Lang.lean` says, and a function read from Lean means what the
function says; `Bridge.lean` proves that a kernel of `Lang.lean` sent
here by `up` has the outcome it has there. The kernels of `tests/array`
are written here by hand, and their theorems state this file's `outcome`:
there it is read, as that test's `Statements.lean` says.

What it does not do: the checker for its arrays is `Region.lean` and
`ArrLoop.lean`, with `carr` in `Check.lean`; `alit`, `amk` and `apush`
have none, and no code is compiled from them. No reader makes an `acopy`:
it is the optimizer's, in the copy it lowers (`RefineArr.lean`).
-/
import Adder.Plain

namespace Adder.Kernel

/-- A part of what a hash takes. -/
inductive Part where
  /-- `len` bytes of the word node `x` is, from its byte `start` on: the
      two are fixed. -/
  | word (x start len : Nat)
  /-- As many bytes of the call's data as node `len` says, from the offset
      node `off` is. -/
  | data (off len : Nat)
  /-- Of array `a`, as many entries as node `count` says from entry node
      `start` on, each as its last `width` bytes. -/
  | arr (a start count width : Nat)
  /-- First len bytes of a big-endian word array, clipped at its end. -/
  | bytePrefix (a len : Nat)
  deriving DecidableEq, Repr

/-- What of a loop's end, or of a function's results, a node is. -/
inductive Out where
  /-- Word `j`, read as its residue. -/
  | res (j : Nat)
  /-- Word `j`, as it is. -/
  | word (j : Nat)
  /-- Array `j`. -/
  | arr (j : Nat)
  deriving DecidableEq, Repr

/-- A node is a word and an array: one that is a word is the empty array,
    and one that is an array is the word 0. The first eighteen are
    `Lang.lean`'s, with its words for them. -/
inductive Node where
  | input (off : Nat)
  | const (c : Nat)
  | add (x y : Nat)
  | mul (x y : Nat)
  | ite (c x y : Nat)
  | neg (x : Nat)
  | word (off : Nat)
  | read (x : Nat)
  | size
  | value
  | keccak (args : List Nat)
  | hash (args : List Nat) (cuts : List (Nat × Nat))
  | num (c : Nat)
  | ofWord (x : Nat)
  | op (o : Op) (args : List Nat)
  | var (j : Nat)
  | pick (table : List Nat) (mask j : Nat)
  | wvar (j : Nat)
  /-- What `out` names of the state a loop ends in. The state is words and
      arrays; it starts from nodes `init` and arrays `ainit` and runs body
      `body` at most as many times as node `count` says. -/
  | loop (body count : Nat) (init ainit : List Nat) (out : Out)
  /-- What `out` names of what function `f` returns on words `args` and
      arrays `aargs`. -/
  | call (f : Nat) (args aargs : List Nat) (out : Out)
  /-- An array of as many entries as node `n` says, each the value of node `v`. -/
  | anew (n v : Nat)
  /-- An array of these constants. -/
  | alit (table : List Nat)
  /-- An array of the values of these nodes. -/
  | amk (xs : List Nat)
  /-- Array `a` with entry `i` set to `v`; `a` itself where `i` is past its end. -/
  | aset (a i v : Nat)
  /-- Array `a` with `v` after its last entry. -/
  | apush (a v : Nat)
  /-- Array `x` where `c` is not zero, `y` where it is. -/
  | aite (c x y : Nat)
  /-- Array parameter `j` of the body this list is. -/
  | avar (j : Nat)
  /-- An array as long as array `a`, entry `i` the word of the call's data
      at the offset node `off` is plus `32 * i`, the sum taken as the code
      takes it: what a loop that sets each entry of `a` so leaves. -/
  | acopy (a off : Nat)
  /-- Entry `i` of array `a`; 0 past its end. -/
  | aget (a i : Nat)
  /-- The number of entries of array `a`. -/
  | alen (a : Nat)
  /-- The hash of these parts, one's bytes after another's. -/
  | hashOf (parts : List Part)
  | pre (p : Precompile) (status : Bool) (parts : List Part) (lane : Nat := 0)
  deriving DecidableEq, Repr

/-- Words and arrays: a loop's state, a function's arguments, its results. -/
structure St where
  words : List Nat
  arrs : List (List Nat)

/-- How a loop or a call ends: with a state or results, or failing with
    the bytes the call then reverts with. -/
inductive Ended where
  | done (σ : St)
  | failed (data : List Nat)

def Ended.words : Ended → List Nat
  | .done σ => σ.words
  | .failed _ => []

def Ended.arrs : Ended → List (List Nat)
  | .done σ => σ.arrs
  | .failed _ => []

def Ended.failure : Ended → Option (List Nat)
  | .done _ => none
  | .failed d => some d

/-- What the bodies of a kernel compute: `turned b r σ` is how body `b`
    ends in at most `r` turns from `σ`, `called f args` how body `f` ends
    as a function of `args`. -/
structure Loops where
  turned : Nat → Nat → St → Ended
  called : Nat → St → Ended

/-- A body's parameters: words and arrays. -/
structure Env where
  word : Nat → Nat
  arr : Nat → List Nat
  /-- Where region `j` of memory starts and how many words it is: what
      the lower check says of the code's memory. No node reads them. -/
  base : Nat → Nat := fun _ => 0
  cap : Nat → Nat := fun _ => 0
  /-- The words of its caller's stack where a function was entered: what
      the lower check says of the words under the function's own. -/
  kept : Nat → Nat := fun _ => 0
  /-- Ghost arrays held outside the current loop. No node reads them. -/
  saved : Nat → List Nat := fun _ => []

def noEnv : Env := { word := fun _ => 0, arr := fun _ => [] }

def noLoops : Loops := ⟨fun _ _ σ => .done σ, fun _ _ => .done ⟨[], []⟩⟩

def anth : List (List Nat) → Nat → List Nat
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, i + 1 => anth l i

/-- A list with entry `i` set to `v`; itself where `i` is past its end. -/
def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: l, 0, v => v :: l
  | a :: l, i + 1, v => a :: setAt l i v

def nodeAt : List Node → Nat → Option Node
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => nodeAt l i

def partBytes (cd : Call) (vals : List Nat) (avals : List (List Nat)) : Part → List Nat
  | .word x start len => ((wordBytes (nth vals x)).drop start).take len
  | .data off len => bytesAt cd.data (nth vals off) (nth vals len)
  | .bytePrefix a len => ((anth avals a).flatMap wordBytes).take (nth vals len)
  | .arr a start count width =>
    (((anth avals a).drop (nth vals start)).take (nth vals count)).flatMap fun e => (wordBytes e).drop (32 - width)

/-- The two word projections of the same deterministic call. -/
def projectCall (status : Bool) (out : Option Nat) : Nat :=
  if status then out.isSome.toNat else out.getD 0

/-- Projection zero preserves the original one-word interface. Every positive
    lane k reads the zero-padded word at byte offset 32 * (k - 1) on success.
    The surface reader restricts explicit output lanes to 1–8. -/
def preAt (cd : Call) (p : Precompile) (input : List Nat) : Nat → Option Nat
  | 0 => precompileWord cd p input
  | k+1 => (precompileBytes cd p input).map fun bs => loadWord (fun i => bs.getD i 0) (32*k)

def callParts (data : Bool) (xs : List Nat) : List Part :=
  match data, xs with
  | true, [o,n] => [.data o n]
  | _, _ => xs.map fun x => .word x 0 32

def callInput (cd : Call) (data : Bool) (xs : List Nat) : List Nat :=
  match data, xs with
  | true, [o,n] => dataBytes cd o n
  | _, _ => xs.flatMap wordBytes

/-- The state or the arguments some nodes name. -/
def stOf (vals : List Nat) (avals : List (List Nat)) (ws as : List Nat) : St := ⟨ws.map (nth vals), as.map (anth avals)⟩

/-- What `out` names of how a loop or a call ended: of one that failed,
    the word 0 and the empty array. -/
def outOf (μ : Nat) (e : Ended) : Out → Nat × List Nat
  | .res j => (nth e.words j % μ, [])
  | .word j => (nth e.words j, [])
  | .arr j => (0, anth e.arrs j)

/-- The word and the array a node is, from those of the nodes before it.
    `μ` is the kernel's modulus. -/
def evalNode (μ : Nat) (cd : Call) (L : Loops) (env : Env) (vals : List Nat) (avals : List (List Nat)) : Node → Nat × List Nat
  | .input off => (cd off % μ, [])
  | .const c => (c % μ, [])
  | .add x y => ((nth vals x + nth vals y) % μ, [])
  | .mul x y => ((nth vals x * nth vals y) % μ, [])
  | .ite c x y => (if nth vals c = 0 then nth vals y else nth vals x, [])
  | .neg x => ((μ - nth vals x % μ) % μ, [])
  | .word off => (cd off, [])
  | .read x => (cd (nth vals x), [])
  | .size => (cd.size % W, [])
  | .value => (cd.value % W, [])
  | .keccak args => (cd.hashWords (args.map (nth vals)), [])
  | .hash args cuts => (cd.hashParts (args.map (nth vals)) cuts, [])
  | .num c => (c, [])
  | .ofWord x => (nth vals x % μ, [])
  | .op o args => (o.eval (args.map (nth vals)), [])
  | .var j => (env.word j % μ, [])
  | .pick table mask j => (nth table (Nat.land (env.word j) mask) % μ, [])
  | .wvar j => (env.word j, [])
  | .loop b count init ainit out => outOf μ (L.turned b (nth vals count) (stOf vals avals init ainit)) out
  | .call f args aargs out => outOf μ (L.called f (stOf vals avals args aargs)) out
  | .anew n v => (0, List.replicate (nth vals n) (nth vals v))
  | .alit table => (0, table)
  | .amk xs => (0, xs.map (nth vals))
  | .aset a i v => (0, setAt (anth avals a) (nth vals i) (nth vals v))
  | .apush a v => (0, anth avals a ++ [nth vals v])
  | .aite c x y => (0, if nth vals c = 0 then anth avals y else anth avals x)
  | .avar j => (0, env.arr j)
  | .acopy a off => (0, (List.range (anth avals a).length).map fun i => cd ((nth vals off + 32 * i % W) % W))
  | .aget a i => (nth (anth avals a) (nth vals i), [])
  | .alen a => ((anth avals a).length % W, [])
  | .pre p status parts lane => (projectCall status (preAt cd p (parts.flatMap (partBytes cd vals avals)) lane), [])
  | .hashOf parts => (cd.chain.hash (parts.flatMap (partBytes cd vals avals)) % W, [])

def evalFrom (μ : Nat) (cd : Call) (L : Loops) (env : Env) : List Node → List Nat → List (List Nat) → List Nat × List (List Nat)
  | [], acc, aacc => (acc, aacc)
  | n :: ns, acc, aacc =>
    evalFrom μ cd L env ns (acc ++ [(evalNode μ cd L env acc aacc n).1]) (aacc ++ [(evalNode μ cd L env acc aacc n).2])

/-- The words and the arrays of all nodes, in order. -/
def eval (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : List Nat × List (List Nat) := evalFrom μ cd L env g [] []

/-- The word node `i` is. -/
def den (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (i : Nat) : Nat := nth (eval μ cd L env g).1 i

/-- The array node `i` is. -/
def aden (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (i : Nat) : List Nat := anth (eval μ cd L env g).2 i

/-- How the loop or the call that a node names failed, if it did. -/
def failureAt (L : Loops) (vals : List Nat) (avals : List (List Nat)) : Node → Option (List Nat)
  | .loop b count init ainit _ => (L.turned b (nth vals count) (stOf vals avals init ainit)).failure
  | .call f args aargs _ => (L.called f (stOf vals avals args aargs)).failure
  | _ => none

/-- What a kernel or a body asks, in the order it asks. -/
inductive Req where
  /-- Node `r` is not zero: else the call reverts with `data` and then
      the words of nodes `args`, 32 bytes each. -/
  | nonzero (r : Nat) (data : List Nat) (args : List Nat)
  /-- The loop or the call node `r` names did not fail: else the call
      reverts with what that failed with. -/
  | ran (r : Nat)
  /-- The same, asked only where node `c` is not zero. -/
  | ranIf (c r : Nat)
  deriving DecidableEq, Repr

/-- The bytes of the first requirement that fails. -/
def firstFailure (L : Loops) (g : List Node) (vals : List Nat) (avals : List (List Nat)) : List Req → Option (List Nat)
  | [] => none
  | .nonzero r data args :: reqs =>
    if nth vals r = 0 then some (data ++ args.flatMap fun a => wordBytes (nth vals a)) else firstFailure L g vals avals reqs
  | .ran r :: reqs =>
    match (nodeAt g r).bind (failureAt L vals avals) with
    | some d => some d
    | none => firstFailure L g vals avals reqs
  | .ranIf c r :: reqs =>
    if nth vals c = 0 then firstFailure L g vals avals reqs else
    match (nodeAt g r).bind (failureAt L vals avals) with
    | some d => some d
    | none => firstFailure L g vals avals reqs

/-- Requirements that ask only that a node is not zero, each with the
    bytes to revert with: all a kernel of words asks. -/
def upReqs (reqs : List (Nat × List Nat)) : List Req := reqs.map fun p => .nonzero p.1 p.2 []

/-- Such requirements again as pairs; of any other, nothing. -/
def downReqs : List Req → List (Nat × List Nat)
  | [] => []
  | .nonzero r data _ :: reqs => (r, data) :: downReqs reqs
  | _ :: reqs => downReqs reqs

/-- A body: its nodes; the nodes that are the next words and the next
    arrays of a loop's state, or a function's results; what it asks; and,
    for a loop, the node that says this turn is the last. -/
structure Body where
  nodes : List Node
  next : List Nat
  anext : List Nat
  requires : List Req
  stop : Option Nat
  deriving DecidableEq

/-- A loop's parameters: its words, then the number of turns left; its arrays. -/
def loopEnv (size : Nat) (σ : St) (r : Nat) : Env :=
  { word := fun j => if j = size then r else nth σ.words j, arr := fun j => anth σ.arrs j }

/-- A function's parameters: its arguments. -/
def callEnv (args : St) : Env := { word := fun j => nth args.words j, arr := fun j => anth args.arrs j }

/-- What a turn does. -/
inductive Step where
  | go (σ : St)
  | stop (σ : St)
  | fail (data : List Nat)

/-- One turn: it fails where a requirement of the body does; else the
    next state is what the body's `next` and `anext` name, and the loop
    stops there where the body's `stop` is not zero. -/
def turn (μ : Nat) (cd : Call) (inner : Loops) (B : Body) (r : Nat) (σ : St) : Step :=
  let v := eval μ cd inner (loopEnv B.next.length σ r) B.nodes
  match firstFailure inner B.nodes v.1 v.2 B.requires with
  | some d => .fail d
  | none =>
    let σ' : St := ⟨B.next.map (nth v.1), B.anext.map (anth v.2)⟩
    match B.stop with
    | none => .go σ'
    | some s => if nth v.1 s = 0 then .go σ' else .stop σ'

/-- At most `r` turns, counting down. -/
def turns (μ : Nat) (cd : Call) (inner : Loops) (B : Body) : Nat → St → Ended
  | 0, σ => .done σ
  | r + 1, σ =>
    match turn μ cd inner B (r + 1) σ with
    | .go σ' => turns μ cd inner B r σ'
    | .stop σ' => .done σ'
    | .fail d => .failed d

/-- A call: it fails where a requirement of the body does, else returns
    what the body's `next` and `anext` name. -/
def applied (μ : Nat) (cd : Call) (inner : Loops) (B : Body) (args : St) : Ended :=
  let v := eval μ cd inner (callEnv args) B.nodes
  match firstFailure inner B.nodes v.1 v.2 B.requires with
  | some d => .failed d
  | none => .done ⟨B.next.map (nth v.1), B.anext.map (anth v.2)⟩

def bodyAt : List Body → Nat → Option Body
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => bodyAt l i

/-- What the first `n` bodies compute: each sees the ones before it. -/
def loopsBelow (μ : Nat) (cd : Call) (bodies : List Body) : Nat → Loops
  | 0 => noLoops
  | n + 1 =>
    { turned := fun b r σ =>
        if b = n then
          match bodyAt bodies n with
          | some B => turns μ cd (loopsBelow μ cd bodies n) B r σ
          | none => .done σ
        else (loopsBelow μ cd bodies n).turned b r σ
      called := fun f args =>
        if f = n then
          match bodyAt bodies n with
          | some B => applied μ cd (loopsBelow μ cd bodies n) B args
          | none => .done ⟨[], []⟩
        else (loopsBelow μ cd bodies n).called f args }

def loopsOf (μ : Nat) (cd : Call) (bodies : List Body) : Loops := loopsBelow μ cd bodies bodies.length

/-- What a kernel does: it reverts with the bytes of its first requirement
    that fails, and returns the words of nodes `outs` if none does. -/
def outcomeOf (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (outs : List Nat) (reqs : List Req) : Outcome :=
  let v := eval μ cd L env g
  match firstFailure L g v.1 v.2 reqs with
  | some d => .reverts d
  | none => .returns (outs.map (nth v.1))

structure Compiled where
  nodes : List Node
  outs : List Nat
  bodies : List Body
  requires : List Req
  modulus : Nat := P

def Compiled.outcome (k : Compiled) (cd : Call) : Outcome :=
  outcomeOf k.modulus cd (loopsOf k.modulus cd k.bodies) noEnv k.nodes k.outs k.requires

/-- The words of a kernel's outputs, where it asks nothing. -/
def Compiled.denote (k : Compiled) (cd : Call) : List Nat :=
  k.outs.map (den k.modulus cd (loopsOf k.modulus cd k.bodies) noEnv k.nodes)

/-! ### Every run that can fail is asked about

A loop or a call that fails is the word 0 and the empty array, and a
kernel that does not ask (`ran`, `ranIf`) goes on. `asksAll` refuses such
a kernel. It is a check for whoever writes one, run by `Gen`: no theorem
assumes it, and it cannot say that the condition of a `ranIf` is the
right one. -/

/-- The run a node names: a loop or a call, its body, its count, what it starts from. -/
def runOf : Node → Option (Bool × Nat × Nat × List Nat × List Nat)
  | .loop b c i a _ => some (true, b, c, i, a)
  | .call f i a _ => some (false, f, 0, i, a)
  | _ => none

def nthB : List Bool → Nat → Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthB l i

/-- Whether a body can fail, given which of the bodies before it can. -/
def canFail (below : List Bool) (B : Body) : Bool :=
  B.requires.any (fun | .nonzero .. => true | _ => false) ||
  B.nodes.any fun n => match runOf n with
    | some (_, b, _) => nthB below b
    | none => false

/-- Which of some bodies can fail, in order. -/
def failing : List Body → List Bool → List Bool
  | [], acc => acc
  | B :: Bs, acc => failing Bs (acc ++ [canFail acc B])

def askedRun (g : List Node) (run : Bool × Nat × Nat × List Nat × List Nat) : List Req → Bool
  | [] => false
  | .ran r :: reqs => ((nodeAt g r).bind runOf == some run) || askedRun g run reqs
  | .ranIf _ r :: reqs => ((nodeAt g r).bind runOf == some run) || askedRun g run reqs
  | _ :: reqs => askedRun g run reqs

def asksOf (fails : List Bool) (g : List Node) (reqs : List Req) : Bool :=
  g.all fun n => match runOf n with
    | some run => !nthB fails run.2.1 || askedRun g run reqs
    | none => true

/-- Every run that can fail is asked about once, in the kernel and in each body. -/
def Compiled.asksAll (k : Compiled) : Bool :=
  let fails := failing k.bodies []
  asksOf fails k.nodes k.requires && k.bodies.all fun B => asksOf fails B.nodes B.requires

end Adder.Kernel

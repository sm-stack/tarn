/- The native exporter can propose the same cuts that Data would find.
   This is only a recipe for generating obligations. It carries no proofs.
   A single literal keeps long paths out of the Lean term elaborator. -/
import Tarn.Tx.Parts
import Tarn.Tx.Follows

namespace Tarn.Tx.DAG.PathPlan
open Kernel

-- Prefix order. Lists carry their length, optional fields a presence bit.
-- Accumulating onto the tail avoids repeated appends along long walks.
private abbrev Put (α : Type) := α → List Nat → List Nat
private def nat : Put Nat := List.cons
private def list (put : Put α) : Put (List α) := fun xs r => xs.length :: xs.foldr put r
private def opt (put : Put α) : Put (Option α)
  | none, r => 0 :: r
  | some x, r => 1 :: put x r

private def tag : Put Tag
  | .lit x, r => 0::x::r
  | .val x b, r => 1::x::b::r
  | .is x, r => 2::x::r
  | .word x, r => 3::x::r
  | .exact x, r => 4::x::r
  | .pos x, r => 5::x::r
  | .pred x, r => 6::x::r
  | .slot x m s b, r => 7::x::m::s::b::r
  | .base x o l h, r => 8::x::o::l::h::r
  | .way x vs, r => 9::x::list nat vs r
  | .addr x, r => 10::x::r
  | .len x, r => 11::x::r
  | .off x, r => 12::x::r
  | .size x, r => 13::x::r
  | .entry j x, r => 14::j::x::r
  | .inside x a t, r => 15::x::a::opt nat t r
  | .guarded j x a t, r => 16::j::x::a::opt nat t r
  | .masked x a t y, r => 17::x::a::opt nat t (y::r)
  | .arr a, r => 18::a::r
  | .any, r => 19::r
  | .kept i, r => 20::i::r

private def place : Put Place
  | .lit x, r => 0::x::r
  | .past k o l, r => 1::k::o::l::r
  | .when b v o, r => 2::b::v::o::r
  | .gone o, r => 3::o::r
  | .region j l, r => 4::j::l::r

private def state : Put CState := fun s r =>
  s.pc :: list tag s.tags (list (fun (m : Seg) r => place m.place (m.len :: tag m.tag (m.start :: r))) s.mem r)
private def stop : Put Stop := fun s r =>
  s.top :: opt nat s.low (match s.room with | .bytes n => 0::n::r | .turns e n => 1::e::n::r)
private def spot : Put Spot := fun x => list nat x.1 ∘ state x.2
private def stage : Put Stage := fun x r => list nat x.fs (stop x.stop (x.most :: state x.s r))
private def pair : Put (Nat × Nat) := fun p r => p.1::p.2::r
private def stand : Put Stand := fun u r =>
  opt pair u.over (u.most :: list (fun p r => p.1 :: opt pair p.2 r) u.parents r)
private def turn : Put Turn := fun t r =>
  stop t.last (t.most :: state t.head (stop t.at_ (state t.past (t.free.toNat :: r))))
private def span : Put Span := fun b r => b.steps :: list nat b.witness r
private def cuts : Put (List Cursor) := list (fun u => state u.1 ∘ list nat u.2)
private def dirs : Put (List Bool) := list (fun b => nat b.toNat)

private def fill : Put Fill
  | .whole, r => 0::r
  | .cell t y p, r => 1::state t (stage y (fill p r))
  | .via xs t, r => 2::list state xs (state t r)
  | .ending b cs t, r => 3::span b (cuts cs (state t r))
  | .walk ds x y p, r => 4::dirs ds (stage x (stage y (fill p r)))
  | .fork x y a b, r => 5::stage x (stage y (fill a (fill b r)))
  | .nest x y u a b, r => 6::stage x (stage y (stand u (fill a (fill b r))))
  | .turn t j v x y u z a b, r =>
    7::state t (state j (state v (stage x (stage y (stand u (turn z (fill a (fill b r))))))))

private def part : Put Part
  | .whole, r => 0::r
  | .walk ds x p, r => 1::dirs ds (spot x (part p r))
  | .long d b cs t x p, r => 2::d.toNat::span b (cuts cs (state t (spot x (part p r))))
  | .fork x y a b, r => 3::spot x (spot y (part a (part b r)))
  | .meet x y z a b p, r => 4::spot x (spot y (spot z (part a (part b (part p r)))))
  | .turn x y t a b, r => 5::spot x (spot y (state t (part a (part b r))))
  | .opens y f none, r => 6::stage y (fill f r)
  | .opens y f (some (x,p)), r => 7::stage y (fill f (spot x (part p r)))

private abbrev Get := StateT (List Nat) Option

private def next : Get Nat := fun
  | [] => none
  | x::xs => some (x,xs)
private def bit : Get Bool := do
  match ← next with
  | 0 => return false
  | 1 => return true
  | _ => failure
private def optional (p : Get α) : Get (Option α) := do
  if ← bit then return some (← p) else return none
-- Consume before allocating. Even a forged count stops at the first missing field.
private def many (p : Get α) : Get (List α) := do
  let mut xs := []
  for _ in [:← next] do xs := (← p)::xs
  return xs.reverse

private def getTag : Get Tag := do
  match ← next with
  | 0 => return .lit (← next)
  | 1 => return .val (← next) (← next)
  | 2 => return .is (← next)
  | 3 => return .word (← next)
  | 4 => return .exact (← next)
  | 5 => return .pos (← next)
  | 6 => return .pred (← next)
  | 7 => return .slot (← next) (← next) (← next) (← next)
  | 8 => return .base (← next) (← next) (← next) (← next)
  | 9 => return .way (← next) (← many next)
  | 10 => return .addr (← next)
  | 11 => return .len (← next)
  | 12 => return .off (← next)
  | 13 => return .size (← next)
  | 14 => return .entry (← next) (← next)
  | 15 => return .inside (← next) (← next) (← optional next)
  | 16 => return .guarded (← next) (← next) (← next) (← optional next)
  | 17 => return .masked (← next) (← next) (← optional next) (← next)
  | 18 => return .arr (← next)
  | 19 => return .any
  | 20 => return .kept (← next)
  | _ => failure

private def getPlace : Get Place := do
  match ← next with
  | 0 => return .lit (← next)
  | 1 => return .past (← next) (← next) (← next)
  | 2 => return .when (← next) (← next) (← next)
  | 3 => return .gone (← next)
  | 4 => return .region (← next) (← next)
  | _ => failure

private def getState : Get CState := do
  let seg : Get Seg := do return ⟨← getPlace,← next,← getTag,← next⟩
  return ⟨← next,← many getTag,← many seg⟩
private def getStop : Get Stop := do
  let room : Get Room := do
    if ← bit then return .turns (← next) (← next) else return .bytes (← next)
  return ⟨← next,← optional next,← room⟩
private def getPair : Get (Nat × Nat) := do return (← next,← next)
private def getSpot : Get Spot := do return (← many next,← getState)
private def getStage : Get Stage := do return ⟨← many next,← getStop,← next,← getState⟩
private def getStand : Get Stand := do
  return ⟨← optional getPair,← next,← many (do return (← next,← optional getPair))⟩
private def getTurn : Get Turn := do return ⟨← getStop,← next,← getState,← getStop,← getState,← bit⟩
private def getSpan : Get Span := do return ⟨← next,← many next⟩
private def getCuts : Get (List Cursor) := many (do return (← getState,← many next))

private partial def getFill : Get Fill := do
  match ← next with
  | 0 => return .whole
  | 1 => return .cell (← getState) (← getStage) (← getFill)
  | 2 => return .via (← many getState) (← getState)
  | 3 => return .ending (← getSpan) (← getCuts) (← getState)
  | 4 => return .walk (← many bit) (← getStage) (← getStage) (← getFill)
  | 5 => return .fork (← getStage) (← getStage) (← getFill) (← getFill)
  | 6 => return .nest (← getStage) (← getStage) (← getStand) (← getFill) (← getFill)
  | 7 => return .turn (← getState) (← getState) (← getState) (← getStage) (← getStage)
                  (← getStand) (← getTurn) (← getFill) (← getFill)
  | _ => failure

private partial def getPart : Get Part := do
  match ← next with
  | 0 => return .whole
  | 1 => return .walk (← many bit) (← getSpot) (← getPart)
  | 2 => return .long (← bit) (← getSpan) (← getCuts) (← getState) (← getSpot) (← getPart)
  | 3 => return .fork (← getSpot) (← getSpot) (← getPart) (← getPart)
  | 4 => return .meet (← getSpot) (← getSpot) (← getSpot) (← getPart) (← getPart) (← getPart)
  | 5 => return .turn (← getSpot) (← getSpot) (← getState) (← getPart) (← getPart)
  | 6 => return .opens (← getStage) (← getFill) none
  | 7 => return .opens (← getStage) (← getFill) (some (← getSpot,← getPart))
  | _ => failure

def encode (ps : List (Option Found)) : String :=
  let put : Put Found := fun a r => a.cost :: a.total :: part a.parts r
  " ".intercalate ((list (opt put) ps []).map toString)

def decode (s : String) : Option (Array (Option Found)) := do
  let words ← (s.splitOn " ").mapM String.toNat?
  let found : Get Found := do return ⟨← next,← next,← getPart⟩
  let (xs,[]) ← (many (optional found)).run words | none
  return xs.toArray

/-- Same entry order, fallback block and per-block joins as addBlocks.
    Naming the budget keeps explicit tarn.parts overrides independent. -/
def render (limit : Nat) (a : Entry) (w : Witness) (l : Layout) (code : List Nat)
    (blocks : List (Exit × Info)) : String :=
  let xs := if blocks.isEmpty then [(.stop,{entry := cut 0 []})] else blocks
  let bodies := (a.body.bodies (xs.map Prod.fst)).1
  let ps := (bodies.zip xs).map fun (p,_,i) =>
    Found.of limit [] a.nodes w (i.layout l) code i.out p i.low i.entry
  s!"def flatPaths{limit} : String := \"{encode ps}\"\n"

end Tarn.Tx.DAG.PathPlan

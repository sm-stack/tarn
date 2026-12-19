/- Immutable generations for storage and returndata. A word and its
   captured memory keep their original indices across later replies. -/
import Tarn.TxProto.Machine
import Tarn.Proof.Sound
import Tarn.Proof.WordBounds

namespace Tarn.TxProto

structure Env where
  cd : TxCall
  worlds : Nat → Own
  count : Nat
  replies : Nat → List Nat

def Env.start (cd : TxCall) (pre : Own) (count : Nat) (ret : List Nat := []) : Env :=
  ⟨cd, fun _ => pre, count, fun _ => ret⟩

def Env.reply (e : Env) (retId : Nat) (d : List Nat) : Env :=
  { e with replies := fun i => if i = retId+1 then d else e.replies i }

def Env.success (e : Env) (gen retId : Nat) (s : Own) (d : List Nat) : Env :=
  { e.reply retId d with worlds := fun i => if i = gen+1 then s else e.worlds i }

mutual
inductive Sym where
  | lit (n : Nat)
  | arg (off : Nat)
  | caller | address | count | value | calldataSize
  | shr (shift : Nat) (a : Sym)
  | slot (gen : Nat) (key : Sym)
  | temp (gen : Nat) (key : Sym)
  | size (retId : Nat)
  | read (m : Mem) (off : Nat)
  | hash (key base : Sym)
  | low160 (a : Sym)
  | mask (a : Sym)
  | add (a b : Sym)
  | sub (a b : Sym)
  | lt (a b : Sym)
  | eq (a b : Sym)
  | zero (a : Sym)
  | select (q k v other : Sym)
  deriving DecidableEq

inductive Mem where
  | empty
  | store (prev : Mem) (off : Nat) (v : Sym)
  | copy (prev : Mem) (retId dst src len : Nat)
  deriving DecidableEq
end

mutual
def Sym.den (e : Env) : Sym → Nat
  | .lit n => n
  | .arg o => e.cd.toCall o
  | .caller => e.cd.sender % 2^160
  | .address => e.cd.self % 2^160
  | .count => e.count
  | .value => e.cd.value % W
  | .calldataSize => e.cd.size % W
  | .shr n a => if n < 256 then a.den e / 2 ^ n else 0
  | .slot gen k => (e.worlds gen).slot (k.den e) % W
  | .temp gen k => (e.worlds gen).temp (k.den e) % W
  | .size retId => (e.replies retId).length
  | .read m off => loadWord (m.den e) off
  | .hash k b => hashPair e.cd (k.den e) (b.den e)
  | .low160 a => a.den e % 2^160
  | .mask a => a.den e % W
  | .add a b => (a.den e + b.den e) % W
  | .sub a b => (a.den e + W - b.den e) % W
  | .lt a b => if a.den e < b.den e then 1 else 0
  | .eq a b => if a.den e = b.den e then 1 else 0
  | .zero a => if a.den e = 0 then 1 else 0
  | .select q k v x => if q.den e = k.den e then v.den e else x.den e

def Mem.den (e : Env) : Mem → Nat → Nat
  | .empty => fun _ => 0
  | .store p o v => storeWord (p.den e) o (v.den e)
  | .copy p retId dst src len => copyBytes ((e.replies retId).drop src) dst len (p.den e)
end

-- Reject forward references in arbitrary starting frames. Both indices
-- refer to the latest available snapshot, inclusive.
mutual
def Sym.scoped (gen retId : Nat) : Sym → Bool
  | .slot i k | .temp i k => decide (i ≤ gen) && k.scoped gen retId
  | .size i => decide (i ≤ retId)
  | .read m _ => m.scoped gen retId
  | .shr _ a | .low160 a | .mask a | .zero a => a.scoped gen retId
  | .hash a b | .add a b | .sub a b | .lt a b | .eq a b =>
    a.scoped gen retId && b.scoped gen retId
  | .select q k v x => q.scoped gen retId && k.scoped gen retId && v.scoped gen retId && x.scoped gen retId
  | _ => true

def Mem.scoped (gen retId : Nat) : Mem → Bool
  | .empty => true
  | .store p _ v => p.scoped gen retId && v.scoped gen retId
  | .copy p i .. => p.scoped gen retId && decide (i ≤ retId)
end

inductive SymStore where
  | root (gen : Nat)
  | slot (prev : SymStore) (k v : Sym)
  | temp (prev : SymStore) (k v : Sym)
  | log (prev : SymStore) (topics : List Sym) (data : Sym)
  deriving DecidableEq

abbrev SymStore.init := SymStore.root 0

def SymStore.gen : SymStore → Nat
  | .root gen => gen
  | .slot p .. | .temp p .. | .log p .. => p.gen

def SymStore.scoped (gen retId : Nat) : SymStore → Bool
  | .root i => decide (i ≤ gen)
  | .slot p k v | .temp p k v => p.scoped gen retId && k.scoped gen retId && v.scoped gen retId
  | .log p ts d => p.scoped gen retId && ts.all (Sym.scoped gen retId) && d.scoped gen retId

def SymStore.den (e : Env) : SymStore → Own
  | .root gen => e.worlds gen
  | .slot p k v => (p.den e).sstore (k.den e) (v.den e)
  | .temp p k v => (p.den e).tstore (k.den e) (v.den e)
  | .log p ts d => (p.den e).emit ⟨ts.map (Sym.den e), bytesOf 32 (d.den e % W)⟩

def masked : Sym → Sym
  | .lit n => .lit (n % W)
  | x => .mask x

def forward (q k v other : Sym) : Sym :=
  if q = k then masked v else .select q k (masked v) other

def SymStore.load (t : Bool) (q : Sym) : SymStore → Sym
  | .root gen => if t then .temp gen q else .slot gen q
  | .slot p k v => if t then p.load t q else forward q k v (p.load t q)
  | .temp p k v => if t then forward q k v (p.load t q) else p.load t q
  | .log p .. => p.load t q

theorem masked_den (e : Env) (x : Sym) : (masked x).den e = x.den e % W := by
  cases x <;> rfl

theorem forward_den (e : Env) (q k v x : Sym) :
    (forward q k v x).den e = if q.den e = k.den e then v.den e % W else x.den e := by
  unfold forward
  split
  · subst q
    simp only [masked_den, ite_true]
  · simp only [Sym.den, masked_den]

theorem SymStore.load_den (e : Env) (p : SymStore) (t : Bool) (q : Sym) :
    (p.load t q).den e = (if t then (p.den e).temp else (p.den e).slot) (q.den e) % W := by
  induction p <;> cases t <;>
    simp only [load, den, forward_den, Own.sstore, Own.tstore, Own.slot, Own.temp, Own.emit, put,
      Bool.false_eq_true, ite_false, ite_true, Sym.den, *] <;> split <;> rfl

structure Frame where
  pc : Nat
  stack : List Sym := []
  mem : Mem := .empty
  own : SymStore := .init
  retId : Nat := 0
  deriving DecidableEq

def Frame.den (e : Env) (s : Frame) : State :=
  ⟨⟨s.pc, s.stack.map (Sym.den e), s.mem.den e⟩, s.own.den e, e.replies s.retId⟩

end Tarn.TxProto

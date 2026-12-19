/- Interpret the ordered fragment of the ordinary imperative reader.
   This uses the same E, Cnd, WOp, Ap and variable numbers as Surface.Pure.
   Unsupported operations fail closed, including a non-tail join. -/
import Tarn.TxProto.Sound
import Tarn.Surface.DoArr

namespace Tarn.TxProto.IR

abbrev Vars := Trie Sym

def sym (v : Vars) : E → Option Sym
  | .var i => v.get i
  | .num n => some (.lit n)
  | .arg o => some (.arg o)
  | .value => some .value
  | .size => some .calldataSize
  | .op1 .iszero a => return .zero (← sym v a)
  | .op2 .shr (.num n) a => return .shr n (← sym v a)
  | .op2 .add a b => return .add (← sym v a) (← sym v b)
  | .op2 .sub a b => return .sub (← sym v a) (← sym v b)
  | .op2 .lt a b => return .lt (← sym v a) (← sym v b)
  | .op2 .eq a b => return .eq (← sym v a) (← sym v b)
  | .hash2 a b => return .hash (← sym v a) (← sym v b)
  | _ => none

def panic : Plan := .error36 (0x4e487b71 * 2^224) (0x11 * 2^224)

def sharedReturn (d : Nat) : Ap → Bool
  | .ret [.w (.var i)] => i == d
  | _ => false

def lower (v : Vars) (s : SymStore) : Ap → Plan
  | .ret [.w x] => match sym v x with
    | some w => .ret s (some w)
    | none => .invalid
  | .word i (.of x) rest => match sym v x with
    | some w => lower (v.put (i+1) i w) s rest
    | none => .invalid
  | .word i (.effect op xs) rest =>
    let read := fun w => lower (v.put (i+1) i w) s rest
    let write := fun t => Plan.write (lower v t rest)
    match op, xs.mapM (sym v) with
    | .caller, some [] => read .caller
    | .address, some [] => read .address
    | .sload, some [k] => read (s.load false k)
    | .tload, some [k] => read (s.load true k)
    | .sstore, some [k, w] => write (.slot s k w)
    | .tstore, some [k, w] => write (.temp s k w)
    | .log, some (d :: ts) => if ts.length ≤ 4 then write (.log s ts d) else .invalid
    | _, _ => .invalid
  | .req rev c data [] rest =>
    match sym v (if rev then c.word else c.nword) with
    | some b => .branch b (if data.isEmpty then .revert else
        if data = Surface.panicPayload 0x11 then panic else .invalid) (lower v s rest)
    | none => .invalid
  | .join c a b [false] d rest =>
    match sym v c.word with
    | some x => if sharedReturn d rest then .branch x (lower v s b) (lower v s a) else .invalid
    | none => .invalid
  | _ => .invalid

def plan (body : Ap) := lower .nil .init body

def denote (p : Plan) : Tx (List Nat) := fun cd pre =>
  p.den (fun _ => .halts) (Env.start cd pre 0)

/-- No open-world or back-edge obligations in an ordered, acyclic entry. -/
def closed : Plan → Bool
  | .ret .. | .revert | .error36 .. => true
  | .write p => closed p
  | .branch _ a b => closed a && closed b
  | _ => false

theorem ready {p : Plan} (h : closed p = true) (code tail e) : p.Ready code tail e := by
  induction p <;> simp only [closed, Bool.and_eq_true] at h <;> try contradiction
  all_goals simp_all only [Plan.Ready, Plan.Needs, ite_self]

end Tarn.TxProto.IR

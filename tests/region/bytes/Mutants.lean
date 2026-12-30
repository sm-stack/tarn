/- The entry in the order of the build with another step in one of its buffers.
   The build asks for `extSloads` first (`weights` in Tarn.toml), so `asked_same`
   has to find each buffer again over other nodes. It refuses each change.
   `make -C tests/region check` runs this file. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified
noncomputable section

private def ordered (b : DAG.Entry) (fs := askedMoves0) : Bool := orders askedMatch askedTables fs dispatch.read b

example : ordered asked = true := by decide +kernel

/-- `f` done to each buffer. -/
private def buffers (f : Grow → Lead → Out → Grow × Lead × Out) : Flow → Flow
  | .choose i a b => .choose i (buffers f a) (buffers f b)
  | .method p => .method (buffers f p)
  | .require i d p => .require i d (buffers f p)
  | .arg i j p => .arg i j (buffers f p)
  | .built b i s l o p => let (s,l,o) := f s l o; .built b i s l o (buffers f p)
  | p => p

/-- `f` done to each step. -/
private def steps (f : Grow → Grow) : Grow → Grow
  | .done n => f (.done n)
  | .read q j p => f (.read q j (steps f p))
  | .look q j p => f (.look q j (steps f p))
  | .said o j p => f (.said o j (steps f p))
  | .require i d p => f (.require i d (steps f p))
  | .fork i a b => f (.fork i (steps f a) (steps f b))
  | .write t x y p => f (.write t x y (steps f p))
  | .put x s p => f (.put x s (steps f p))
  | .peek d i n a j p => f (.peek d i n a j (steps f p))
  | .poke d i n a x p => f (.poke d i n a x (steps f p))
  | .under x s p => f (.under x s (steps f p))
  | .bytes o n l s p => f (.bytes o n l s (steps f p))
  | .raw o n s p => f (.raw o n s (steps f p))
  | .part n x y s p => f (.part n x y s (steps f p))
  | .reply full n l s p => f (.reply full n l s (steps f p))
  | .loop h a l b p => f (.loop h a l (steps f b) (steps f p))
  | .next js ys => f (.next js ys)
  | .leave js ys => f (.leave js ys)
  | .built i n w b l o p => f (.built i n w (steps f b) l o (steps f p))
  | .take l n o p => f (.take l n o (steps f p))
  | .clear s p => f (.clear s (steps f p))
  | .relay ok => f (.relay ok)

private def refused (f : Grow → Lead → Out → Grow × Lead × Out) : Bool :=
  let b : DAG.Entry := ⟨asked.nodes,buffers f asked.body⟩
  !decide (b.body = asked.body) && !ordered b

private def refusedStep (f : Grow → Grow) : Bool := refused fun s l o => (steps f s,l,o)

-- `extSloads`: another word a turn, another slot, a turn less of the count, no
-- guard on the index, and the words below the buffer.
theorem rejectWord : refusedStep (fun | .put x s p => .put (x-1) s p | p => p) = true := by decide +kernel
theorem rejectSlot : refusedStep (fun | .read (.slot x) j p => .read (.slot (x-1)) j p | p => p) = true := by decide +kernel
theorem rejectCount : refusedStep (fun | .loop h a l b p => .loop {h with count := h.i} a l b p | p => p) = true := by
  decide +kernel
theorem rejectNoGuard : refusedStep (fun | .require _ _ p => p | p => p) = true := by decide +kernel
theorem rejectLead : refused (fun s l o => (s,{l with xs := l.xs.drop 1},o)) = true := by decide +kernel
-- `digest`: the length as the offset, and the hash as another word.
theorem rejectBytes : refusedStep (fun | .raw off len s p => .raw len off s p | p => p) = true := by decide +kernel
theorem rejectHash : refused (fun s l o => (s,l,match o with | .hash j => .hash (j-1) | o => o)) = true := by
  decide +kernel
-- A return where the hash was.
theorem rejectTaker : refused (fun s l o => (s,l,match o with | .hash _ => .ret | o => o)) = true := by decide +kernel

/-- The last nodes of the arm of `extSloads`, its loop among them, stay. -/
private def shorter : List Asking.Moves → List Asking.Moves
  | f::fs => (f.dropLast ++ (f.getLast?.map fun (i,j,n) => (i,j,n/2)).toList)::fs
  | [] => []

theorem rejectUnmoved : (decide (shorter askedMoves0 = askedMoves0) || ordered asked (shorter askedMoves0)) = false := by
  decide +kernel

end
end Verified

import Tarn.Tx.LocalCall

open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel Tarn.Tx.Procedure.ArrayCall
open Tarn.Tx.Procedure.ArrayCall.Local
namespace Probe

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

-- PC 0: suspend 42 under both calls. PC 11: s[0] := 7.
-- PC 25: return all eight words. PC 32: [back, k, n, quiet].
def code : List Nat := [
  0x60,42, 0x60,4, 0x60,3, 0x60,11, 0x60,32, 0x56,
  0x5b, 0x60,7, 0x5f, 0x52, 0x60,6, 0x60,5, 0x60,25, 0x60,32, 0x56,
  0x5b, 0x50, 0x61,1,0, 0x5f, 0xf3,
  0x5b, 0x5f,
  0x5b, 0x83, 0x81, 0x10, 0x60,48, 0x57,
  0x50, 0x90, 0x91, 0x50, 0x90, 0x50, 0x56,
  0x5b, 0x60,8, 0x81, 0x06, 0x60,5, 0x1b, 0x5f, 0x90, 0x01, 0x80, 0x51,
  0x84, 0x90, 0x02, 0x82, 0x90, 0x01, 0x90, 0x52,
  0x60,1, 0x90, 0x01, 0x60,34, 0x56]

-- The bounded address i % 8 equals i in both calls.
def common : Nodes := [
  .num 8, .num 256, .num 0, .num 1, .num 5, .wvar 9,
  .op .add [9,7], .op .lt [9,2], .op .mod [9,4], .op .shl [8,12],
  .op .add [13,6], .wvar 15, .op .mul [15,1], .op .add [16,9]]

def inner : Nodes := [.wvar 0, .wvar 1, .wvar 2, .wvar 3] ++ common
def outer : Nodes := [.num 5, .num 3, .num 4, .num 6] ++ common ++
  [.op .lt [9,3], .op .mul [15,0], .op .add [19,9], .num 7]

def identity (g : Nodes) : Witness :=
  let ids := List.range g.length
  let facts := g.zipIdx.map fun (node,i) => match node with
    | .num n => Kernel.Entry.node ⟨i,.lit n,[]⟩
    | .op _ xs => .node ⟨i,.is i,xs⟩
    | _ => .node ⟨i,.is i,[]⟩
  ⟨g,ids,g,ids,facts,ids⟩

def update (n test sum : Nat) : Grow :=
  .loop ⟨9,6,test,10,n,[],[],false⟩ 5 (.bytes 0)
    (.peek 0 12 4 14 15 (.poke 0 12 4 14 sum (.next [] []))) (.done 5)

def first := update 2 11 17
def second := update 3 18 20
def headState := cut 34 [.is 9,.is 0,.is 1,.is 2,.is 3]
def spans := layout [(32,⟨2,[]⟩), (34,⟨5,[11]⟩), (41,⟨6,[]⟩),
    (48,⟨10,[12,13,14]⟩), (61,⟨7,[16,17]⟩), (69,⟨4,[10]⟩)]
  [(34,headState)] (data := some 0)
def child : Child := ⟨inner,identity inner,spans,0,8,5,32,0,[1,2],[3],first,none,[]⟩
def one : Site := ⟨child,10,11,[1,2],{},[1,2,4,9,12,15,16,17],9,[]⟩
def two : Site := ⟨child,24,25,[0,3],numbering [(0,1),(3,2),(18,11),(19,16),(20,17)],
  [0,3,4,9,12,15,19,20],9,[]⟩

def caller := layout [(0,⟨5,[]⟩), (11,⟨3,[]⟩), (16,⟨4,[]⟩), (25,⟨4,[]⟩)] (data := some 0)
def jumpOne := cut 10 [.lit 32,.lit 11,.lit 3,.lit 4,.lit 42]
def jumpTwo := cut 24 [.lit 32,.lit 25,.lit 5,.lit 6,.lit 42]
def resumeAt (pc : Nat) := cut pc [.lit 42]
def w := identity outer

theorem innerValid : Valid inner (identity inner) := upper_ok (by decide +kernel)
theorem outerValid : Valid outer w := upper_ok (by decide +kernel)
theorem words : outer.all wordy = true := by decide +kernel

end Probe

-- A concrete execution check in addition to the general Runs theorem.
#guard
  let cd : TxCall := ⟨⟨fun _ => 0,0,0,{hash := fun _ => 0}⟩,0,false,0,
    ⟨0,0,0,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,0⟩⟩
  match EVM.segment cd Probe.code 512 (EVM.start EVM.blank) with
  | some (.done (.pure xs _)) => xs == [35,6,12,18,4,5,0,0]
  | _ => false

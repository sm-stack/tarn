/- Specializations of the runtime proof for the three nonempty suffixes. -/
import Tarn.Tx.Runtime
import Tarn.Tx.Link

namespace Tarn.Tx.DAG.Runtime

/-- With immutable words after the code. The account's own code is what
    the source reads them from. -/
theorem verifiedData {a : Entry} {src code m n} (eq : src = a.runData n) (ok : Checked a code m (32*n)) (size : m = 0)
    (data : List Nat) (words : data.length = 32*n) (cd pre)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ data) :
    Runs cd pre (code ++ data) (src cd pre) := by
  subst src
  have run := ok.runs [] data size.symm words cd pre
  unfold Entry.runData
  rwa [ownData_eq words own]

/-- With the image that the entry's creations run after the code. -/
theorem verifiedImage {a : Entry} {src code m image} (eq : src = a.runWith image []) (ok : Checked a code m 0)
    (size : image.length = m) (cd pre) : Runs cd pre (code ++ image) (src cd pre) := by
  subst src
  have run := ok.runs image [] size rfl cd pre
  rwa [List.append_nil] at run

/-- With both: the image and then the immutable words. -/
theorem verifiedBoth {a : Entry} {src code m image n} (eq : src = a.runBoth image n) (ok : Checked a code m (32*n))
    (size : image.length = m) (data : List Nat) (words : data.length = 32*n) (cd pre)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ image ++ data) :
    Runs cd pre (code ++ image ++ data) (src cd pre) := by
  subst src
  have run := ok.runs image data size words cd pre
  unfold Entry.runBoth
  rwa [ownData_eq words own,List.append_assoc]

end Tarn.Tx.DAG.Runtime

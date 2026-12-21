import ExtraProofs
open Tarn.Tx.DAG
set_option maxRecDepth 16000

-- ADD → SUB in the span following SLOAD.
example : accepts accumulate.read Verified.witness Verified.cuts
    (Verified.code.set 6 0x03) = false := by decide +kernel

-- Redirect the XOR rewrite to the input, losing the storage term.
example : accepts accumulate.read
    {Verified.witness with rewrite := Verified.witness.rewrite.set 5 2}
    Verified.cuts Verified.code = false := by decide +kernel

-- Cite the calldata word twice in the ADD fact, dropping the load.
example : accepts accumulate.read
    {Verified.witness with facts := Verified.witness.facts.set 4 (.node ⟨4,.is 3,[3,3]⟩)}
    Verified.cuts Verified.code = false := by decide +kernel

-- Redirect the boundary ID to the input instead of the sum.
example : accepts accumulate.read {Verified.witness with ids := Verified.witness.ids.set 5 2}
    Verified.cuts Verified.code = false := by decide +kernel

-- Jump over the next diamond to a valid but incorrect JUMPDEST.
example : accepts (entry (diamonds 2)) Diamond2.witness Diamond2.cuts
    (Diamond2.code.set 14 50) = false := by decide +kernel

-- Rewrite the post-join store while leaving both arms intact.
example : accepts (entry (diamonds 2)) Diamond2.witness Diamond2.cuts
    (Diamond2.code.set 57 0x5d) = false := by decide +kernel

-- Drop the topic from the event following the last join.
example : accepts (entry (diamonds 2)) Diamond2.witness Diamond2.cuts
    (Diamond2.code.set 66 0xa0) = false := by decide +kernel

-- Change the loop body store, keeping the back edge intact.
example : (loopEntry increment totals).accepts Totals.witness Totals.cuts
    (Totals.code.set 18 0x5d) Totals.back = false := by decide +kernel

-- Increment the counter instead of decrementing it.
example : (loopEntry increment totals).accepts Totals.witness Totals.cuts
    (Totals.code.set (Totals.back+3) 1) Totals.back = false := by decide +kernel

-- Return only the first word after the loop.
example : (loopEntry increment totals).accepts Totals.witness Totals.cuts
    (Totals.code.set 40 32) Totals.back = false := by decide +kernel

-- Accept an out-of-capacity count.
example : accepts (entry nameWords (some false)) NameWords.witness NameWords.cuts
    (NameWords.code.set 35 5) = false := by decide +kernel

-- Replace CALLDATACOPY with CODECOPY.
example : accepts (entry echoBytes (some true)) EchoBytes.witness EchoBytes.cuts
    (EchoBytes.code.set 66 0x39) = false := by decide +kernel

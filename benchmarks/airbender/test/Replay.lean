import Main

-- Test the state predicate independently of Fiat–Shamir. Mutating a valid
-- proof would also invalidate its transcript, including for allowed states.
private def checkChain (cd : Tarn.Call) : IO Unit := do
  for (milestones, limit) in [(6, 12), (7, 11)] do
    for extra in [0:2] do
      let byte (i : Nat) :=
        if i == 116 then milestones
        else if i == 104 then limit - 1 + extra
        else if i == 108 then 1
        else cd.data i
      let changed := { cd with data := byte }
      unless @Airbender.chain ⟨changed⟩ == 1 - extra do
        throw (IO.userError "wrong chain depth boundary")
  for (offset, value) in [(116, 5), (116, 8), (112, 1), (112, 3), (111, 1)] do
    let changed := { cd with data := fun i => if i == offset then value else cd.data i }
    unless @Airbender.chain ⟨changed⟩ == 0 do
      throw (IO.userError "invalid chain state accepted")

-- Replay the exact fallback payload without padding it to ABI words.
def main : IO Unit := do
  let data ← IO.FS.readBinFile "../fixtures/proof.bin"
  let mark ← IO.FS.readBinFile "../fixtures/mark.bin"
  let call : Tarn.Call := {
    data := fun i => (data[i]?.getD 0).toNat
    size := data.size
    value := 0
    chain := { hash := Tarn.ABI.keccak256 }
  }
  checkChain call
  let .ok [a,b] := verify call | throw (IO.userError "canonical proof rejected")
  unless data.size == Airbender.proofBytes && mark.size == 64 do
    throw (IO.userError "wrong fixture length")
  for i in [0:64] do
    let word := if i < 32 then a else b
    unless (word >>> (8*(31-i%32))) % 256 == mark[i]!.toNat do
      throw (IO.userError s!"statement differs at byte {i}")
  IO.println s!"Accepted {data.size} bytes and matched all {mark.size} statement bytes"

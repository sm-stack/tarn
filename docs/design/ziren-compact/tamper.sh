#!/bin/zsh
# Run after adder verify from the Ziren directory.
set -eu
cd "$1/.adder"
entry=$(sed -n 's/^entry = "\(.*\)"/\1/p' ../Adder.toml)
module=Export
if test -s "out/$1.frames"; then module=Planned; fi
if test -s "out/$1.low"; then
cat > Mutate.lean <<LEAN
import $module
import Adder.GenArr
#eval do
  let status ← Adder.Kernel.GenArr.main $entry.kernel "$entry.kernel" ["$module"]
    ["tamper", "Refusal", "Artifact", "out/$1.hex", "out/$1.facts", "out/$1.plan", "out/$1.low", "Refusal.lean"]
  unless status == 0 do throw (IO.userError "mutant generation failed")
LEAN
else
cat > Mutate.lean <<LEAN
import $module
import Adder.Gen
#eval do
  let status ← Adder.Kernel.Gen.main $entry.kernel "$entry.kernel" ["$module"]
    ["tamper-facts", "Refusal", "Artifact", "out/$1.hex", "out/$1.ir", "out/$1.facts", "Refusal.lean"]
  unless status == 0 do throw (IO.userError "mutant generation failed")
LEAN
fi
lake env lean Mutate.lean
lake env lean Refusal.lean
grep -c '^example ' Refusal.lean

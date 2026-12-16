import Adder.Gen.GenTree
import Lean.Elab.Command

namespace Adder.Kernel.Gen

-- PUSH0 / POP pairs, then return zero bytes. Each instruction occupies
-- one table position, so the cases straddle the 512-node boundary.
run_cmd do
  let generate (pairs : Nat) (tree : Bool) := do
    let code := String.join (List.replicate pairs "5f50") ++ "5f5ff3"
    match artifact 17 (Src.ofBuild (pure [])) ⟨"program", [], "Proof"⟩ code "" "" [] tree with
    | .error e => throwError e
    | .ok text => pure text
  let subtree := "private noncomputable def tableT_sub"
  unless !(← generate 254 true).contains subtree && (← generate 255 true).contains subtree do
    throwError "unexpected instruction trie split"
  let plain ← generate 900 false
  if plain.contains subtree || plain.contains "theorem transport" then
    throwError "tree generation leaked into the default path"
  -- Four full segments and one terminal segment. The last join takes
  -- two independently composed pairs, with no linear continuation chain.
  let tree ← generate 900 true
  unless tree.contains "combine_transport0_2 cd out (combine_transport2_2 cd out k)" &&
      tree.contains "combine_transport0_4 cd _" do
    throwError "expected balanced composition of four segment proofs"
  for line in tree.splitOn "\n" do
    if (line.splitOn "(.node ").length > 513 then throwError "oversized trie literal"

end Adder.Kernel.Gen

import merklePath.src.Main

-- Keep this route in its own environment, as in the Merkle project.
run_cmd do discard <| Adder.Prelude.exportContract `TypedVerify

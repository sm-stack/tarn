import src.Main

-- Generate exactly the single-route wrapper used by the Sum project.
run_cmd do discard <| Tarn.Prelude.exportContract `TypedSum

/- What the frontend leaves in an environment for `tarn` to read: the methods
   of each table, the events and the errors. The probe of a project loads this
   file and none of the frontend, so it imports no more of Lean than the
   extensions take. It has no syntax and no elaborator. -/
import Lean.EnvExtension
import Tarn.Surface.PreludeABI

namespace Tarn.Tx
open Lean

initialize events : SimplePersistentEnvExtension (String × Name) (Array (String × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

/-- The signature of each `error!`, the definition and its selector. -/
initialize errors : SimplePersistentEnvExtension (String × Name × Name) (Array (String × Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

namespace External

-- Keep the source order for inspecting the actual generated method literals.
initialize tables : SimplePersistentEnvExtension (Name × Array Name) (Array (Name × Array Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

/-- Whether an entry has a `receive` and a `fallback`. -/
initialize doors : SimplePersistentEnvExtension (Name × Bool × Bool) (Array (Name × Bool × Bool)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

/-- In what order a hybrid table is asked: the methods of a leaf one after
    another, and at a fork those whose selector is below `pivot` or the rest. -/
inductive Search where
  | leaf (methods : Array Name)
  | fork (pivot : Nat) (low high : Search)
deriving Inhabited

/-- The entries with a hybrid table, how many methods each asks for first and
    how it finds the others. -/
initialize searches : SimplePersistentEnvExtension (Name × Nat × Search) (Array (Name × Nat × Search)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

end External
end Tarn.Tx

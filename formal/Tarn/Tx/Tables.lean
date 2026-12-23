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

end External
end Tarn.Tx

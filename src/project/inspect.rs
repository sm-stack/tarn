//! Print declarations from the same elaborated module used for verification.
use super::*;

impl Project {
    pub(super) fn inspect(&self) -> Result<()> {
        let module = self.export(&ExportPlan::Spec)?;
        let entry = self.lean_entry(module)?;
        // Follow the original entry, including user-defined route handlers.
        // Printing only the dispatcher can hide the whole method behind a name.
        let source = format!(
            r#"import {module}
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.notation false
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
set_option maxRecDepth 65536
set_option maxHeartbeats {heartbeats}
#check {entry}
#print {entry}
#print axioms {entry}
open Lean Elab Command in
run_cmd do
  for n in (← liftCoreM <| Adder.Read.reached `{entry}).drop 1 do
    if let some (.defnInfo _) := (← getEnv).find? n then
      elabCommand (← `(#print $(mkIdent (`_root_ ++ n))))
"#,
            heartbeats = self.max_heartbeats.unwrap_or(2_000_000),
        );
        write_changed("Inspect.lean", &source)?;
        let output = run_command(Command::new("lake").args(["env", "lean", "Inspect.lean"]))?;
        println!("Entry {entry}");
        for sig in self.abi(module)? {
            let types = |ps: &[adder::pack::Param]| {
                ps.iter().map(|p| p.ty.text()).collect::<Vec<_>>().join(",")
            };
            println!(
                "  0x{}  {}({}) → ({})",
                evmrun::to_hex(&deploy::selector(&sig)),
                sig.name,
                types(&sig.inputs),
                types(&sig.outputs)
            );
        }
        println!("Surface specification boundary");
        println!("  Review the entry and its helpers below against the imported Lean definitions");
        println!("  in PreludeSpec, Types, Cursor, PreludeABI, DynamicReturn and Precompiles.");
        println!(
            "  Verification targets the elaborated entry. Prelude macros generate that entry.\n"
        );
        print!("{}", String::from_utf8(output)?);
        Ok(())
    }
}

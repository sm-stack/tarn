//! Print declarations from the same elaborated module used for verification.
use super::*;

fn safety_notes(sites: &str) -> String {
    use std::fmt::Write;
    let mut report = String::from("Safety notes (unchecked & wrapping)\n");
    if sites.trim().is_empty() {
        report.push_str("  none\n");
    }
    for site in sites.lines() {
        writeln!(report, "  {site}").unwrap();
    }
    report
}

impl Project {
    pub(super) fn inspect(&self, expanded: bool) -> Result<()> {
        let module = self.export(&ExportPlan::Spec)?;
        let entry = self.lean_entry(module)?;
        // Follow the original entry, including user-defined route handlers.
        // Printing only the dispatcher can hide the whole method behind a name.
        let source = include_str!("Inspect.lean")
            .replace("@EXPLICIT@", if expanded { "false" } else { "true" })
            .replace("@MODULE@", module)
            .replace("@ENTRY@", &entry)
            .replace("@OFFSET@", &export_offset().to_string())
            .replace(
                "@HEARTBEATS@",
                &self.max_heartbeats.unwrap_or(DEFAULT_MAX_HEARTBEATS).to_string(),
            );
        write_changed("Inspect.lean", &source)?;
        let output = run_command(Command::new("lake").args(["env", "lean", "Inspect.lean"]))?;
        println!("Entry {entry}");
        for sig in self.abi(module)? {
            let types = |ps: &[tarn::pack::Param]| {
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
        println!("{}", safety_notes(&fs::read_to_string("Inspect.safety")?));
        println!("Surface specification boundary");
        println!("  Review the entry and its helpers below against the imported Lean definitions");
        println!("  in PreludeSpec, Types, Cursor, PreludeABI, DynamicReturnDef and Precompiles.");
        println!(
            "  Verification targets the elaborated entry. Prelude macros generate that entry.\n"
        );
        print!("{}", String::from_utf8(output)?);
        Ok(())
    }
}

#[test]
fn inspect_safety_lists_distinct_sites_and_explicit_none() {
    let sites = "src/Lib.lean:4:2  unchecked getElem! in f\nsrc/Lib.lean:4:8  wrapping + in f\n";
    let report = safety_notes(sites);
    assert!(report.starts_with("Safety notes (unchecked & wrapping)\n"));
    for site in sites.lines() {
        assert!(report.contains(site));
    }
    assert_eq!(
        safety_notes(""),
        "Safety notes (unchecked & wrapping)\n  none\n"
    );
}

use super::*;
use sha2::{Digest, Sha256};

impl Project {
    pub(super) fn verify(&self, runs: u64) -> Result<Vec<u8>> {
        let base = format!("out/{}", self.name);
        let has = |ext: &str| Path::new(&format!("{base}.{ext}")).is_file();
        if !has("hex") {
            self.build(false, runs, "out")?;
        }
        let code = bytes(fs::read_to_string(format!("{base}.hex"))?.trim())?;
        let len = code.len();
        if !(1..=CODE_LIMIT).contains(&len) {
            return Err(
                format!("invalid runtime size {len} B (EIP-170 limit {CODE_LIMIT} B)").into(),
            );
        }
        let module = self.export(&fs::read_to_string(format!("{base}.frames"))?)?;
        let threshold = self.proof_split_segments.unwrap_or(24);
        let (generator, mode, files) = match (has("wit"), has("plan"), has("low")) {
            (true, false, false) => ("Adder.Gen", "artifact", "hex ir facts wit"),
            (false, true, false) => ("Adder.Gen", "structured", "hex ir facts plan"),
            (false, true, true) => {
                let plan = fs::read_to_string(format!("{base}.plan"))?;
                let segments = plan.lines().filter(|s| s.contains(" :")).count();
                let split = segments >= threshold || len >= 4096;
                (
                    "Adder.Kernel.GenArr",
                    if split { "modules" } else { "structured" },
                    "hex facts plan low",
                )
            }
            _ => return Err("missing or inconsistent proof files. Run adder build".into()),
        };
        let entry = &self.entry;
        let inputs = files
            .split_whitespace()
            .map(|ext| format!("\"{base}.{ext}\""))
            .collect::<Vec<_>>()
            .join(", ");
        let lib = if has("low") {
            "Adder.GenArr"
        } else {
            "Adder.Gen"
        };
        // GenArr takes a soft source-byte limit instead of an output path
        // in modules mode. It splits only at declaration boundaries.
        let output = if mode == "modules" {
            threshold
                .saturating_mul(2048)
                .clamp(8192, 65536)
                .to_string()
        } else {
            "Artifact.lean".into()
        };
        let gen = include_str!("Gen.lean")
            .replace("@MODULE@", module)
            .replace("@ENTRY@", entry)
            .replace("@LIB@", lib)
            .replace("@GEN@", generator)
            .replace("@MODE@", mode)
            .replace("@OUTPUT@", &output)
            .replace("@INPUTS@", &inputs);
        write_changed("Gen.lean", &gen)?;
        lake(&["build", &format!("+{lib}")])?;
        lake(&["env", "lean", "Gen.lean"])?;
        if mode == "modules" {
            let parts = fs::read_to_string("Artifact.modules")?;
            println!("Checking {} proof modules", parts.lines().count());
        } else if Path::new("Artifact.modules").exists() {
            fs::remove_file("Artifact.modules")?;
        }
        self.configure()?;

        let spec = fs::read_to_string(format!("{module}.spec"))?;
        let (claim, value) = spec.split_once(' ').ok_or("missing Lean statement")?;
        let (meaning, link) = match claim {
            "Runs" => ("outcome", "runs"),
            "Returns" => ("denote", "returns"),
            _ => return Err("unknown Lean statement".into()),
        };
        let lemma = if has("wit") { "returns" } else { link };
        let hex = evmrun::to_hex(&code);
        let statements = format!(
            r#"import Artifact

-- Read the entry in src/Main.lean, Prelude, Plain and the Call and EVM semantics.
-- This model does not bound gas or physical memory. Chain supplies hashes and precompiles.
namespace Verified

@[irreducible] def code : List Nat := Adder.bytesOf {len} 0x{hex}

theorem bytecode (cd : Adder.Call) : Adder.{claim} cd code {value} := by
  have h : Adder.{claim} cd Artifact.code ({entry}.kernel.{meaning} cd) := Artifact.{lemma} cd
  have same : Artifact.code = code := by
    unfold Artifact.code code
    rfl
  rw [{entry}.{meaning}, same] at h
  exact h

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bytecode

-- The instruction table used in the proof must refuse both a truncated
-- runtime and one whose first opcode has been replaced by INVALID.
example : Adder.Kernel.tableOk Artifact.ctx.table Artifact.ctx.stop [] 0 0 = false := by
  decide +kernel
example : Adder.Kernel.tableOk Artifact.ctx.table Artifact.ctx.stop (0xfe :: code.tail) 0 0 = false := by
  decide +kernel

end Verified
"#
        );
        write_changed("Statements.lean", &statements)?;
        lake(&["build", "+Statements"])?;
        if bytes(fs::read_to_string(format!("{base}.hex"))?.trim())? != code {
            return Err("runtime changed during verification".into());
        }
        println!("Verified {} · {generator} ({mode})", self.name);
        println!("  ∀ cd, Adder.{claim} cd Verified.code {value}");
        println!("  Axioms [propext, Quot.sound] · 2 tamper checks passed");
        println!("  Runtime SHA-256 {:x}", Sha256::digest(&code));
        println!("  .adder/Statements.lean");
        Ok(code)
    }
}

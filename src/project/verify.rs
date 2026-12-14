use super::*;
use sha2::{Digest, Sha256};

impl Project {
    pub(super) fn verify(&self, runs: u64) -> Result<Vec<u8>> {
        self.check_proof(runs, false)
    }

    pub(super) fn check_proof(&self, runs: u64, audit: bool) -> Result<Vec<u8>> {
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
        let plan = ExportPlan::load(Path::new(&base))?;
        let module = self.export(&plan)?;
        let threshold = self.proof_split_segments.unwrap_or(24);
        let segments = if has("plan") {
            fs::read_to_string(format!("{base}.plan"))?
                .lines()
                .filter(|s| s.contains(" :"))
                .count()
        } else {
            0
        };
        let bundle = split::Bundle::load("out", &code)?;
        let rom = self.rom("out")?;
        if rom.is_some() && (bundle.is_some() || !has("low")) {
            return Err("external ROM requires a single structured array program".into());
        }
        let split = bundle.is_some() || segments >= threshold || len >= 4096;
        let (generator, mode, files) = match (has("wit"), has("plan"), has("low")) {
            (true, false, false) => ("Adder.Gen", "artifact", "hex ir facts wit"),
            (false, true, false) => ("Adder.Gen", "structured", "hex ir facts plan"),
            (false, true, true) => (
                "Adder.Kernel.GenArr",
                if split { "modules" } else { "structured" },
                "hex facts plan low",
            ),
            _ => return Err("missing or inconsistent proof files. Run adder build".into()),
        };
        let entry = &self.lean_entry(module)?;
        let inputs = files
            .split_whitespace()
            .map(|ext| format!("\"{base}.{ext}\""))
            .collect::<Vec<_>>()
            .join(", ");
        let lib = if bundle.is_some() {
            "Adder.GenBundle"
        } else if has("low") || split {
            "Adder.GenArr"
        } else {
            "Adder.Gen"
        };
        // GenArr takes a soft source-byte limit instead of an output path
        // in modules mode. It splits only at declaration boundaries.
        let limit = threshold
            .saturating_mul(2048)
            .clamp(8192, 65536)
            .to_string();
        let output = if mode == "modules" {
            &limit
        } else {
            "Artifact.lean"
        };
        // Scalar generators emit the same header and declaration boundaries.
        // Share GenArr's splitter while retaining Gen's witness/rewrite handling.
        let post = if split && !has("low") {
            format!("  Adder.Kernel.GenArr.writeModules \"Artifact\" (← IO.FS.readFile \"Artifact.lean\") {limit}")
        } else {
            String::new()
        };
        let rom_arg = rom.as_ref().map(|r| format!(
            r#" (rom := some (0x{}, Adder.Kernel.Gen.fromHex (← IO.FS.readFile "{base}.rom.hex")))"#,
            r.address()
        )).unwrap_or_default();
        let gen = include_str!("Gen.lean")
            .replace("@MODULE@", module)
            .replace("@ENTRY@", entry)
            .replace("@LIB@", lib)
            .replace("@ROM@", &rom_arg)
            .replace("@GEN@", generator)
            .replace("@MODE@", mode)
            .replace("@OUTPUT@", output)
            .replace("@SPLIT@", &post)
            .replace("@INPUTS@", &inputs);
        let gen = if let Some(b) = &bundle {
            let header = gen.split_once("#eval do").unwrap().0;
            format!("{header}#eval Adder.Kernel.Gen.bundle {entry}.kernel \"{entry}.kernel\" \"{base}\" {} {limit} \"{module}\"\n", b.lean())
        } else {
            gen
        };
        write_changed("Gen.lean", &gen)?;
        lake(&["build", &format!("+{lib}")])?;
        lake(&["env", "lean", "Gen.lean"])?;
        if split {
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
        let (pins, instance) = if let Some(r) = &rom {
            (
                format!(
                    " (pinRom : cd.chain.codeAt 0x{} = Adder.bytesOf {} 0x{})",
                    r.address(),
                    r.code.len(),
                    evmrun::to_hex(&r.code)
                ),
                "  letI : Artifact.Pins cd.chain := ⟨pinRom⟩\n".to_owned(),
            )
        } else {
            bundle.as_ref().map(split::Bundle::pins).unwrap_or_default()
        };
        let statements = format!(
            r#"import Artifact

-- Read the entry in src/Main.lean, Prelude, Plain and the Call and EVM semantics.
-- This model does not bound gas or physical memory. Chain supplies hashes and precompiles.
namespace Verified

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

@[irreducible] def code : List Nat := Adder.bytesOf {len} 0x{hex}

theorem bytecode (cd : Adder.Call){pins} : Adder.{claim} cd code {value} := by
{instance}  have h : Adder.{claim} cd Artifact.code ({entry}.kernel.{meaning} cd) := Artifact.{lemma} cd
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
        if audit
            && Path::new("Statements.lean").exists()
            && fs::read_to_string("Statements.lean")? != statements
        {
            return Err("Statements.lean differs from the generated proof. Inspect the changes and run adder verify to regenerate it".into());
        }
        write_changed("Statements.lean", &statements)?;
        lake(&["build", "+Statements"])?;
        if ExportPlan::load(Path::new(&base))? != plan {
            return Err("export plan changed during verification".into());
        }
        if self.rom("out")? != rom {
            return Err("ROM changed during verification".into());
        }
        if split::Bundle::load("out", &code)? != bundle {
            return Err("bundle changed during verification".into());
        }
        if bytes(fs::read_to_string(format!("{base}.hex"))?.trim())? != code {
            return Err("runtime changed during verification".into());
        }
        if audit {
            // Re-elaborate all checks even when Statements.olean is cached.
            lake(&["env", "lean", "Statements.lean"])?;
            // leanchecker schedules one task per argument. Replay sequentially
            // so a large split proof never accumulates every module in memory.
            let artifacts = if split {
                fs::read_to_string("Artifact.modules")?
            } else {
                "Artifact".to_owned()
            };
            for target in std::iter::once(module)
                .chain(artifacts.lines())
                .chain(["Statements"])
            {
                lake(&["env", "leanchecker", target])?;
            }
            if ExportPlan::load(Path::new(&base))? != plan {
                return Err("export plan changed during audit".into());
            }
            if self.rom("out")? != rom {
                return Err("ROM changed during verification".into());
            }
            if split::Bundle::load("out", &code)? != bundle {
                return Err("bundle changed during verification".into());
            }
            if bytes(fs::read_to_string(format!("{base}.hex"))?.trim())? != code {
                return Err("runtime changed during audit".into());
            }
            if fs::read_to_string("Statements.lean")? != statements {
                return Err("Statements.lean changed during audit".into());
            }
            return Ok(code);
        }
        if bundle.is_some() {
            println!("Verified {} · Adder.GenBundle (compositional)", self.name);
        } else {
            println!("Verified {} · {generator} ({mode})", self.name);
        }
        println!("  ∀ cd{pins}, Adder.{claim} cd Verified.code {value}");
        println!("  Axioms [propext, Quot.sound] · 2 tamper checks passed");
        println!("  Runtime SHA-256 {:x}", Sha256::digest(&code));
        println!("  .adder/Statements.lean");
        Ok(code)
    }
}

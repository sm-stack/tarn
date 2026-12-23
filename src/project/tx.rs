//! A Tx project uses an ordinary Lake package in formal/. Main defines the
//! entry, Witness is generated and Statements composes the checked segments.
use super::*;

#[derive(Clone, Copy, Default, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Fork {
    Osaka,
    #[default]
    Glamsterdam,
}

impl Fork {
    fn byte_gas(self) -> u64 {
        match self {
            Fork::Osaka => tarn::codegen::OSAKA_BYTE,
            Fork::Glamsterdam => tarn::codegen::GLAMSTERDAM_BYTE,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct TxProject {
    kind: String,
    name: String,
    entry: String,
    constructor: Option<String>,
    /// How many words of the constructor follow the code in the account.
    #[serde(default)]
    immutables: usize,
    optimizer_runs: Option<u64>,
    /// The fork whose price of a deployed byte layouts are compared by.
    #[serde(default)]
    fork: Fork,
    #[serde(default)]
    raw_entry: bool,
    /// Generate `<namespace>/Witness.lean` and `<namespace>/Creation.lean`, so
    /// that one module can import the witnesses of several projects.
    namespace: Option<String>,
}

pub(super) fn manifest() -> Result<Option<TxProject>> {
    let Some(path) = ["Tarn.toml", "tarn.toml"]
        .into_iter()
        .find(|p| Path::new(p).is_file())
    else {
        return Ok(None);
    };
    let config = fs::read_to_string(path)?;
    if !config.contains("kind") || !config.parse::<toml::Table>()?.contains_key("kind") {
        return Ok(None);
    }
    let p: TxProject = toml::from_str(&config)?;
    if p.kind != "tx"
        || !valid_name(&p.name)
        || ![Some(&p.entry), p.constructor.as_ref(), p.namespace.as_ref()]
            .into_iter()
            .flatten()
            .flat_map(|name| name.split('.'))
            .all(|s| valid_name(s) && !s.contains('-') && !s.as_bytes()[0].is_ascii_digit())
    {
        return Err("expected kind = \"tx\", a project name and Lean names of the entry and any constructor and namespace".into());
    }
    Ok(Some(p))
}

/// Build `modules` and run one step of TxProbe.lean on them, in one Lean
/// process that imports nothing of the project itself.
pub(super) fn probe(modules: &[&str], step: &str) -> Result<String> {
    let mut args = vec!["build", "+Tarn.Tx.Dispatch"];
    args.extend(modules);
    run_command(Command::new("lake").args(args))?;
    let lib = include_str!("TxProbe.lean");
    write_changed(
        ".lake/TxProbe.lean",
        &format!("{lib}\nrun_cmd liftTermElabM ({step})\n"),
    )?;
    let out = run_command(Command::new("lake").args(["env", "lean", ".lake/TxProbe.lean"]))?;
    Ok(String::from_utf8(out)?)
}

impl TxProject {
    pub(super) fn execute(self, cmd: &str, args: &[String]) -> Result<()> {
        let supplied = if cmd == "audit" {
            args.first().map(|path| audit::input(path)).transpose()?
        } else {
            None
        };
        env::set_current_dir("formal")?;
        match (cmd, args) {
            ("inspect", []) => inspect::tx("Main"),
            ("inspect", [module]) => inspect::tx(module),
            ("build", []) => self.build(self.optimizer_runs.unwrap_or(500)),
            ("build", [flag, n]) if flag == "--runs" => self.build(n.parse()?),
            ("verify", []) | ("audit", [] | [_]) => self.check(supplied, cmd == "audit", false).map(drop),
            ("export", [flag]) if flag == "--sol" => self.export(),
            _ => Err(
                "Tx commands: build [--runs N], verify, export --sol, inspect [module], audit [file|0xHEX]"
                    .into(),
            ),
        }
    }

    /// Check the proof of the bytes under `out/`, building them if there are
    /// none. Returns the probe's report and the bytes that it speaks of: the
    /// runtime and, with a constructor, the creation code before arguments.
    fn check(&self, supplied: Option<Vec<u8>>, fresh: bool, export: bool) -> Result<(String, Vec<u8>, Option<Vec<u8>>)> {
        let created = self.constructor.is_some() && !Path::new("../out/Creation.hex").exists();
        if created || !Path::new("../out/Witness.hex").exists() {
            audit::tx_main(&self.entry, self.raw_entry)?;
            self.build(self.optimizer_runs.unwrap_or(500))?;
        }
        let bytes = audit::input("../out/Witness.hex")?;
        if let Some(actual) = supplied {
            // Deployed code carries its immutable words, the build does not.
            let deployed = self.immutables > 0 && actual.len() == bytes.len() + 32 * self.immutables;
            let (code, words) = actual.split_at(if deployed { bytes.len() } else { actual.len() });
            audit::compare(code, &bytes)?;
            for (i, word) in words.chunks(32).enumerate() {
                println!("  immutable word {i} 0x{}", evmrun::to_hex(word));
            }
        }
        let creation = self.creation(&bytes)?;
        // The build puts the initcode of the entry's creations last.
        let tail = if Path::new("../out/Embedded.hex").exists() { audit::input("../out/Embedded.hex")? } else { vec![] };
        let code = bytes.strip_suffix(&tail[..]).ok_or("Witness.hex does not end in Embedded.hex")?;
        let files = [self.module("Witness"), self.module("Creation")];
        let claim = audit::Claim { code, embedded: &tail, immutables: self.immutables, creation: creation.as_ref(), files: &files, export };
        let report = audit::tx(&self.entry, self.raw_entry, claim, fresh)?;
        let init = creation.map(|c| [&c.prologue[..], &bytes].concat());
        Ok((report, bytes, init))
    }

    /// Write the ABI, the interface and the deployment library for the bytes
    /// that were just checked, never for what a file holds afterwards. After
    /// a refusal there are none, not even those of an earlier export.
    fn export(&self) -> Result<()> {
        self.remove_export()?;
        if self.raw_entry {
            return Err("export needs a tx_dispatch table. A raw_entry has no ABI to write".into());
        }
        if self.immutables > 0 && self.constructor.is_none() {
            return Err("export needs the constructor that writes the immutable words".into());
        }
        let (report, runtime, init) = self.check(None, false, true)?;
        let (abi, arguments) = interface::abi(&report, init.is_some())?;
        if runtime.len() + 32 * self.immutables > CODE_LIMIT {
            return Err(format!("the runtime exceeds the EIP-170 limit of {CODE_LIMIT} B").into());
        }
        let init = init.map_or_else(|| deploy::creation(&runtime, &[]), Ok)?;
        let words = match &arguments { interface::Arguments::Typed(args) => args.len(), interface::Arguments::Raw => 0 };
        if init.len() + 32 * words > 2 * CODE_LIMIT {
            return Err(format!("the creation code exceeds the EIP-3860 limit of {} B", 2 * CODE_LIMIT).into());
        }
        foundry::tx_emit(&self.name, Path::new("../out"), &abi, &init, &arguments)?;
        println!("Exported out/{}", foundry::tx_files(&self.name).join(", out/"));
        Ok(())
    }

    fn remove_export(&self) -> Result<()> {
        for file in foundry::tx_files(&self.name) {
            match fs::remove_file(Path::new("../out").join(file)) {
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
                _ => {}
            }
        }
        Ok(())
    }

    /// The generated module `name` as a Lean name.
    fn module(&self, name: &str) -> String {
        self.namespace.as_ref().map_or(name.into(), |ns| format!("{ns}.{name}"))
    }

    /// The namespace inside it. Without the key it is the one Statements uses.
    fn inside(&self, name: &str, plain: &str) -> String {
        self.namespace.as_ref().map_or(plain.into(), |_| self.module(name))
    }

    fn install(&self, name: &str, from: &str) -> Result<()> {
        let path = audit::module_path(&self.module(name));
        if let Some(dir) = path.parent() {
            fs::create_dir_all(dir)?;
        }
        write_changed(&path.to_string_lossy(), &fs::read_to_string(from)?)?;
        Ok(())
    }

    fn build(&self, runs: u64) -> Result<()> {
        fs::create_dir_all("../out")?;
        // An export of the bytes that this build replaces.
        self.remove_export()?;
        lake(&["build", "+Main", "+Tarn.Tx.Generate"])?;
        let script = include_str!("TxExport.lean")
            .replace("@ENTRY@", &self.entry)
            .replace("@NAMESPACE@", &self.inside("Witness", "Verified"));
        write_changed(".lake/TxExport.lean", &script)?;
        // Lean runs the optimizer between the graph and the certificate.
        let trace = run_command(
            Command::new("lake")
                .args(["env", "lean", "--run", ".lake/TxExport.lean"])
                .arg(own_exe()?)
                .args(["lean", "../out/Witness.graph", "../out", "Witness"])
                .args(["--verify-ir", "--runs", &runs.to_string()])
                .args(["--byte-gas", &self.fork.byte_gas().to_string()]),
        )?;
        fs::write("../out/Witness.trace", &trace)?;
        print!("{}", String::from_utf8(trace)?);
        self.install("Witness", "../out/Witness.lean")?;
        let tail = fs::read_to_string("../out/Embedded.hex")?;
        if tail.is_empty() {
            fs::remove_file("../out/Embedded.hex")?;
        } else {
            let code = fs::read_to_string("../out/Witness.hex")?;
            write_changed("../out/Witness.hex", &format!("{}{tail}", code.trim()))?;
        }
        write_changed("Witness.hex", &fs::read_to_string("../out/Witness.hex")?)?;
        println!("{} built out/Witness.hex", self.name);
        if let Some(name) = &self.constructor {
            self.create(name)?;
        }
        Ok(())
    }

    /// Lay out the prologue for the runtime just built. It runs once and no
    /// byte of it is deposited, so size decides. Creation.hex is what a
    /// creation transaction carries before the ABI words of the arguments.
    fn create(&self, name: &str) -> Result<()> {
        let runtime = audit::input("../out/Witness.hex")?;
        let script = include_str!("TxCreate.lean")
            .replace("@CREATE@", name)
            .replace("@NAMESPACE@", &self.inside("Creation", "Created"));
        write_changed(".lake/TxCreate.lean", &script)?;
        let trace = run_command(
            Command::new("lake")
                .args(["env", "lean", "--run", ".lake/TxCreate.lean", &runtime.len().to_string()])
                .arg(own_exe()?)
                .args(["lean", "../out/Prologue.graph", "../out", "Prologue"])
                .args(["--verify-ir", "--runs", "1", "--image", &runtime.len().to_string()]),
        )?;
        fs::write("../out/Prologue.trace", &trace)?;
        print!("{}", String::from_utf8(trace)?);
        self.install("Creation", "../out/Prologue.lean")?;
        let initcode = [audit::input("../out/Prologue.hex")?, runtime].concat();
        write_changed("../out/Creation.hex", &evmrun::to_hex(&initcode))?;
        println!("{} built out/Creation.hex", self.name);
        Ok(())
    }

    fn creation(&self, runtime: &[u8]) -> Result<Option<audit::Creation>> {
        let Some(name) = &self.constructor else { return Ok(None) };
        let initcode = audit::input("../out/Creation.hex")?;
        let prologue = initcode.strip_suffix(runtime).ok_or("Creation.hex does not end in the runtime")?;
        Ok(Some(audit::Creation { entry: name.clone(), prologue: prologue.to_vec() }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_byte_costs_what_it_does_under_glamsterdam_unless_the_manifest_names_osaka() {
        let price = |line: &str| {
            let manifest = format!("kind = \"tx\"\nname = \"a\"\nentry = \"main\"\n{line}");
            toml::from_str::<TxProject>(&manifest).map(|p| p.fork.byte_gas()).ok()
        };
        assert_eq!(price(""), Some(1530));
        assert_eq!(price("fork = \"glamsterdam\""), Some(1530));
        assert_eq!(price("fork = \"osaka\""), Some(200));
        assert_eq!(price("fork = \"prague\""), None);
    }
}

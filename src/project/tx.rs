//! A Tx project uses an ordinary Lake package in formal/. Main defines the
//! entry, Witness is generated and Statements composes the checked segments.
use super::*;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct TxProject {
    kind: String,
    name: String,
    entry: String,
    optimizer_runs: Option<u64>,
    #[serde(default)]
    raw_entry: bool,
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
        || !p
            .entry
            .split('.')
            .all(|s| valid_name(s) && !s.contains('-') && !s.as_bytes()[0].is_ascii_digit())
    {
        return Err("expected kind = \"tx\", a project name and a Lean entry name".into());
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
            ("verify", []) | ("audit", [] | [_]) => {
                if !Path::new("../out/Witness.hex").exists() {
                    audit::tx_main(&self.entry, self.raw_entry)?;
                    self.build(self.optimizer_runs.unwrap_or(500))?;
                }
                let bytes = audit::input("../out/Witness.hex")?;
                if let Some(actual) = supplied {
                    audit::compare(&actual, &bytes)?;
                }
                audit::tx(&self.entry, self.raw_entry, &bytes, cmd == "audit")
            }
            _ => Err(
                "Tx commands: build [--runs N], verify, inspect [module], audit [file|0xHEX]"
                    .into(),
            ),
        }
    }

    fn build(&self, runs: u64) -> Result<()> {
        fs::create_dir_all("../out")?;
        lake(&["build", "+Main", "+Tarn.Tx.Generate"])?;
        let script = include_str!("TxExport.lean").replace("@ENTRY@", &self.entry);
        write_changed(".lake/TxExport.lean", &script)?;
        // Lean runs the optimizer between the graph and the certificate.
        let trace = run_command(
            Command::new("lake")
                .args(["env", "lean", "--run", ".lake/TxExport.lean"])
                .arg(env::current_exe()?)
                .args(["lean", "../out/Witness.graph", "../out", "Witness"])
                .args(["--verify-ir", "--runs", &runs.to_string()]),
        )?;
        fs::write("../out/Witness.trace", &trace)?;
        print!("{}", String::from_utf8(trace)?);
        write_changed("Witness.lean", &fs::read_to_string("../out/Witness.lean")?)?;
        write_changed("Witness.hex", &fs::read_to_string("../out/Witness.hex")?)?;
        println!("{} built out/Witness.hex", self.name);
        Ok(())
    }
}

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
                let core = audit::tx_frontend(&self.entry, self.raw_entry)?;
                if !Path::new("../out/Witness.hex").exists() {
                    self.build(self.optimizer_runs.unwrap_or(500))?;
                }
                let bytes = audit::input("../out/Witness.hex")?;
                if let Some(actual) = supplied {
                    audit::compare(&actual, &bytes)?;
                }
                audit::tx(&self.entry, &bytes, cmd == "audit", &core)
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
        let export = || {
            let mut cmd = Command::new("lake");
            cmd.args(["env", "lean", "--run", ".lake/TxExport.lean"]);
            cmd
        };
        fs::write("../out/Witness.graph", run_command(&mut export())?)?;
        let trace = run_command(Command::new(env::current_exe()?).args([
            "lean",
            "../out/Witness.graph",
            "../out",
            "Witness",
            "--verify-ir",
            "--runs",
            &runs.to_string(),
        ]))?;
        fs::write("../out/Witness.trace", &trace)?;
        print!("{}", String::from_utf8(trace)?);
        run_command(export().arg("cert"))?;
        write_changed("Witness.lean", &fs::read_to_string("../out/Witness.lean")?)?;
        write_changed("Witness.hex", &fs::read_to_string("../out/Witness.hex")?)?;
        println!("{} built out/Witness.hex", self.name);
        Ok(())
    }
}

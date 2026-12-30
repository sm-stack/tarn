use super::*;

pub(super) const PIN: &str = include_str!("../../formal/lean-toolchain");

impl Project {
    pub(super) fn ensure_formal(&self) -> Result<()> {
        let dir = self.formal(Path::new(".."))?;
        if !dir.join(".lake/build").try_exists()? {
            println!("Building Tarn library in {}", dir.display());
            // Inherit the caller's LEAN_NUM_THREADS and the library's toolchain.
            run_command(lake_command().current_dir(dir).arg("build"))?;
        }
        Ok(())
    }

    // root is the directory containing Tarn.toml, including after chdir.
    pub(super) fn formal(&self, root: &Path) -> Result<PathBuf> {
        let dir = tx::library(&root.join("src")).ok_or("src/lakefile.toml has no [[require]] of tarn")?;
        Ok(dir.canonicalize().map_err(|e| format!("check the path of tarn in src/lakefile.toml ({e})"))?)
    }
}

fn library(dir: &Path) -> Result<String> {
    for file in [
        "lakefile.toml",
        "Tarn/Prelude.lean",
        "Tarn/Surface/PreludeSpec.lean",
        "lean-toolchain",
    ] {
        if !dir.join(file).is_file() {
            return Err(format!(
                "missing {}. Check the tarn dependency in src/lakefile.toml",
                dir.join(file).display()
            )
            .into());
        }
    }
    Ok(fs::read_to_string(dir.join("lean-toolchain"))?)
}

fn locate() -> Result<PathBuf> {
    if Path::new("Tarn.toml").is_file() {
        Project::parse(&fs::read_to_string("Tarn.toml")?)?.formal(Path::new("."))
    } else {
        Ok(Path::new(env!("CARGO_MANIFEST_DIR")).join("formal"))
    }
}

pub(super) fn run() -> Result<()> {
    let mut failed = false;
    let in_project = Path::new("Tarn.toml").exists();
    let release_pin = release().filter(|_| !in_project);
    let located = locate().and_then(|dir| Ok((dir.clone(), library(&dir)?)));
    // elan would fetch whatever a directory names.
    if let Ok((dir, _)) = &located {
        lakefile::toolchain(dir)?;
    }
    let (cwd, pin) = match located {
        Ok((dir, pin)) => {
            println!("  OK  Tarn library {}", dir.display());
            (dir, pin)
        }
        Err(e) => {
            if let Some((git, rev)) = release_pin {
                println!("  OK  Tarn library release pin {} ({git})", &rev[..rev.len().min(12)]);
            } else {
                failed = true;
                println!("  FAIL  Tarn library: {e}");
            }
            (env::current_dir()?, PIN.to_owned())
        }
    };
    let pin = pin.trim();
    let version = pin
        .rsplit(':')
        .next()
        .unwrap_or(pin)
        .trim_start_matches('v');
    println!("  lean-toolchain {pin}");
    let install = format!("elan toolchain install {pin} and put ~/.elan/bin first on PATH");
    for (name, fix) in [
        (
            "elan",
            "brew install elan or visit https://github.com/leanprover/elan",
        ),
        ("lean", install.as_str()),
        ("lake", install.as_str()),
        ("cargo", "install Rust via https://rustup.rs"),
        ("forge", "optional, install via https://getfoundry.sh"),
    ] {
        let info = run_command(Command::new(name).current_dir(&cwd).arg("--version"))
            .ok()
            .and_then(|b| {
                String::from_utf8_lossy(&b)
                    .lines()
                    .next()
                    .map(str::to_owned)
            });
        match info {
            Some(line)
                if name == "lean"
                    && line
                        .split_whitespace()
                        .nth(2)
                        .map(|v| v.trim_end_matches(','))
                        != Some(version) =>
            {
                failed = true;
                println!("  FAIL  {line} — expected {version}. Run {install}");
            }
            Some(line) => println!("  OK  {line}"),
            None if name == "forge" => println!("  --  forge ({fix})"),
            None => {
                failed = true;
                println!("  FAIL  {name} unavailable — {fix}");
            }
        }
    }
    let leap_bin = env::var("TARN_LEAP_KERNEL")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| "leap-kernel".to_owned());
    match Command::new(&leap_bin)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
    {
        Ok(_) => println!("  OK  leap-kernel ({leap_bin}, optional dual-kernel audit)"),
        Err(_) => println!(
            "  --  leap-kernel (optional for `tarn audit --checker leap|both`, build from https://github.com/zksecurity/leap kernel/)"
        ),
    }
    if failed {
        Err("resolve the checks above and rerun tarn doctor".into())
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_key_of_earlier_versions_is_refused_by_name() {
        for line in [
            "kernel_seconds = 30", "max_heartbeats = 30", "bounded_layout = true", "bounded_layout = false",
            "[build]\ninline = 'never'", "[build]\ninline = 'auto'",
        ] {
            let key = line.trim_start_matches("[build]\n").split(' ').next().unwrap();
            let Err(e) = Project::parse(&format!("name = 'sum'\n{line}")) else { panic!("{line}") };
            assert!(e.to_string().starts_with(&format!("{key} is no setting any more: remove the line")), "{e}");
        }
        let Err(e) = Project::parse("name = 'sum'\nkernel_minutes = 1") else { panic!() };
        assert!(e.to_string().contains("unknown field `kernel_minutes`"), "{e}");
    }

    #[test]
    fn removed_manifest_keys_are_rejected() {
        for key in ["kind", "tarn_path", "tarn_git", "tarn_rev", "raw_entry", "bench"] {
            let Err(e) = Project::parse(&format!("name = 'sum'\n{key} = 'x'")) else { panic!("{key}") };
            assert!(e.to_string().contains("unknown field"), "{e}");
        }
    }
}

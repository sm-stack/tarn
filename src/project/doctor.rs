use super::*;

pub(super) const PIN: &str = include_str!("../../formal/lean-toolchain");
const GIT_FORMAL: &str = ".tarn/.lake/packages/tarn/formal";

impl Project {
    pub(super) fn ensure_formal(&self) -> Result<()> {
        if let Some(entry) = &self.stored {
            let worker = env::var("TARN_GEN_WORKER").as_deref() == Ok("1");
            return if entry.ready(worker) { Ok(()) } else { entry.build(worker) };
        }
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
        match (&self.tarn_path, &self.tarn_git, &self.tarn_rev) {
            (Some(path), None, None) if !path.as_os_str().is_empty() => root
                .join(path)
                .join("formal")
                .canonicalize()
                .map_err(|e| format!("check tarn_path in Tarn.toml ({e})").into()),
            (None, Some(url), Some(rev)) if !url.trim().is_empty() && !rev.trim().is_empty() => {
                Ok(self.stored.as_ref().map_or_else(|| root.join(GIT_FORMAL), store::Entry::formal))
            }
            _ => Err("set either tarn_path or both tarn_git and tarn_rev in Tarn.toml".into()),
        }
    }

    pub(super) fn dependency(&self, root: &Path) -> Result<String> {
        let dir = self.formal(root)?;
        let spec = match (&self.tarn_git, &self.tarn_rev) {
            (Some(url), Some(rev)) if self.stored.is_none() => format!(
                "git = {}\nrev = {}\nsubDir = \"formal\"",
                toml::Value::String(url.clone()),
                toml::Value::String(rev.clone())
            ),
            _ => format!(
                "path = {}",
                toml::Value::String(dir.to_str().ok_or("tarn_path must be UTF-8")?.into())
            ),
        };
        Ok(format!("[[require]]\nname = \"tarn\"\n{spec}"))
    }

    // Consult Lake's own resolution, including after an interrupted update.
    fn resolved(&self, root: &Path) -> Result<bool> {
        let dir = self.formal(root)?;
        let manifest = root.join(".tarn/lake-manifest.json");
        if !dir.is_dir() || !manifest.is_file() {
            return Ok(false);
        }
        let lock: serde_json::Value = serde_json::from_slice(&fs::read(manifest)?)?;
        let Some(pkg) = lock["packages"]
            .as_array()
            .and_then(|pkgs| pkgs.iter().find(|p| p["name"] == "tarn"))
        else {
            return Ok(false);
        };
        Ok(match (&self.tarn_git, &self.tarn_rev) {
            (Some(url), Some(rev)) if self.stored.is_none() => {
                pkg["type"] == "git"
                    && pkg["url"] == *url
                    && pkg["inputRev"] == *rev
                    && pkg["subDir"] == "formal"
                    && lock["packagesDir"] == ".lake/packages"
            }
            _ => pkg["type"] == "path" && pkg["dir"].as_str() == dir.to_str(),
        })
    }

    pub(super) fn configure_library(&self) -> Result<()> {
        let root = Path::new("..");
        let dir = self.formal(root)?;
        // Bootstrap Git dependencies with the CLI pin before Lake can read theirs.
        // A checkout names the Lean that builds it, before Lake runs there.
        let pin = PIN;
        if self.tarn_git.is_none() {
            library(&dir)?;
            lakefile::toolchain(&dir)?;
        }
        if dir.is_dir() {
            lakefile::toml_only(&dir)?;
        }
        write_changed("lean-toolchain", pin)?;
        self.configure()?;
        if !self.resolved(root)? {
            // Lake would check the new revision out of what is there.
            let clone = Path::new(clone::DIR);
            if clone.symlink_metadata().is_ok() {
                clone::within(Path::new("."), clone::DIR)?;
                fs::remove_dir_all(clone)?;
            }
            lake(&["update"])?;
            if !self.resolved(root)? {
                return Err("Lake resolved a different Tarn package. Check Tarn.toml and .tarn/lake-manifest.json".into());
            }
        }
        let actual = library(&dir)?;
        if actual.trim() != pin.trim() {
            return Err(format!(
                "tarn_rev requires {}. Use a matching Tarn CLI ({}) or tarn_path",
                actual.trim(),
                pin.trim()
            )
            .into());
        }
        Ok(())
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
                "missing {}. Check tarn_path or run tarn build to fetch tarn_git",
                dir.join(file).display()
            )
            .into());
        }
    }
    Ok(fs::read_to_string(dir.join("lean-toolchain"))?)
}

fn locate() -> Result<PathBuf> {
    if tx::manifest()?.is_some() {
        let formal = Path::new("formal");
        let dir = tx::library(formal).ok_or("formal/lakefile.toml has no [[require]] of tarn")?;
        if !dir.exists() && dir.starts_with(formal.join(".lake")) {
            return Err("Git dependency unresolved. Run tarn check to fetch it".into());
        }
        Ok(dir.canonicalize().map_err(|e| format!("check the path of tarn in formal/lakefile.toml ({e})"))?)
    } else if Path::new("Tarn.toml").exists() {
        let mut project = Project::parse(&fs::read_to_string("Tarn.toml")?)?;
        if let (Some(url), Some(rev)) = (&project.tarn_git, &project.tarn_rev) {
            project.stored = store::Entry::noted(Path::new(".tarn"), url, rev)?;
        }
        if project.tarn_git.is_some() && !project.resolved(Path::new("."))? {
            return Err("Git dependency unresolved. Run tarn build to fetch tarn_rev".into());
        }
        project.formal(Path::new("."))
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
    fn git_package_lakefile() {
        let config = "name = 'sum'\nentry = 'add'\ntarn_git = 'https://example.org/tarn.git'\ntarn_rev = 'v1.2.3'";
        let p: Project = toml::from_str(config).unwrap();
        let generated = p.dependency(Path::new(".")).unwrap();
        let lake: toml::Value = toml::from_str(&generated).unwrap();
        let dep = &lake["require"][0];
        assert_eq!(dep["name"].as_str(), Some("tarn"));
        assert_eq!(dep["git"].as_str(), p.tarn_git.as_deref());
        assert_eq!(dep["rev"].as_str(), p.tarn_rev.as_deref());
        assert_eq!(dep["subDir"].as_str(), Some("formal"));
        assert!(dep.get("path").is_none());
        for bad in [
            config.replace("tarn_rev = 'v1.2.3'", ""),
            format!("{config}\ntarn_path = '.'"),
        ] {
            assert!(toml::from_str::<Project>(&bad)
                .unwrap()
                .dependency(Path::new("."))
                .is_err());
        }
    }
}

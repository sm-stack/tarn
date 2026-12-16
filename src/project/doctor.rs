use super::*;

const PIN: &str = include_str!("../../formal/lean-toolchain");
const GIT_FORMAL: &str = ".adder/.lake/packages/adder/formal";

impl Project {
    pub(super) fn ensure_formal(&self) -> Result<()> {
        let dir = self.formal(Path::new(".."))?;
        if !dir.join(".lake/build").try_exists()? {
            println!("Building Adder library in {}", dir.display());
            // Inherit the caller's LEAN_NUM_THREADS and the library's toolchain.
            run_command(Command::new("lake").current_dir(dir).arg("build"))?;
        }
        Ok(())
    }

    // root is the directory containing Adder.toml, including after chdir.
    pub(super) fn formal(&self, root: &Path) -> Result<PathBuf> {
        match (&self.adder_path, &self.adder_git, &self.adder_rev) {
            (Some(path), None, None) if !path.as_os_str().is_empty() => root
                .join(path)
                .join("formal")
                .canonicalize()
                .map_err(|e| format!("check adder_path in Adder.toml ({e})").into()),
            (None, Some(url), Some(rev)) if !url.trim().is_empty() && !rev.trim().is_empty() => {
                Ok(root.join(GIT_FORMAL))
            }
            _ => Err("set either adder_path or both adder_git and adder_rev in Adder.toml".into()),
        }
    }

    pub(super) fn dependency(&self, root: &Path) -> Result<String> {
        let dir = self.formal(root)?;
        let spec = match (&self.adder_git, &self.adder_rev) {
            (Some(url), Some(rev)) => format!(
                "git = {}\nrev = {}\nsubDir = \"formal\"",
                toml::Value::String(url.clone()),
                toml::Value::String(rev.clone())
            ),
            _ => format!(
                "path = {}",
                toml::Value::String(dir.to_str().ok_or("adder_path must be UTF-8")?.into())
            ),
        };
        Ok(format!("[[require]]\nname = \"adder\"\n{spec}"))
    }

    // Consult Lake's own resolution, including after an interrupted update.
    fn resolved(&self, root: &Path) -> Result<bool> {
        let dir = self.formal(root)?;
        let manifest = root.join(".adder/lake-manifest.json");
        if !dir.is_dir() || !manifest.is_file() {
            return Ok(false);
        }
        let lock: serde_json::Value = serde_json::from_slice(&fs::read(manifest)?)?;
        let Some(pkg) = lock["packages"]
            .as_array()
            .and_then(|pkgs| pkgs.iter().find(|p| p["name"] == "adder"))
        else {
            return Ok(false);
        };
        Ok(match (&self.adder_git, &self.adder_rev) {
            (Some(url), Some(rev)) => {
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
        let pin = if self.adder_git.is_some() {
            PIN.to_owned()
        } else {
            library(&dir)?
        };
        write_changed("lean-toolchain", &pin)?;
        self.configure()?;
        if !self.resolved(root)? {
            lake(&["update"])?;
            if !self.resolved(root)? {
                return Err("Lake resolved a different Adder package. Check Adder.toml and .adder/lake-manifest.json".into());
            }
        }
        let actual = library(&dir)?;
        if actual.trim() != pin.trim() {
            return Err(format!(
                "adder_rev requires {}. Use a matching Adder CLI ({}) or adder_path",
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
        "Adder/Prelude.lean",
        "Adder/Surface/PreludeSpec.lean",
        "lean-toolchain",
    ] {
        if !dir.join(file).is_file() {
            return Err(format!(
                "missing {}. Check adder_path or run adder build to fetch adder_git",
                dir.join(file).display()
            )
            .into());
        }
    }
    Ok(fs::read_to_string(dir.join("lean-toolchain"))?)
}

fn locate() -> Result<PathBuf> {
    if Path::new("Adder.toml").exists() {
        let project: Project = toml::from_str(&fs::read_to_string("Adder.toml")?)?;
        if project.adder_git.is_some() && !project.resolved(Path::new("."))? {
            return Err("Git dependency unresolved. Run adder build to fetch adder_rev".into());
        }
        project.formal(Path::new("."))
    } else {
        Ok(Path::new(env!("CARGO_MANIFEST_DIR")).join("formal"))
    }
}

pub(super) fn run() -> Result<()> {
    let mut failed = false;
    let (cwd, pin) = match locate().and_then(|dir| Ok((dir.clone(), library(&dir)?))) {
        Ok((dir, pin)) => {
            println!("  OK  Adder library {}", dir.display());
            (dir, pin)
        }
        Err(e) => {
            failed = true;
            println!("  FAIL  Adder library — {e}");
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
    if failed {
        Err("resolve the checks above and rerun adder doctor".into())
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn git_package_lakefile() {
        let config = "name = 'sum'\nentry = 'add'\nadder_git = 'https://example.org/adder.git'\nadder_rev = 'v1.2.3'";
        let p: Project = toml::from_str(config).unwrap();
        let generated = p.dependency(Path::new(".")).unwrap();
        let lake: toml::Value = toml::from_str(&generated).unwrap();
        let dep = &lake["require"][0];
        assert_eq!(dep["name"].as_str(), Some("adder"));
        assert_eq!(dep["git"].as_str(), p.adder_git.as_deref());
        assert_eq!(dep["rev"].as_str(), p.adder_rev.as_deref());
        assert_eq!(dep["subDir"].as_str(), Some("formal"));
        assert!(dep.get("path").is_none());
        for bad in [
            config.replace("adder_rev = 'v1.2.3'", ""),
            format!("{config}\nadder_path = '.'"),
        ] {
            assert!(toml::from_str::<Project>(&bad)
                .unwrap()
                .dependency(Path::new("."))
                .is_err());
        }
    }
}

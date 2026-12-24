use super::*;

fn expect(dir: &Path, args: &[&str], message: Option<&str>) -> Result {
    let out = Command::new(root().join("target/release/tarn"))
        .current_dir(dir)
        .args(args)
        .output()?;
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    match message {
        Some(s) => assert!(
            !out.status.success() && log.contains(s),
            "expected {s}, got {log}"
        ),
        None => assert!(out.status.success(), "{log}"),
    }
    Ok(())
}

pub fn check(project: &str) -> Result {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    if project == "broadcaster" {
        let code = hex(&read(".tarn/out/broadcaster.hex")?);
        for target in [0x20, 0x35, 0x57] {
            let mut pc = 0;
            while code.get(pc) != Some(&target) {
                let op = *code.get(pc).ok_or("missing opcode")?;
                pc += 1 + if (0x60..=0x7f).contains(&op) {
                    usize::from(op - 0x5f)
                } else {
                    0
                };
            }
            let mut bad = code.clone();
            bad[pc] ^= 1;
            let path = dir.join(format!("changed-{target:02x}.hex"));
            fs::write(&path, to_hex(&bad))?;
            expect(
                Path::new("."),
                &["audit", "-j", "2", path.to_str().unwrap()],
                Some(&format!("runtime mismatch at byte {pc} ")),
            )?;
            println!("Rejected mutation at {pc} (opcode 0x{target:02x})");
        }
        return Ok(());
    }
    let config = read("Tarn.toml")?.replacen("\"../..\"", &serde_json::to_string(root())?, 1);
    fs::write(dir.join("Tarn.toml"), config)?;
    for sub in ["src", "fixtures", ".tarn/out"] {
        copy_tree(Path::new(sub), &dir.join(sub))?;
    }
    fs::copy(".tarn/Statements.lean", dir.join(".tarn/Statements.lean"))?;
    let out = dir.join(".tarn/out");
    let manifest = out.join("bundle.json");
    let original = read(&manifest)?;
    let bundle: Value = serde_json::from_str(&original)?;
    let profile = |msg| expect(dir, &["test", "--profile"], msg);
    profile(None)?;
    let count = array(&bundle["satellites"]).len();
    assert!(count > 0);
    for i in 0..=count {
        let main = i == count;
        let name = if main {
            "ziren".to_owned()
        } else {
            format!("sat_{i}")
        };
        for field in ["bytes", "keccak256", "address"] {
            let mut bad = bundle.clone();
            let part = if main {
                &mut bad["main"]
            } else {
                &mut bad["satellites"][i]
            };
            let v = &mut part[field];
            *v = if field == "bytes" {
                json!(v.as_u64().unwrap() + 1)
            } else {
                json!("0".repeat(string(v).len()))
            };
            fs::write(&manifest, serde_json::to_vec(&bad)?)?;
            profile(Some("bundle runtime mismatch"))?;
            println!("Rejected {name} {field}");
        }
        fs::write(&manifest, &original)?;
        let path = out.join(format!("{name}.hex"));
        let code = read(&path)?;
        let mut bad = hex(&code);
        bad[0] ^= 255;
        fs::write(&path, to_hex(&bad))?;
        profile(Some(if main {
            "source or runtime changed"
        } else {
            "bundle runtime mismatch"
        }))?;
        fs::write(path, code)?;
        println!("Rejected mutated runtime {name}");
    }
    let mut empty = bundle;
    empty["satellites"] = json!([]);
    fs::write(&manifest, serde_json::to_vec(&empty)?)?;
    profile(Some("empty satellite manifest"))?;
    fs::remove_file(&manifest)?;
    profile(Some("missing bundle.json"))?;
    fs::write(manifest, original)?;
    profile(None)?;
    expect(
        dir,
        &["audit", "-j", "2", ".tarn/out/sat_0.hex"],
        Some("runtime mismatch at byte"),
    )
}

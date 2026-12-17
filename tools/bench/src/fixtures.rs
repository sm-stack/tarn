use super::*;

fn sphincs_calls(source: &str) -> Vec<Vec<u8>> {
    let mut calls = vec![];
    for test in source.split("function test_python_").skip(1) {
        let body = test.split_once('{').unwrap().1.split_once('}').unwrap().0;
        let words: Vec<_> = body.split("0x").skip(1).map(|s| hex(&s[..64])).collect();
        let sig = hex(body
            .split_once("hex\"")
            .unwrap()
            .1
            .split_once('"')
            .unwrap()
            .0);
        assert_eq!(words.len(), 4);
        assert_eq!(sig.len(), 6772);
        assert_eq!(body.contains("check("), calls.len() < 10);
        let mut call = hex("f2fd7e98");
        call.extend(words.concat());
        call.extend(word(160));
        call.extend(word(sig.len()));
        call.extend(sig);
        call.extend([0; 12]);
        calls.push(call);
    }
    assert_eq!(calls.len(), 37);
    calls
}

pub fn sphincs(up: &Path, generator: Generator) -> Result {
    let evm = up.join("evm");
    assert!(
        fs::read(evm.join("src/LeanSphincs.sol"))? == fs::read("test/LeanSphincs.sol")?,
        "upstream verifier differs"
    );
    let calls = sphincs_calls(&read(evm.join("test/LeanSphincs.t.sol"))?);
    generator.emit("test/vectors.bin", calls.concat())?;
    generator.emit("fixtures/key0_0.bin", &calls[0])?;
    generator.emit("fixtures/sum_below_layer0.bin", &calls[10])?;
    Ok(())
}

pub fn roundtrip() -> Result {
    let world = World::new(&hex(&read("mixed-returns/.adder/out/mixed.hex")?));
    let call = |sig: &str, args: &[&str], expected: &str| -> Result {
        let data = output(Command::new("cast").args(["calldata", sig]).args(args))?;
        let result = world.call(&hex(&data));
        assert_eq!(result.error, None, "{sig}");
        if sig.ends_with("()") {
            assert!(result.output.is_empty());
        } else {
            let decoded =
                output(Command::new("cast").args(["abi-decode", sig, &prefixed(&result.output)]))?;
            assert_eq!(decoded, expected, "{sig}");
        }
        Ok(())
    };
    call("next(uint256)(uint256)", &["41"], "42")?;
    call(
        "pair(uint256,uint256)(uint256,uint256)",
        &["7", "8"],
        "15\n56",
    )?;
    call("ping()()", &[], "")?;
    let digest = prefixed(&[255; 32]);
    call("equal(bytes32,bytes32)(bool)", &[&digest, &digest], "true")?;
    for n in (0..=8).chain([64]) {
        let words = format!("{:?}", (0..n).collect::<Vec<_>>());
        call("words(uint256[])(uint256[])", &[&words], &words)?;
    }
    for n in [0, 5, 31, 32, 33, 64] {
        let bytes = prefixed(&(0..n).collect::<Vec<u8>>());
        call("echo(bytes)(bytes)", &[&bytes], &bytes)?;
    }
    println!("20 cast → revm → cast cases passed");
    Ok(())
}

fn identical(a: &Path, b: &Path) -> Result {
    assert!(
        fs::read(a)? == fs::read(b)?,
        "{} and {} differ",
        a.display(),
        b.display()
    );
    Ok(())
}

fn compare_calls(
    old: &Path,
    new: &Path,
    inputs: &[(usize, Vec<u8>)],
    delta: fn(i64) -> i64,
) -> Result {
    let a = hex(&read(old)?);
    let b = hex(&read(new)?);
    println!(
        "{} → {} ({} → {} B)",
        old.display(),
        new.display(),
        a.len(),
        b.len()
    );
    let (a, b) = (World::new(&a), World::new(&b));
    for (n, data) in inputs {
        let (x, y) = (a.call(data), b.call(data));
        assert_eq!(x.error, None);
        assert_eq!(y.error, None);
        assert_eq!(x.output, y.output, "input {n}");
        let diff = y.gas as i64 - x.gas as i64;
        println!("  {n:2} {:5} → {:5} {diff:+}", x.gas, y.gas);
        assert_eq!(diff, delta(*n as i64), "input {n}");
    }
    Ok(())
}

fn legacy(name: &str) -> PathBuf {
    let base = if name.starts_with("sum") {
        "calldata"
    } else {
        "merkle"
    };
    PathBuf::from(format!("legacy/{base}/artifacts/{name}.hex"))
}

fn encode(selector: &str, words: impl IntoIterator<Item = usize>) -> Vec<u8> {
    let mut call = hex(selector);
    call.extend(words.into_iter().flat_map(word));
    call
}
pub fn compare() -> Result {
    let scratch = tempfile::tempdir()?;
    let out = scratch.path();
    let examples = root().join("examples");
    let showcase = examples.join("highlevel");
    let adder = root().join("target/release/adder");
    output(
        Command::new("lake")
            .args(["env", "lean", "--run", "Bench.lean"])
            .arg(out),
    )?;
    let runtime = |name: &str| out.join(format!("{name}.hex"));
    for name in [
        "sum",
        "sum-checked",
        "pair",
        "verify",
        "verify-checked",
        "min",
        "manual",
        "inputs",
    ] {
        let mut build = Command::new(&adder);
        build
            .arg("lean")
            .arg(out.join(format!("{name}.graph")))
            .arg(out)
            .args([name, "--turns", "16"]);
        // The pinned checked decoders predate the length * 32 → SHL rewrite.
        if name.ends_with("-checked") {
            build.args(["--simplify", "0"]);
        }
        output(&mut build)?;
        if !matches!(name, "min" | "manual" | "inputs") {
            identical(&legacy(name), &runtime(name))?;
        }
    }
    identical(&runtime("pair"), &runtime("inputs"))?;
    identical(&runtime("manual"), &runtime("min"))?;
    let sums: Vec<_> = (0..=32)
        .map(|n| (n, encode("0194db8e", [32, n].into_iter().chain(0..n))))
        .collect();
    let paths: Vec<_> = (0..=32)
        .map(|n| (n, encode("5a9a49c7", [96, 7, 9, n].into_iter().chain(0..n))))
        .collect();
    let pairs: Vec<_> = [[9, 3], [3, 9], [3, 3]]
        .into_iter()
        .enumerate()
        .map(|(i, p)| (i, encode("00000000", p)))
        .collect();
    compare_calls(&runtime("manual"), &runtime("min"), &pairs, |_| 0)?;
    for (name, inputs) in [("sum", &sums), ("verify", &paths), ("pair", &pairs)] {
        compare_calls(&legacy(name), &runtime(name), inputs, |_| 0)?;
    }
    compare_calls(
        &runtime("sum-checked"),
        &showcase.join(".adder/out/sum.hex"),
        &sums,
        |_| 62,
    )?;
    compare_calls(
        &runtime("verify-checked"),
        &showcase.join("merklePath/.adder/out/verify.hex"),
        &paths,
        // The project decoder costs 91 extra gas. Each four-sibling group
        // saves a swap, while each remaining sibling needs one extra swap.
        |n| 91 + 3 * (n % 4) - 3 * (n / 4),
    )?;
    for (sub, typed, name, inputs) in [
        ("", "sum", "sum", &sums),
        ("merklePath", "merkle", "verify", &paths),
    ] {
        let a = showcase.join(sub).join(".adder");
        let project = Path::new("typed-abi").join(typed);
        output(Command::new(&adder).current_dir(&project).arg("build"))?;
        let b = project.join(".adder");
        identical(&a.join("Export.graph"), &b.join("Export.graph"))?;
        let file = format!("out/{name}.hex");
        identical(&a.join(&file), &b.join(&file))?;
        compare_calls(&a.join(&file), &b.join(file), inputs, |_| 0)?;
    }
    let seeds = [1, 100].map(|n| (n, encode("00000000", [n])));
    let packed = [
        (0, vec![0; 4]),
        (1, encode("", [11].into_iter().chain(0..128))),
        (2, vec![255; 129 * 32]),
    ];
    for (sub, entry, baseline, source, name, inputs) in [
        (
            "combinators",
            "imperative",
            "imperative",
            PathBuf::from("Imperative.lean"),
            "combine",
            &seeds[..],
        ),
        (
            "baby",
            "BabyScalar.compute",
            "scalar",
            examples.join("swar/src/BabyScalar.lean"),
            "baby",
            &packed[..],
        ),
    ] {
        let project = out.join(baseline);
        fs::create_dir_all(project.join("src"))?;
        let mut manifest: toml::Value =
            toml::from_str(&read(showcase.join(sub).join("Adder.toml"))?)?;
        manifest["adder_path"] = toml::Value::String(root().display().to_string());
        manifest["entry"] = toml::Value::String(entry.into());
        fs::write(project.join("Adder.toml"), toml::to_string(&manifest)?)?;
        fs::copy(source, project.join("src/Main.lean"))?;
        output(Command::new(&adder).current_dir(&project).arg("build"))?;
        identical(
            &project.join(".adder/Export.graph"),
            &out.join(format!("{baseline}.graph")),
        )?;
        let file = format!(".adder/out/{name}.hex");
        let a = project.join(&file);
        let b = showcase.join(sub).join(file);
        identical(&a, &b)?;
        compare_calls(&a, &b, inputs, |_| 0)?;
    }
    Ok(())
}

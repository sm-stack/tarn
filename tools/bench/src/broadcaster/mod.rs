//! Storage proof corpus, Lean replay, Forge replay and Anvil receipt comparison.
mod trie;
use super::*;
use alloy_rlp::{Header, PayloadView};

fn dir() -> PathBuf {
    env::temp_dir().join("adder-bench")
}

fn upstream() -> PathBuf {
    dir().join("broadcaster-upstream")
}

fn bytes(data: &[u8]) -> Vec<u8> {
    let mut out = word(data.len()).to_vec();
    out.extend(data);
    out.resize(out.len().next_multiple_of(32), 0);
    out
}

// ABI head offsets are relative to the tuple, excluding the selector or array length.
fn tuple(mut head: Vec<[u8; 32]>, fields: impl IntoIterator<Item = (usize, Vec<u8>)>) -> Vec<u8> {
    let mut tail = vec![];
    for (idx, data) in fields {
        head[idx] = word(32 * head.len() + tail.len());
        tail.extend(data);
    }
    [head.concat(), tail].concat()
}

fn items(mut data: &[u8]) -> Option<Vec<&[u8]>> {
    match Header::decode_raw(&mut data).ok()? {
        PayloadView::List(children) if data.is_empty() => Some(children),
        _ => None,
    }
}

#[derive(Clone)]
struct Proof {
    hash: [u8; 32],
    header: Vec<u8>,
    account: [u8; 32],
    slot: [u8; 32],
    account_proof: Vec<u8>,
    storage_proof: Vec<u8>,
}

impl Proof {
    fn calldata(&self) -> Vec<u8> {
        let mut call = keccak(b"getSlotFromBlockHeader(bytes32,bytes,address,uint256,bytes,bytes)")
            [..4]
            .to_vec();
        call.extend(tuple(
            vec![
                self.hash,
                word(0),
                self.account,
                self.slot,
                word(0),
                word(0),
            ],
            [
                (1, bytes(&self.header)),
                (4, bytes(&self.account_proof)),
                (5, bytes(&self.storage_proof)),
            ],
        ));
        call
    }
    fn case(&self, name: &str, expected: Option<U256>, solidity: Option<U256>) -> Value {
        let depth = |b: &[u8]| items(b).map_or_else(|| "-".to_owned(), |v| v.len().to_string());
        let result = |v: Option<U256>| {
            v.map_or_else(|| "revert".to_owned(), |x| prefixed(&x.to_be_bytes::<32>()))
        };
        json!({
            "name": name,
            "data": prefixed(&self.calldata()),
            "expected": result(expected),
            "solidity": result(solidity),
            "depth": format!("{}/{}", depth(&self.account_proof), depth(&self.storage_proof))
        })
    }
}

fn number(v: &Value) -> U256 {
    string(v).parse().expect("quantity")
}

fn mainnet(main: &Value) -> Vec<Value> {
    let header = hex(string(&main["header"]));
    let hash = keccak(&header);
    assert_eq!(prefixed(&hash), main["hash"]);
    let nodes =
        |v: &Value| trie::proof(&array(v).iter().map(|s| hex(string(s))).collect::<Vec<_>>());
    array(&main["storageProof"])
        .iter()
        .map(|v| {
            let slot = number(&v["key"]);
            let value = Some(number(&v["value"]));
            Proof {
                hash,
                header: header.clone(),
                account: number(&main["address"]).to_be_bytes(),
                slot: slot.to_be_bytes(),
                account_proof: nodes(&main["accountProof"]),
                storage_proof: nodes(&v["proof"]),
            }
            .case(&format!("mainnet-slot-{slot}"), value, value)
        })
        .collect()
}

fn corpus(up: &Path, main: &Value) -> Result<Vec<Value>> {
    let mut cases = mainnet(main);
    let mut header = None;
    for chain in ["ethereum", "arbitrum", "taiko"] {
        let mut paths = fs::read_dir(up.join("test/payloads").join(chain))?
            .map(|e| e.map(|item| item.path()))
            .collect::<std::io::Result<Vec<_>>>()?;
        paths.sort();
        for path in paths {
            if path.extension().is_none_or(|e| e != "json")
                || path.to_string_lossy().ends_with("-info.json")
            {
                continue;
            }
            let v = load(path)?;
            let proof = Proof {
                hash: number(&v["blockHash"]).to_be_bytes(),
                header: hex(string(&v["rlpBlockHeader"])),
                account: number(&v["account"]).to_be_bytes(),
                slot: number(&v["slot"]).to_be_bytes(),
                account_proof: hex(string(&v["rlpAccountProof"])),
                storage_proof: hex(string(&v["rlpStorageProof"])),
            };
            header.get_or_insert_with(|| proof.header.clone());
            let name = format!("{chain}-{}", number(&v["blockNumber"]));
            let expected = Some(number(&v["slotValue"]));
            cases.push(proof.case(&name, expected, expected));
        }
    }
    trie::synthetic(&mut cases, &header.ok_or("missing upstream block header")?);
    assert_eq!(cases.len(), 45);
    Ok(cases)
}

pub fn vectors() -> Result {
    let cases = corpus(&upstream(), &load("mainnet.json")?)?;
    let case = |name: &str| cases.iter().find(|v| v["name"] == name).unwrap();
    assert!(
        fs::read("fixtures/mainnet-slot-2.bin")? == hex(string(&case("mainnet-slot-2")["data"])),
        "mainnet fixture differs"
    );
    fs::create_dir_all(".adder")?;
    fs::write(".adder/vectors.json", serde_json::to_vec(&cases)?)?;
    let replay = cases
        .iter()
        .map(|v| {
            format!(
                "{} {} {}",
                string(&v["name"]),
                &string(&v["data"])[2..],
                string(&v["expected"]).trim_start_matches("0x")
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(".adder/replay.txt", replay)?;
    let mut profile = String::new();
    for name in ["shallow", "embedded"] {
        let v = case(name);
        fs::write(format!(".adder/{name}.bin"), hex(string(&v["data"])))?;
        profile += &format!(
            "\n[[bench]]\nname = \"{name}\"\ncalldata_file = \"fixtures/{name}.bin\"\nreturns = [{}]\n",
            v["expected"]
        );
    }
    Ok(fs::write(".adder/profile.toml", profile)?)
}

fn forge_input(cases: &[Value]) -> Vec<u8> {
    let columns = ["data", "solidity", "expected"].map(|key| {
        let entries = cases.iter().map(|v| {
            if v[key] == "revert" {
                bytes(&[])
            } else {
                bytes(&hex(string(&v[key])))
            }
        });
        let mut array = word(cases.len()).to_vec();
        array.extend(tuple(vec![word(0); cases.len()], entries.enumerate()));
        array
    });
    tuple(vec![word(0); 3], columns.into_iter().enumerate())
}

pub fn measure() -> Result {
    let reference = load(upstream().join("out/Reference.sol/Reference.json"))?;
    let osaka = load(upstream().join("out-osaka/Reference.sol/Reference.json"))?;
    for k in ["bytecode", "deployedBytecode"] {
        let a = string(&reference[k]["object"]);
        let b = string(&osaka[k]["object"]);
        assert!(
            a[..a.len() - 106] == b[..b.len() - 106],
            "Solidity executable differs across targets"
        );
    }
    let cases = load(".adder/vectors.json")?;
    let cases = array(&cases);
    assert_eq!(cases.len(), 45);
    let forge = dir().join("broadcaster-forge");
    fs::create_dir_all(forge.join("test"))?;
    fs::copy("Compare.t.sol", forge.join("test/Compare.t.sol"))?;
    fs::write(
        forge.join("foundry.toml"),
        r#"[profile.default]
evm_version = "osaka"
fs_permissions = [{access="read",path="./"}]
"#,
    )?;
    fs::write(forge.join("vectors.bin"), forge_input(cases))?;
    let chain = chain::Chain::new(env::var("RPC").ok())?;
    let mut targets = vec![];
    for (name, artifact) in [
        ("solidity", Some(reference)),
        ("osaka", Some(osaka)),
        ("adder", None),
    ] {
        let (init, code) = if let Some(v) = artifact {
            (
                hex(string(&v["bytecode"]["object"])),
                hex(string(&v["deployedBytecode"]["object"])),
            )
        } else {
            (
                hex(&read(".adder/out/broadcaster.creation.hex")?),
                hex(&read(".adder/out/broadcaster.hex")?),
            )
        };
        let receipt = chain.create2(&init)?;
        assert!(
            chain.code(&receipt.address)? == code,
            "{name} runtime mismatch"
        );
        println!("{name} {} {}", code.len(), receipt.gas);
        fs::write(format!(".adder/{name}.runtime.hex"), to_hex(&code))?;
        if name != "osaka" {
            fs::write(forge.join(format!("{name}.bin")), &code)?;
        }
        targets.push((name, receipt.address, World::new(&code)));
    }
    let mut rows = vec![];
    for v in cases {
        let data = hex(string(&v["data"]));
        let mut row = json!({"name":v["name"],"depth":v["depth"]});
        for (name, to, world) in &targets {
            let actual = chain.call(to, &data)?;
            let want = &v[if *name == "adder" {
                "expected"
            } else {
                "solidity"
            }];
            let value = actual
                .as_deref()
                .map_or_else(|| "revert".to_owned(), prefixed);
            assert_eq!(value, *want, "{} {name}", v["name"]);
            let result = world.call(&data);
            if let Some(bytes) = &actual {
                assert_eq!(result.error, None);
                assert_eq!(&result.output, bytes);
            } else {
                assert!(result.reverted);
            }
            let exec = result.gas;
            let tx = chain.send(Some(to), &data, actual.is_none())?.gas;
            let cost = chain::calldata_cost(&data);
            assert_eq!(tx, 21000 + (10 * (cost / 4)).max(exec + cost));
            row[name] = json!({"exec":exec,"tx":tx,"actual":value});
        }
        assert_eq!(row["solidity"], row["osaka"]);
        let (s, a) = (&row["solidity"], &row["adder"]);
        let verdict = if s["actual"] == a["actual"] {
            "agree"
        } else {
            "different"
        };
        println!(
            "{} {} {} {} {} {} {verdict}",
            string(&v["name"]),
            string(&v["depth"]),
            s["exec"],
            s["tx"],
            a["exec"],
            a["tx"]
        );
        rows.push(row);
    }
    Ok(fs::write(
        ".adder/receipts.json",
        serde_json::to_vec_pretty(&rows)?,
    )?)
}

#[test]
fn mainnet_slot_encoding() {
    let base = root().join("benchmarks/broadcaster");
    let cases = mainnet(&load(base.join("mainnet.json")).unwrap());
    assert_eq!(cases.len(), 2);
    assert_eq!(cases[0]["name"], "mainnet-slot-2");
    assert!(
        hex(string(&cases[0]["data"]))
            == fs::read(base.join("fixtures/mainnet-slot-2.bin")).unwrap()
    );
}

// Fetch only the Solidity dependencies used by Reference.sol. The digest is
// the integrity pin for @eth-optimism/contracts in the upstream lockfile.
pub fn fetch() -> Result {
    let up = upstream();
    fs::create_dir_all(dir())?;
    if !up.join(".git").exists() {
        output(
            Command::new("git")
                .args([
                    "clone",
                    "https://github.com/openintentsframework/broadcaster",
                ])
                .arg(&up),
        )?;
    }
    output(Command::new("git").current_dir(&up).args([
        "checkout",
        "--detach",
        "5963b463446797461491b3262172f91e4214c11c",
    ]))?;
    output(Command::new("git").current_dir(&up).args([
        "submodule",
        "update",
        "--init",
        "--depth",
        "1",
        "lib/openzeppelin-contracts",
    ]))?;
    let archive = tempfile::NamedTempFile::new()?;
    output(
        Command::new("curl")
            .args([
                "-fsSL",
                "--retry",
                "3",
                "https://registry.npmjs.org/@eth-optimism/contracts/-/contracts-0.6.0.tgz",
                "-o",
            ])
            .arg(archive.path()),
    )?;
    let digest = sha2::Sha512::digest(fs::read(archive.path())?);
    assert_eq!(
        to_hex(&digest),
        concat!(
            "bd0d38c1f1bd90c7f5170cb714432a1f64196e04b482574a85c05e0543df3bcc",
            "eeebc2fad5523ded40d79ac3105f34ec100c4af079e8916dff828b25e3f356df"
        )
    );
    let dest = up.join("node_modules/@eth-optimism/contracts");
    fs::create_dir_all(&dest)?;
    output(
        Command::new("tar")
            .arg("-xzf")
            .arg(archive.path())
            .arg("-C")
            .arg(dest)
            .args([
                "--strip-components=1",
                "package/libraries/trie/Lib_MerkleTrie.sol",
                "package/libraries/trie/Lib_SecureMerkleTrie.sol",
                "package/libraries/rlp/Lib_RLPReader.sol",
                "package/libraries/rlp/Lib_RLPWriter.sol",
                "package/libraries/utils/Lib_BytesUtils.sol",
            ]),
    )?;
    Ok(())
}

#[test]
fn forge_replay_offsets_exclude_the_array_length() {
    let data = forge_input(&[json!({"data":"0x1234","expected":"revert","solidity":"0xff"})]);
    // The three bytes[] tails occupy 128, 128 and 96 bytes.
    let words: Vec<_> = data.chunks_exact(32).collect();
    assert_eq!(words[0], word(96));
    assert_eq!(words[1], word(224));
    assert_eq!(words[2], word(352));
    assert_eq!(words[3], word(1));
    assert_eq!(words[4], word(32));
    assert_eq!(words[5], word(2));
    assert_eq!(&words[6][..2], &[0x12, 0x34]);
    assert_eq!(words[13], word(0));
}

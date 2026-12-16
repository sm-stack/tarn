//! FIPS 204 public key expansion in the Fireblocks data-contract layout.
use super::*;
use ml_dsa::{Keypair, MlDsa44, Signer, SigningKey};
use shake::{ExtendableOutput, Shake128, Shake256, Update, XofReader};

const Q: u64 = 8_380_417;

fn ntt(row: &mut [u64; 256]) {
    let mut m = 0u8;
    for level in (0..8).rev() {
        let half = 1 << level;
        for block in row.chunks_exact_mut(2 * half) {
            m += 1;
            let z = (0..m.reverse_bits()).fold(1u64, |a, _| a * 1753 % Q);
            let (left, right) = block.split_at_mut(half);
            for (x, y) in left.iter_mut().zip(right) {
                let t = z * *y % Q;
                *y = (*x + Q - t) % Q;
                *x = (*x + t) % Q;
            }
        }
    }
}

fn pack(out: &mut Vec<u8>, row: &[u64; 256]) {
    // mload reads each word big endian, coefficient zero occupies its low lane.
    for lanes in row.chunks_exact(8) {
        for &x in lanes.iter().rev() {
            out.extend((x as u32).to_be_bytes());
        }
    }
}

fn prepared(pk: &[u8]) -> Vec<u8> {
    assert_eq!(pk.len(), 1312);
    let mut out = vec![0; 64];
    Shake256::default().chain(pk).finalize_xof().read(&mut out);
    let mut row = [0; 256];
    for poly in pk[32..].chunks_exact(320) {
        for (bytes, coeffs) in poly.chunks_exact(5).zip(row.chunks_exact_mut(4)) {
            let mut bits = [0; 8];
            bits[..5].copy_from_slice(bytes);
            for (i, x) in coeffs.iter_mut().enumerate() {
                *x = (((u64::from_le_bytes(bits) >> (10 * i)) & 1023) << 13) % Q;
            }
        }
        ntt(&mut row);
        pack(&mut out, &row);
    }
    for i in 0..4 {
        for j in 0..4 {
            let mut stream = Shake128::default()
                .chain(&pk[..32])
                .chain([j, i])
                .finalize_xof();
            for x in &mut row {
                loop {
                    let mut b = [0; 8];
                    stream.read(&mut b[..3]);
                    *x = u64::from_le_bytes(b) & 0x7fffff;
                    if *x < Q {
                        break;
                    }
                }
            }
            pack(&mut out, &row);
        }
    }
    assert_eq!(out.len(), 20544);
    out
}

fn input(pk: &str, sig: &str, msg: &str) -> Vec<u8> {
    assert_eq!(sig.len(), 4840);
    [prepared(&hex(pk)), hex(sig), hex(msg)].concat()
}

fn shard(generator: Generator, name: &str, rows: &[Vec<u8>]) -> Result {
    let mut data = Vec::new();
    for row in rows {
        data.extend(u16::try_from(row.len())?.to_be_bytes());
        data.extend(row);
    }
    generator.emit(format!("test/vectors/{name}.bin"), data)
}

fn seed_inputs() -> Vec<(String, Vec<u8>)> {
    let seed: [u8; 32] = hex(&"cafe".repeat(16)).try_into().unwrap();
    let key = SigningKey::<MlDsa44>::from_seed(&seed.into());
    let msg = hex(&"1111222233334444".repeat(4));
    let mut call = prepared(&key.verifying_key().encode());
    call.extend_from_slice(&key.sign(&msg).encode());
    call.extend(msg);
    let mut files = vec![("seed.bin".into(), call)];
    for n in [0, 69, 70, 71] {
        files.push((
            format!("zero-{n}.sig"),
            key.sign(&vec![0; n]).encode().to_vec(),
        ));
    }
    files
}

pub fn generate(up: &Path, generator: Generator) -> Result {
    assert_eq!(
        output(
            Command::new("git")
                .current_dir(up)
                .args(["rev-parse", "HEAD"])
        )?,
        "cca262b537a5ac2ee55efb427e5c61de0308e566"
    );
    let rsp = read(up.join("pythonref/assets/PQCsignKAT_Dilithium2.rsp"))?;
    let mut kats = Vec::new();
    for record in rsp.split("count = ").skip(1) {
        let fields: std::collections::HashMap<_, _> =
            record.lines().filter_map(|l| l.split_once(" = ")).collect();
        let msg = fields["msg"];
        let sig = fields["sm"]
            .strip_suffix(msg)
            .ok_or("signed message mismatch")?;
        kats.push(input(fields["pk"], sig, msg));
    }
    assert_eq!(kats.len(), 100);
    for i in [11, 43] {
        generator.emit(format!("fixtures/kat{i}.bin"), &kats[i])?;
    }
    for (i, rows) in kats.chunks_exact(25).enumerate() {
        shard(generator, &format!("kat{}", 25 * i), rows)?;
    }
    let acvp = load(up.join("tools/fixtures/acvp_data/mldsa44.json"))?;
    let vector = |v: &Value| {
        input(
            string(&v["pk"]),
            string(&v["signature"]),
            string(&v["message"]),
        )
    };
    let cases = array(&acvp["sigVer"]["pure"]);
    assert_eq!(cases.len(), 15);
    for v in cases {
        assert!(v["testPassed"] == false || !string(&v["context"]).is_empty());
    }
    shard(
        generator,
        "sigVer",
        &cases.iter().map(vector).collect::<Vec<_>>(),
    )?;
    for group in ["sigGen", "tr1"] {
        for v in array(&acvp[group]["pure"]) {
            if v["context"] == "" || v["context"].is_null() {
                generator.emit(
                    format!("test/vectors/{group}-{}.bin", v["tcId"].as_u64().unwrap()),
                    vector(v),
                )?;
            }
        }
    }
    for (name, data) in seed_inputs() {
        generator.emit(Path::new("test/vectors").join(name), data)?;
    }
    Ok(())
}

#[test]
fn deterministic_vectors_match_forge() {
    for (name, data) in seed_inputs() {
        let file = root().join("benchmarks/mldsa/test/vectors").join(&name);
        assert_eq!(sha(&data), sha(&fs::read(file).unwrap()), "{name}");
    }
}

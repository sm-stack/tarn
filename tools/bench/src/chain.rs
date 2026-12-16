//! Shared Osaka runner. Cast reads JSON from stdin, including calls larger than ARG_MAX.
use super::*;
use std::{net::TcpListener, process::Child, thread::sleep, time::Duration};

pub struct Chain {
    url: String,
    sender: String,
    node: Option<Child>,
}

impl Drop for Chain {
    fn drop(&mut self) {
        if let Some(child) = &mut self.node {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

pub struct Receipt {
    pub address: String,
    pub hash: String,
    pub gas: u64,
}

pub fn calldata_cost(data: &[u8]) -> u64 {
    data.iter().map(|b| if *b == 0 { 4 } else { 16 }).sum()
}

pub fn execution(data: &[u8], gas: u64) -> u64 {
    let cost = calldata_cost(data);
    assert!(gas > 21000 + 10 * (cost / 4), "EIP-7623 floor active");
    gas - 21000 - cost
}

pub fn fixture(digest: &str) -> Result<Vec<u8>> {
    let config: toml::Value = toml::from_str(&read("Adder.toml")?)?;
    pinned(
        config["bench"][0]["calldata_file"]
            .as_str()
            .ok_or("missing calldata_file")?,
        digest,
    )
}

pub fn creation(name: &str) -> Result<Vec<u8>> {
    let artifact = load(format!(".adder/forge-out/{name}.sol/{name}.json"))?;
    Ok(hex(string(&artifact["bytecode"]["object"])))
}

impl Chain {
    pub fn new(rpc: Option<String>) -> Result<Self> {
        let (url, node) = if let Some(url) = rpc {
            (url, None)
        } else {
            let port = TcpListener::bind("127.0.0.1:0")?.local_addr()?.port();
            let child = Command::new("anvil")
                .args([
                    "--hardfork",
                    "osaka",
                    "--host",
                    "127.0.0.1",
                    "--port",
                    &port.to_string(),
                    "--threads",
                    "2",
                    "--enable-tx-gas-limit",
                    "--silent",
                ])
                .spawn()?;
            (format!("http://127.0.0.1:{port}"), Some(child))
        };
        let mut chain = Self {
            url,
            node,
            sender: String::new(),
        };
        for _ in 0..100 {
            if let Some(child) = chain.node.as_mut() {
                if let Some(status) = child.try_wait()? {
                    return Err(format!("Anvil exited with {status}").into());
                }
            }
            if let Ok(accounts) = chain.rpc("eth_accounts", json!([])) {
                chain.sender = string(&accounts[0]).to_owned();
                assert!(string(&chain.rpc("anvil_nodeInfo", json!([]))?["hardFork"])
                    .eq_ignore_ascii_case("osaka"));
                assert!(!chain.code(&evmrun::PROXY.to_string())?.is_empty());
                return Ok(chain);
            }
            sleep(Duration::from_millis(50));
        }
        Err("Anvil did not start".into())
    }

    fn request(&self, method: &str, params: Value) -> Result<Option<Value>> {
        let out = pipe(
            Command::new("cast").args([
                "rpc",
                "--rpc-url",
                &self.url,
                "--raw",
                "--threads",
                "2",
                method,
            ]),
            &params,
        )?;
        if !out.status.success() {
            let message = String::from_utf8_lossy(&out.stderr);
            if method == "eth_call" && message.contains("execution reverted") {
                return Ok(None);
            }
            return Err(format!("{method}: {message}").into());
        }
        Ok(Some(serde_json::from_slice(&out.stdout)?))
    }

    pub fn rpc(&self, method: &str, params: Value) -> Result<Value> {
        self.request(method, params)?
            .ok_or_else(|| format!("{method} reverted").into())
    }

    pub fn code(&self, addr: &str) -> Result<Vec<u8>> {
        Ok(hex(string(
            &self.rpc("eth_getCode", json!([addr, "latest"]))?,
        )))
    }

    pub fn call(&self, to: &str, data: &[u8]) -> Result<Option<Vec<u8>>> {
        let tx = json!({"from":self.sender,"to":to,"data":prefixed(data),"gas":"0x1000000"});
        Ok(self
            .request("eth_call", json!([tx, "latest"]))?
            .map(|v| hex(string(&v))))
    }

    pub fn send(&self, to: Option<&str>, data: &[u8], revert: bool) -> Result<Receipt> {
        let mut tx = json!({"from":self.sender,"data":prefixed(data),"gas":"0x1000000"});
        if let Some(addr) = to {
            tx["to"] = json!(addr);
        }
        let hash = self.rpc("eth_sendTransaction", json!([tx]))?;
        for _ in 0..500 {
            let r = self.rpc("eth_getTransactionReceipt", json!([hash]))?;
            if !r.is_null() {
                assert_eq!(r["status"], if revert { "0x0" } else { "0x1" }, "{hash}");
                let gas = u64::from_str_radix(string(&r["gasUsed"]).trim_start_matches("0x"), 16)?;
                let address = to
                    .unwrap_or_else(|| string(&r["contractAddress"]))
                    .to_owned();
                return Ok(Receipt {
                    address,
                    hash: string(&hash).to_owned(),
                    gas,
                });
            }
            sleep(Duration::from_millis(20));
        }
        Err(format!("missing receipt {hash}").into())
    }

    pub fn create2(&self, init: &[u8]) -> Result<Receipt> {
        let addr = evmrun::create2_address(evmrun::PROXY, &[0; 32], init);
        let address = prefixed(addr.as_slice());
        assert!(
            self.code(&address)?.is_empty(),
            "already deployed at {address}"
        );
        let data = [&[0; 32][..], init].concat();
        let receipt = self.send(Some(&evmrun::PROXY.to_string()), &data, false)?;
        Ok(Receipt { address, ..receipt })
    }

    pub fn bundle(&self, name: &str, bundle: &Value) -> Result<Vec<(String, Receipt, Vec<u8>)>> {
        let mut modules = vec![(name.to_owned(), &bundle["main"])];
        modules.extend(
            array(&bundle["satellites"])
                .iter()
                .enumerate()
                .map(|(i, m)| (format!("sat_{i}"), m)),
        );
        let mut deployed = Vec::new();
        for (label, part) in modules.into_iter().rev() {
            let path = format!(".adder/out/{label}");
            let receipt = self.create2(&hex(&read(format!("{path}.creation.hex"))?))?;
            assert_eq!(receipt.address, format!("0x{}", string(&part["address"])));
            let code = self.code(&receipt.address)?;
            assert!(
                code == hex(&read(format!("{path}.hex"))?),
                "runtime mismatch for {label}"
            );
            assert!((1..=24576).contains(&code.len()));
            assert_eq!(code.len(), part["bytes"]);
            assert_eq!(to_hex(&keccak(&code)), part["keccak256"]);
            deployed.push((label, receipt, code));
        }
        deployed.reverse();
        Ok(deployed)
    }
}

#[test]
fn receipt_gas_excludes_the_intrinsic_cost() {
    let data = [0, 1, 0, 2];
    assert_eq!(calldata_cost(&data), 40);
    assert_eq!(execution(&data, 21_140), 100);
}

#[test]
#[should_panic(expected = "EIP-7623 floor active")]
fn floor_bound_receipts_are_not_execution_profiles() {
    execution(&[1], 21_040);
}

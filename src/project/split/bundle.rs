use super::*;

pub(in crate::project) fn clear(dir: &str, project: &str) -> Result<()> {
    let path = Path::new(dir);
    let codes = foundry::codes_file(project);
    for entry in fs::read_dir(path)? {
        let file = entry?.path();
        let name = file.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name.split('.').next() == Some(project) && name.starts_with("sat_") {
            continue;
        }
        if matches!(name, "bundle.json" | "Deploy.s.sol")
            || name == codes
            || name
                .strip_prefix("sat_")
                .and_then(|s| s.split_once('.'))
                .is_some_and(|(n, ext)| {
                    n.parse::<usize>().is_ok() && matches!(ext, "hex" | "plan" | "creation.hex")
                })
        {
            fs::remove_file(file)?
        }
    }
    Ok(())
}

impl Bundle {
    pub fn publish(&self, p: &Project, dir: &str, module: &str) -> Result<Vec<u8>> {
        if (0..self.satellites.len()).any(|i| p.name.eq_ignore_ascii_case(&format!("sat_{i}"))) {
            return Err("project name conflicts with a generated satellite filename".into());
        }
        clear(dir, &p.name)?;
        let base = Path::new(dir).join(&p.name);
        let dependencies = dependencies(&self.satellites);
        for (name, m) in self
            .satellites
            .iter()
            .enumerate()
            .map(|(i, m)| (format!("sat_{i}"), m))
            .chain([(p.name.clone(), &self.main)])
        {
            let dst = Path::new(dir).join(&name);
            write_new(dst.with_extension("hex"), to_hex(&m.code))?;
            write_new(
                dst.with_extension("creation.hex"),
                to_hex(&deploy::creation(&m.code, if name == p.name { &dependencies } else { &[] })?),
            )?;
            write_new(dst.with_extension("plan"), &m.plan)?;
        }
        spans::save(&base, module, &p.entry, &self.main.code)?;
        write_new(
            Path::new(dir).join("bundle.json"),
            serde_json::to_string_pretty(self)?,
        )?;
        Ok(self.main.code.clone())
    }

    /// Write what deploys the bundle in `out/`.
    pub fn deployable(&self, p: &Project, module: &str, signatures: &[tarn::pack::Signature]) -> Result<()> {
        p.artifacts(module, &self.main.code, signatures, &dependencies(&self.satellites))?;
        self.script(&p.name)
    }

    pub fn announce(&self, name: &str) {
        println!("Built {name} · {} B monolith → Main + {} satellites", self.monolithic_bytes, self.satellites.len());
        self.table();
    }

    /// The bytes of Main and of every satellite.
    pub fn bytes(&self) -> usize {
        self.main.code.len() + self.sizes().iter().sum::<usize>()
    }

    /// The bytes of each satellite.
    pub fn sizes(&self) -> Vec<usize> {
        self.satellites.iter().map(|m| m.code.len()).collect()
    }

    pub fn main(&self) -> &[u8] {
        &self.main.code
    }

    pub fn load(dir: &str, code: &[u8]) -> Result<Option<Self>> {
        let file = Path::new(dir).join("bundle.json");
        if !file.exists() {
            if Path::new(dir).join("sat_0.plan").exists()
                && !Path::new(dir).join("sat_0.frames").exists()
            {
                return Err("missing bundle.json. Run tarn build".into());
            }
            return Ok(None);
        }
        let mut bundle: Self = serde_json::from_slice(&fs::read(file)?)?;
        if bundle.satellites.is_empty() {
            return Err("empty satellite manifest".into());
        }
        bundle.main.code = code.to_vec();
        for (i, m) in bundle.satellites.iter_mut().enumerate() {
            m.code = bytes(fs::read_to_string(format!("{dir}/sat_{i}.hex"))?.trim())?;
        }
        let validate = |i: usize, m: &mut Module, pins: &[&[u8]]| -> Result<()> {
            let old = (m.bytes, m.address.clone(), m.keccak256.clone());
            m.finish(pins)?;
            if old != (m.bytes, m.address.clone(), m.keccak256.clone()) {
                return Err(format!("bundle runtime mismatch at module {i}: size, CREATE2 address or satellite code hash changed").into());
            }
            Ok(())
        };
        for (i, m) in bundle.satellites.iter_mut().enumerate() {
            validate(i, m, &[])?;
        }
        let pins = dependencies(&bundle.satellites);
        validate(pins.len(), &mut bundle.main, &pins)?;
        Ok(Some(bundle))
    }
    fn table(&self) {
        println!("Partition · runtime bytes · proof weight · functions");
        for (name, m) in self
            .satellites
            .iter()
            .enumerate()
            .map(|(i, m)| (format!("sat_{i}"), m))
            .chain([("Main".into(), &self.main)])
        {
            println!(
                "  {name} · {} B · {} · {}",
                m.bytes,
                m.weight,
                m.functions.join(", ")
            );
        }
    }
    pub fn install(&self, world: &mut evmrun::World) -> Result<()> {
        for m in self.satellites.iter().rev() {
            world.deploy(
                create2_address(PROXY, &[0; 32], &init_code(&m.code)?),
                &m.code,
            )
        }
        Ok(())
    }
    pub fn run(&self, case: &Case) -> Result<(evmrun::Outcome, evmrun::Profile)> {
        self.run_with_entry(case, None)
    }

    pub(super) fn run_with_entry(
        &self,
        case: &Case,
        entry: Option<&str>,
    ) -> Result<(evmrun::Outcome, evmrun::Profile)> {
        let (mut world, data) = case.input(&self.main.code, None)?;
        self.install(&mut world)?;
        let (out, trace) = world.profile(&data);
        let detail = match (case.expect(&out)?, entry) {
            (Some(_), Some(name)) if out.reverted => {
                let source = fs::read_to_string("Export.source").unwrap_or_default();
                format!("\n    {name} → {}", revert::says(&out.output, &revert::errors(&source).unwrap_or_default()))
            }
            _ => String::new(),
        };
        case.settle(&world, &data, &out, &detail).map_err(|e| within(&case.name, &e.to_string()))?;
        Ok((out, trace))
    }
    pub(super) fn measure(&self, case: &Case) -> Result<u64> {
        let (mut world, data) = case.input(&self.main.code, None)?;
        self.install(&mut world)?;
        let out = world.call(&data);
        case.settle(&world, &data, &out, "").map_err(|e| within(&case.name, &e.to_string()))?;
        Ok(out.gas)
    }

    /// Keep the trial at `path` with the runtimes of this cut, which answered
    /// wrongly: the trial itself has only the object they were cut from.
    pub(super) fn failed(&self, path: &Path, error: Box<dyn std::error::Error>) -> Box<dyn std::error::Error> {
        let Some(out) = path.parent() else { return error };
        for (name, m) in [("cut.main".into(), &self.main)].into_iter()
            .chain(self.satellites.iter().enumerate().map(|(i, m)| (format!("cut.sat_{i}"), m)))
        {
            // The error itself matters more than a file that is missing.
            let _ = fs::write(out.join(format!("{name}.hex")), to_hex(&m.code));
        }
        keep::failed(out, &error.to_string());
        error
    }

    pub fn profile_deployment(&self) -> Result<()> {
        self.table();
        for warning in &self.warnings {
            println!("  warning: {warning}");
        }
        let (deploy, _) = self.deployment_gas()?;
        println!("  CREATE2 deployment execution gas {deploy}");
        Ok(())
    }

    // One transaction per CREATE2 through the deterministic proxy. The
    // proxy calldata includes the zero salt and Main's dependency pins.
    pub(super) fn deployment_gas(&self) -> Result<(u64, u64)> {
        let mut world = evmrun::World::new(&[]);
        let mut deploy = 0;
        let mut intrinsic = 0;
        let pins = dependencies(&self.satellites);
        for (i, m) in self.satellites.iter().rev().chain([&self.main]).enumerate() {
            let init = deploy::creation(&m.code, if i == pins.len() { &pins } else { &[] })?;
            let made = world.create(&[0; 32], &init)?;
            if made.code != m.code || to_hex(made.at.as_slice()) != m.address {
                return Err("CREATE2 runtime mismatch".into());
            }
            deploy += made.gas;
            intrinsic += 21_000 + 32 * 4
                + init.iter().map(|&b| if b == 0 { 4 } else { 16 }).sum::<u64>();
        }
        Ok((deploy, deploy + intrinsic))
    }
    /// Main and then each satellite: its address and the name of its files.
    pub fn contracts(&self, project: &str) -> Result<Vec<(evmrun::Address, String, &[u8])>> {
        let mut all = vec![(evmrun::TARGET, project.to_owned(), self.main.code.as_slice())];
        for (i, m) in self.satellites.iter().enumerate() {
            let address = create2_address(PROXY, &[0; 32], &init_code(&m.code)?);
            all.push((address, format!("sat_{i}"), m.code.as_slice()));
        }
        Ok(all)
    }

    // A PC is meaningful only in the contract executing it. Name the
    // dispatch prefix, Main's stubs and each shared frame separately. The
    // plans are those in `dir`.
    pub fn frames(&self, project: &str, dir: &Path) -> Result<Vec<evmrun::frames::Frame>> {
        let stubs: BTreeSet<_> = self
            .satellites
            .iter()
            .flat_map(|m| &m.routes)
            .flat_map(|r| {
                r.stub
                    .map(|_| (0, r.id))
                    .into_iter()
                    .chain(r.callers.iter().map(|&(i, _)| (i + 1, r.id)))
            })
            .collect();
        let mut frames = vec![];
        let modules = std::iter::once(&self.main).chain(&self.satellites);
        for (i, (m, (code, file, _))) in modules.zip(self.contracts(project)?).enumerate() {
            let plan = fs::read_to_string(dir.join(format!("{file}.plan")))?;
            let mut names = m.functions.iter();
            let first = if i == 0 {
                names.next().ok_or("missing Main")?.clone()
            } else {
                format!("{file} dispatcher")
            };
            let mut last = 0;
            frames.push(evmrun::frames::Frame { code, start: 0, name: first });
            for line in plan.lines().filter_map(|l| l.strip_prefix("FN ")) {
                let mut fields = line.split_whitespace();
                let id: usize = fields.next().ok_or("missing FN id")?.parse()?;
                let start: usize = fields.next().ok_or("missing FN entry")?.parse()?;
                if start < last || start >= m.bytes {
                    return Err("invalid frame offset".into());
                }
                last = start;
                let name = if stubs.contains(&(i, id)) {
                    format!("stub {id}")
                } else {
                    names.next().ok_or("missing frame name")?.clone()
                };
                frames.push(evmrun::frames::Frame { code, start, name });
            }
            if names.next().is_some() {
                return Err("missing frame plan".into());
            }
        }
        Ok(frames)
    }

    pub fn profile_calls(&self, trace: &evmrun::Profile) {
        for (i, m) in self.satellites.iter().enumerate() {
            let mut calls = 0;
            let mut gas = 0;
            for pc in m.routes.iter().filter_map(|r| r.stub) {
                if let Some(&(g, n)) = trace.static_calls.get(&(evmrun::TARGET, pc)) {
                    calls += n;
                    gas += g;
                }
            }
            for &(from, pc) in m.routes.iter().flat_map(|r| &r.callers) {
                let source = &self.satellites[from];
                let Ok(init) = init_code(&source.code) else { continue };
                let addr = create2_address(PROXY, &[0; 32], &init);
                if let Some(&(g, n)) = trace.static_calls.get(&(addr, pc)) {
                    calls += n;
                    gas += g;
                }
            }
            println!("  sat_{i} · {calls} STATICCALLs · {gas} gas (call overhead)");
        }
    }
    pub fn links(&self) -> Vec<serde_json::Value> {
        self.satellites.iter().map(|m| {
            // Lean encodes products as nested pairs and addresses exceed u64.
            let routes = m.routes.iter()
                .map(|r| (r.id, (r.target, (r.stub, &r.callers))))
                .collect::<Vec<_>>();
            serde_json::json!({ "address": m.address, "routes": routes })
        }).collect()
    }

    pub fn lean(&self) -> String {
        let mut modules = vec![];
        for (i, m) in self.satellites.iter().enumerate() {
            let routes = m
                .routes
                .iter()
                .map(|r| {
                    format!(
                        "({},{},{},{:?})",
                        r.id,
                        r.target,
                        r.stub.map_or("none".into(), |n| format!("some {n}")),
                        r.callers
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            modules.push(format!("⟨{i}, 0x{}, [{routes}]⟩", m.address));
        }
        format!("[{}]", modules.join(","))
    }
    pub fn runtimes(&self) -> impl Iterator<Item = (String, &[u8])> {
        self.satellites.iter().map(|m| (m.address.clone(), m.code.as_slice()))
    }

    /// What `copiesKnown` refuses in Main or a satellite, before a proof, and
    /// which functions lie there.
    pub fn unknown_copy(&self) -> Result<Option<String>> {
        let known = self.satellites.iter()
            .map(|m| <[u8; 20]>::try_from(bytes(&m.address)?).map_err(|_| "invalid satellite address".into()))
            .collect::<Result<Vec<_>>>()?;
        Ok(std::iter::once(&self.main).chain(&self.satellites).enumerate().find_map(|(i, m)| {
            let at = tarn::copies::unknown_copy(&m.code, &known)?;
            let name = i.checked_sub(1).map_or("Main".into(), |i| format!("sat_{i}"));
            Some(format!("{}, in {name} with the code of {}", tarn::copies::refusal(at), m.functions.join(", ")))
        }))
    }

    pub fn pins(&self) -> (String, String) {
        let mut binders = String::new();
        let mut fields = vec![];
        for (i, m) in self.satellites.iter().enumerate() {
            binders += &format!(
                " (pin{i} : cd.chain.codeAt 0x{} = _root_.ArtifactSat{i}.code)",
                m.address
            );
            fields.push(format!("pin{i}"));
        }
        (
            binders,
            format!(
                "  letI : _root_.Artifact.Pins cd.chain := ⟨{}⟩\n",
                fields.join(",")
            ),
        )
    }
    pub fn script(&self, name: &str) -> Result<()> {
        script(
            self.satellites
                .iter()
                .enumerate()
                .rev()
                .map(|(i, m)| (format!("sat_{i}"), m.code.as_slice()))
                .chain([(name.to_owned(), self.main.code.as_slice())]),
        )
    }
}

fn script<'a>(modules: impl IntoIterator<Item = (String, &'a [u8])>) -> Result<()> {
    let mut body = String::new();
    let mut modules = modules.into_iter().peekable();
    let mut pins = Vec::new();
    while let Some((file, code)) = modules.next() {
        let init = deploy::creation(code, if modules.peek().is_none() { &pins } else { &[] })?;
        pins.push(code);
        body += &format!(
            "        deployed = install(\"../out/{file}.creation.hex\", hex\"{}\", hex\"{}\");\n",
            to_hex(&keccak(&init)),
            to_hex(&keccak(code))
        );
    }
    let source = format!(
        r#"// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;
interface Vm {{
    function readFile(string calldata) external view returns (string memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function startBroadcast() external;
    function stopBroadcast() external;
}}
contract Deploy {{
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant proxy = 0x4e59b44847b379578588920cA78FbF26c0B4956C;
    function install(string memory path, bytes32 initHash, bytes32 runtimeHash) internal returns (address deployedAt) {{
        bytes memory init = vm.parseBytes(string.concat("0x", vm.readFile(path)));
        require(keccak256(init) == initHash, "creation bytes changed");
        deployedAt = address(uint160(uint256(keccak256(abi.encodePacked(hex"ff", proxy, bytes32(0), initHash)))));
        if (deployedAt.code.length == 0) {{
            (bool ok,) = proxy.call(abi.encodePacked(bytes32(0), init));
            require(ok, "CREATE2 failed");
        }}
        require(deployedAt.codehash == runtimeHash, "runtime changed");
    }}
    function run() public returns (address deployed) {{
        require(proxy.codehash == keccak256(hex"{}"), "missing CREATE2 proxy");
        vm.startBroadcast();
{body}        vm.stopBroadcast();
    }}
}}
"#,
        evmrun::PROXY_CODE
    );
    write_changed("../out/Deploy.s.sol", &source)?;
    write_changed(
        "foundry.toml",
        r#"[profile.default]
src = "../out"
out = "forge-out"
fs_permissions = [{ access = "read", path = "../out" }]
"#,
    )?;
    Ok(())
}

impl Project {
    pub(in crate::project) fn main_script(&self, code: &[u8], rom: Option<&Rom>) -> Result<()> {
        script(
            rom.into_iter()
                .map(|r| (format!("{}.rom", self.name), r.code.as_slice()))
                .chain([(self.name.clone(), code)]),
        )
    }

    pub(in crate::project) fn deploy(&self, runs: u64, rpc: Option<&str>) -> Result<()> {
        let code = self.verify(runs)?;
        if let Some(b) = Bundle::load("../out", &code)? {
            b.script(&self.name)?;
        } else {
            self.main_script(&code, self.rom("../out")?.as_ref())?;
        }
        let mut cmd = Command::new("forge");
        cmd.args(["script", "../out/Deploy.s.sol:Deploy", "--root", "."]);
        if let Some(url) = rpc {
            cmd.args(["--rpc-url", url, "--broadcast"]);
        }
        if !cmd.status()?.success() {
            return Err("Forge deployment failed".into());
        }
        Ok(())
    }
}

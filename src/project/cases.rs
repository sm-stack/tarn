//! The [[test]] and [[bench]] cases of a manifest: their inputs and what
//! each expects.
use super::*;
use ruint::aliases::U256;

#[derive(Clone, Deserialize)]
#[serde(untagged)]
enum Word {
    Small(u64),
    Large(String),
}

impl Word {
    fn value(&self) -> Result<U256> {
        Ok(match self {
            Self::Small(n) => U256::from(*n),
            Self::Large(s) => s.parse()?,
        })
    }
}

/// How a completed call ended.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Answer {
    reverts: bool,
    data: Vec<u8>,
}

impl std::fmt::Display for Answer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} 0x{}", if self.reverts { "revert" } else { "return" }, evmrun::to_hex(&self.data))
    }
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Case {
    pub(super) name: String,
    selector: Option<String>,
    #[serde(rename = "fn", alias = "call")]
    function: Option<String>,
    weight: Option<u64>,
    #[serde(skip)]
    benchmark: bool,
    args: Option<Vec<Word>>,
    calldata_file: Option<PathBuf>,
    #[serde(skip)]
    pub(super) calldata: Option<std::sync::Arc<[u8]>>,
    value: Option<Word>,
    #[serde(skip)]
    oracle: Option<Answer>,
    returns: Option<Vec<Word>>,
    revert: Option<String>,
    state_before: Option<toml::Value>,
    state_after: Option<toml::Value>,
}

fn words(xs: &[Word]) -> Result<Vec<u8>> {
    let mut buf = Vec::new();
    for x in xs {
        buf.extend(x.value()?.to_be_bytes::<32>());
    }
    Ok(buf)
}

pub(super) fn cause(out: &evmrun::Outcome, spans: &str) -> String {
    if !out.reverted || out.output.is_empty() {
        return String::new();
    }
    let code = evmrun::to_hex(&out.output);
    let prefix = format!("error {} ", &code[..code.len().min(8)]);
    let sites = spans
        .lines()
        .filter_map(|s| s.strip_prefix(&prefix))
        .collect::<Vec<_>>();
    match sites.as_slice() {
        [] => format!(" · revert 0x{code}"),
        [at] => format!(" · revert 0x{code} at {at}"),
        _ => format!(" · revert 0x{code} at one of {}", sites.join(", ")),
    }
}

// Read once, before entering .tarn. Trials and cache keys use the same snapshot.
fn read_calldata(root: &Path, path: &Path) -> Result<Vec<u8>> {
    if path.is_absolute() {
        return Err("expected a project-relative path inside the project".into());
    }
    let file = root.join(path).canonicalize()?;
    if !file.starts_with(root) {
        return Err("expected a project-relative path inside the project".into());
    }
    let raw = fs::read(file)?;
    let ext = path
        .extension()
        .and_then(|s| s.to_str())
        .unwrap_or_default();
    if ext.eq_ignore_ascii_case("bin") {
        return Ok(raw);
    }
    let text = raw.trim_ascii();
    let prefixed = text.starts_with(b"0x") || text.starts_with(b"0X");
    if ext.eq_ignore_ascii_case("hex") || prefixed || text.iter().all(u8::is_ascii_hexdigit) {
        let digits = if prefixed { &text[2..] } else { text };
        return hex_digits(std::str::from_utf8(digits)?);
    }
    Ok(raw)
}

impl Case {
    fn load(&mut self, root: &Path) -> Result<()> {
        for (field, state) in [
            ("state_before", &self.state_before),
            ("state_after", &self.state_after),
        ] {
            match state {
                None => {}
                Some(toml::Value::Table(t)) if t.is_empty() => {}
                Some(toml::Value::Array(a)) if a.is_empty() => {}
                _ => return Err(format!("{}: {field} must be empty in stateless mode", self.name).into()),
            }
        }
        let Some(path) = &self.calldata_file else {
            return Ok(());
        };
        if self.args.is_some() || self.selector.is_some() || self.function.is_some() {
            return Err(format!(
                "{}: calldata_file supplies the complete input and cannot be combined with args, selector, fn or call",
                self.name
            ).into());
        }
        self.calldata = Some(
            read_calldata(root, path)
                .map_err(|e| format!("{}: calldata_file {}: {e}", self.name, path.display()))?
                .into(),
        );
        Ok(())
    }

    /// What can be told of a case without the ABI, before any trial.
    fn validate(&self) -> Result<()> {
        let named = |e: Box<dyn std::error::Error>| format!("{}: {e}", self.name);
        if self.selector.is_some() && self.function.is_some() {
            return Err(format!("{}: choose either fn or selector", self.name).into());
        }
        if (self.returns.is_some() && self.revert.is_some())
            || (!self.benchmark && self.returns.is_none() && self.revert.is_none())
        {
            return Err(named("set exactly one of returns or revert".into()).into());
        }
        let field = |name: &str, e: Box<dyn std::error::Error>| format!("{}: {name} in Tarn.toml: {e}", self.name);
        self.declared().map_err(|e| field(if self.revert.is_some() { "revert" } else { "returns" }, e))?;
        words(self.args.as_deref().unwrap_or_default()).map_err(|e| field("args", e))?;
        let (_, data) = self.input(&[], None).map_err(named)?;
        if !evmrun::World::new(&[]).affords(&data) {
            return Err(field("the input", format!("{} bytes cost more than a transaction can pay", data.len()).into()).into());
        }
        Ok(())
    }

    /// What the manifest says of the answer.
    fn declared(&self) -> Result<Option<Answer>> {
        Ok(match (&self.returns, &self.revert) {
            (Some(xs), None) => Some(Answer { reverts: false, data: words(xs)? }),
            (None, Some(s)) => Some(Answer { reverts: true, data: bytes(s)? }),
            (None, None) if self.benchmark => None,
            _ => return Err("set exactly one of returns or revert".into()),
        })
    }

    pub(super) fn weight(&self) -> u64 {
        self.weight.unwrap_or(1)
    }
    pub(super) fn cost(&self, gas: u64) -> u128 {
        u128::from(gas) * u128::from(self.weight())
    }
    pub(super) fn route(&self) -> Result<(Vec<u8>, usize)> {
        if let Some(data) = &self.calldata {
            let prefix = if data.len() % 32 == 4 { 4 } else { 0 };
            return Ok((data[..prefix].to_vec(), data.len() / 32));
        }
        Ok((
            bytes(self.selector.as_deref().unwrap_or_default())?,
            self.args.as_deref().unwrap_or_default().len(),
        ))
    }
    pub(super) fn input(&self, code: &[u8], rom: Option<&Rom>) -> Result<(evmrun::World, Vec<u8>)> {
        let data = if let Some(raw) = &self.calldata {
            raw.to_vec()
        } else {
            let mut data = bytes(self.selector.as_deref().unwrap_or_default())?;
            if self.selector.is_some() && data.len() != 4 {
                return Err("expected a four-byte selector".into());
            }
            data.extend(words(self.args.as_deref().unwrap_or_default())?);
            data
        };
        let mut world = evmrun::World::new(code);
        if let Some(r) = rom {
            r.install(&mut world);
        }
        if let Some(value) = &self.value {
            let value = value.value()?;
            if value > U256::MAX >> 1 {
                return Err("value exceeds the revm test sender's balance".into());
            }
            world = world.sending(value);
        }
        Ok((world, data))
    }

    pub(super) fn expect(&self, out: &evmrun::Outcome) -> Result<()> {
        let expected = match self.declared()? {
            Some(answer) => answer,
            None => self.oracle.clone().unwrap_or_else(|| Answer { reverts: false, data: out.output.clone() }),
        };
        if out.reverted != expected.reverts
            || out.output != expected.data
            || (!out.reverted && out.error.is_some())
        {
            return Err(format!(
                "expected {expected}, got {} 0x{} ({} gas)",
                out.error.as_deref().unwrap_or("return"),
                evmrun::to_hex(&out.output),
                out.gas
            )
            .into());
        }
        Ok(())
    }

    pub(super) fn measure(
        &self,
        code: &[u8],
        spans: &str,
        rom: Option<&Rom>,
    ) -> Result<evmrun::Outcome> {
        let (world, data) = self.input(code, rom)?;
        let out = world.call(&data);
        self.expect(&out)
            .map_err(|e| format!("{e}{}", cause(&out, spans)))?;
        Ok(out)
    }

    pub(super) fn check(
        &self,
        code: &[u8],
        spans: &str,
        rom: Option<&Rom>,
        bundle: Option<&split::Bundle>,
        trace: &revert::Trace,
    ) -> Result<()> {
        let (mut world, data) = self.input(code, rom)?;
        if let Some(b) = bundle {
            b.install(&mut world)?;
        }
        let out = world.call(&data);
        let mut detail = cause(&out, spans);
        if out.reverted {
            // Only collect the instruction trace on a revert. The world
            // starts both executions from the same state.
            detail += &trace.render(&data, &out, &world.profile(&data).1);
        }
        self.expect(&out).map_err(|e| format!("{e}{detail}"))?;
        println!("  PASS  {} ({} gas){detail}", self.name, out.gas);
        Ok(())
    }

    pub(super) fn profile(
        &self,
        code: &[u8],
        spans: &str,
        rom: Option<&Rom>,
    ) -> Result<(evmrun::Outcome, evmrun::Profile)> {
        let (world, data) = self.input(code, rom)?;
        let (out, profile) = world.profile(&data);
        self.expect(&out)
            .map_err(|e| format!("{e}{}", cause(&out, spans)))?;
        Ok((out, profile))
    }
}

// ABI JSON names tuple fields separately. Selectors use canonical
// parenthesized component types, including for arrays of tuples.
fn abi_type(p: &serde_json::Value) -> Result<String> {
    let ty = p["type"].as_str().ok_or("missing ABI type")?;
    let Some(suffix) = ty.strip_prefix("tuple") else {
        return Ok(ty.into());
    };
    let fields = p["components"]
        .as_array()
        .ok_or("missing ABI tuple components")?
        .iter()
        .map(abi_type)
        .collect::<Result<Vec<_>>>()?;
    Ok(format!("({}){suffix}", fields.join(",")))
}

// Resolve against the exact JSON shape we publish. A fresh build must never
// consult an old out/*.abi.json while it is still choosing a candidate.
pub(super) fn resolve(cases: &mut [Case], abi: &[serde_json::Value]) -> Result<()> {
    for case in cases {
        let Some(name) = case.function.take() else {
            continue;
        };
        if case.selector.is_some() {
            return Err(format!("{}: choose either fn or selector", case.name).into());
        }
        let mut routes = abi
            .iter()
            .filter(|f| f["type"] == "function" && f["name"] == name);
        let f = routes
            .next()
            .ok_or_else(|| format!("{}: unknown ABI function {name}", case.name))?;
        if routes.next().is_some() {
            return Err(
                format!("{}: ambiguous ABI function {name}, use selector", case.name).into(),
            );
        }
        let args = f["inputs"]
            .as_array()
            .ok_or("invalid ABI inputs")?
            .iter()
            .map(abi_type)
            .collect::<Result<Vec<_>>>()?
            .join(",");
        case.selector = Some(evmrun::to_hex(
            &evmrun::keccak(format!("{name}({args})").as_bytes())[..4],
        ));
    }
    Ok(())
}

impl Project {
    pub(super) fn validate_cases(&mut self) -> Result<()> {
        if self.test.iter().any(|c| c.weight.is_some()) {
            return Err("weight belongs on [[bench]]".into());
        }
        let root = env::current_dir()?.canonicalize()?;
        for case in self.test.iter_mut().chain(&mut self.bench) {
            case.load(&root)?;
        }
        let mut total = 0u64;
        for case in &mut self.bench {
            case.benchmark = true;
            total = total
                .checked_add(case.weight())
                .ok_or("total benchmark weight overflow")?;
        }
        self.test.iter().chain(&self.bench).try_for_each(Case::validate)
    }

    /// In a benchmark-only project, check unlabelled inputs against
    /// Lean. The performance scorer alone only checks for a normal halt.
    pub(super) fn benchmark_tests(&self, code: &[u8]) -> Result<Vec<Case>> {
        use std::fmt::Write;
        let mut cases = self.workload("Export")?;
        let mut batch = String::new();
        let mut missing = Vec::new();
        for case in &mut cases {
            if case.returns.is_some() || case.revert.is_some() { continue; }
            let (_, data) = case.input(code, None)?;
            write!(batch, "{}", case.value.as_ref().map(Word::value).transpose()?.unwrap_or_default())?;
            for b in data { write!(batch, " {b}")?; }
            batch.push('\n');
            missing.push(case);
        }
        if !missing.is_empty() {
            let rows = self.oracle(batch)?;
            if rows.len() != missing.len() { return Err("unexpected Lean result count".into()); }
            for (case, ((status, output), calls)) in missing.into_iter().zip(rows) {
                if calls != 0 {
                    return Err(format!("{} uses a precompile. Set returns or revert for this benchmark", case.name).into());
                }
                case.oracle = Some(Answer { reverts: status == "revert", data: output });
            }
        }
        Ok(cases)
    }

    fn selected(&self) -> Vec<Case> {
        if !self.bench.is_empty() {
            return self.bench.clone();
        }
        let all_revert = self.test.iter().all(|c| c.revert.is_some());
        self.test
            .iter()
            .filter(|c| all_revert || c.revert.is_none())
            .cloned()
            .collect()
    }

    /// Every function a case names is in the ABI, one that no trial prices too.
    pub(super) fn resolve_cases(&self, module: &str) -> Result<()> {
        let mut cases = [self.test.clone(), self.bench.clone()].concat();
        if cases.iter().any(|c| c.function.is_some()) {
            resolve(&mut cases, &deploy::abi_json(&self.abi(module)?))?;
        }
        Ok(())
    }

    pub(super) fn workload(&self, module: &str) -> Result<Vec<Case>> {
        let mut cases = self.selected();
        if cases.iter().any(|c| c.function.is_some()) {
            resolve(&mut cases, &deploy::abi_json(&self.abi(module)?))?;
        }
        Ok(cases)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn calldata_formats_and_conflicts() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        for (ext, raw, expected) in [
            ("bin", b"abcd".as_slice(), b"abcd".as_slice()),
            ("hex", b" 0x00ff\n", &[0, 255]),
            ("HEX", b"abcd", &[0xab, 0xcd]),
            ("raw", b"0Xabcd", &[0xab, 0xcd]),
            ("data", b"0123", &[1, 35]),
            ("bytes", &[255, 0, 32], &[255, 0, 32]),
        ] {
            let path = format!("proof.{ext}");
            fs::write(root.join(&path), raw).unwrap();
            for table in ["test", "bench"] {
                let mut p: Project = toml::from_str(&format!(
                    "name='p'\n[[{table}]]\nname='case'\ncalldata_file='{path}'"
                ))
                .unwrap();
                let case = p.test.iter_mut().chain(&mut p.bench).next().unwrap();
                case.load(&root).unwrap();
                assert_eq!(case.input(&[], None).unwrap().1, expected);
            }
        }
        for field in ["args=[]", "selector='11223344'", "fn='f'", "call='f'"] {
            let mut case: Case =
                toml::from_str(&format!("name='case'\ncalldata_file='proof.bin'\n{field}"))
                    .unwrap();
            assert!(
                case.load(&root)
                    .unwrap_err()
                    .to_string()
                    .contains("cannot be combined")
            );
        }
        for invalid in ["0x123", "zz", "0x0x01", "0X0x01"] {
            fs::write(root.join("bad.hex"), invalid).unwrap();
            assert!(read_calldata(&root, Path::new("bad.hex")).is_err());
        }
        assert!(read_calldata(&root, &root.join("bad.hex")).is_err());
        assert!(read_calldata(&root, Path::new("..")).is_err());
    }

    #[test]
    fn a_manifest_is_refused_before_any_trial() {
        for (table, fields, why) in [
            ("test", "", "set exactly one of returns or revert"),
            ("test", "returns = []\nrevert = ''", "set exactly one of returns or revert"),
            ("bench", "returns = []\nrevert = ''", "set exactly one of returns or revert"),
            ("test", "returns = ['2x']", "case: returns in Tarn.toml: "),
            ("test", "revert = '0x123'", "case: revert in Tarn.toml: "),
            ("bench", "args = ['-1']", "case: args in Tarn.toml: "),
            ("bench", "selector = '0x1234'", "expected a four-byte selector"),
            ("bench", "selector = '0x12345678'\nfn = 'f'", "choose either fn or selector"),
            ("bench", "value = '0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff'", "sender's balance"),
        ] {
            // Arrange
            let mut p: Project = toml::from_str(&format!("name='p'\n[[{table}]]\nname='case'\n{fields}")).unwrap();

            // Act
            let error = p.validate_cases().unwrap_err();

            // Assert
            assert!(error.to_string().contains(why), "{fields}: {error}");
            assert_eq!(diag::report(&*error).1, Some(diag::Class::Config), "{fields}: {error}");
        }
        let mut bench: Project = toml::from_str("name='p'\n[[bench]]\nname='case'").unwrap();
        bench.validate_cases().unwrap();
    }

    #[test]
    fn reserved_state_fields() {
        for field in ["state_before", "state_after"] {
            for value in ["[]", "{}", "[1]", "{slot = 1}"] {
                let mut case: Case = toml::from_str(&format!("name=\"case\"\n{field}={value}")).unwrap();
                let result = case.load(Path::new("."));
                if value.len() == 2 {
                    result.unwrap();
                } else {
                    assert!(result.unwrap_err().to_string().contains(&format!("{field} must be empty in stateless mode")));
                }
            }
        }
    }

    #[test]
    fn selection_and_abi() {
        let mut p: Project = toml::from_str("name='p'\n[[test]]\nname='bad'\nrevert=''").unwrap();
        assert_eq!(p.selected().len(), 1);
        p.test
            .push(toml::from_str("name='ok'\nreturns=[]").unwrap());
        assert_eq!(p.selected().len(), 1);
        assert_eq!(p.selected()[0].name, "ok");
        p.bench
            .push(toml::from_str("name='hot'\nfn='pair'\nweight=7").unwrap());
        p.validate_cases().unwrap();
        let mut cases = p.selected();
        assert_eq!(cases.len(), 1);
        assert_eq!(cases[0].cost(10), 70);
        let sig = tarn::pack::Signature::parse("pair(uint256,uint256)(uint256,uint256)").unwrap();
        let abi = deploy::abi_json(&[sig]);
        assert!(resolve(&mut cases.clone(), &[]).is_err());
        assert!(resolve(&mut cases.clone(), &[abi[0].clone(), abi[0].clone()]).is_err());
        resolve(&mut cases, &abi).unwrap();
        assert_eq!(cases[0].route().unwrap().0, evmrun::from_hex("9280bddf"));
    }
}

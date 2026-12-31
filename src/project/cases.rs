//! The [[test]] and [[profile]] cases of a manifest: their inputs, what each
//! expects and whose fault it is when a runtime answers something else.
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
/// How a call differs from what was expected of it.
#[derive(Debug, PartialEq)]
pub(super) enum Mismatch {
    /// It ended as expected, with other bytes.
    Output { expected: Answer, got: Vec<u8>, gas: u64 },
    /// It returned in place of a revert, or reverted in place of a return.
    Status { expected: Answer, got: Vec<u8>, gas: u64 },
    /// It did neither: out of gas, a bad jump, a stack underflow.
    Halt { expected: Answer, reason: String, gas: u64 },
}

impl Mismatch {
    fn of(expected: Answer, out: &evmrun::Outcome) -> Option<Self> {
        let (got, gas) = (out.output.clone(), out.gas);
        match &out.error {
            Some(reason) if !out.reverted => Some(Self::Halt { expected, reason: reason.clone(), gas }),
            _ if out.reverted != expected.reverts => Some(Self::Status { expected, got, gas }),
            _ if got != expected.data => Some(Self::Output { expected, got, gas }),
            _ => None,
        }
    }

    /// What was expected and what came, on a line each. `says` reads the
    /// bytes of a revert.
    pub(super) fn lines(&self, says: impl Fn(&[u8]) -> String) -> [String; 2] {
        let answer = |reverts: bool, data: &[u8]| if reverts { format!("revert with {}", says(data)) } else { format!("return {}", returned(data)) };
        let (expected, got) = match self {
            Self::Output { expected, got, .. } => (expected, answer(expected.reverts, got)),
            Self::Status { expected, got, .. } => (expected, answer(!expected.reverts, got)),
            Self::Halt { expected, reason, .. } => (expected, format!("the call halted: {reason}")),
        };
        [format!("expected {}", answer(expected.reverts, &expected.data)), format!("got      {got}")]
    }

}

/// Returned words, a small one in decimal. Other bytes as they are.
fn returned(data: &[u8]) -> String {
    match data.len() {
        0 => "nothing".into(),
        n if n % 32 == 0 && n <= 32 * 16 => data.chunks(32).map(|word| backtrace::number(U256::from_be_slice(word))).collect::<Vec<_>>().join(", "),
        _ => format!("0x{}", evmrun::to_hex(data)),
    }
}

impl std::fmt::Display for Mismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (expected, how, got, gas) = match self {
            Self::Output { expected, got, gas } => {
                (expected, if expected.reverts { "execution reverted" } else { "return" }, got.as_slice(), gas)
            }
            Self::Status { expected, got, gas } => {
                (expected, if expected.reverts { "return" } else { "execution reverted" }, got.as_slice(), gas)
            }
            Self::Halt { expected, reason, gas } => (expected, reason.as_str(), &[][..], gas),
        };
        write!(f, "expected {expected}, got {how} 0x{} ({gas} gas)", evmrun::to_hex(got))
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
    /// Whether it is a [[profile]] case, which need not say what it returns.
    #[serde(skip)]
    profiled: bool,
    args: Option<Vec<Word>>,
    calldata_file: Option<PathBuf>,
    #[serde(skip)]
    pub(super) calldata: Option<std::sync::Arc<[u8]>>,
    value: Option<Word>,
    returns: Option<Vec<Word>>,
    revert: Option<String>,
}
fn words(xs: &[Word]) -> Result<Vec<u8>> {
    let mut buf = Vec::new();
    for x in xs {
        buf.extend(x.value()?.to_be_bytes::<32>());
    }
    Ok(buf)
}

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
            || (!self.profiled && self.returns.is_none() && self.revert.is_none())
        {
            return Err(named("set exactly one of returns or revert".into()).into());
        }
        let field = |name: &str, e: Box<dyn std::error::Error>| format!("{}: {name} in Tarn.toml: {e}", self.name);
        self.declared().map_err(|e| field(if self.revert.is_some() { "revert" } else { "returns" }, e))?;
        words(self.args.as_deref().unwrap_or_default()).map_err(|e| field("args", e))?;
        let (_, data) = self.input(&[]).map_err(named)?;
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
            (None, None) if self.profiled => None,
            _ => return Err("set exactly one of returns or revert".into()),
        })
    }

    pub(super) fn weight(&self) -> u64 {
        self.weight.unwrap_or(1)
    }
    /// Resolve a workload against the selected entry, including raw calldata
    /// that does not end at a word boundary. Short inputs have no selector.
    pub(super) fn method(&self, methods: &[(String, u32)]) -> Result<Option<u32>> {
        if let Some(name) = &self.function {
            let mut ids = methods.iter().filter(|(sig, _)| sig.split('(').next() == Some(name));
            let (_, id) = ids.next().ok_or_else(|| format!("{}: unknown ABI function {name}", self.name))?;
            if ids.next().is_some() {
                return Err(format!("{}: ambiguous ABI function {name}, use selector", self.name).into());
            }
            return Ok(Some(*id));
        }
        let prefix = if let Some(data) = &self.calldata {
            data.get(..4).unwrap_or_default().to_vec()
        } else {
            self.route()?.0
        };
        Ok(prefix.try_into().ok().map(u32::from_be_bytes))
    }

    pub(super) fn heat_input(&self, methods: &[(String, u32)]) -> Result<(u64, String, String)> {
        let mut case = self.clone();
        if case.function.is_some() {
            case.selector = Some(format!("{:08x}", case.method(methods)?.ok_or("missing profile selector")?));
        }
        let value = case.value.as_ref().map(Word::value).transpose()?.unwrap_or_default();
        Ok((case.weight(), value.to_string(), evmrun::to_hex(&case.input(&[])?.1)))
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
    pub(super) fn input(&self, code: &[u8]) -> Result<(evmrun::World, Vec<u8>)> {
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
        if let Some(value) = &self.value {
            let value = value.value()?;
            if value > U256::MAX >> 1 {
                return Err("value exceeds the revm test sender's balance".into());
            }
            world = world.sending(value);
        }
        Ok((world, data))
    }

    pub(super) fn expect(&self, out: &evmrun::Outcome) -> Result<Option<Mismatch>> {
        let expected = match self.declared()? {
            Some(answer) => answer,
            // A profile that declares nothing has to return, whatever it says.
            None => Answer { reverts: false, data: out.output.clone() },
        };
        Ok(Mismatch::of(expected, out))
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
    /// Bind both export stamps to the bytes the optimizer actually saw.
    /// Proof-only and deployment checks may have no loaded cases. A missing
    /// file there must stay distinct from an empty input without blocking
    /// the replay of a proof that needs no optimizer inputs.
    pub(super) fn case_inputs(&self, key: &mut cache::Key, root: &Path, limit: usize) {
        key.add(limit.to_le_bytes());
        for case in self.test.iter().chain(&self.profiled) {
            let Some(path) = &case.calldata_file else { continue };
            let data = case.calldata.clone().or_else(|| read_calldata(root, path).ok().map(Into::into));
            key.add([data.is_some() as u8]);
            if let Some(bytes) = data { key.add(bytes); }
        }
    }

    pub(super) fn validate_cases(&mut self) -> Result<()> {
        if self.test.iter().any(|c| c.weight.is_some()) {
            return Err("weight belongs on [[profile]]".into());
        }
        let root = env::current_dir()?.canonicalize()?;
        for case in self.test.iter_mut().chain(&mut self.profiled) {
            case.load(&root)?;
        }
        let mut total = 0u64;
        for case in &mut self.profiled {
            case.profiled = true;
            total = total
                .checked_add(case.weight())
                .ok_or("total [[profile]] weight overflow")?;
        }
        self.test.iter().chain(&self.profiled).try_for_each(Case::validate)
    }

    /// Named manifest calls need the table even without a Forge project.
    /// Bind just the ABI to the test stamp, without a deployment library.
    pub(super) fn write_case_abi(&self) -> Result<()> {
        if self.test.iter().any(|c| c.function.is_some()) {
            let report = inspect::interface(&self.entry, self.constructor.as_deref())?;
            let (abi, _) = interface::abi(&report, self.constructor.is_some())?;
            let file = Path::new("../out").join(&foundry::tx_files(&self.name)[0]);
            write_new(file, serde_json::to_string_pretty(&abi)? + "\n")?;
        }
        Ok(())
    }

    pub(super) fn run_cases(&self, code: &[u8]) -> Result<()> {
        let mut tests = self.test.clone();
        if tests.iter().any(|c| c.function.is_some()) {
            let file = Path::new("../out").join(&foundry::tx_files(&self.name)[0]);
            let abi: Vec<serde_json::Value> = serde_json::from_slice(&fs::read(file)?)?;
            resolve(&mut tests, &abi)?;
        }
        for case in tests {
            let (world, data) = case.input(code)?;
            let out = world.call(&data);
            if let Some(mismatch) = case.expect(&out)? {
                let [want, got] = mismatch.lines(|data| format!("0x{}", evmrun::to_hex(data)));
                return Err(format!("{}: {want}, {got}", case.name).into());
            }
            println!("  {}: passed ({} gas)", case.name, out.gas);
        }
        Ok(())
    }

    pub(super) fn selected(&self) -> Vec<Case> {
        if !self.profiled.is_empty() {
            return self.profiled.clone();
        }
        let all_revert = self.test.iter().all(|c| c.revert.is_some());
        self.test
            .iter()
            .filter(|c| all_revert || c.revert.is_none())
            .cloned()
            .collect()
    }

}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn case_fingerprints_track_file_contents_and_the_effective_split_limit() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap();
        let file = root.join("call.bin");
        for table in ["test", "profile"] {
            let mut p: Project = toml::from_str(&format!(
                "name='p'\n[[{table}]]\nname='case'\ncalldata_file='call.bin'"
            )).unwrap();
            let fingerprint = |p: &Project, limit| {
                let mut key = cache::Key::default();
                p.case_inputs(&mut key, &root, limit);
                key.digest()
            };
            fs::write(&file, [1, 2]).unwrap();
            let before = fingerprint(&p, 520);
            let load = |p: &mut Project| {
                p.test.iter_mut().chain(&mut p.profiled).next().unwrap().load(&root).unwrap();
            };
            load(&mut p);
            assert_eq!(fingerprint(&p, 520), before);
            assert_ne!(fingerprint(&p, 521), before);
            fs::write(&file, [1, 3]).unwrap();
            assert_eq!(fingerprint(&p, 520), before, "use the loaded snapshot");
            load(&mut p);
            assert_ne!(fingerprint(&p, 520), before);
        }
    }

    #[test]
    fn a_mismatch_says_what_was_expected_and_what_came() {
        // Arrange
        let word = |n: u64| U256::from(n).to_be_bytes::<32>().to_vec();
        let expected = |reverts, data| Answer { reverts, data };
        let out = |reverted: bool, output: Vec<u8>, error: Option<&str>| evmrun::Outcome { gas: 9, output, error: error.map(Into::into), reverted };
        let lines = |expected, out: evmrun::Outcome| Mismatch::of(expected, &out).map(|m| m.lines(|data| format!("{} bytes", data.len())));

        // Act and Assert
        assert_eq!(lines(expected(false, word(7)), out(false, word(7), None)), None);
        let cases = [
            (expected(false, word(7)), out(false, word(8), None), ["expected return 7", "got      return 8"]),
            (expected(false, vec![]), out(true, word(8), Some("revert")), ["expected return nothing", "got      revert with 32 bytes"]),
            (expected(true, vec![]), out(false, vec![1, 2], None), ["expected revert with 0 bytes", "got      return 0x0102"]),
            (expected(false, word(7)), out(false, vec![], Some("OutOfGas")), ["expected return 7", "got      the call halted: OutOfGas"]),
        ];
        for (expected, out, said) in cases {
            assert_eq!(lines(expected, out), Some(said.map(String::from)));
        }
    }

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
            for table in ["test", "profile"] {
                let mut p: Project = toml::from_str(&format!(
                    "name='p'\n[[{table}]]\nname='case'\ncalldata_file='{path}'"
                ))
                .unwrap();
                let case = p.test.iter_mut().chain(&mut p.profiled).next().unwrap();
                case.load(&root).unwrap();
                assert_eq!(case.input(&[]).unwrap().1, expected);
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
}

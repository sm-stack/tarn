//! The [[test]] and [[profile]] cases of a manifest: their inputs, what each
//! expects and whose fault it is when a runtime answers something else.
use super::*;
use optimize::{TrialDiagnostic, TrialFailure};
use ruint::aliases::U256;
use std::sync::{Arc, OnceLock};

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

/// How long Lean may take over one call, its imports included. After that a
/// difference is judged without it.
const ORACLE_LIMIT: std::time::Duration = std::time::Duration::from_secs(60);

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

/// The rules of a failure that is not known to be a bug: a call that ran out
/// of gas, and one that differs where Lean has no answer.
pub(super) const STARVED: &str = "starved";
pub(super) const UNDECIDED: &str = "undecided";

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

    fn rule(&self) -> &'static str {
        match self {
            Self::Output { .. } => "output",
            Self::Status { .. } => "status",
            Self::Halt { .. } => "halt",
        }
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
    #[serde(skip)]
    oracle: Option<Answer>,
    /// The entry of the project, for asking Lean. Without one it is not asked.
    #[serde(skip)]
    entry: String,
    /// What the source answers, or why that is not known. Every copy of the
    /// case shares it, and so does the next.
    #[serde(skip)]
    source: Arc<OnceLock<std::result::Result<Answer, String>>>,
    /// The first answer a runtime gave.
    #[serde(skip)]
    first: Arc<OnceLock<Answer>>,
    returns: Option<Vec<Word>>,
    revert: Option<String>,
    state_before: Option<toml::Value>,
    state_after: Option<toml::Value>,
}

/// A case that ran, in the world it ran in.
pub(super) struct Ran {
    pub(super) world: evmrun::World,
    pub(super) data: Vec<u8>,
    pub(super) value: U256,
    pub(super) out: evmrun::Outcome,
    /// How it differs from what was expected.
    pub(super) wrong: Option<Mismatch>,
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
            || (!self.profiled && self.returns.is_none() && self.revert.is_none())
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
            (None, None) if self.profiled => None,
            _ => return Err("set exactly one of returns or revert".into()),
        })
    }

    pub(super) fn weight(&self) -> u64 {
        self.weight.unwrap_or(1)
    }
    pub(super) fn cost(&self, gas: u64) -> u128 {
        u128::from(gas) * u128::from(self.weight())
    }
    /// What tells its call from another of the same name.
    pub(super) fn digest(&self) -> Result<String> {
        let (_, data) = self.input(&[], None)?;
        let mut key = cache::Key::default();
        key.add(data);
        key.add(self.value.as_ref().map(Word::value).transpose()?.unwrap_or_default().to_be_bytes::<32>());
        Ok(key.digest())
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

    pub(super) fn expect(&self, out: &evmrun::Outcome) -> Result<Option<Mismatch>> {
        let expected = match self.declared()? {
            Some(answer) => answer,
            // A profile that declares nothing has to return, whatever it says.
            None => self.oracle.clone().unwrap_or_else(|| Answer { reverts: false, data: out.output.clone() }),
        };
        Ok(Mismatch::of(expected, out))
    }

    /// Hold a call of a trial to what is expected, and say whose fault a
    /// difference is. The manifest is compared with the Lean source first and
    /// the runtime after that. Without an answer from Lean two runtimes of
    /// one source that answer differently still show a miscompile.
    ///
    /// Lean is asked at the first difference only: its interpreter can take
    /// minutes over a call that revm runs in a millisecond.
    pub(super) fn settle(&self, world: &evmrun::World, data: &[u8], out: &evmrun::Outcome, detail: &str) -> Result<()> {
        let near = world.near_limit(data, out);
        let answer = Answer { reverts: out.reverted, data: out.output.clone() };
        let blame = |kind, rule, verdict: String| {
            let detail = format!("{verdict}{detail}");
            Err(TrialDiagnostic::new(kind, "workload", rule, detail).calling(data).wire().into())
        };
        let Some(found) = self.expect(out)? else {
            // Short of gas inside, a source can still go on to an answer.
            if !near && self.first.get_or_init(|| answer.clone()) != &answer {
                return blame(TrialFailure::Miscompile, "candidates", format!(
                    "got {answer} ({} gas), but another runtime of the same source gave {}", out.gas, self.first.get().unwrap()));
            }
            return Ok(());
        };
        // Neither of these is known to be a bug, so neither is kept by default.
        let open = |kind, rule, verdict: String| {
            let detail = format!("{verdict}{detail}");
            Err(TrialDiagnostic::new(kind, "workload", rule, detail).calling(data).wire().into())
        };
        if near && world.profile(data).1.starved {
            return open(TrialFailure::Refused, STARVED, found.to_string());
        }
        if matches!(found, Mismatch::Halt { .. }) {
            return blame(TrialFailure::Miscompile, found.rule(), format!("{found}, as no source ends"));
        }
        match (self.source_answer(), self.declared()?) {
            (Ok(source), Some(declared)) if source != declared => blame(TrialFailure::Workload, found.rule(), format!(
                "{found}. The Lean source gives {source}, so {} in Tarn.toml is wrong{}",
                if declared.reverts { "revert" } else { "returns" },
                if source == answer { "" } else { ", and the runtime differs from both" })),
            (Ok(source), None) if source == answer => blame(TrialFailure::Workload, found.rule(), format!(
                "{found}. The Lean source reverts here too: declare revert = \"0x{}\" for this [[profile]] or change its input",
                evmrun::to_hex(&source.data))),
            (Ok(source), _) => blame(TrialFailure::Miscompile, found.rule(), format!(
                "{found}. The Lean source gives {source}")),
            (Err(why), _) => match self.first.get_or_init(|| answer.clone()) {
                first if first != &answer => blame(TrialFailure::Miscompile, "candidates", format!(
                    "{found}, but another runtime of the same source gave {first}")),
                _ => {
                    // Lean may answer the next time it is asked.
                    let kind = if optimize::unknown(&why) { TrialFailure::Environment } else { TrialFailure::Refused };
                    open(kind, UNDECIDED, format!("{found}. Lean gives no answer to compare with: {}", optimize::plain(&why)))
                }
            },
        }
    }

    fn source_answer(&self) -> std::result::Result<Answer, String> {
        self.source.get_or_init(|| {
            if self.entry.is_empty() {
                return Err("no project".into());
            }
            println!("  Asking Lean what the source gives on '{}'", self.name);
            let rows = fuzz::oracle(&self.entry, self.line().map_err(|e| e.to_string())?, Some(ORACLE_LIMIT)).map_err(optimize::told)?;
            match rows.as_slice() {
                [((status, data), 0)] => Ok(Answer { reverts: *status == "revert", data: data.clone() }),
                [_] => Err("it asks a precompile, which Lean does not run".into()),
                _ => Err("unexpected Lean result count".into()),
            }
        }).clone()
    }

    /// The input as `Fuzz.lean` reads it: the value and then the bytes.
    fn line(&self) -> Result<String> {
        let mut line = self.value.as_ref().map(Word::value).transpose()?.unwrap_or_default().to_string();
        for b in self.input(&[], None)?.1 {
            line += &format!(" {b}");
        }
        Ok(line + "\n")
    }

    pub(super) fn measure(
        &self,
        code: &[u8],
        spans: &str,
        rom: Option<&Rom>,
    ) -> Result<evmrun::Outcome> {
        let (world, data) = self.input(code, rom)?;
        let out = world.call(&data);
        self.settle(&world, &data, &out, &cause(&out, spans))?;
        Ok(out)
    }

    /// Run the case once and hold it to what the manifest says.
    pub(super) fn run(&self, code: &[u8], rom: Option<&Rom>, bundle: Option<&split::Bundle>) -> Result<Ran> {
        let (mut world, data) = self.input(code, rom)?;
        if let Some(b) = bundle {
            b.install(&mut world)?;
        }
        let out = world.call(&data);
        let wrong = self.expect(&out)?;
        Ok(Ran { world, data, value: self.value.as_ref().map(Word::value).transpose()?.unwrap_or_default(), out, wrong })
    }

    pub(super) fn profile(
        &self,
        code: &[u8],
        spans: &str,
        rom: Option<&Rom>,
    ) -> Result<(evmrun::Outcome, evmrun::Profile)> {
        let (world, data) = self.input(code, rom)?;
        let (out, profile) = world.profile(&data);
        self.settle(&world, &data, &out, &cause(&out, spans))?;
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
            return Err("weight belongs on [[profile]]".into());
        }
        let root = env::current_dir()?.canonicalize()?;
        for case in self.test.iter_mut().chain(&mut self.profiled) {
            case.load(&root)?;
            case.entry.clone_from(&self.entry);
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

    /// In a project with [[profile]] alone, check unlabelled inputs against
    /// Lean. The performance scorer alone only checks for a normal halt.
    pub(super) fn profile_tests(&self) -> Result<Vec<Case>> {
        let mut cases = self.workload("Export")?;
        let mut batch = String::new();
        let mut missing = Vec::new();
        for case in &mut cases {
            if case.returns.is_some() || case.revert.is_some() { continue; }
            batch += &case.line()?;
            missing.push(case);
        }
        if !missing.is_empty() {
            let rows = fuzz::oracle(&self.entry, batch, None)?;
            if rows.len() != missing.len() { return Err("unexpected Lean result count".into()); }
            for (case, ((status, output), calls)) in missing.into_iter().zip(rows) {
                if calls != 0 {
                    return Err(format!("{} uses a precompile. Set returns or revert for this [[profile]]", case.name).into());
                }
                case.oracle = Some(Answer { reverts: status == "revert", data: output });
            }
        }
        Ok(cases)
    }

    /// A line on what ranks the layouts where no [[profile]] does.
    pub(super) fn ranking(&self) -> Option<&'static str> {
        if !self.profiled.is_empty() {
            None
        } else if self.test.is_empty() {
            Some("warning: Tarn.toml has no [[profile]] and no [[test]]: layouts are ranked by modelled gas alone. Add a [[profile]] with a typical call")
        } else if self.test.iter().all(|c| c.revert.is_some()) {
            Some("Ranking layouts by the [[test]] cases, which all revert. A [[profile]] would say which calls count")
        } else {
            Some("Ranking layouts by the [[test]] cases that return. A [[profile]] would say which calls count, and how much")
        }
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

    /// Every case by an id of its own, with its share in the price: 0 where
    /// `selected` leaves it out.
    pub(super) fn weighed(&self, module: &str) -> Result<Vec<(String, u64, Case)>> {
        let mut cases = [self.test.clone(), self.profiled.clone()].concat();
        if cases.iter().any(|c| c.function.is_some()) {
            resolve(&mut cases, &deploy::abi_json(&self.abi(module)?))?;
        }
        let all_revert = self.test.iter().all(|c| c.revert.is_some());
        let mut ids = std::collections::BTreeMap::new();
        Ok(cases.into_iter().map(|case| {
            let priced = case.profiled || (self.profiled.is_empty() && (all_revert || case.revert.is_none()));
            let mut id = format!("{}/{}", if case.profiled { "profile" } else { "test" }, case.name);
            let before = ids.entry(id.clone()).and_modify(|n| *n += 1).or_insert(1);
            if *before > 1 {
                id = format!("{id} #{before}");
            }
            (id, if priced { case.weight() } else { 0 }, case)
        }).collect())
    }

    /// Every function a case names is in the ABI, one that no trial prices too.
    pub(super) fn resolve_cases(&self, module: &str) -> Result<()> {
        let mut cases = [self.test.clone(), self.profiled.clone()].concat();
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

    fn case(text: &str) -> Case {
        toml::from_str(&format!("name = 'x'\n{text}")).unwrap()
    }

    /// A code that returns the word `n`, or that reverts with it.
    fn ends(n: u8, how: &str) -> Vec<u8> {
        evmrun::from_hex(&format!("60{n:02x}5f5260205f{how}"))
    }

    fn knows(case: &Case, reverts: bool, n: u8) {
        let mut data = vec![0; 32];
        data[31] = n;
        case.source.set(Ok(Answer { reverts, data })).unwrap();
    }

    fn kind(case: &Case, code: &[u8]) -> Option<TrialFailure> {
        let error = case.measure(code, "", None).err()?.to_string();
        Some(optimize::diagnosed(&error).unwrap().kind())
    }

    #[test]
    fn a_mismatch_says_what_differs() {
        // Arrange
        let expects = [case("returns = [2]"), case("revert = ''"), case("returns = [3]")];
        let codes = [ends(3, "f3"), ends(3, "f3"), vec![0xfe], ends(3, "f3")];

        // Act
        let found = [(0, 0), (1, 1), (2, 2), (2, 3)].map(|(i, code)| {
            expects[i].expect(&evmrun::World::new(&codes[code]).call(&[])).unwrap()
        });

        // Assert
        assert!(matches!(found[0], Some(Mismatch::Output { .. })));
        assert!(matches!(found[1], Some(Mismatch::Status { .. })));
        assert!(matches!(&found[2], Some(Mismatch::Halt { reason, .. }) if reason.contains("InvalidFEOpcode")), "{:?}", found[2]);
        assert_eq!(found[3], None);
        let text = found[1].as_ref().unwrap().to_string();
        assert!(text.starts_with("expected revert 0x, got return 0x00") && text.ends_with(" gas)"), "{text}");
    }

    #[test]
    fn the_manifest_is_held_to_the_source_before_the_runtime_is() {
        use TrialFailure::*;
        for (manifest, reverts, source, code, expected) in [
            // The manifest is wrong, whether or not the runtime is.
            ("returns = [2]", false, 3, ends(3, "f3"), Some(Workload)),
            ("returns = [2]", false, 3, ends(4, "f3"), Some(Workload)),
            ("revert = ''", false, 3, ends(3, "f3"), Some(Workload)),
            // The manifest is right.
            ("returns = [3]", false, 3, ends(4, "f3"), Some(Miscompile)),
            ("returns = [3]", false, 3, ends(3, "fd"), Some(Miscompile)),
            ("returns = [3]", false, 3, ends(3, "f3"), None),
            // No runtime of a source ends in a bad opcode.
            ("returns = [2]", false, 3, vec![0xfe], Some(Miscompile)),
        ] {
            let test = case(manifest);
            knows(&test, reverts, source);
            assert_eq!(kind(&test, &code), expected, "{manifest} {code:02x?}");
        }
    }

    #[test]
    fn a_profile_that_declares_nothing_is_held_to_the_first_answer() {
        use TrialFailure::*;
        let silent = || Case { profiled: true, ..case("") };

        // Two runtimes of one source cannot answer differently.
        let first = silent();
        assert_eq!(kind(&first, &ends(3, "f3")), None);
        assert_eq!(kind(&first.clone(), &ends(3, "f3")), None);
        assert_eq!(kind(&first.clone(), &ends(4, "f3")), Some(Miscompile));

        // Lean tells an input that reverts from a runtime that should not.
        for (reverts, expected) in [(true, Workload), (false, Miscompile)] {
            let known = silent();
            knows(&known, reverts, 3);
            assert_eq!(kind(&known, &ends(3, "fd")), Some(expected));
        }
    }

    #[test]
    fn without_lean_the_second_answer_decides() {
        // Arrange: which of the two is wrong is not known at the first.
        let test = case("returns = [3]");

        // Act
        let found = [ends(4, "f3"), ends(4, "f3"), ends(3, "f3")].map(|code| kind(&test, &code));

        // Assert: the right one gives the wrong one away.
        assert_eq!(found, [Some(TrialFailure::Refused), Some(TrialFailure::Refused), Some(TrialFailure::Miscompile)]);
    }

    #[test]
    fn a_call_short_of_gas_is_no_miscompile() {
        let test = case("returns = [3]");
        knows(&test, false, 3);
        // An endless loop, and a caller that reverts where one starves.
        assert_eq!(kind(&test, &evmrun::from_hex("5b5f56")), Some(TrialFailure::Refused));
        let mut world = evmrun::World::new(&evmrun::from_hex("5f5f5f5f610bad5afa600f575f5ffd5b00"));
        let callee = evmrun::from_hex("5b5f56");
        world.deploy(evmrun::from_hex("0000000000000000000000000000000000000bad")[..].try_into().unwrap(), &callee);
        let error = test.settle(&world, &[], &world.call(&[]), "").unwrap_err().to_string();
        assert!(optimize::fatal(&error).is_none() && !optimize::is_bug(&error), "{error}");
        assert!(optimize::is_open(&error, STARVED) && !optimize::is_open(&error, UNDECIDED), "{error}");
    }

    #[test]
    fn a_manifest_is_refused_before_any_trial() {
        for (table, fields, why) in [
            ("test", "", "set exactly one of returns or revert"),
            ("test", "returns = []\nrevert = ''", "set exactly one of returns or revert"),
            ("profile", "returns = []\nrevert = ''", "set exactly one of returns or revert"),
            ("test", "returns = ['2x']", "case: returns in Tarn.toml: "),
            ("test", "revert = '0x123'", "case: revert in Tarn.toml: "),
            ("profile", "args = ['-1']", "case: args in Tarn.toml: "),
            ("profile", "selector = '0x1234'", "expected a four-byte selector"),
            ("profile", "selector = '0x12345678'\nfn = 'f'", "choose either fn or selector"),
            ("profile", "value = '0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff'", "sender's balance"),
        ] {
            // Arrange
            let mut p: Project = toml::from_str(&format!("name='p'\n[[{table}]]\nname='case'\n{fields}")).unwrap();

            // Act
            let error = p.validate_cases().unwrap_err();

            // Assert
            assert!(error.to_string().contains(why), "{fields}: {error}");
            assert_eq!(diag::report(&*error).1, Some(diag::Class::Config), "{fields}: {error}");
        }
        let mut silent: Project = toml::from_str("name='p'\n[[profile]]\nname='case'").unwrap();
        silent.validate_cases().unwrap();
    }

    #[test]
    fn a_profile_ranks_layouts() {
        let mut p = Project::parse("name='p'\n[[profile]]\nname='hot'\nargs=[1]\nweight=7").unwrap();
        p.validate_cases().unwrap();
        let [case] = &p.selected()[..] else { panic!() };
        assert_eq!((case.name.as_str(), case.cost(10), case.profiled), ("hot", 70, true));
    }

    #[test]
    fn a_line_says_what_ranks_where_no_profile_does() {
        for (cases, said) in [
            ("", "warning: Tarn.toml has no [[profile]] and no [[test]]"),
            ("[[test]]\nname='a'\nreturns=[]\n[[test]]\nname='b'\nrevert=''", "Ranking layouts by the [[test]] cases that return."),
            ("[[test]]\nname='b'\nrevert=''", "Ranking layouts by the [[test]] cases, which all revert."),
        ] {
            let p = Project::parse(&format!("name='p'\n{cases}")).unwrap();
            assert!(p.ranking().unwrap().starts_with(said), "{cases}");
            assert_eq!(p.selected().is_empty(), said.starts_with("warning"), "{cases}");
        }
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
        p.profiled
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

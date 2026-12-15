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
    #[serde(default)]
    args: Vec<Word>,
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

impl Case {
    pub(super) fn weight(&self) -> u64 {
        self.weight.unwrap_or(1)
    }
    pub(super) fn cost(&self, gas: u64) -> u128 {
        u128::from(gas) * u128::from(self.weight())
    }
    pub(super) fn route(&self) -> Result<(Vec<u8>, usize)> {
        Ok((
            bytes(self.selector.as_deref().unwrap_or_default())?,
            self.args.len(),
        ))
    }
    pub(super) fn input(&self, code: &[u8], rom: Option<&Rom>) -> Result<(evmrun::World, Vec<u8>)> {
        let mut data = bytes(self.selector.as_deref().unwrap_or_default())?;
        if self.selector.is_some() && data.len() != 4 {
            return Err("expected a four-byte selector".into());
        }
        data.extend(words(&self.args)?);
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
        let (revert, expected) = match (&self.returns, &self.revert) {
            (Some(xs), None) => (false, words(xs)?),
            (None, Some(s)) => (true, bytes(s)?),
            (None, None) if self.benchmark => (false, out.output.clone()),
            _ => return Err("set exactly one of returns or revert".into()),
        };
        if out.reverted != revert
            || out.output != expected
            || (!out.reverted && out.error.is_some())
        {
            return Err(format!(
                "expected {} 0x{}, got {} 0x{} ({} gas)",
                if revert { "revert" } else { "return" },
                evmrun::to_hex(&expected),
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
        let mut total = 0u64;
        for case in &mut self.bench {
            case.benchmark = true;
            total = total
                .checked_add(case.weight())
                .ok_or("total benchmark weight overflow")?;
        }
        Ok(())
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
        let sig = adder::pack::Signature::parse("pair(uint256,uint256)(uint256,uint256)").unwrap();
        let abi = deploy::abi_json(&[sig]);
        assert!(resolve(&mut cases.clone(), &[]).is_err());
        assert!(resolve(&mut cases.clone(), &[abi[0].clone(), abi[0].clone()]).is_err());
        resolve(&mut cases, &abi).unwrap();
        assert_eq!(cases[0].route().unwrap().0, evmrun::from_hex("9280bddf"));
    }
}

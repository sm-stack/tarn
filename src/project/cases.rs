use super::*;
use ruint::aliases::U256;

#[derive(Deserialize)]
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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Case {
    pub(super) name: String,
    selector: Option<String>,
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
    let prefix = format!("error {code} ");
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

    pub(super) fn check(&self, code: &[u8], spans: &str, rom: Option<&Rom>) -> Result<()> {
        let out = self.measure(code, spans, rom)?;
        println!(
            "  PASS  {} ({} gas){}",
            self.name,
            out.gas,
            cause(&out, spans)
        );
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

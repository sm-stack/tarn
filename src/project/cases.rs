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

impl Case {
    pub(super) fn check(&self, code: &[u8]) -> Result<()> {
        let mut data = bytes(self.selector.as_deref().unwrap_or_default())?;
        if self.selector.is_some() && data.len() != 4 {
            return Err("expected a four-byte selector".into());
        }
        data.extend(words(&self.args)?);
        let (revert, expected) = match (&self.returns, &self.revert) {
            (Some(xs), None) => (false, words(xs)?),
            (None, Some(s)) => (true, bytes(s)?),
            _ => return Err("set exactly one of returns or revert".into()),
        };
        let mut world = evmrun::World::new(code);
        if let Some(value) = &self.value {
            let value = value.value()?;
            if value > U256::MAX >> 1 {
                return Err("value exceeds the revm test sender's balance".into());
            }
            world = world.sending(value);
        }
        let out = world.call(&data);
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
        println!("  PASS  {} ({} gas)", self.name, out.gas);
        Ok(())
    }
}

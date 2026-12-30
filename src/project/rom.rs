//! One STOP-prefixed runtime for all live packed tables in a project.
use super::*;
use evmrun::{create2_address, to_hex, PROXY};

#[derive(PartialEq)]
pub(super) struct Rom {
    pub code: Vec<u8>,
    pub init: Vec<u8>,
}

impl Rom {
    pub fn load(base: &Path) -> Result<Option<Self>> {
        let path = base.with_extension("rom.hex");
        if !path.try_exists()? {
            return Ok(None);
        }
        let code = bytes(fs::read_to_string(path)?.trim())?;
        if code.len() < 2 || code[0] != 0 {
            return Err("expected STOP followed by ROM data".into());
        }
        if code.len() - 1 > remote::room(CODE_LIMIT, remote::Region::Table.transfer()) {
            return Err("literal data exceeds the space after the ROM stop".into());
        }
        let init = tarn::pack::init_code(&code)?;
        Ok(Some(Self { code, init }))
    }

    pub fn address(&self) -> String {
        to_hex(&self.account())
    }

    pub fn account(&self) -> [u8; 20] {
        create2_address(PROXY, &[0; 32], &self.init).into_array()
    }

    pub fn install(&self, world: &mut evmrun::World) {
        world.deploy(create2_address(PROXY, &[0; 32], &self.init), &self.code);
    }
}

impl Project {
    pub(super) fn rom(&self, dir: &str) -> Result<Option<Rom>> {
        let rom = Rom::load(&Path::new(dir).join(&self.name))?;
        if self.build.external_rom && rom.is_none() {
            return Err("external_rom setting and ROM artifact disagree. Run tarn build".into());
        }
        if let Some(data) = &rom {
            // An inferred dependency must actually be read by this runtime.
            // A stale file cannot silently add a chain hypothesis.
            let code = bytes(fs::read_to_string(Path::new(dir).join(&self.name).with_extension("hex"))?.trim())?;
            if tarn::copies::unknown_copy(&code, &[]).is_none() ||
                tarn::copies::unknown_copy(&code, &[data.account()]).is_some() {
                return Err("ROM account does not match the runtime copy sites".into());
            }
        }
        Ok(rom)
    }
}

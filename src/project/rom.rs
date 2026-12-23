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
        if rom.is_some() != self.build.external_rom {
            return Err("external_rom setting and ROM artifact disagree. Run tarn build".into());
        }
        Ok(rom)
    }
}

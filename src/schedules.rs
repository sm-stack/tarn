//! Reuse the winning method schedules between address rounds of one split.
//! The graph, lowering, fit and witness are always those of the new round.
use serde::{Deserialize, Serialize};
use std::{cell::RefCell, collections::BTreeMap};
use tarn::codegen::{self, Options};

#[derive(Clone, Default, PartialEq, Serialize, Deserialize)]
pub enum Schedule {
    #[default]
    Original,
    One { form: u8, trim: bool },
    Arms { pressure: bool, bare: bool, trim: bool, forms: Vec<u8> },
}

impl Schedule {
    pub fn arms(opt: &Options) -> Self {
        if !WRITE.with_borrow(Option::is_some) { return Self::Original; }
        Self::Arms { pressure: opt.pressure, bare: opt.bare, trim: opt.trim, forms: opt.arm_forms.to_vec() }
    }

    pub fn options(&self, opt: &Options) -> Option<Options> {
        match self {
            Self::Original => Some(*opt),
            Self::One { form, trim } if *form < 2 * codegen::EITHER =>
                Some(Options { shapes: false, trim: *trim, ..codegen::form(opt, *form) }),
            Self::Arms { pressure, bare, trim, forms } if forms.iter().all(|&f| f < 2 * codegen::EITHER) =>
                Some(Options { pressure: *pressure, bare: *bare, shapes: false, trim: *trim,
                    arm_forms: forms.as_slice().try_into().ok()?, ..*opt }),
            _ => None,
        }
    }
}

// Only the driver reads and records choices. No worker owns a schedule file.
type Table = BTreeMap<String, (Schedule, Option<Schedule>)>;
thread_local! {
    static READ: RefCell<Table> = RefCell::default();
    static WRITE: RefCell<Option<Table>> = const { RefCell::new(None) };
}

pub fn begin(path: &str, replay: bool) {
    if replay {
        let table = std::fs::read(path).ok().and_then(|data| serde_json::from_slice(&data).ok());
        READ.set(table.unwrap_or_default());
    }
    WRITE.set(Some(Table::new()));
}

pub fn get(key: &str) -> Option<(Schedule, Option<Schedule>)> {
    READ.with_borrow(|table| table.get(key).cloned())
}

pub fn keep(key: String, schedule: Schedule, gas: Option<Schedule>) {
    WRITE.with_borrow_mut(|table| {
        if let Some(table) = table { table.insert(key, (schedule, gas)); }
    });
}

pub fn finish(path: &str) {
    if let Some(table) = WRITE.take() {
        super::write(path, serde_json::to_vec(&table).unwrap());
    }
}

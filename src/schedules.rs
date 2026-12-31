//! Reuse the winning method schedules between address rounds of one split.
//! The graph, lowering, fit and witness are always those of the new round.
use serde::{Deserialize, Serialize};
use std::{cell::RefCell, collections::BTreeMap};
use tarn::codegen::{self, Options};

/// Identical forms from different passes can emit different code. Keep the
/// pass with each layout, including uniform trials saved for the size pass.
#[derive(Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum Pass {
    Osaka,
    Project,
    Regress,
}

impl Pass {
    fn of(opt: &Options) -> Self {
        if opt.max_regress > 0 { Self::Regress }
        else if opt.byte_gas > codegen::OSAKA_BYTE { Self::Project }
        else { Self::Osaka }
    }

    fn options(self, initial: &Options, asked: &Options) -> Options {
        match self {
            Self::Osaka => *initial,
            Self::Project => Options { max_regress: 0, ..*asked },
            Self::Regress => *asked,
        }
    }
}

#[derive(Clone, Default, PartialEq, Serialize, Deserialize)]
pub enum Schedule {
    #[default]
    Original,
    One { pass: Pass, form: u8, trim: bool },
    Arms { pass: Pass, pressure: bool, bare: bool, sink: bool, trim: bool, forms: Vec<u8> },
}

impl Schedule {
    pub fn one(opt: &Options, form: u8, trim: bool) -> Self {
        Self::One { pass: Pass::of(opt), form, trim }
    }

    pub fn arms(opt: &Options) -> Self {
        if !WRITE.with_borrow(Option::is_some) { return Self::Original; }
        Self::Arms { pass: Pass::of(opt), pressure: opt.pressure, bare: opt.bare, sink: opt.sink, trim: opt.trim, forms: opt.arm_forms.to_vec() }
    }

    pub fn options(&self, initial: &Options, asked: &Options) -> Option<Options> {
        match self {
            Self::Original => None,
            Self::One { pass, form, trim } if *form < 2 * codegen::IDLE =>
                Some(Options { shapes: false, trim: *trim, ..codegen::form(&pass.options(initial, asked), *form) }),
            Self::Arms { pass, pressure, bare, sink, trim, forms } if forms.iter().all(|&f| f < 2 * codegen::IDLE) =>
                Some(Options { pressure: *pressure, bare: *bare, sink: *sink, shapes: false, trim: *trim,
                    arm_forms: forms.as_slice().try_into().ok()?, ..pass.options(initial, asked) }),
            _ => None,
        }
    }
}

/// What a search kept of one copy: its layout, and those that it was held to
/// where they have another schedule.
#[derive(Clone, Default, Serialize, Deserialize)]
pub struct Kept {
    pub winner: Schedule,
    /// The cheapest in gas, from which a call's allowance is counted.
    pub gas: Option<Schedule>,
    /// The one before the last round (`Structured::early`).
    pub early: Option<Schedule>,
}

// Only the driver reads and records choices. No worker owns a schedule file.
type Table = BTreeMap<String, Kept>;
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

pub fn get(key: &str) -> Option<Kept> {
    READ.with_borrow(|table| table.get(key).cloned())
}

pub fn keep(key: String, kept: Kept) {
    WRITE.with_borrow_mut(|table| {
        if let Some(table) = table { table.insert(key, kept); }
    });
}

pub fn finish(path: &str) {
    if let Some(table) = WRITE.take() {
        super::write(path, serde_json::to_vec(&table).unwrap());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_kinds_of_schedule_keep_the_price_of_the_emission() {
        // Arrange
        let initial = Options::default();
        let asked = Options { byte_gas: 1530, max_regress: 17, ..initial };
        WRITE.set(Some(Table::new()));

        // Act
        let mut schedules = Vec::new();
        for (byte_gas, max_regress) in [(200, 0), (1530, 0), (1530, 17)] {
            let opt = Options { byte_gas, max_regress, ..asked };
            schedules.push([Schedule::one(&opt, 1, true), Schedule::arms(&opt)]);
        }
        WRITE.set(None);
        let saved = serde_json::to_vec(&schedules).unwrap();
        let read: Vec<[Schedule; 2]> = serde_json::from_slice(&saved).unwrap();

        // Assert: the gas baseline is retained even when the forms match.
        for kind in 0..2 {
            assert!(read[0][kind] != read[1][kind] && read[1][kind] != read[2][kind]);
            let prices: Vec<_> = read.iter().map(|pair| {
                let opt = pair[kind].options(&initial, &asked).unwrap();
                (opt.byte_gas, opt.max_regress)
            }).collect();
            assert_eq!(prices, [(200, 0), (1530, 0), (1530, 17)]);
        }
    }

    #[test]
    fn the_last_round_is_replayed_as_it_was_kept() {
        // Arrange: constants below the forks, and an arm that leaves dead words.
        let initial = Options::default();
        let form = codegen::EITHER + codegen::IDLE + codegen::DROPS + 1;
        let mut opt = Options { sink: true, trim: true, ..initial };
        opt.arm_forms[1] = form;
        WRITE.set(Some(Table::new()));
        let kept = Kept { winner: Schedule::arms(&opt), gas: None, early: Some(Schedule::one(&initial, form, true)) };
        WRITE.set(None);

        // Act
        let read: Kept = serde_json::from_slice(&serde_json::to_vec(&kept).unwrap()).unwrap();
        let late = read.winner.options(&initial, &initial).unwrap();
        let early = read.early.unwrap().options(&initial, &initial).unwrap();

        // Assert
        assert!(late.sink && late.trim && late.arm_forms == opt.arm_forms);
        assert!(early.idle && early.either && !early.sink);
    }
}

pub struct Snapshot(Table, bool);
pub fn snapshot() -> Snapshot {
    Snapshot(READ.with_borrow(Clone::clone), WRITE.with_borrow(Option::is_some))
}
impl Snapshot {
    pub fn install(self) {
        READ.set(self.0);
        if self.1 { WRITE.set(Some(Table::new())); }
    }
}
pub fn additions() -> Vec<(String,Kept)> {
    WRITE.take().into_iter().flatten().collect()
}

//! Runs every case of the manifest on the cheapest layout of each plan and on
//! the one taken, for `costs.rs`. The search has ended by then: nothing here
//! changes what it chose, and a call that fails is noted and no error.
use super::ranking::Layout;
use super::*;
use crate::project::costs::{Call, Costs, Plans, Proof, Ran, VERSION};
use std::collections::VecDeque;

pub(super) struct Record {
    /// Each case by its id, with its share in the price.
    cases: Vec<(String, u64, Case)>,
    uncalled: Vec<String>,
    /// By the place of the layout in the ranking, the cheapest first.
    rows: BTreeMap<usize, Costs>,
}

impl Record {
    pub fn of(p: &Project, layouts: &VecDeque<Layout>) -> Result<Self> {
        let abi = p.abi("Export")?;
        let cases = p.weighed("Export")?;
        let called: BTreeSet<_> = cases.iter().filter_map(|(_, _, case)| Some(case.input(&[], None).ok()?.1.get(..4)?.to_vec())).collect();
        let uncalled = abi.iter().filter(|sig| !called.contains(&deploy::selector(sig)[..])).map(|sig| sig.name.clone()).collect();
        let mut record = Self { cases, uncalled, rows: BTreeMap::new() };
        let mut seen = BTreeSet::new();
        for (at, layout) in layouts.iter().enumerate() {
            if seen.insert(layout.plan().label()) {
                record.rows.insert(at, record.measure(layout)?);
            }
        }
        Ok(record)
    }

    /// Note that no proof of this layout was accepted.
    pub fn refused(&mut self, at: usize) {
        if let Some(row) = self.rows.get_mut(&at) {
            row.proof = Proof::Refused;
        }
    }

    /// Write to `base` what `out/` keeps where the layout at this place is taken.
    pub fn save(&mut self, at: usize, layout: &Layout, base: &Path) -> Result<()> {
        if !self.rows.contains_key(&at) {
            self.rows.insert(at, self.measure(layout)?);
        }
        let taken = self.rows.keys().position(|&row| row == at).unwrap();
        let mut rows: Vec<_> = self.rows.values().cloned().collect();
        rows[taken].proof = Proof::Marked;
        let plans = Plans { version: VERSION, taken, uncalled: self.uncalled.clone(), plans: rows, discarded: vec![] };
        write_new(base.with_extension("costs.json"), serde_json::to_string_pretty(&plans)? + "\n")
    }

    /// What each case costs in this layout.
    pub fn measure(&self, layout: &Layout) -> Result<Costs> {
        let (code, rom, bundle) = match layout {
            Layout::Whole(c) => (&c.code[..], Rom::load(&c.path)?, None),
            Layout::Split(c) => (c.partition.bundle.main(), None, Some(&c.partition.bundle)),
        };
        let cases = self.cases.iter().map(|(id, weight, case)| {
            let input = case.digest().unwrap_or_default();
            (id.clone(), Call { input, weight: *weight, ran: ran(case.run(code, rom.as_ref(), bundle)) })
        });
        Ok(Costs {
            plan: serde_json::to_value(layout.plan())?,
            cases: cases.collect(),
            bytes: code.len(),
            satellites: bundle.map(split::Bundle::sizes).unwrap_or_default(),
            rom: rom.as_ref().map(|r| r.code.len()),
            deploy: match layout {
                Layout::Whole(c) if c.code.len() <= CODE_LIMIT => creation(code, rom.as_ref()).ok(),
                Layout::Whole(_) => None,
                Layout::Split(c) => Some(c.partition.deploy),
            },
            proof: Proof::Untried,
        })
    }
}

fn ran(result: Result<cases::Ran>) -> Ran {
    match result {
        Err(e) => Ran::Unmeasured(plain(&e.to_string())),
        Ok(cases::Ran { wrong: Some(wrong), .. }) => Ran::Unmeasured(wrong.to_string()),
        Ok(cases::Ran { out, .. }) if out.reverted => Ran::Reverted(out.gas),
        Ok(cases::Ran { out, .. }) => Ran::Returned(out.gas),
    }
}

/// The execution gas of creating a runtime and its ROM, by the deterministic
/// proxy as `Bundle::deployment_gas` counts a bundle.
fn creation(code: &[u8], rom: Option<&Rom>) -> Result<u64> {
    let mut world = evmrun::World::new(&[]);
    let pins: Vec<_> = rom.iter().map(|r| r.code.as_slice()).collect();
    let mut gas = 0;
    for init in rom.iter().map(|r| r.init.clone()).chain([deploy::creation(code, &pins)?]) {
        gas += world.create(&[0; 32], &init)?.gas;
    }
    Ok(gas)
}

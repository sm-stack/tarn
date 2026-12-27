//! What each case of the manifest costs under each plan of a build. A build
//! writes it and the gate of `src/regression/gate.rs` reads it, which compiles
//! this file as well, so it uses nothing else of the project. Which layout is
//! taken is decided by the price of the workload and not by this.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// How a call of a case ended. One without an answer has no gas at all: a
/// zero would be the cheapest of all.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Ran {
    Returned(u64),
    Reverted(u64),
    /// It halted, gave a wrong answer or was not run, and why.
    Unmeasured(String),
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Call {
    /// The digest of the calldata and the value, since a name can stay while
    /// the call changes.
    pub input: String,
    /// Its share in the price that ranks the layouts. A case outside of the
    /// workload has 0.
    pub weight: u64,
    pub ran: Ran,
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Proof {
    Checked,
    /// No proof of it was accepted, so a dearer layout was taken.
    Refused,
    /// None was asked for.
    Untried,
    /// In the file, for the bytes in `out/`: they have a proof unless
    /// `<name>.unverified` is beside them. A proof can come long after.
    Marked,
}

/// The cheapest layout of one plan, or the one that the build took.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Costs {
    /// The `ExportPlan`.
    pub plan: serde_json::Value,
    /// By `test/<name>` and `profile/<name>`.
    pub cases: BTreeMap<String, Call>,
    /// The bytes of the runtime that is called, of each satellite and of the
    /// ROM.
    pub bytes: usize,
    pub satellites: Vec<usize>,
    pub rom: Option<usize>,
    /// The execution gas of creating all of them. None is over EIP-170.
    pub deploy: Option<u64>,
    pub proof: Proof,
}

/// A set of frames that was tried beside that of the manifest, and why the
/// build did not take it.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Discarded {
    pub plan: serde_json::Value,
    pub why: String,
}

pub const VERSION: u32 = 1;

/// What a build keeps in `out/<name>.costs.json`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Plans {
    pub version: u32,
    /// The place in `plans` of the layout that is in `out/`.
    pub taken: usize,
    /// The methods of the ABI that no case calls. Nothing is known of them.
    pub uncalled: Vec<String>,
    pub plans: Vec<Costs>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub discarded: Vec<Discarded>,
}

/// What a way that reverts may cost more, as for a stateful project.
const REVERT_SLACK: u64 = 16;

/// The cases that keep `after` from the place of `before`: one that costs more,
/// was not measured in both or is another call. Empty where there is none.
pub fn dearer(after: &Costs, before: &Costs) -> Vec<String> {
    let mut why = Vec::new();
    if before.cases.is_empty() {
        why.push("no case says what a call cost before".into());
    }
    for name in after.cases.keys().filter(|&name| !before.cases.contains_key(name)) {
        why.push(format!("{name}: not a case before"));
    }
    for (name, old) in &before.cases {
        let Some(new) = after.cases.get(name) else {
            why.push(format!("{name}: no case any more"));
            continue;
        };
        if new.input != old.input {
            why.push(format!("{name}: another call than before"));
            continue;
        }
        let (from, to, slack) = match (&old.ran, &new.ran) {
            (Ran::Returned(from), Ran::Returned(to)) => (from, to, 0),
            (Ran::Reverted(from), Ran::Reverted(to)) => (from, to, REVERT_SLACK),
            (Ran::Unmeasured(e), _) => {
                why.push(format!("{name}: not measured before · {e}"));
                continue;
            }
            (_, Ran::Unmeasured(e)) => {
                why.push(format!("{name}: not measured · {e}"));
                continue;
            }
            _ => {
                why.push(format!("{name}: one returns and the other reverts"));
                continue;
            }
        };
        if *to > from.saturating_add(slack) {
            why.push(format!("{name}: {from} → {to} gas (+{})", to - from));
        }
    }
    why
}

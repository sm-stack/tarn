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
}

//! Runs contract bytecode in revm under Osaka rules and reports what a call
//! returns and what it costs. Gas is execution gas: the transaction's
//! intrinsic cost is taken off, so a figure is what the contract itself burns.

use revm::bytecode::opcode::OpCode;
use revm::bytecode::Bytecode;
use revm::context::result::ExecutionResult;
use revm::context::{Context, TxEnv};
use revm::database::{CacheDB, EmptyDB};
use revm::inspector::inspectors::GasInspector;
use revm::interpreter::interpreter::EthInterpreter;
use revm::interpreter::interpreter_types::{Jumps, MemoryTr};
use revm::interpreter::Interpreter;
use revm::primitives::hardfork::SpecId;
use revm::primitives::{address, Address, Bytes, TxKind, U256};
use revm::state::AccountInfo;
use revm::{ExecuteEvm, InspectEvm, Inspector, MainBuilder, MainContext};
use std::collections::BTreeMap;

/// Where the contract under test lives.
pub const TARGET: Address = address!("0x000000000000000000000000000000000000c0de");

const CALLER: Address = address!("0x00000000000000000000000000000000000ca11e");
const GAS_LIMIT: u64 = 10_000_000;

pub struct Outcome {
    pub output: Vec<u8>,
    /// Execution gas, without the transaction's intrinsic cost.
    pub gas: u64,
    /// Why the call did not return normally, if it did not.
    pub error: Option<String>,
    /// The call ended in REVERT; `output` is then the revert data.
    pub reverted: bool,
}

/// Gas and count per opcode, by name.
#[derive(Default)]
pub struct Profile {
    pub ops: BTreeMap<&'static str, (u64, u64)>,
    /// Every instruction run, in order: its offset, its opcode, its gas.
    pub steps: Vec<(usize, u8, u64)>,
    /// The length of memory after each of them, in bytes.
    pub memory: Vec<usize>,
}

#[derive(Default)]
struct Tracer {
    gas: Option<GasInspector>,
    opcode: u8,
    pc: usize,
    profile: Profile,
}

impl<CTX> Inspector<CTX, EthInterpreter> for Tracer {
    fn step(&mut self, interp: &mut Interpreter<EthInterpreter>, _: &mut CTX) {
        self.opcode = interp.bytecode.opcode();
        self.pc = interp.bytecode.pc();
        self.gas.get_or_insert_with(GasInspector::new).step(&interp.gas);
    }

    fn step_end(&mut self, interp: &mut Interpreter<EthInterpreter>, _: &mut CTX) {
        let gas = self.gas.get_or_insert_with(GasInspector::new);
        gas.step_end(&interp.gas);
        let name = OpCode::new(self.opcode).map_or("INVALID", |op| op.as_str());
        let entry = self.profile.ops.entry(name).or_default();
        entry.0 += gas.last_gas_cost();
        entry.1 += 1;
        self.profile.steps.push((self.pc, self.opcode, gas.last_gas_cost()));
        self.profile.memory.push(interp.memory.size());
    }
}

/// The chain state a call runs against: the contract under test and any others.
pub struct World {
    db: CacheDB<EmptyDB>,
    /// What every call sends: nothing, unless `sending` said otherwise.
    value: U256,
}

/// What every transaction pays before its first opcode.
fn intrinsic_gas(calldata: &[u8]) -> u64 {
    21_000 + calldata.iter().map(|&b| if b == 0 { 4 } else { 16 }).sum::<u64>()
}

fn outcome(result: ExecutionResult, calldata: &[u8]) -> Outcome {
    let gas = result.gas().total_gas_spent().saturating_sub(intrinsic_gas(calldata));
    match result {
        ExecutionResult::Success { output, .. } => Outcome { output: output.into_data().to_vec(), gas, error: None, reverted: false },
        ExecutionResult::Revert { output, .. } => {
            Outcome { output: output.to_vec(), gas, error: Some("execution reverted".into()), reverted: true }
        }
        ExecutionResult::Halt { reason, .. } => Outcome { output: vec![], gas, error: Some(format!("{reason:?}")), reverted: false },
    }
}

impl World {
    pub fn new(code: &[u8]) -> Self {
        let mut world = World { db: CacheDB::new(EmptyDB::new()), value: U256::ZERO };
        world.deploy(TARGET, code);
        world
    }

    /// The same world, where every call sends `value`: the caller has it.
    pub fn sending(mut self, value: U256) -> Self {
        self.db.insert_account_info(CALLER, AccountInfo::default().with_balance(U256::MAX >> 1));
        self.value = value;
        self
    }

    pub fn deploy(&mut self, at: Address, code: &[u8]) {
        let bytecode = Bytecode::new_raw(Bytes::copy_from_slice(code));
        self.db.insert_account_info(at, AccountInfo::default().with_code(bytecode));
    }

    fn tx(&self, calldata: &[u8]) -> TxEnv {
        TxEnv::builder()
            .caller(CALLER)
            .value(self.value)
            .kind(TxKind::Call(TARGET))
            .data(Bytes::copy_from_slice(calldata))
            .gas_limit(GAS_LIMIT)
            .build()
            .expect("transaction")
    }

    /// Call the contract under test. State changes are not kept.
    pub fn call(&self, calldata: &[u8]) -> Outcome {
        let context = Context::mainnet().with_db(self.db.clone()).modify_cfg_chained(|cfg| cfg.spec = SpecId::OSAKA);
        let mut evm = context.build_mainnet();
        let result = evm.transact_one(self.tx(calldata)).expect("transaction is valid");
        outcome(result, calldata)
    }

    /// The same call, with the gas of every executed opcode.
    pub fn profile(&self, calldata: &[u8]) -> (Outcome, Profile) {
        let context = Context::mainnet().with_db(self.db.clone()).modify_cfg_chained(|cfg| cfg.spec = SpecId::OSAKA);
        let mut evm = context.build_mainnet_with_inspector(Tracer::default());
        let result = evm.inspect_one_tx(self.tx(calldata)).expect("transaction is valid");
        (outcome(result, calldata), std::mem::take(&mut evm.inspector.profile))
    }
}

/// Keccak-256, as the EVM's KECCAK256 computes it: for inputs whose answer
/// depends on it.
pub fn keccak(bytes: &[u8]) -> [u8; 32] {
    revm::primitives::keccak256(bytes).0
}

pub fn from_hex(text: &str) -> Vec<u8> {
    let text = text.trim().trim_start_matches("0x");
    (0..text.len() / 2).map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).expect("hex")).collect()
}

pub fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Runtime bytecode from a forge artifact (JSON) or a file holding hex.
pub fn load_code(path: &str) -> Vec<u8> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|why| panic!("read {path}: {why}"));
    if text.trim_start().starts_with('{') {
        let artifact: serde_json::Value = serde_json::from_str(&text).expect("artifact JSON");
        return from_hex(artifact["deployedBytecode"]["object"].as_str().expect("deployedBytecode.object"));
    }
    from_hex(&text)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// PUSH1 42, PUSH0, MSTORE, PUSH1 32, PUSH0, RETURN.
    const RETURN_42: &str = "602a5f5260205ff3";

    #[test]
    fn call_reports_output_and_execution_gas() {
        let world = World::new(&from_hex(RETURN_42));

        let outcome = world.call(&[]);

        assert!(outcome.error.is_none());
        assert_eq!(outcome.output, U256::from(42).to_be_bytes::<32>().to_vec());
        // 3 + 2 + (3 + 3 for the first memory word) + 3 + 2 + 0.
        assert_eq!(outcome.gas, 16);
    }

    #[test]
    fn calldata_cost_is_not_counted() {
        let world = World::new(&from_hex(RETURN_42));

        let outcome = world.call(&[0xff; 64]);

        assert_eq!(outcome.gas, 16);
    }

    #[test]
    fn revert_is_reported() {
        // PUSH0, PUSH0, REVERT.
        let world = World::new(&from_hex("5f5ffd"));

        let outcome = world.call(&[]);

        assert_eq!(outcome.error.as_deref(), Some("execution reverted"));
        assert_eq!(outcome.gas, 4);
    }

    #[test]
    fn first_call_to_another_contract_is_cold() {
        // Twice: STATICCALL(gas, 0xb0b, 0, 0, 0, 0). The callee is a single STOP.
        let call = "5f5f5f5f73".to_string() + &"00".repeat(18) + "0b0b" + "5afa";
        let mut world = World::new(&from_hex(&format!("{call}{call}00")));
        world.deploy(address!("0x0000000000000000000000000000000000000b0b"), &[0x00]);

        let outcome = world.call(&[]);

        // Per call: four PUSH0 (8), PUSH20 (3), GAS (2); then 2600 cold, 100 warm.
        assert!(outcome.error.is_none());
        assert_eq!(outcome.gas, 2 * 13 + 2600 + 100);
    }

    #[test]
    fn profile_accounts_for_all_gas() {
        let world = World::new(&from_hex(RETURN_42));

        let (outcome, profile) = world.profile(&[]);

        let total: u64 = profile.ops.values().map(|&(gas, _)| gas).sum();
        assert_eq!(total, outcome.gas);
        assert_eq!(profile.ops["MSTORE"], (6, 1));
    }
}

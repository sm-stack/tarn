//! Runs contract bytecode in revm under Osaka rules and reports what a call
//! returns and what it costs. Gas is execution gas: the transaction's
//! intrinsic cost is taken off, so a figure is what the contract itself burns.

use revm::bytecode::opcode::OpCode;
use revm::bytecode::Bytecode;
use revm::context::result::ExecutionResult;
use revm::context::{Context, TransactionType, TxEnv};
use revm::database::{CacheDB, EmptyDB};
use revm::inspector::inspectors::GasInspector;
use revm::interpreter::interpreter::EthInterpreter;
use revm::interpreter::interpreter_types::{Jumps, MemoryTr};
use revm::interpreter::{CallInputs, CallOutcome, CreateInputs, CreateOutcome, InstructionResult, Interpreter};
use revm::primitives::hardfork::SpecId;
pub use revm::primitives::Address;
use revm::primitives::{address, Bytes, TxKind, B256, U256};
use revm::state::AccountInfo;
use revm::{DatabaseCommit, ExecuteEvm, InspectEvm, Inspector, MainBuilder, MainContext};
use std::collections::BTreeMap;

pub mod frames;

/// Where the contract under test lives.
pub const TARGET: Address = address!("0x000000000000000000000000000000000000c0de");

const CALLER: Address = address!("0x00000000000000000000000000000000000ca11e");
const GAS_LIMIT: u64 = 1 << 24; // Osaka transaction gas limit (EIP-7825)

/// The deterministic deployment proxy: at this address on every chain that
/// has it. A call's data is a salt of 32 bytes and an init code; it makes the
/// contract by CREATE2 and returns its address, so the address depends on the
/// salt and the init code alone.
pub const PROXY: Address = address!("0x4e59b44847b379578588920cA78FbF26c0B4956C");

/// The code at that address on Ethereum mainnet.
pub const PROXY_CODE: &str = "7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3";

/// What a deployment through the proxy left.
pub struct Deployed {
    pub at: Address,
    /// The code at that address.
    pub code: Vec<u8>,
    /// Execution gas of the call of the proxy: the creation and what the
    /// proxy's own code burns, without the transaction's intrinsic cost.
    pub gas: u64,
}

pub struct Outcome {
    pub output: Vec<u8>,
    /// Execution gas, without the transaction's intrinsic cost.
    pub gas: u64,
    /// Why the call did not return normally, if it did not.
    pub error: Option<String>,
    /// The call ended in REVERT; `output` is then the revert data.
    pub reverted: bool,
}

#[derive(Default)]
pub struct JumpProfile {
    pub calls: u64,
    /// Largest second argument at an FN jump (destination, return PC,
    /// first argument, second argument). Only interpreted at known sites.
    pub second: Option<u32>,
}

/// A call that goes on, or that starts, at a step of the trace.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Running {
    pub step: usize,
    /// How many calls are open, this one among them.
    pub depth: usize,
    /// Whose code runs: under DELEGATECALL not the contract it runs for.
    pub code: Address,
}

/// Gas and count per opcode, by name.
#[derive(Default)]
pub struct Profile {
    pub ops: BTreeMap<&'static str, (u64, u64)>,
    /// Indirect JUMPs, including returns from shared bodies.
    pub returns: u64,
    /// Loads and stores whose address was pushed by the preceding instruction.
    pub fixed_memory: BTreeMap<usize, u64>,
    /// Every instruction run, in order: its offset, its opcode, its gas.
    pub steps: Vec<(usize, u8, u64)>,
    /// The length of memory after each of them, in bytes.
    pub memory: Vec<usize>,
    /// Step index and address at each change of executing contract.
    pub contracts: Vec<(usize, Address)>,
    /// The call that runs, at each change of it.
    pub calls: Vec<Running>,
    /// Per-contract branch counts. PCs overlap between nested calls.
    pub jumps: BTreeMap<(Address, usize), JumpProfile>,
    /// Net gas and completed calls per STATICCALL site, excluding child steps.
    pub static_calls: BTreeMap<(Address, usize), (u64, u64)>,
    /// Whether a frame, a precompile's among them, ended for want of gas.
    /// Its caller can go on and revert, which says nothing of the code.
    pub starved: bool,
}

#[derive(Default)]
struct Tracer {
    gas: Option<GasInspector>,
    /// Calls that are open: the depth each was made at, the offset it goes
    /// on at, its step and the gas there was before it.
    forwarded: Vec<(usize, usize, usize, u64)>,
    depth: usize,
    opcode: u8,
    pc: usize,
    profile: Profile,
}

impl<CTX> Inspector<CTX, EthInterpreter> for Tracer {
    fn step(&mut self, interp: &mut Interpreter<EthInterpreter>, _: &mut CTX) {
        // A call debits forwarded gas before returning unused gas.
        // At the caller's continuation, exclude separately traced child
        // steps from the balance delta. Precompiles have no child steps.
        let caller = interp.input.target_address;
        if self
            .profile
            .contracts
            .last()
            .is_none_or(|&(_, addr)| addr != caller)
        {
            self.profile
                .contracts
                .push((self.profile.steps.len(), caller));
        }
        let (depth, code) = (self.depth, interp.input.bytecode_address.unwrap_or(caller));
        if self.profile.calls.last().is_none_or(|c| (c.depth, c.code) != (depth, code)) {
            self.profile.calls.push(Running { step: self.profile.steps.len(), depth, code });
        }
        let pc = interp.bytecode.pc();
        if let Some(&(at, resume, index, before)) = self.forwarded.last() {
            if at == depth && pc == resume {
                self.forwarded.pop();
                let child: u64 = self.profile.steps[index + 1..].iter().map(|s| s.2).sum();
                let net = before.saturating_sub(interp.gas.remaining()).saturating_sub(child);
                let (_, op, cost) = &mut self.profile.steps[index];
                let op = *op;
                let total = &mut self.profile.ops.get_mut(name(op)).expect("the call ran").0;
                *total = *total - *cost + net;
                *cost = net;
                if op == 0xfa {
                    let site = self.profile.static_calls.entry((caller, resume - 1)).or_default();
                    site.0 += net;
                    site.1 += 1;
                }
            }
        }
        let pushed = matches!(self.opcode, 0x5f..=0x7f)
            && self.pc + 1 + usize::from(self.opcode - 0x5f) == pc
            && self.profile.calls.last().is_some_and(|c| c.step < self.profile.steps.len());
        self.opcode = interp.bytecode.opcode();
        if pushed && matches!(self.opcode, 0x51 | 0x52) {
            if let Ok(address) = interp.stack.peek(0) {
                if let Ok(slot) = usize::try_from(address) {
                    *self.profile.fixed_memory.entry(slot).or_default() += 1;
                }
            }
        }
        if self.opcode == 0x56 {
            self.profile.returns += u64::from(!pushed);
            let jump = self.profile.jumps.entry((caller, pc)).or_default();
            jump.calls += 1;
            if let Ok(n) = interp.stack.peek(3) {
                jump.second = jump.second.max(u32::try_from(n).ok());
            }
        }
        if matches!(self.opcode, 0xf0..=0xf2 | 0xf4 | 0xf5 | 0xfa) {
            self.forwarded.push((depth, pc + 1, self.profile.steps.len(), interp.gas.remaining()));
        }
        self.pc = interp.bytecode.pc();
        self.gas.get_or_insert_with(GasInspector::new).step(&interp.gas);
    }

    fn step_end(&mut self, interp: &mut Interpreter<EthInterpreter>, _: &mut CTX) {
        let gas = self.gas.get_or_insert_with(GasInspector::new);
        gas.step_end(&interp.gas);
        let entry = self.profile.ops.entry(name(self.opcode)).or_default();
        entry.0 += gas.last_gas_cost();
        entry.1 += 1;
        self.profile.steps.push((self.pc, self.opcode, gas.last_gas_cost()));
        self.profile.memory.push(interp.memory.size());
    }

    fn call(&mut self, _: &mut CTX, _: &mut CallInputs) -> Option<CallOutcome> {
        self.depth += 1;
        None
    }

    fn create(&mut self, _: &mut CTX, _: &mut CreateInputs) -> Option<CreateOutcome> {
        self.depth += 1;
        None
    }

    fn create_end(&mut self, _: &mut CTX, _: &CreateInputs, _: &mut CreateOutcome) {
        self.depth -= 1;
        self.leave();
    }

    fn call_end(&mut self, _: &mut CTX, _: &CallInputs, outcome: &mut CallOutcome) {
        use InstructionResult::*;
        self.depth -= 1;
        self.leave();
        self.profile.starved |= matches!(
            outcome.result.result,
            OutOfGas | MemoryOOG | MemoryLimitOOG | PrecompileOOG | InvalidOperandOOG | ReentrancySentryOOG
        );
    }
}

impl Tracer {
    /// A call that ended with calls of its own open does not go on with them.
    fn leave(&mut self) {
        while self.forwarded.last().is_some_and(|f| f.0 > self.depth) {
            self.forwarded.pop();
        }
    }
}

pub fn name(op: u8) -> &'static str {
    OpCode::new(op).map_or("INVALID", |op| op.as_str())
}

/// What the precompile at `address` returns on `input`. None where it fails.
pub fn precompile(address: u32, input: &[u8]) -> Option<Vec<u8>> {
    // Copy the calldata to memory, STATICCALL, and end as the call did.
    let code = format!("365f5f375f5f365f61{address:04x}5afa3d5f5f3e3d5f82601857fd5bf3");
    let out = World::new(&from_hex(&code)).call(input);
    out.error.is_none().then_some(out.output)
}

/// The chain state a call runs against: the contract under test and any others.
pub struct World {
    db: CacheDB<EmptyDB>,
    /// What every call sends: nothing, unless `sending` said otherwise.
    value: U256,
    /// The gas limit of every transaction.
    limit: u64,
    /// The versioned hashes of the blobs of every `transact`.
    blobs: Vec<B256>,
    /// The rules every transaction runs under.
    spec: SpecId,
    /// What TIMESTAMP answers to every `transact`.
    time: u64,
    /// What every `transact` pays for gas.
    price: u128,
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
        let mut world = World { db: CacheDB::new(EmptyDB::new()), value: U256::ZERO, limit: GAS_LIMIT, blobs: vec![], spec: SpecId::OSAKA, time: 1, price: 0 };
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

    /// Restore a deployed contract's initial storage for a profile.
    pub fn set_storage(&mut self, at: Address, slot: U256, value: U256) {
        self.db.insert_account_storage(at, slot, value).expect("empty backing database");
    }

    /// All nonzero words, including any unexpected writes. EmptyDB has no backing slots.
    pub fn storage(&self, at: Address) -> BTreeMap<U256, U256> {
        self.db.cache.accounts[&at].storage.iter()
            .filter(|(_, v)| !v.is_zero()).map(|(&k, &v)| (k, v)).collect()
    }

    /// Provision a sender before a sequence of transactions.
    pub fn fund(&mut self, at: Address, balance: U256) {
        let info = self.db.load_account(at).expect("empty backing database").info.clone();
        self.db.insert_account_info(at, info.with_balance(balance));
    }

    /// Native balance after the last committed transaction.
    pub fn balance(&mut self, at: Address) -> U256 {
        self.db.load_account(at).expect("empty backing database").info.balance
    }

    /// Give every later transaction this gas limit.
    pub fn limiting(mut self, gas: u64) -> Self {
        self.limit = gas;
        self
    }

    /// Run every later transaction under the rules of another fork.
    pub fn under(mut self, spec: SpecId) -> Self {
        self.spec = spec;
        self
    }

    /// The time of every later `transact`. It is 1 before.
    pub fn warp(&mut self, time: u64) {
        self.time = time;
    }

    /// Every later `transact` pays this for its gas. It is 0 before.
    pub fn pricing(mut self, price: u128) -> Self {
        self.price = price;
        self
    }

    /// Every later `transact` carries blobs with these versioned hashes.
    pub fn carrying(mut self, blobs: Vec<B256>) -> Self {
        self.blobs = blobs;
        self
    }

    /// Profile a full transaction and commit its journal, including sender nonce.
    /// Each transaction gets fresh warm sets and transient storage.
    pub fn transact(&mut self, caller: Address, value: U256, data: &[u8]) -> (ExecutionResult, Profile) {
        self.transact_to(TxKind::Call(TARGET), caller, value, data)
    }

    /// The same for any recipient, or a creation whose `data` is the init code.
    pub fn transact_to(&mut self, kind: TxKind, caller: Address, value: U256, data: &[u8]) -> (ExecutionResult, Profile) {
        let nonce = self.db.load_account(caller).expect("empty backing database").info.nonce;
        let mut tx = TxEnv { caller, value, nonce, kind, gas_price: self.price, ..self.tx(data) };
        if !self.blobs.is_empty() {
            tx.tx_type = TransactionType::Eip4844 as u8;
            tx.blob_hashes = self.blobs.clone();
            tx.max_fee_per_blob_gas = 1;
        }
        let time = U256::from(self.time);
        let context = Context::mainnet().with_db(&mut self.db).modify_cfg_chained(|cfg| cfg.set_spec_and_mainnet_gas_params(self.spec))
            .modify_block_chained(|block| block.timestamp = time);
        let mut evm = context.build_mainnet_with_inspector(Tracer::default());
        let result = evm.inspect_one_tx(tx).expect("transaction is valid");
        let state = evm.finalize();
        let profile = std::mem::take(&mut evm.inspector.profile);
        drop(evm);
        self.db.commit(state);
        (result, profile)
    }

    /// Send `init` to the deployment proxy with `salt`, and keep what it
    /// makes: the contract is in this world afterwards. An error where the
    /// proxy reverts, which is what it does when the creation fails.
    pub fn create(&mut self, salt: &[u8; 32], init: &[u8]) -> Result<Deployed, String> {
        self.deploy(PROXY, &from_hex(PROXY_CODE));
        let calldata = [&salt[..], init].concat();
        let context = Context::mainnet().with_db(self.db.clone()).modify_cfg_chained(|cfg| cfg.set_spec_and_mainnet_gas_params(self.spec));
        let mut evm = context.build_mainnet();
        let result = evm.transact_one(self.tx_to(PROXY, &calldata)).expect("transaction is valid");
        // What the transaction did to its sender is not kept: the next one is
        // again its first.
        let mut state = evm.finalize();
        state.remove(&CALLER);
        let outcome = outcome(result, &calldata);
        if let Some(why) = outcome.error {
            return Err(format!("the proxy made no contract: {why}"));
        }
        self.db.commit(state);
        let at = Address::from_slice(&outcome.output);
        Ok(Deployed { at, code: self.code_at(at), gas: outcome.gas })
    }

    /// The code at an address: nothing where there is no contract.
    pub fn code_at(&mut self, at: Address) -> Vec<u8> {
        let account = self.db.load_account(at).expect("an account");
        account.info.code.as_ref().map_or(vec![], |code| code.original_byte_slice().to_vec())
    }

    fn tx(&self, calldata: &[u8]) -> TxEnv {
        self.tx_to(TARGET, calldata)
    }

    fn tx_to(&self, to: Address, calldata: &[u8]) -> TxEnv {
        TxEnv::builder()
            .caller(CALLER)
            .value(self.value)
            .kind(TxKind::Call(to))
            .data(Bytes::copy_from_slice(calldata))
            .gas_limit(self.limit)
            .build()
            .expect("transaction")
    }

    /// Call the contract under test. State changes are not kept.
    pub fn call(&self, calldata: &[u8]) -> Outcome {
        self.call_at(TARGET, calldata)
    }

    /// Execute a call at an address installed in this world, including CREATE2 deployments.
    pub fn call_at(&self, at: Address, calldata: &[u8]) -> Outcome {
        let context = Context::mainnet().with_db(self.db.clone()).modify_cfg_chained(|cfg| cfg.set_spec_and_mainnet_gas_params(self.spec));
        let mut evm = context.build_mainnet();
        let result = evm.transact_one(self.tx_to(at, calldata)).expect("transaction is valid");
        outcome(result, calldata)
    }

    /// Whether a transaction can pay for this data before its first opcode,
    /// with the floor of EIP-7623. One that cannot is not valid.
    pub fn affords(&self, calldata: &[u8]) -> bool {
        let tokens = calldata.iter().map(|&b| if b == 0 { 1 } else { 4 }).sum::<u64>();
        intrinsic_gas(calldata).max(21_000 + 10 * tokens) <= self.limit
    }

    /// Whether a call used so much that a frame of it can have starved. An
    /// inner call takes all but a 64th of the gas and burns what it takes.
    pub fn near_limit(&self, calldata: &[u8], out: &Outcome) -> bool {
        let given = self.limit.saturating_sub(intrinsic_gas(calldata));
        out.gas >= given - given / 32
    }

    /// The same call, with the gas of every executed opcode.
    pub fn profile(&self, calldata: &[u8]) -> (Outcome, Profile) {
        let context = Context::mainnet().with_db(self.db.clone()).modify_cfg_chained(|cfg| cfg.set_spec_and_mainnet_gas_params(self.spec));
        let mut evm = context.build_mainnet_with_inspector(Tracer::default());
        let result = evm.inspect_one_tx(self.tx(calldata)).expect("transaction is valid");
        (outcome(result, calldata), std::mem::take(&mut evm.inspector.profile))
    }
}

/// An init code for `runtime`: ten bytes that return what follows them.
/// PUSH2 length, DUP1, PUSH1 10, PUSH0, CODECOPY, PUSH0, RETURN.
pub fn init_code(runtime: &[u8]) -> Vec<u8> {
    let length = u16::try_from(runtime.len()).expect("a code of fewer than 65,536 bytes");
    let mut init = vec![0x61, (length >> 8) as u8, length as u8, 0x80, 0x60, 0x0a, 0x5f, 0x39, 0x5f, 0xf3];
    init.extend_from_slice(runtime);
    init
}

/// The address CREATE2 gives a contract made by `maker` with `salt` from
/// `init`: the last 20 bytes of the hash of 0xff, the maker, the salt and
/// the init code's hash.
pub fn create2_address(maker: Address, salt: &[u8; 32], init: &[u8]) -> Address {
    let preimage = [&[0xff][..], maker.as_slice(), &salt[..], &keccak(init)[..]].concat();
    Address::from_slice(&keccak(&preimage)[12..])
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
    fn profile_distinguishes_pushed_targets_and_addresses() {
        // Jump to 5 with 7 as the return address. Store at 0, load twice
        // at 128 and once at a computed address.
        let code = from_hex("60076005565b565b5f5f526080515061008051505f5f015100");
        let (result, profile) = World::new(&code).profile(&[]);
        assert_eq!(result.error, None);
        assert_eq!(profile.returns, 1);
        assert_eq!(profile.fixed_memory, BTreeMap::from([(0, 1), (128, 2)]));
    }

    #[test]
    fn a_precompile_answers_or_fails_as_it_does_for_a_contract() {
        // A digest, the identity, a sum of points on no curve, P256Verify of
        // what is no signature, and an address without a precompile.
        let digest = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
        assert_eq!(precompile(2, &[]), Some(from_hex(digest)));
        assert_eq!(precompile(4, &[7; 40]), Some(vec![7; 40]));
        assert_eq!(precompile(6, &[1; 128]), None);
        assert_eq!(precompile(0x100, &[1; 160]), Some(vec![]));
        assert_eq!(precompile(0x99, &[1]), Some(vec![]));
    }

    #[test]
    fn osaka_comparisons_and_leading_zeroes() {
        let gt = World::new(&from_hex("6020355f35115f5260205ff3"));
        let sgt = World::new(&from_hex("6020355f35135f5260205ff3"));
        let clz = World::new(&from_hex("5f351e5f5260205ff3"));
        let mut words = vec![[0; 32], [0xff; 32]];
        let mut seed = [1; 32];
        for bit in 0..256 {
            let mut power = [0; 32];
            power[31 - bit / 8] = 1 << (bit % 8);
            seed = keccak(&seed);
            words.extend([power, seed]);
        }
        for (i, a) in words.iter().enumerate() {
            let count = a.iter().position(|&b| b != 0).map_or(256, |j| 8 * j + a[j].leading_zeros() as usize);
            let (out, profile) = clz.profile(a);
            assert_eq!(out.output, U256::from(count).to_be_bytes::<32>());
            assert_eq!(profile.ops["CLZ"], (5, 1));
            for b in [a, &words[(i + 1) % words.len()]] {
                let data = [*a, *b].concat();
                let signed = if (a[0] ^ b[0]) >= 128 { a[0] < 128 } else { a > b };
                for (vm, expected) in [(&gt, a > b), (&sgt, signed)] {
                    assert_eq!(vm.call(&data).output, U256::from(expected as u8).to_be_bytes::<32>());
                }
            }
        }
    }

    #[test]
    fn a_starved_inner_frame_is_told_from_a_revert() {
        // Arrange: a caller that reverts where its callee fails.
        let callee = address!("0x0000000000000000000000000000000000000bad");
        let caller = from_hex("5f5f5f5f610bad5afa600f575f5ffd5b00");
        let run = |code: &str| {
            let mut world = World::new(&caller);
            world.deploy(callee, &from_hex(code));
            let (out, trace) = world.profile(&[]);
            (out.reverted, trace.starved, world.near_limit(&[], &out))
        };

        // Act: an endless loop, a REVERT, an INVALID and a STOP.
        let ended = ["5b5f56", "5f5ffd", "fe", "00"].map(run);

        // Assert: INVALID burns the gas too, but was not short of it.
        assert_eq!(ended, [(true, true, true), (true, false, false), (true, false, true), (false, false, false)]);
        let (out, trace) = World::new(&from_hex("5b5f56")).profile(&[]);
        assert!(trace.starved && out.error.unwrap().starts_with("OutOfGas"));
    }

    #[test]
    fn mcopy_reads_a_snapshot_even_for_unaligned_overlap() {
        let data: Vec<u8> = (0..128).collect();
        for (dst, src, len) in [(1, 0, 91), (0, 1, 91), (65, 2, 33), (17, 17, 64), (255, 255, 0)] {
            let mut code = from_hex("60805f5f37");
            code.extend([0x60, len, 0x60, src, 0x60, dst, 0x5e, 0x60, 128, 0x5f, 0xf3]);
            let mut expected = data.clone();
            if len > 0 {
                expected.copy_within(src as usize..(src + len) as usize, dst as usize);
            }
            let (out, profile) = World::new(&code).profile(&data);
            assert_eq!(out.output, expected);
            assert_eq!(profile.ops["MCOPY"], (3 + 3 * u64::from(len).div_ceil(32), 1));
        }
    }

    #[test]
    fn extcodecopy_masks_the_address_and_zero_pads() {
        let mut code = from_hex("6006600160037f");
        code.extend([0xff; 12]);
        code.extend(PROXY.as_slice());
        code.extend(from_hex("3c600a5ff3"));
        let mut world = World::new(&code);
        world.deploy(PROXY, &[0x60, 0x42, 0x5f, 0x52]);
        assert_eq!(world.call(&[]).output, [0, 0, 0, 0x42, 0x5f, 0x52, 0, 0, 0, 0]);
    }

    #[test]
    fn profile_excludes_unused_precompile_gas() {
        // Empty input to SHA-256, twice, with full gas forwarding.
        let world = World::new(&from_hex("60205f5f5f60025f19fa5060205f5f5f60025f19fa5000"));
        let (out, trace) = world.profile(&[]);
        assert!(out.error.is_none());
        assert_eq!(trace.ops["STATICCALL"], (323, 2));
        assert_eq!(trace.steps.iter().map(|x| x.2).sum::<u64>(), out.gas);
        assert_eq!(trace.ops.values().map(|x| x.0).sum::<u64>(), out.gas);
    }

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
    fn osaka_budget_includes_intrinsic_gas() {
        // Return GAS at entry, after the opcode's own two gas.
        let world = World::new(&from_hex("5a5f5260205ff3"));
        let data = [0x01, 0, 0xff];
        let expected = U256::from((1 << 24) - intrinsic_gas(&data) - 2);
        for out in [world.call(&data), world.profile(&data).0] {
            assert_eq!(out.output, expected.to_be_bytes::<32>());
        }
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
    fn satellite_profile_excludes_child_execution_and_refunded_gas() {
        let mut world = World::new(&from_hex("5f5f5f5f610b0b5afa00"));
        world.deploy(address!("0x0000000000000000000000000000000000000b0b"), &from_hex(RETURN_42));
        let (out, trace) = world.profile(&[]);
        assert_eq!(
            trace.contracts,
            [
                (0, TARGET),
                (7, address!("0x0000000000000000000000000000000000000b0b")),
                (7 + 6, TARGET)
            ]
        );
        assert_eq!(trace.ops["STATICCALL"], (2600, 1));
        assert_eq!(out.gas, trace.steps.iter().map(|s| s.2).sum::<u64>());
    }

    #[test]
    fn satellite_precompile_at_same_pc_is_a_separate_site() {
        let child = address!("0x0000000000000000000000000000000000000b0b");
        let mut world = World::new(&from_hex("5f5f5f5f610b0b5afa00"));
        world.deploy(child, &from_hex("5f5f5f5f6100025afa00"));
        let (out, trace) = world.profile(&[]);
        assert!(out.error.is_none());
        assert_eq!(trace.static_calls[&(TARGET, 8)], (2600, 1));
        assert_eq!(trace.static_calls[&(child, 8)], (160, 1));
        assert_eq!(trace.ops["STATICCALL"], (2760, 2));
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

    /// Reverts unless the code at `at` has the hash `hash`: PUSH32 hash,
    /// PUSH20 at, EXTCODEHASH, EQ, PUSH1 62, JUMPI, PUSH0, PUSH0, REVERT,
    /// JUMPDEST, STOP.
    fn hash_check(at: Address, hash: [u8; 32]) -> Vec<u8> {
        from_hex(&format!("7f{}73{}3f14603e575f5ffd5b00", to_hex(&hash), to_hex(at.as_slice())))
    }

    #[test]
    fn the_proxy_puts_the_runtime_code_at_the_create2_address() {
        let runtime = from_hex(RETURN_42);
        let init = init_code(&runtime);
        let mut world = World::new(&[]);

        let deployed = world.create(&[0; 32], &init).expect("a contract");

        assert_eq!(deployed.code, runtime);
        assert_eq!(deployed.at, create2_address(PROXY, &[0; 32], &init));
        assert_eq!(world.code_at(deployed.at), runtime);
    }

    #[test]
    fn a_code_of_more_than_255_bytes_comes_back_whole() {
        // STOP, then bytes that are never run.
        let runtime: Vec<u8> = (0..0x1234u32).map(|i| if i == 0 { 0 } else { (i % 251) as u8 }).collect();
        let mut world = World::new(&[]);

        let deployed = world.create(&[0; 32], &init_code(&runtime)).expect("a contract");

        assert_eq!(deployed.code, runtime);
    }

    #[test]
    fn a_second_creation_at_the_same_address_is_an_error() {
        let init = init_code(&from_hex(RETURN_42));
        let mut world = World::new(&[]);
        world.create(&[0; 32], &init).expect("a contract");

        let again = world.create(&[0; 32], &init);

        assert!(again.is_err());
    }

    #[test]
    fn a_code_over_the_size_limit_is_not_created() {
        let runtime = vec![0; 24_577];
        let mut world = World::new(&[]);

        let deployed = world.create(&[0; 32], &init_code(&runtime));

        assert!(deployed.is_err());
    }

    #[test]
    fn a_check_of_the_hash_passes_on_the_code_deployed() {
        let runtime = from_hex(RETURN_42);
        let init = init_code(&runtime);
        let at = create2_address(PROXY, &[0; 32], &init);
        let mut world = World::new(&hash_check(at, keccak(&runtime)));
        world.create(&[0; 32], &init).expect("a contract");

        let outcome = world.call(&[]);

        assert!(outcome.error.is_none());
    }

    #[test]
    fn a_check_of_the_hash_reverts_on_another_code_at_the_address() {
        let runtime = from_hex(RETURN_42);
        let at = create2_address(PROXY, &[0; 32], &init_code(&runtime));
        let mut world = World::new(&hash_check(at, keccak(&runtime)));
        // The same code but for the number it returns.
        world.deploy(at, &from_hex("602b5f5260205ff3"));

        let outcome = world.call(&[]);

        assert!(outcome.reverted);
    }

    #[test]
    fn a_check_of_the_hash_reverts_where_no_code_is_at_the_address() {
        let runtime = from_hex(RETURN_42);
        let at = create2_address(PROXY, &[0; 32], &init_code(&runtime));
        let world = World::new(&hash_check(at, keccak(&runtime)));

        let outcome = world.call(&[]);

        assert!(outcome.reverted);
    }

    #[test]
    fn a_call_of_an_address_with_no_code_succeeds_with_no_answer() {
        // STATICCALL(gas, 0xb0b, 0, 0, 0, 0), then its result and the length
        // of what came back, each a word. A caller that wants an answer has
        // to look at the length: the call itself does not fail.
        let call = "5f5f5f5f73".to_string() + &"00".repeat(18) + "0b0b" + "5afa";
        let world = World::new(&from_hex(&format!("{call}5f523d60205260405ff3")));

        let outcome = world.call(&[]);

        assert!(outcome.error.is_none());
        assert_eq!(outcome.output[..32], U256::from(1).to_be_bytes::<32>());
        assert_eq!(outcome.output[32..], U256::ZERO.to_be_bytes::<32>());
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

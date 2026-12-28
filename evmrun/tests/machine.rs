//! formal/Tarn/Machine.lean against revm: SIGNEXTEND, and what a callee
//! sees that is called for good (a STATICCALL with all of the gas). Then
//! formal/Tarn/Tx/Bundle.lean: a DELEGATECALL of that kind. The
//! expected words are in machine/*.txt, which formal/Test/MachineTest.lean
//! and formal/Test/Tx/Bundle.lean read too, so that the model and revm are
//! held to the same lines.
use evmrun::{from_hex, to_hex};
use revm::bytecode::Bytecode;
use revm::context::result::ExecutionResult;
use revm::context::{Context, TxEnv};
use revm::database::{CacheDB, EmptyDB};
use revm::interpreter::{CallInputs, CallOutcome};
use revm::primitives::hardfork::SpecId;
use revm::primitives::{address, Address, Bytes, TxKind, U256};
use revm::state::AccountInfo;
use revm::{ExecuteEvm, InspectEvm, Inspector, MainBuilder, MainContext};

const SENDER: Address = address!("0000000000000000000000000000000000000abc");
const ROOT: Address = address!("0000000000000000000000000000000000001000");
const CALLEE: Address = address!("0000000000000000000000000000000000002000");
const NEXT: Address = address!("0000000000000000000000000000000000003000");
/// 2023-11-14, far from every other word of these tests.
const NOW: u64 = 1_700_000_000;
/// Returns its CALLER, as NEXT does in the closed calls.
const THIRD: Address = address!("0000000000000000000000000000000000004000");

/// Returns the second word of the data, extended from the byte that the
/// first names.
const SIGNEXTEND: &str = "6020355f350b5f5260205ff3";
/// Calls CALLEE with no data and `W - 1` gas. Returns whether that succeeded
/// as a word, and then the whole return buffer.
const ROOT_CODE: &str = "5f5f5f5f6120005f19fa5f523d5f60203e3d6020015ff3";
/// Returns its CALLER.
const NEXT_CODE: &str = "335f5260205ff3";
/// At CALLEE: sends the call on to NEXT with DELEGATECALL and `W - 1` gas, and
/// hands back what it hears. It takes the first byte off what NEXT reverts
/// with, and halts where there is none.
const ROUTER_CODE: &str = "365f5f375f5f365f6130005f19f4601c5760013d038060015f3e5ffd5b3d5f5f3e3d5ff3";
/// Hands the call on as ROUTER_CODE does, and returns its own slot 0 after it.
const READER_CODE: &str = "5f5f365f6130005f19f46010575f5ffd5b5f545f5260205ff3";

/// How the frame of CALLEE ended, and its bytes.
#[derive(Default)]
struct Ending(Option<(&'static str, String)>);

impl<CTX> Inspector<CTX> for Ending {
    fn call_end(&mut self, _: &mut CTX, inputs: &CallInputs, outcome: &mut CallOutcome) {
        if inputs.bytecode_address == CALLEE {
            let result = outcome.result.result;
            let ending = if result.is_ok() { "return" } else if result.is_revert() { "revert" } else { "halt" };
            self.0 = Some((ending, to_hex(&outcome.result.output)));
        }
    }
}

/// What a call of `to` with this value and data comes to, and how CALLEE ended in it.
fn observe(to: Address, codes: &[(Address, &str)], value: u64, data: &[u8]) -> (ExecutionResult, Ending) {
    let mut db = CacheDB::new(EmptyDB::new());
    db.insert_account_info(SENDER, AccountInfo::default().with_balance(U256::from(value)));
    for &(at, code) in codes {
        let code = Bytecode::new_raw(Bytes::from(from_hex(code)));
        db.insert_account_info(at, AccountInfo::default().with_code(code));
    }
    let mut evm = Context::mainnet()
        .with_db(db)
        .modify_cfg_chained(|cfg| cfg.set_spec_and_mainnet_gas_params(SpecId::OSAKA))
        .modify_block_chained(|block| block.timestamp = U256::from(NOW))
        .build_mainnet_with_inspector(Ending::default());
    let tx = TxEnv::builder().caller(SENDER).kind(TxKind::Call(to)).value(U256::from(value));
    let tx = tx.data(Bytes::copy_from_slice(data)).gas_limit(1 << 20);
    let result = evm.inspect_one_tx(tx.build().unwrap()).unwrap();
    (result, evm.inspector)
}

/// The bytes that a call of `ROOT` returns.
fn run(codes: &[(Address, &str)], data: &[u8]) -> Vec<u8> {
    match observe(ROOT, codes, 0, data).0 {
        ExecutionResult::Success { output, .. } => output.into_data().to_vec(),
        other => panic!("{other:?}"),
    }
}

/// The fields of each line that is no comment.
fn rows<const N: usize>(text: &str) -> Vec<[&str; N]> {
    let lines = text.lines().filter(|l| !l.starts_with('#'));
    lines.map(|l| l.split(' ').collect::<Vec<_>>().try_into().unwrap()).collect()
}

#[test]
fn signextend_is_the_model() {
    let rows = rows::<3>(include_str!("machine/signextend.txt"));
    assert_eq!(rows.len(), 54);
    for [byte, word, extended] in rows {
        let data = from_hex(&format!("{byte}{word}"));

        let output = run(&[(ROOT, SIGNEXTEND)], &data);

        assert_eq!(to_hex(&output), extended, "byte {byte} of {word}");
    }
}

#[test]
fn a_closed_callee_sees_what_the_model_says() {
    let rows = rows::<4>(include_str!("machine/closed.txt"));
    assert_eq!(rows.len(), 13);
    for [name, callee, success, answer] in rows {
        let output = run(&[(ROOT, ROOT_CODE), (CALLEE, callee), (NEXT, NEXT_CODE)], &[]);

        let (word, data) = output.split_at(32);
        assert_eq!(U256::from_be_slice(word), success.parse::<U256>().unwrap(), "{name}");
        assert_eq!(to_hex(data), answer.trim_start_matches('-'), "{name}");
    }
}

#[test]
fn a_closed_delegate_does_what_the_model_says() {
    let rows = rows::<6>(include_str!("machine/delegated.txt"));
    assert_eq!(rows.len(), 23);
    for [name, frame, facet, ending, bytes, log] in rows {
        let router = if frame == "reads" { READER_CODE } else { ROUTER_CODE };
        let codes = [(ROOT, ROOT_CODE), (CALLEE, router), (NEXT, facet), (THIRD, NEXT_CODE)];
        let (to, value, data): (_, _, &[u8]) = if frame == "static" { (ROOT, 0, &[]) } else { (CALLEE, 7, &[1, 2, 3]) };

        let (result, seen) = observe(to, &codes, value, data);

        let expected = (ending, bytes.trim_start_matches('-').to_string());
        assert_eq!(seen.0, Some(expected), "{name} in a {frame} frame");
        let logs = result.logs().iter().map(|l| {
            let topics: String = l.topics().iter().map(|t| to_hex(t.as_slice())).collect();
            format!("{}/{topics}/{}", to_hex(l.address.as_slice()).trim_start_matches('0'), to_hex(&l.data.data))
        });
        let logs: Vec<String> = logs.collect();
        assert_eq!(logs, if log == "-" { vec![] } else { vec![log.to_string()] }, "the log of {name}");
    }
}

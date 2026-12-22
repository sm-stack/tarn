//! formal/Tarn/Machine.lean against revm: SIGNEXTEND, and what a callee
//! sees that is called for good (a STATICCALL with all of the gas). The
//! expected words are in machine/*.txt, which formal/Test/MachineProbe.lean
//! reads too, so that the model and revm are held to the same lines.
use evmrun::{from_hex, to_hex};
use revm::bytecode::Bytecode;
use revm::context::result::ExecutionResult;
use revm::context::{Context, TxEnv};
use revm::database::{CacheDB, EmptyDB};
use revm::primitives::hardfork::SpecId;
use revm::primitives::{address, Address, Bytes, TxKind, U256};
use revm::state::AccountInfo;
use revm::{ExecuteEvm, MainBuilder, MainContext};

const SENDER: Address = address!("0000000000000000000000000000000000000abc");
const ROOT: Address = address!("0000000000000000000000000000000000001000");
const CALLEE: Address = address!("0000000000000000000000000000000000002000");
const NEXT: Address = address!("0000000000000000000000000000000000003000");
/// 2023-11-14, far from every other word of these tests.
const NOW: u64 = 1_700_000_000;

/// Returns the second word of the data, extended from the byte that the
/// first names.
const SIGNEXTEND: &str = "6020355f350b5f5260205ff3";
/// Calls CALLEE with no data and `W - 1` gas. Returns whether that succeeded
/// as a word, and then the whole return buffer.
const ROOT_CODE: &str = "5f5f5f5f6120005f19fa5f523d5f60203e3d6020015ff3";
/// Returns its CALLER.
const NEXT_CODE: &str = "335f5260205ff3";

/// The bytes that a call of `ROOT` returns.
fn run(codes: &[(Address, &str)], data: &[u8]) -> Vec<u8> {
    let mut db = CacheDB::new(EmptyDB::new());
    for &(at, code) in codes {
        let code = Bytecode::new_raw(Bytes::from(from_hex(code)));
        db.insert_account_info(at, AccountInfo::default().with_code(code));
    }
    let mut evm = Context::mainnet()
        .with_db(db)
        .modify_cfg_chained(|cfg| cfg.set_spec_and_mainnet_gas_params(SpecId::OSAKA))
        .modify_block_chained(|block| block.timestamp = U256::from(NOW))
        .build_mainnet();
    let tx = TxEnv::builder().caller(SENDER).kind(TxKind::Call(ROOT)).data(Bytes::copy_from_slice(data)).gas_limit(1 << 20);
    match evm.transact_one(tx.build().unwrap()).unwrap() {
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
    assert_eq!(rows.len(), 11);
    for [name, callee, success, answer] in rows {
        let output = run(&[(ROOT, ROOT_CODE), (CALLEE, callee), (NEXT, NEXT_CODE)], &[]);

        let (word, data) = output.split_at(32);
        assert_eq!(U256::from_be_slice(word), success.parse::<U256>().unwrap(), "{name}");
        assert_eq!(to_hex(data), answer.trim_start_matches('-'), "{name}");
    }
}

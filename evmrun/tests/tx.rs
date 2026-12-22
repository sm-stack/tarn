//! Run the generated two-selector witness in a fresh Osaka world per case.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, Bytes, Log, B256, U256};
use std::collections::BTreeMap;

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const OTHER: Address = address!("0000000000000000000000000000000000000309");
const FULL: Address = address!("1111111111111111111111111111111111111111");
const UNIT: u64 = 1_000_000_000_000_000_000;

fn slot(account: Address) -> U256 {
    let mut preimage = [0; 64];
    preimage[..32].copy_from_slice(account.into_word().as_slice());
    U256::from_be_bytes(keccak(&preimage))
}

fn input(signature: &str, args: &[B256]) -> Vec<u8> {
    let mut data = keccak(signature.as_bytes())[..4].to_vec();
    for arg in args {
        data.extend_from_slice(arg.as_slice());
    }
    data
}

fn word(n: u64) -> B256 {
    U256::from(n).into()
}

fn balances(other: Address, debit: u64, credit: U256) -> BTreeMap<U256, U256> {
    [(slot(SENDER), U256::from(debit)), (slot(other), credit)]
        .into_iter()
        .filter(|(_, n)| !n.is_zero())
        .collect()
}

fn seeded(code: &[u8], other: Address, debit: u64, credit: U256) -> World {
    let mut world = World::new(code);
    world.fund(SENDER, U256::ONE);
    for (key, amount) in balances(other, debit, credit) {
        world.set_storage(TARGET, key, amount);
    }
    world
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/tx osaka"]
fn transfer_osaka() {
    let code = load_code("../tests/tx/formal/Witness.hex");
    let seven = U256::from(7);
    let signature = "transfer(address,uint256)";
    let panic = input("Panic(uint256)", &[word(0x11)]);
    let topic = keccak(b"Transfer(address,address,uint256)").into();
    for (name, other, initial, credit, to, amount, writes, success) in [
        ("normal", OTHER, 100, seven, OTHER, 40, 2, true),
        ("new-balance", OTHER, 100, U256::ZERO, OTHER, 40, 2, true),
        ("empty-sender", OTHER, 100, seven, OTHER, 100, 2, true),
        ("self", OTHER, 100, seven, SENDER, 40, 2, true),
        ("insufficient", OTHER, 100, seven, OTHER, 101, 0, false),
        ("overflow", OTHER, 100, U256::MAX, OTHER, 1, 1, false),
        ("zero", OTHER, 100, seven, OTHER, 0, 2, true),
        (
            "unit",
            FULL,
            UNIT * 2,
            U256::from(UNIT),
            FULL,
            UNIT,
            2,
            true,
        ),
        ("unit-new", FULL, UNIT * 2, U256::ZERO, FULL, UNIT, 2, true),
    ] {
        let mut world = seeded(&code, other, initial, credit);
        let data = input(signature, &[to.into_word(), word(amount)]);
        let (result, trace) = world.transact(SENDER, U256::ZERO, &data);
        let expected = if success && to != SENDER {
            balances(other, initial - amount, credit + U256::from(amount))
        } else {
            balances(other, initial, credit)
        };
        assert_eq!(world.storage(TARGET), expected, "{name}");
        assert_eq!(result.is_success(), success, "{name}");
        if success {
            let log = Log::new(
                TARGET,
                vec![topic, SENDER.into_word(), to.into_word()],
                Bytes::copy_from_slice(word(amount).as_slice()),
            )
            .unwrap();
            assert_eq!(
                result.output().unwrap().as_ref(),
                word(1).as_slice(),
                "{name}"
            );
            assert_eq!(result.logs(), &[log], "{name}");
        } else {
            assert!(
                matches!(&result, ExecutionResult::Revert { output, .. } if output.as_ref() == panic),
                "{name}"
            );
            assert!(result.logs().is_empty(), "{name}");
        }
        let count = |op| trace.steps.iter().filter(|s| s.1 == op).count();
        assert_eq!(count(0x55), writes, "{name}");
        assert_eq!(count(0xa3), usize::from(success), "{name}");
        let execution: u64 = trace.steps.iter().map(|s| s.2).sum();
        let used = result.tx_gas_used();
        match name {
            "unit" => assert_eq!(used, 33_755),
            "unit-new" => assert_eq!(used, 50_855),
            "self" => assert_eq!(result.gas().final_refunded(), 2_800),
            _ => {}
        }
        println!(
            "{name} gasUsed={used} execution={execution} refund={}",
            result.gas().final_refunded()
        );
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/tx osaka"]
fn read_and_reject_osaka() {
    let code = load_code("../tests/tx/formal/Witness.hex");
    let seven = U256::from(7);
    let balance = "balanceOf(address)";
    let transfer = "transfer(address,uint256)";
    let mut world = seeded(&code, OTHER, 100, seven);
    for (name, data, value, success) in [
        ("balanceOf", input(balance, &[OTHER.into_word()]), 0, true),
        ("unknown", from_hex("deadbeef"), 0, false),
        (
            "nonpayable",
            input(transfer, &[OTHER.into_word(), word(40)]),
            1,
            false,
        ),
        ("short-transfer", input(transfer, &[]), 0, false),
        ("short-balance", input(balance, &[]), 0, false),
        (
            "bad-balance-address",
            input(balance, &[B256::repeat_byte(0xff)]),
            0,
            false,
        ),
        (
            "bad-transfer-address",
            input(transfer, &[B256::repeat_byte(0xff), word(1)]),
            0,
            false,
        ),
    ] {
        let (result, trace) = world.transact(SENDER, U256::from(value), &data);
        if success {
            assert!(result.is_success(), "{name}");
            assert_eq!(result.output().unwrap().as_ref(), word(7).as_slice());
        } else {
            assert!(
                matches!(&result, ExecutionResult::Revert { output, .. } if output.is_empty()),
                "{name}"
            );
        }
        assert!(trace.steps.iter().all(|s| s.1 != 0x55), "{name}");
        assert!(result.logs().is_empty(), "{name}");
        assert_eq!(world.balance(TARGET), U256::ZERO, "{name}");
        assert_eq!(world.storage(TARGET), balances(OTHER, 100, seven), "{name}");
        println!("{name} gasUsed={}", result.tx_gas_used());
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/tx osaka"]
fn effects_multiword_osaka() {
    let mut w = World::new(&load_code("../tests/tx/out/Effects.hex"));
    w.fund(SENDER, U256::ONE);
    w.set_storage(
        TARGET,
        U256::from_be_bytes(SENDER.into_word().0),
        U256::from(42),
    );
    let (result, trace) = w.transact(SENDER, U256::ZERO, &[]);
    assert!(result.is_success());
    let expected = [SENDER.into_word(), TARGET.into_word(), word(42), word(42)];
    assert_eq!(
        result.output().unwrap().as_ref(),
        expected.map(|x| x.0).as_flattened()
    );
    let ops: Vec<_> = trace
        .steps
        .iter()
        .map(|s| s.1)
        .filter(|op| matches!(op, 0x30 | 0x33 | 0x54 | 0x55 | 0x5c | 0x5d | 0xa0..=0xa4))
        .collect();
    // The source reads the slot twice, writes it twice and reads back the
    // transient word it wrote. One of each is left, in the source's order.
    assert_eq!(ops, [0x33, 0x30, 0x54, 0x55, 0x5d, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4]);
}

//! Exercise generated external tables against fresh Osaka worlds.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, Log, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");

fn selector(sig: &str) -> Vec<u8> {
    keccak(sig.as_bytes())[..4].to_vec()
}

fn word(x: u64) -> [u8; 32] {
    U256::from(x).to_be_bytes()
}

fn run(code: &[u8], value: u64, input: &[u8]) -> Vec<u8> {
    let mut world = World::new(code);
    world.fund(SENDER, U256::from(20));
    let (r, _) = world.transact(SENDER, U256::from(value), input);
    assert!(r.is_success(), "{r:?}");
    assert!(r.logs().is_empty());
    assert!(world.storage(TARGET).is_empty());
    r.output().unwrap().to_vec()
}

fn exercise(site: &str, update: &str, query: &str, event: &str, base: u64) {
    let code = load_code(&format!("../tests/{site}/out/Api.hex"));
    let mut world = World::new(&code);
    world.fund(SENDER, U256::from(20));
    let mut data = selector(&format!("{update}(address,uint256,bool)"));
    let read = selector(query);
    let who = SENDER.into_word();
    data.extend(who.as_slice());
    data.extend(word(42));
    data.extend(word(1));
    let (r, _) = world.transact(SENDER, U256::ONE, &data);
    assert!(r.is_success(), "{site}: {r:?}");
    assert_eq!(r.output().unwrap().as_ref(), word(42));
    let topic = keccak(format!("{event}(address,uint256,bool,uint256)").as_bytes());
    let log = Log::new(
        TARGET,
        vec![topic.into(), who, word(1).into()],
        [word(42), word(42)].concat().into(),
    )
    .unwrap();
    assert_eq!(r.logs(), &[log]);
    let slot = |base: [u8; 32]| keccak(&[who.as_slice(), &base].concat());
    let key = U256::from_be_bytes(slot(slot(word(base + 3))));
    let storage = world.storage(TARGET);
    assert_eq!(storage.len(), 4);
    assert_eq!(storage[&key], U256::from(42));
    assert_eq!(
        storage[&U256::from(base)],
        U256::from_be_slice(who.as_slice())
    );
    assert_eq!(storage[&U256::from(base + 1)], U256::from(42));
    assert_eq!(storage[&U256::from(base + 2)], U256::ONE);
    let (r, _) = world.transact(SENDER, U256::ZERO, &read);
    assert!(r.is_success(), "{site}: {r:?}");
    assert_eq!(r.output().unwrap().as_ref(), word(42));
    assert!(r.logs().is_empty());
    let mut dirty_address = data.clone();
    dirty_address[4] = 1;
    let mut dirty_bool = data.clone();
    dirty_bool[99] = 2;
    for (value, input) in [
        (1, &read[..]),
        (0, &data[..99]),
        (0, &dirty_address[..]),
        (0, &dirty_bool[..]),
        (0, &[0; 4][..]),
        (0, &read[..3]),
    ] {
        let (r, _) = world.transact(SENDER, U256::from(value), input);
        assert!(
            matches!(r, ExecutionResult::Revert { ref output, .. } if output.is_empty()),
            "{r:?}"
        );
    }
    assert_eq!(world.storage(TARGET), storage);
}

fn check_context(site: &str, sig: &str, block: u8) {
    // Independent reference stores each opcode's result immediately.
    let mut reference = Vec::new();
    for (i, op) in [
        0x32, 0x3a, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x4a,
    ]
    .into_iter()
    .enumerate()
    {
        if op == 0x40 {
            reference.extend([0x60, block]);
        }
        reference.extend([op, 0x61, (i >> 3) as u8, (i * 32) as u8, 0x52]);
    }
    reference.extend([0x61, 1, 128, 0x5f, 0xf3]);
    let code = load_code(&format!("../tests/{site}/out/Context.hex"));
    let input = selector(sig);
    let actual = run(&code, 7, &input);
    assert_eq!(actual, run(&reference, 7, &input));
    assert_eq!(actual[288..320], word(7));
}

fn check_string(site: &str, sig: &str, text: &str) {
    let code = load_code(&format!("../tests/{site}/out/Metadata.hex"));
    let mut expected = [word(32), word(text.len() as u64)].concat();
    expected.extend(text.as_bytes());
    expected.resize(expected.len().next_multiple_of(32), 0);
    assert_eq!(run(&code, 0, &selector(sig)), expected);
}

#[test]
#[ignore = "make -C tests/tx external"]
fn tx() {
    exercise("tx", "deposit", "held()", "Deposited", 0);
    check_context("tx", "snapshot()", 0);
    check_string("tx", "name()", "Tarn");
}

#[test]
#[ignore = "make -C tests/phaseb external"]
fn phaseb() {
    exercise("phaseb", "recordAmount", "saved()", "Recorded", 1);
    check_context("phaseb", "environment()", 1);
    check_string("phaseb", "symbol()", "A second string spans two words — Ξ");
}

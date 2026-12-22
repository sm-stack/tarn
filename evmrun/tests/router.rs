//! The runtimes of tests/router together under Osaka: a vault that pays with
//! an open call, a router in front of it and callees that call back. Run by
//! `make -C tests/router check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, Log, TxKind, U256};
use std::collections::BTreeMap;

const VAULT: Address = TARGET;
const ROUTER: Address = address!("000000000000000000000000000000000000b0de");
const THEM: Address = address!("0000000000000000000000000000000000000309");
const CODE: Address = address!("00000000000000000000000000000000000c0de5");
const PEOPLE: [Address; 3] = [
    address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266"),
    address!("70997970c51812dc3a010c7d01b50e0d17dc79c8"),
    address!("ffffffffffffffffffffffffffffffffffffffff"),
];
const ANN: Address = PEOPLE[0];
const BOB: Address = PEOPLE[1];

const DEPOSIT: &str = "deposit()";
const WITHDRAW: &str = "withdraw(uint256)";
const BALANCE: &str = "balanceOf(address)";
const PUT: &str = "put()";
const TAKE: &str = "take(uint256)";

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn bytes(words: &[U256]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes::<32>()).collect()
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    [&keccak(signature.as_bytes())[..4], &bytes(args)].concat()
}

/// The slot of an address in the mapping whose base is `base`.
fn entry(who: Address, base: u64) -> U256 {
    U256::from_be_slice(&keccak(&bytes(&[word(who), n(base)])))
}

fn world() -> World {
    let mut world = World::new(&load_code("../tests/router/vault/formal/Witness.hex"));
    world.deploy(ROUTER, &load_code("../tests/router/router/formal/Witness.hex"));
    PEOPLE.iter().for_each(|&p| world.fund(p, n(1_000_000)));
    let init = encode("init(address,address)", &[word(VAULT), word(CODE)]);
    assert_eq!(send(&mut world, ROUTER, ANN, 0, &init), returns(&[]));
    world
}

type Reply = Option<Result<Vec<u8>, Vec<u8>>>;

/// Returned bytes, or the bytes of a revert. An exceptional halt is `None`.
fn send(world: &mut World, to: Address, from: Address, value: u64, data: &[u8]) -> Reply {
    logged(world, to, from, value, data).0
}

fn logged(world: &mut World, to: Address, from: Address, value: u64, data: &[u8]) -> (Reply, Vec<Log>) {
    match world.transact_to(TxKind::Call(to), from, n(value), data).0 {
        ExecutionResult::Success { output, logs, .. } => (Some(Ok(output.data().to_vec())), logs),
        ExecutionResult::Revert { output, .. } => (Some(Err(output.to_vec())), vec![]),
        ExecutionResult::Halt { .. } => (None, vec![]),
    }
}

fn returns(words: &[U256]) -> Reply {
    Some(Ok(bytes(words)))
}

fn reverts(data: &[u8]) -> Reply {
    Some(Err(data.to_vec()))
}

/// The total and each balance that is not zero, as the vault stores them.
fn vault_of(shares: &[(Address, u64)]) -> BTreeMap<U256, U256> {
    let mut slots: BTreeMap<_, _> = shares.iter().map(|&(a, v)| (entry(a, 1), n(v))).collect();
    slots.insert(n(0), n(shares.iter().map(|s| s.1).sum()));
    slots.retain(|_, v| !v.is_zero());
    slots
}

// ---- callees ----

/// CALL of `to` with the value that `value` pushes. Leaves the status.
fn call(to: Address, value: &[u8], data: &[u8]) -> Vec<u8> {
    let mut code = vec![];
    for (i, part) in data.chunks(32).enumerate() {
        let mut word = [0; 32];
        word[..part.len()].copy_from_slice(part);
        code.extend([&[0x7f], &word[..], &[0x60, 32 * i as u8, 0x52]].concat());
    }
    code.extend([0x5f, 0x5f, 0x60, data.len() as u8, 0x5f]);
    code.extend_from_slice(value);
    code.push(0x73);
    code.extend_from_slice(to.as_slice());
    code.extend([0x5a, 0xf1]);
    code
}

/// SSTORE of the status plus one, so that a call never made reads zero.
fn note(slot: u8) -> Vec<u8> {
    vec![0x60, 1, 0x01, 0x60, slot, 0x55]
}

/// Runs `paid` when it is called without calldata and `main` otherwise.
fn account(main: &[Vec<u8>], paid: &[Vec<u8>]) -> Vec<u8> {
    let (main, paid) = (main.concat(), paid.concat());
    let at = u16::try_from(5 + paid.len() + 1).unwrap().to_be_bytes();
    [&[0x36, 0x61, at[0], at[1], 0x57], &paid[..], &[0x00, 0x5b], &main[..], &[0x00]].concat()
}

const NOTHING: &[u8] = &[0x5f];
const VALUE: &[u8] = &[0x34];

fn noted(world: &World, count: u64) -> Vec<u64> {
    let slots = world.storage(THEM);
    (0..count).map(|i| slots.get(&n(i)).map_or(0, |v| v.to())).collect()
}

const REFUSED: u64 = 1;
const PASSED: u64 = 2;

/// When it is paid, it tries every way to write to the vault and one to read.
fn attacker() -> Vec<u8> {
    let take = encode(WITHDRAW, &[n(30)]);
    let main = [call(VAULT, VALUE, &encode(DEPOSIT, &[])), note(0), call(VAULT, NOTHING, &take), note(1)];
    let paid = [
        call(VAULT, NOTHING, &take), note(2),
        call(VAULT, &[0x60, 5], &encode(DEPOSIT, &[])), note(3),
        call(VAULT, &[0x60, 5], &[]), note(4),
        call(VAULT, &[0x60, 5], &[1]), note(5),
        call(ROUTER, &[0x60, 5], &encode(PUT, &[])), note(6),
        call(VAULT, NOTHING, &encode(BALANCE, &[word(THEM)])), note(7),
    ];
    account(&main, &paid)
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/router check"]
fn a_callee_cannot_enter_the_vault_while_it_pays() {
    // Arrange
    let mut w = world();
    w.deploy(THEM, &attacker());
    assert_eq!(send(&mut w, VAULT, BOB, 500, &encode(DEPOSIT, &[])), returns(&[n(500)]));

    // Act
    let (reply, logs) = logged(&mut w, THEM, ANN, 100, &[1]);

    // Assert: it was paid once, and only the read came through.
    assert_eq!(reply, Some(Ok(vec![])));
    assert_eq!(noted(&w, 8), [PASSED, PASSED, REFUSED, REFUSED, REFUSED, REFUSED, REFUSED, PASSED]);
    assert_eq!(w.storage(VAULT), vault_of(&[(BOB, 500), (THEM, 70)]));
    assert_eq!((w.balance(VAULT), w.balance(THEM)), (n(570), n(30)));
    assert_eq!(logs.iter().filter(|l| l.address == VAULT).count(), 2);
}

/// The control: without the test of the lock each of those calls goes through.
#[test]
#[ignore = "requires the generated witnesses, run make -C tests/router check"]
fn it_is_the_lock_that_refuses_them() {
    let mut w = world();
    // PUSH0 TLOAD, before the jump to the revert, becomes PUSH0 JUMPDEST:
    // always open.
    let mut code = w.code_at(VAULT);
    let tests: Vec<_> = (0..code.len() - 2).filter(|&i| code[i..i + 3] == [0x5f, 0x5c, 0x61]).collect();
    assert_eq!(tests.len(), 4, "deposit, withdraw, receive and fallback");
    tests.into_iter().for_each(|i| code[i..i + 3].copy_from_slice(&[0x5f, 0x5b, 0x61]));
    w.deploy(VAULT, &code);
    w.deploy(THEM, &attacker());
    assert_eq!(send(&mut w, VAULT, BOB, 500, &encode(DEPOSIT, &[])), returns(&[n(500)]));
    assert_eq!(send(&mut w, THEM, ANN, 100, &[1]), Some(Ok(vec![])));
    assert_eq!(noted(&w, 8), [PASSED; 8]);
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/router check"]
fn the_lock_opens_again_in_the_same_transaction() {
    let take = encode(WITHDRAW, &[n(30)]);
    let main = [
        call(VAULT, VALUE, &encode(DEPOSIT, &[])), note(0),
        call(VAULT, NOTHING, &take), note(1),
        // More than is left: this one reverts, and the next is not locked out.
        call(VAULT, NOTHING, &encode(WITHDRAW, &[n(71)])), note(2),
        call(VAULT, NOTHING, &take), note(3),
    ];
    let mut w = world();
    w.deploy(THEM, &account(&main, &[]));
    assert_eq!(send(&mut w, THEM, ANN, 100, &[1]), Some(Ok(vec![])));
    assert_eq!(noted(&w, 4), [PASSED, PASSED, REFUSED, PASSED]);
    assert_eq!(w.storage(VAULT), vault_of(&[(THEM, 40)]));
    assert_eq!(w.balance(THEM), n(60));
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/router check"]
fn a_payment_that_fails_reverts_with_the_callees_bytes() {
    // The callee reverts with "abc" when it is paid. `main` keeps the bytes
    // that the vault gave back, which are the same.
    let main = [
        call(VAULT, VALUE, &encode(DEPOSIT, &[])), note(0),
        call(VAULT, NOTHING, &encode(WITHDRAW, &[n(30)])), note(1),
        // The length of the reply, then its bytes as a word.
        from_hex("3d6002553d5f5f3e5f51600355"),
    ];
    let mut w = world();
    w.deploy(THEM, &account(&main, &[from_hex("626162635f526003601dfd")]));
    assert_eq!(send(&mut w, THEM, ANN, 100, &[1]), Some(Ok(vec![])));
    assert_eq!(noted(&w, 3), [PASSED, REFUSED, 3]);
    let kept = w.storage(THEM)[&n(3)].to_be_bytes::<32>();
    assert_eq!(&kept[..3], b"abc");
    assert_eq!(w.storage(VAULT), vault_of(&[(THEM, 100)]));
    assert_eq!((w.balance(VAULT), w.balance(THEM)), (n(100), n(0)));
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/router check"]
fn ether_without_a_method_is_a_deposit_or_refused() {
    let mut w = world();
    assert_eq!(send(&mut w, VAULT, ANN, 7, &[]), Some(Ok(vec![])));
    assert_eq!(send(&mut w, VAULT, ANN, 0, &[]), Some(Ok(vec![])));
    assert_eq!(send(&mut w, VAULT, BOB, 9, b"hello"), Some(Ok(vec![])));
    assert_eq!(send(&mut w, VAULT, BOB, 0, b"hello"), reverts(&[]));
    assert_eq!(w.storage(VAULT), vault_of(&[(ANN, 7), (BOB, 9)]));
    // Only the vault may send ether to the router without calldata.
    assert_eq!(send(&mut w, ROUTER, ANN, 7, &[]), reverts(&[]));
    assert_eq!(w.balance(ROUTER), n(0));
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/router check"]
fn the_proxy_runs_foreign_code_on_its_own_storage() {
    let mut w = world();
    let before = w.storage(ROUTER);
    // Slot 5 takes the call's value and slot 6 the caller. Echoes calldata.
    w.deploy(CODE, &from_hex("3460055533600655365f5f37365ff3"));
    let data = encode("nobody(uint256)", &[n(5)]);
    assert_eq!(send(&mut w, ROUTER, BOB, 11, &data), Some(Ok(data.clone())));
    let after = w.storage(ROUTER);
    assert_eq!((after[&n(5)], after[&n(6)]), (n(11), word(BOB)));
    assert!(before.iter().all(|(k, v)| after.get(k) == Some(v)) && after.len() == before.len() + 2);
    assert!(w.storage(CODE).is_empty());
    assert_eq!((w.balance(ROUTER), w.balance(CODE)), (n(11), n(0)));
    // A revert passes through and undoes the write before it.
    w.deploy(CODE, &from_hex("6001600755626162635f526003601dfd"));
    assert_eq!(send(&mut w, ROUTER, BOB, 0, &data), reverts(b"abc"));
    assert_eq!(w.storage(ROUTER), after);
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/router check"]
fn queries_ask_the_other_contract() {
    let mut w = world();
    let across = |other: Address, who: Address| encode("across(address,address)", &[word(other), word(who)]);
    let backing = encode("backing()", &[]);
    // A second vault, deployed from the same code.
    let code = w.code_at(VAULT);
    w.deploy(THEM, &code);
    assert_eq!(send(&mut w, VAULT, ANN, 40, &[]), Some(Ok(vec![])));
    assert_eq!(send(&mut w, THEM, ANN, 2, &[]), Some(Ok(vec![])));
    assert_eq!(send(&mut w, ROUTER, BOB, 8, &encode(PUT, &[])), returns(&[n(8)]));
    assert_eq!(send(&mut w, VAULT, BOB, 0, &across(THEM, ANN)), returns(&[n(40), n(2)]));
    assert_eq!(send(&mut w, ROUTER, BOB, 0, &backing), returns(&[n(8)]));
    // No code, a reply of 31 bytes, and one that writes under STATICCALL.
    assert_eq!(send(&mut w, VAULT, BOB, 0, &across(CODE, ANN)), reverts(&[]));
    for them in ["601f5ff3", "60015f55"] {
        w.deploy(CODE, &from_hex(them));
        assert_eq!(send(&mut w, VAULT, BOB, 0, &across(CODE, ANN)), reverts(&[]), "{them}");
    }
    w.deploy(CODE, &from_hex("626162635f526003601dfd"));
    assert_eq!(send(&mut w, VAULT, BOB, 0, &across(CODE, ANN)), reverts(b"abc"));
}

/// Random calls of both contracts against a model of three maps.
#[test]
#[ignore = "requires the generated witnesses, run make -C tests/router check"]
fn both_contracts_follow_a_model() {
    let mut w = world();
    let (mut own, mut routed) = ([0u64; 3], [0u64; 3]);
    let mut seed = 0x7a017_u64;
    let mut next = |below: u64| {
        // xorshift64
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % below
    };
    let (mut paid, mut refused) = (0, 0);
    for step in 0..2_000 {
        let i = next(3) as usize;
        let who = PEOPLE[i];
        // Small enough that a withdrawal is often covered and often not.
        let amount = next(60);
        let pool: u64 = routed.iter().sum();
        let (to, value, data, want) = match next(6) {
            0 => (VAULT, amount, encode(DEPOSIT, &[]), returns(&[n(own[i] + amount)])),
            1 => (VAULT, 0, encode(WITHDRAW, &[n(amount)]), if amount <= own[i] { returns(&[n(0)]) } else { reverts(&panic()) }),
            2 => (ROUTER, amount, encode(PUT, &[]), returns(&[n(pool + amount)])),
            3 => (ROUTER, 0, encode(TAKE, &[n(amount)]), if amount <= routed[i] { returns(&[n(routed[i] - amount)]) } else { reverts(&panic()) }),
            4 => (VAULT, 0, encode(BALANCE, &[word(who)]), returns(&[n(own[i])])),
            _ => (ROUTER, 0, encode("backing()", &[]), returns(&[n(pool)])),
        };
        let selector: [u8; 4] = data[..4].try_into().unwrap();
        assert_eq!(send(&mut w, to, who, value, &data), want, "step {step}");
        if matches!(want, Some(Ok(_))) {
            let is = |s: &str| selector == encode(s, &[])[..];
            if is(DEPOSIT) { own[i] += amount }
            if is(WITHDRAW) { own[i] -= amount; paid += 1 }
            if is(PUT) { routed[i] += amount }
            if is(TAKE) { routed[i] -= amount; paid += 1 }
        } else {
            refused += 1;
        }
        let pool: u64 = routed.iter().sum();
        let mut vault: Vec<_> = PEOPLE.into_iter().zip(own).collect();
        vault.push((ROUTER, pool));
        assert_eq!(w.storage(VAULT), vault_of(&vault), "step {step}");
        let mut router: BTreeMap<_, _> = PEOPLE.iter().zip(routed).map(|(&p, v)| (entry(p, 2), n(v))).collect();
        router.retain(|_, v| !v.is_zero());
        router.extend([(n(0), word(VAULT)), (n(1), word(CODE))]);
        assert_eq!(w.storage(ROUTER), router, "step {step}");
        assert_eq!((w.balance(VAULT), w.balance(ROUTER)), (n(own.iter().sum::<u64>() + pool), n(0)));
        for ((p, o), r) in PEOPLE.into_iter().zip(own).zip(routed) {
            assert_eq!(w.balance(p), n(1_000_000 - o - r), "step {step}");
        }
    }
    assert!(paid > 100 && refused > 100, "paid {paid}, refused {refused}");
}

/// Panic(0x11), an arithmetic overflow.
fn panic() -> Vec<u8> {
    [&keccak(b"Panic(uint256)")[..4], &bytes(&[n(0x11)])].concat()
}

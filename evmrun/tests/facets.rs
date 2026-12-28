//! tests/facets, built as one code and as a router with facets, side by side:
//! the same results, storage, logs and balances, called directly and in a
//! static frame. Each facet is deployed by CREATE2 and has to be where the
//! router looks for it. Run by `make -C tests/facets check`.
use evmrun::{from_hex, init_code, keccak, load_code, to_hex, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, hardfork::SpecId, Address, TxKind, U256};
use std::collections::BTreeMap;

const OWNER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const OTHER: Address = address!("70997970c51812dc3a010c7d01b50e0d17dc79c8");
const HEIR: Address = address!("00000000000000000000000000000000000abcde");
/// Answers with a word, reverts with 40 bytes, and answers with nothing.
const FEEDS: [(Address, &str); 3] = [
    (address!("0000000000000000000000000000000000fee001"), "611e615f5260205ff3"),
    (address!("0000000000000000000000000000000000fee002"), "60ff60275360285ffd"),
    (address!("0000000000000000000000000000000000fee003"), "00"),
];
/// Hands its calldata to TARGET in a STATICCALL and reverts with the answer
/// and whether there was success, so that both can be seen.
const WATCHER: Address = address!("0000000000000000000000000000000000057a7c");
const CAP: u64 = 1000;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(at: Address) -> U256 {
    U256::from_be_slice(at.as_slice())
}

fn data(name: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(name.as_bytes())[..4].iter().copied().chain(words).collect()
}

fn out(file: &str) -> String {
    format!("../tests/facets/out/{file}")
}

/// The facets that the build named, each with its address and its code.
fn facets() -> Vec<(Address, Vec<u8>)> {
    let list: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(out("facets.json")).unwrap()).unwrap();
    let text = |facet: &serde_json::Value, key: &str| facet[key].as_str().unwrap().to_owned();
    list.as_array().unwrap().iter().map(|f| (text(f, "address").parse().unwrap(), load_code(&out(&text(f, "code"))))).collect()
}

fn words() -> Vec<u8> {
    [word(OWNER), n(CAP)].iter().flat_map(|w| w.to_be_bytes::<32>()).collect()
}

/// A world with the contract, its immutable words after `code`.
fn world(code: &[u8], split: bool, fork: SpecId) -> World {
    let mut world = World::new(&[code, &words()].concat()).under(fork);
    if split {
        for (at, code) in facets() {
            assert_eq!(world.create(&[0; 32], &init_code(&code)).unwrap().at, at, "a facet is where the router calls it");
        }
    }
    for (at, code) in FEEDS {
        world.deploy(at, &from_hex(code));
    }
    let target = to_hex(TARGET.as_slice());
    world.deploy(WATCHER, &from_hex(&format!("365f5f375f5f365f73{target}5afa5f523d5f60203e3d6020015ffd")));
    for who in [OWNER, OTHER, TARGET] {
        world.fund(who, n(1) << 100);
    }
    world
}

#[derive(Debug, PartialEq)]
struct Seen {
    ended: String,
    /// By the account that logs. Amsterdam logs each transfer of ether too.
    logs: Vec<(Address, Vec<U256>, Vec<u8>)>,
    storage: BTreeMap<U256, U256>,
    heir: U256,
}

fn see(world: &mut World, to: Address, caller: Address, value: u64, data: &[u8]) -> (Seen, u64) {
    let result = world.transact_to(TxKind::Call(to), caller, n(value), data).0;
    let ended = match &result {
        ExecutionResult::Success { output, .. } => format!("returns {}", to_hex(output.data())),
        ExecutionResult::Revert { output, .. } => format!("reverts {}", to_hex(output)),
        ExecutionResult::Halt { .. } => "halts".into(),
    };
    let logs = result.logs().iter()
        .map(|l| (l.address, l.topics().iter().map(|t| U256::from_be_bytes(t.0)).collect(), l.data.data.to_vec())).collect();
    (Seen { ended, logs, storage: world.storage(TARGET), heir: world.balance(HEIR) }, result.tx_gas_used())
}

type Step = (&'static str, Address, u64, Vec<u8>);

fn steps() -> Vec<Step> {
    let mut steps = vec![
        ("price", OTHER, 0, data("price()", &[])),
        ("deposit", OTHER, 0, data("deposit(uint256)", &[n(600)])),
        ("deposit", OTHER, 0, data("deposit(uint256)", &[n(401)])),
        ("deposit", OWNER, 0, data("deposit(uint256)", &[n(400)])),
        ("deposit", OWNER, 0, data("deposit(uint256)", &[U256::MAX])),
        ("deposit", OWNER, 1, data("deposit(uint256)", &[n(0)])),
        ("deposit", OWNER, 0, data("deposit(uint256)", &[])),
        ("total", OTHER, 0, data("total()", &[])),
        ("balanceOf", OTHER, 0, data("balanceOf(address)", &[word(OTHER)])),
        ("shares", OTHER, 0, data("shares(address)", &[word(OTHER)])),
        ("shares", OTHER, 0, data("shares(address)", &[U256::MAX])),
        ("setFeed", OTHER, 0, data("setFeed(address)", &[word(OTHER)])),
        ("sweep", OTHER, 0, data("sweep(address)", &[word(HEIR)])),
        ("sweep", OWNER, 0, data("sweep(address)", &[word(FEEDS[1].0)])),
        ("sweep", OWNER, 0, data("sweep(address)", &[word(HEIR)])),
        ("force", OTHER, 0, data("force(uint256)", &[n(CAP + 1)])),
        ("force", OTHER, 0, data("force(uint256)", &[n(CAP)])),
        ("total", OTHER, 0, data("total()", &[])),
        ("none", OWNER, 0, vec![]),
        ("none", OWNER, 0, data("none()", &[])),
        ("close", OTHER, 0, data("close(address)", &[word(HEIR)])),
    ];
    for (feed, _) in FEEDS {
        steps.push(("setFeed", OWNER, 0, data("setFeed(address)", &[word(feed)])));
        steps.push(("price", OTHER, 0, data("price()", &[])));
        steps.push(("peek", OTHER, 0, data("peek(address)", &[word(feed)])));
    }
    steps.push(("close", OWNER, 0, data("close(address)", &[word(HEIR)])));
    steps
}

#[test]
#[ignore = "needs the builds of make -C tests/facets"]
fn a_router_with_facets_does_what_the_one_code_does() {
    let [one, router] = ["One.hex", "Witness.hex"].map(|file| load_code(&out(file)));
    assert!(router.len() < one.len());
    let mut more: BTreeMap<&str, i64> = BTreeMap::new();
    let (mut returns, mut reverts, mut halts) = (0, 0, 0);
    for fork in [SpecId::OSAKA, SpecId::AMSTERDAM] {
        // Arrange
        let mut whole = world(&one, false, fork);
        let mut split = world(&router, true, fork);

        for (name, caller, value, data) in steps() {
            // Act: a static frame first, which leaves no trace, then the call.
            let watched = [&mut whole, &mut split].map(|w| see(w, WATCHER, caller, 0, &data).0);
            let [(plain, gas), (cut, gas_cut)] = [&mut whole, &mut split].map(|w| see(w, TARGET, caller, value, &data));

            // Assert
            assert_eq!(watched[0], watched[1], "{name} in a static frame, {fork:?}");
            assert_eq!(plain, cut, "{name}, {fork:?}");
            match &plain.ended[..3] { "ret" => returns += 1, "rev" => reverts += 1, _ => halts += 1 }
            if plain.ended.starts_with("ret") && fork == SpecId::OSAKA {
                let most = more.entry(name).or_insert(i64::MIN);
                *most = (*most).max(gas_cut as i64 - gas as i64);
            }
        }
    }
    println!("{returns} returned, {reverts} reverted, {halts} halted. Gas over the one code, at most: {more:?}");
    assert!(returns >= 20 && reverts >= 16, "{returns} {reverts}");
}

/// Without a facet the router would answer for its methods with nothing and
/// success. So its constructor reverts until each is there, and no other code
/// at the address counts.
#[test]
#[ignore = "needs the builds of make -C tests/facets"]
fn the_constructor_reverts_until_each_facet_has_its_code() {
    let init = [load_code(&out("Creation.hex")), words()].concat();
    for fork in [SpecId::OSAKA, SpecId::AMSTERDAM] {
        // Arrange
        let mut world = world(&[0], false, fork);
        let make = |world: &mut World| world.transact_to(TxKind::Create, OWNER, n(0), &init).0;
        let refused = |world: &mut World| matches!(make(world), ExecutionResult::Revert { output, .. } if output.is_empty());

        // Act and assert: none, all but the last, and the last with other code.
        assert!(refused(&mut world), "{fork:?}: no facet");
        let facets = facets();
        let (last, first) = facets.split_last().unwrap();
        for (at, code) in first {
            assert_eq!(world.create(&[0; 32], &init_code(code)).unwrap().at, *at);
            assert!(refused(&mut world), "{fork:?}: a facet is missing");
        }
        world.deploy(last.0, &[&last.1[..], &[0]].concat());
        assert!(refused(&mut world), "{fork:?}: another code at the address of a facet");
        world.deploy(last.0, &last.1);
        assert!(matches!(make(&mut world), ExecutionResult::Success { .. }), "{fork:?}");
    }
}

/// The constructor deploys the router with its words, and the facets read
/// them there.
#[test]
#[ignore = "needs the builds of make -C tests/facets"]
fn the_constructor_makes_the_router_that_the_facets_read() {
    let router = load_code(&out("Witness.hex"));
    let init = [load_code(&out("Creation.hex")), words()].concat();
    let mut world = world(&router, true, SpecId::OSAKA);

    let made = match world.transact_to(TxKind::Create, OWNER, n(0), &init).0 {
        ExecutionResult::Success { output, .. } => *output.address().unwrap(),
        other => panic!("{other:?}"),
    };

    assert_eq!(world.code_at(made), [&router[..], &words()].concat());
    let over = world.transact_to(TxKind::Call(made), OTHER, n(0), &data("deposit(uint256)", &[n(CAP + 1)])).0;
    let ExecutionResult::Revert { output, .. } = over else { panic!("{over:?}") };
    assert_eq!(output[..], data("OverCap(uint256,uint256)", &[n(CAP + 1), n(CAP)]), "the cap is the word after the router");
}

//! `benchmarks/morpho-blue` beside the original from solc: the gas of each
//! path under Osaka and Glamsterdam, the bytes, what is run of a few opcodes,
//! then random calls that have to end as the original's do. `make compare`
//! there builds what this reads. With `--against <page>` the tables of that
//! page have to be these. It proves nothing.
use evmrun::{from_hex, keccak, Profile, World};
use revm::{
    context::result::{ExecutionResult, Output},
    primitives::{address, hardfork::SpecId, Address, TxKind, U256},
    bytecode::opcode::OpCode,
};
use std::{collections::BTreeMap, fs};

const FORKS: [(&str, SpecId); 2] = [("Osaka", SpecId::OSAKA), ("Glamsterdam", SpecId::AMSTERDAM)];
/// Each build: its name and its creation code. The first is ours.
const BUILDS: [(&str, &str); 4] = [
    ("Tarn", "out/Creation.hex"),
    ("solc 0.8.19, 999999", "reference/upstream/out/b0/Morpho.bin"),
    ("solc 0.8.34, 200", "reference/upstream/out/b1-200/Morpho.bin"),
    ("solc 0.8.34, 999999", "reference/upstream/out/b1-999999/Morpho.bin"),
];
const CALLS: usize = 20_000;
/// What the random calls are counted by.
const METHODS: [&str; 17] = [
    SUPPLY, WITHDRAW, BORROW, REPAY, SUPPLY_COLLATERAL, WITHDRAW_COLLATERAL, LIQUIDATE, FLASH_LOAN, WITH_SIG,
    "setAuthorization(address,bool)", "accrueInterest(P)", "createMarket(P)", "setFee(P,uint256)",
    "setFeeRecipient(address)", "setOwner(address)", "enableIrm(address)", "enableLltv(uint256)",
];
const VIEWS: [&str; 11] = [
    "owner()", "feeRecipient()", "DOMAIN_SEPARATOR()", "position(bytes32,address)", "market(bytes32)",
    "idToMarketParams(bytes32)", "isIrmEnabled(address)", "isLltvEnabled(uint256)", "isAuthorized(address,address)",
    "nonce(address)", EXT_SLOADS,
];

const OWNER: Address = address!("00000000000000000000000000000000000a11ce");
/// The account of the private key 1, for which a signature takes one sum.
const KEY: Address = address!("7e5f4552091a69125d5dfcb7b8c2659029395bdf");
const YOU: Address = address!("0000000000000000000000000000000000000b0b");
const ACTOR: Address = address!("000000000000000000000000000000000000ac70");
const LOAN: Address = address!("00000000000000000000000000000000000070a0");
const COLL: Address = address!("00000000000000000000000000000000000070b1");
const VOID: Address = address!("00000000000000000000000000000000000070c2");
const FALSE: Address = address!("00000000000000000000000000000000000070d3");
const REFUSES: Address = address!("00000000000000000000000000000000000070e4");
const NOBODY: Address = address!("00000000000000000000000000000000000070f5");
const ORACLE: Address = address!("0000000000000000000000000000000000000c1e");
const RATE: Address = address!("0000000000000000000000000000000000000a7e");

const PARAMS: &str = "(address,address,address,address,uint256)";
const WAD: u64 = 1_000_000_000_000_000_000;

fn n(x: u128) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn bytes(words: &[U256]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes::<32>()).collect()
}

fn hash(bytes: &[u8]) -> U256 {
    U256::from_be_bytes(keccak(bytes))
}

/// The call of a method, where a first `P` in the signature stands for a market's five
/// words and `tail` for a last argument of type `bytes`.
fn call(signature: &str, words: &[U256], tail: Option<&[u8]>) -> Vec<u8> {
    let signature = signature.replace("(P", &format!("({PARAMS}"));
    let mut data = [&keccak(signature.as_bytes())[..4], &bytes(words)].concat();
    if let Some(tail) = tail {
        data.extend(bytes(&[n(32 * (words.len() as u128 + 1)), n(tail.len() as u128)]));
        data.extend(tail);
        data.resize(data.len() + tail.len().next_multiple_of(32) - tail.len(), 0);
    }
    data
}

fn ext_sloads(slots: &[U256]) -> Vec<u8> {
    call(EXT_SLOADS, &[&[n(32), n(slots.len() as u128)], slots].concat(), None)
}

type Market = [U256; 5];

fn market(loan: Address, collateral: Address, irm: Address, lltv: u64) -> Market {
    [word(loan), word(collateral), word(ORACLE), word(irm), U256::from(lltv)]
}

fn id(m: &Market) -> U256 {
    hash(&bytes(m))
}

/// The slot of a key in the mapping at `base`.
fn slot(key: U256, base: U256) -> U256 {
    hash(&bytes(&[key, base]))
}

fn position(m: &Market, who: Address) -> U256 {
    slot(word(who), slot(id(m), n(2)))
}

fn read(path: &str) -> Vec<u8> {
    let path = format!("{}/../benchmarks/morpho-blue/{path}", env!("CARGO_MANIFEST_DIR"));
    from_hex(fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}. Run `make compare`")).trim())
}

/// Morpho made by its owner, among the mocks. Every build gets the same
/// address, and so the same domain.
fn deployed(build: usize, fork: SpecId) -> (World, Address, u64) {
    // The state that a creation makes costs more than a transaction under
    // Osaka may take.
    let limit = if fork == SpecId::AMSTERDAM { 1 << 26 } else { 1 << 24 };
    let mut world = World::new(&[]).under(fork).limiting(limit);
    let init = [read(BUILDS[build].1), bytes(&[word(OWNER)])].concat();
    let (made, _) = world.transact_to(TxKind::Create, OWNER, U256::ZERO, &init);
    let gas = made.gas().total_gas_spent();
    let ExecutionResult::Success { output: Output::Create(_, Some(at)), .. } = made else { panic!("{}: {made:?}", BUILDS[build].0) };
    let mock = |name: &str| read(&format!("reference/upstream/out/mocks/{name}.bin-runtime"));
    for (kind, token) in [LOAN, VOID, FALSE, REFUSES, COLL].into_iter().enumerate() {
        world.deploy(token, &mock("Token"));
        world.set_storage(token, n(1), n(kind as u128 % 4));
        for who in [KEY, YOU, ACTOR, at] {
            world.set_storage(token, slot(word(who), n(0)), n(1 << 100));
        }
    }
    world.deploy(ORACLE, &mock("Oracle"));
    world.deploy(RATE, &mock("Rate"));
    world.deploy(ACTOR, &mock("Actor"));
    world.set_storage(ORACLE, n(0), scale());
    world.set_storage(RATE, n(0), n(1_000_000_000));
    (world, at, gas)
}

/// What the oracle's prices are multiples of.
fn scale() -> U256 {
    n(1_000_000_000_000_000_000_000_000_000_000_000_000)
}

/// The signature of an authorization by the key 1 with the nonce 1. Its first
/// word is the x of the generator of secp256k1, whose y is even.
fn signed(at: Address, message: &[U256; 5]) -> [U256; 3] {
    let order = U256::from_be_bytes::<32>(from_hex("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141").try_into().unwrap());
    let x = U256::from_be_bytes::<32>(from_hex("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798").try_into().unwrap());
    let kind = |text: &str| hash(text.as_bytes());
    let domain = hash(&bytes(&[kind("EIP712Domain(uint256 chainId,address verifyingContract)"), n(1), word(at)]));
    let named = kind("Authorization(address authorizer,address authorized,bool isAuthorized,uint256 nonce,uint256 deadline)");
    let body = hash(&[bytes(&[named]), bytes(message)].concat());
    let digest = hash(&[&[0x19, 0x01][..], &bytes(&[domain, body])].concat());
    [n(27), x, (digest % order).add_mod(x, order)]
}

const SUPPLY: &str = "supply(P,uint256,uint256,address,bytes)";
const WITHDRAW: &str = "withdraw(P,uint256,uint256,address,address)";
const BORROW: &str = "borrow(P,uint256,uint256,address,address)";
const REPAY: &str = "repay(P,uint256,uint256,address,bytes)";
const SUPPLY_COLLATERAL: &str = "supplyCollateral(P,uint256,address,bytes)";
const WITHDRAW_COLLATERAL: &str = "withdrawCollateral(P,uint256,address,address)";
const LIQUIDATE: &str = "liquidate(P,address,uint256,uint256,bytes)";
const FLASH_LOAN: &str = "flashLoan(address,uint256,bytes)";
const WITH_SIG: &str = "setAuthorizationWithSig((address,address,bool,uint256,uint256),(uint8,bytes32,bytes32))";
const EXT_SLOADS: &str = "extSloads(bytes32[])";

struct Path {
    name: &'static str,
    ok: bool,
    from: Address,
    data: Vec<u8>,
    /// Slots of Morpho and of others that differ from the common state.
    set: Vec<(Address, U256, U256)>,
}

/// Every path of the tables, from one state: a market with a supplier, a
/// borrower at two thirds of its limit and 100 seconds since it was touched.
fn paths(at: Address) -> (Vec<(U256, U256)>, Vec<Path>) {
    let m = market(LOAN, COLL, RATE, WAD / 10 * 8);
    let place = slot(id(&m), n(3));
    let full = U256::from(1u8) << 128;
    let state = vec![
        (n(1), word(OWNER)),
        (slot(word(RATE), n(4)), n(1)),
        (slot(n(0), n(4)), n(1)),
        (slot(m[4], n(5)), n(1)),
        (slot(word(YOU), slot(word(KEY), n(6))), n(1)),
        (place, n(1 << 60) + full * n(1 << 80)),
        (place + n(1), n(1 << 50) + full * n(1 << 70)),
        (place + n(2), n(1000)),
        (position(&m, KEY), n(1 << 78)),
        (position(&m, KEY) + n(1), n(1 << 69) + full * n(3 << 48)),
        (position(&m, YOU), n(1 << 77)),
    ];
    let fee = (at, place + n(2), n(1000) + full * n(100_000_000_000_000_000));
    let now = (at, place + n(2), n(1100));
    let fresh = (at, position(&m, KEY) + n(1), U256::ZERO);
    let cheap = (ORACLE, n(0), scale() / n(4) * n(3));
    let worthless = (ORACLE, n(0), scale() / n(100));
    let (me, you) = (word(KEY), word(YOU));
    let with = |more: &[U256]| [&m[..], more].concat();
    let supply = |assets: u128, shares: u128, tail: &[u8]| call(SUPPLY, &with(&[n(assets), n(shares), me]), Some(tail));
    let repay = |assets: u128, shares: u128, tail: &[u8]| call(REPAY, &with(&[n(assets), n(shares), me]), Some(tail));
    let collateral = |tail: &[u8]| call(SUPPLY_COLLATERAL, &with(&[n(9), me]), Some(tail));
    let draw = |method: &str, assets: u128, shares: u128| call(method, &with(&[n(assets), n(shares), me, you]), None);
    let take = |assets: u128| call(WITHDRAW_COLLATERAL, &with(&[n(assets), me, you]), None);
    let liquidate = |seized: u128, repaid: u128| call(LIQUIDATE, &with(&[me, n(seized), n(repaid)]), Some(&[]));
    let accrue = call("accrueInterest(P)", &m, None);
    let mut other = m;
    other[2] = n(0x98);
    let mut idle = other;
    idle[3] = n(0);
    let message = [me, you, n(0), n(0), n(5000)];
    let sig = [&message[..], &signed(at, &message)].concat();
    let mut forged = sig.clone();
    forged[7] += n(1);
    let run = |data: Vec<u8>| call("run(address,bytes)", &[word(at)], Some(&data));
    let mut all = Vec::new();
    let mut path = |name, ok, from, data, set: &[(Address, U256, U256)]| all.push(Path { name, ok, from, data, set: set.to_vec() });
    path("supply, assets", true, KEY, supply(1000, 0, &[]), &[]);
    path("supply, assets, with a fee", true, KEY, supply(1000, 0, &[]), &[fee]);
    path("supply, assets, same block", true, KEY, supply(1000, 0, &[]), &[now]);
    path("supply, shares", true, KEY, supply(0, 1 << 40, &[]), &[]);
    path("supply, with a callback", true, ACTOR, supply(1000, 0, &[0, 0]), &[]);
    path("withdraw, assets", true, KEY, draw(WITHDRAW, 1000, 0), &[]);
    path("withdraw, assets, same block", true, KEY, draw(WITHDRAW, 1000, 0), &[now]);
    path("withdraw, shares, for another", true, YOU, draw(WITHDRAW, 0, 1 << 40), &[]);
    path("borrow, assets", true, KEY, draw(BORROW, 1000, 0), &[]);
    path("borrow, assets, same block", true, KEY, draw(BORROW, 1000, 0), &[now]);
    path("borrow, shares, for another", true, YOU, draw(BORROW, 0, 1 << 40), &[]);
    path("repay, assets", true, KEY, repay(1000, 0, &[]), &[]);
    path("repay, shares, all", true, KEY, repay(0, 1 << 69, &[]), &[]);
    path("repay, with a callback", true, ACTOR, repay(1000, 0, &[0, 0]), &[]);
    path("supplyCollateral", true, KEY, collateral(&[]), &[]);
    path("supplyCollateral, first", true, KEY, collateral(&[]), &[fresh]);
    path("withdrawCollateral", true, KEY, take(9), &[]);
    path("withdrawCollateral, no debt", true, KEY, take(9), &[(at, position(&m, KEY) + n(1), full * n(9))]);
    path("liquidate, collateral", true, YOU, liquidate(1 << 40, 0), &[cheap]);
    path("liquidate, shares", true, YOU, liquidate(0, 1 << 60), &[cheap]);
    path("liquidate, with bad debt", true, YOU, liquidate(3 << 48, 0), &[worthless]);
    path("flashLoan", true, ACTOR, call(FLASH_LOAN, &[word(LOAN), n(5)], Some(&[0, 0])), &[]);
    path("accrueInterest", true, YOU, accrue.clone(), &[]);
    path("accrueInterest, with a fee", true, YOU, accrue.clone(), &[fee]);
    path("accrueInterest, same block", true, YOU, accrue, &[now]);
    path("createMarket", true, YOU, call("createMarket(P)", &other, None), &[]);
    path("createMarket, no rate model", true, YOU, call("createMarket(P)", &idle, None), &[]);
    path("setAuthorization", true, KEY, call("setAuthorization(address,bool)", &[word(ACTOR), n(1)], None), &[]);
    path("setAuthorizationWithSig", true, YOU, call(WITH_SIG, &sig, None), &[]);
    path("setFee", true, OWNER, call("setFee(P,uint256)", &with(&[n(7)]), None), &[]);
    path("setFeeRecipient", true, OWNER, call("setFeeRecipient(address)", &[me], None), &[]);
    path("setOwner", true, OWNER, call("setOwner(address)", &[me], None), &[]);
    path("enableIrm", true, OWNER, call("enableIrm(address)", &[me], None), &[]);
    path("enableLltv", true, OWNER, call("enableLltv(uint256)", &[n(5)], None), &[]);
    path("owner", true, YOU, call("owner()", &[], None), &[]);
    path("feeRecipient", true, YOU, call("feeRecipient()", &[], None), &[]);
    path("position", true, YOU, call("position(bytes32,address)", &[id(&m), me], None), &[]);
    path("market", true, YOU, call("market(bytes32)", &[id(&m)], None), &[]);
    path("idToMarketParams", true, YOU, call("idToMarketParams(bytes32)", &[id(&m)], None), &[]);
    path("isIrmEnabled", true, YOU, call("isIrmEnabled(address)", &[word(RATE)], None), &[]);
    path("isLltvEnabled", true, YOU, call("isLltvEnabled(uint256)", &[m[4]], None), &[]);
    path("isAuthorized", true, YOU, call("isAuthorized(address,address)", &[me, you], None), &[]);
    path("nonce", true, YOU, call("nonce(address)", &[me], None), &[]);
    path("DOMAIN_SEPARATOR", true, YOU, call("DOMAIN_SEPARATOR()", &[], None), &[]);
    for (name, count) in [("extSloads, no slots", 0), ("extSloads, 1 slot", 1), ("extSloads, 10 slots", 10), ("extSloads, 100 slots", 100)] {
        path(name, true, YOU, ext_sloads(&(0..count).map(|k| place + n(k)).collect::<Vec<_>>()), &[]);
    }
    path("supply, no such market", false, KEY, call(SUPPLY, &[&other[..], &[n(1), n(0), me]].concat(), Some(&[])), &[]);
    path("withdraw, by a stranger", false, ACTOR, draw(WITHDRAW, 1000, 0), &[]);
    path("withdraw, more than is there", false, KEY, draw(WITHDRAW, 1 << 60, 0), &[]);
    path("borrow, over the limit", false, KEY, draw(BORROW, 1 << 50, 0), &[]);
    path("liquidate, a healthy position", false, YOU, liquidate(9, 0), &[]);
    path("setAuthorizationWithSig, forged", false, YOU, call(WITH_SIG, &forged, None), &[]);
    path("setOwner, by a stranger", false, YOU, call("setOwner(address)", &[me], None), &[]);
    for p in &mut all {
        if p.from == ACTOR && p.ok {
            p.data = run(p.data.clone());
        }
    }
    (state, all)
}

/// The opcodes that the code at `at` ran and the gas of each, without what a
/// callee spent.
fn own(profile: &Profile, at: Address) -> Vec<(usize, u8, u64)> {
    let mut runs = profile.calls.iter().peekable();
    let mut here = false;
    let mut own = Vec::new();
    for (k, step) in profile.steps.iter().enumerate() {
        while let Some(r) = runs.next_if(|r| r.step <= k) {
            here = r.code == at;
        }
        if here {
            own.push(*step);
        }
    }
    own
}

/// How often the code at `at` ran each opcode.
fn counts(profile: &Profile, at: Address) -> BTreeMap<u8, u64> {
    let mut counts = BTreeMap::new();
    own(profile, at).iter().for_each(|(_, op, _)| *counts.entry(*op).or_default() += 1);
    counts
}

/// What Morpho's own gas went to, by kind of opcode, and what of all these
/// was spent up to the last jump that the selector decides.
#[derive(Default, Clone, Copy)]
struct Shares {
    kinds: [u64; 6],
    dispatch: u64,
}

const KINDS: [&str; 6] = ["SWAP, POP, DUP, PUSH", "SLOAD, SSTORE", "calls", "hash, memory, log", "jumps", "computing"];

fn shares(profile: &Profile, at: Address, code: &[u8]) -> Shares {
    let mut out = Shares::default();
    // Of each word of the stack: whether it comes from the first word of the
    // calldata, and whether it is a zero that was pushed.
    let mut stack: Vec<(bool, bool)> = Vec::new();
    let mut spent = 0;
    for (pc, op, gas) in own(profile, at) {
        spent += gas;
        let kind = match op {
            0x50 | 0x5f..=0x9f => 0,
            0x54 | 0x55 => 1,
            0x3b..=0x3f | 0xf1 | 0xf4 | 0xfa => 2,
            0x20 | 0x37 | 0x39 | 0x51..=0x53 | 0x5e | 0xa0..=0xa4 => 3,
            0x56 | 0x57 | 0x5b => 4,
            _ => 5,
        };
        out.kinds[kind] += gas;
        match op {
            0x5f..=0x7f => stack.push((false, code[pc + 1..][..(op - 0x5f) as usize].iter().all(|b| *b == 0))),
            0x80..=0x8f => stack.push(stack[stack.len() - (op - 0x7f) as usize]),
            0x90..=0x9f => {
                let top = stack.len() - 1;
                stack.swap(top, top - (op - 0x8f) as usize);
            }
            _ => {
                let info = OpCode::new(op).expect("an opcode");
                let taken = stack.split_off(stack.len() - info.inputs() as usize);
                let named = taken.iter().any(|w| w.0) || op == 0x35 && taken[0].1;
                if matches!(op, 0x56 | 0x57) && named {
                    out.dispatch = spent;
                }
                stack.extend((0..info.outputs()).map(|_| (named, false)));
            }
        }
    }
    out
}

struct Row {
    name: String,
    gas: u64,
    counts: BTreeMap<u8, u64>,
    shares: Shares,
}

/// One build through every path. The gas is before refunds and less that of
/// the same transaction to a code that is only STOP; it has the callees' own.
fn figures(build: usize, fork: SpecId) -> Vec<Row> {
    let (_, at, made) = deployed(build, fork);
    let (state, paths) = paths(at);
    let mut idle = World::new(&[]).under(fork);
    let mut rows = vec![Row { name: "creation transaction".into(), gas: made, counts: BTreeMap::new(), shares: Shares::default() }];
    for p in paths {
        let (mut world, _, _) = deployed(build, fork);
        world.warp(1100);
        for (k, v) in &state {
            world.set_storage(at, *k, *v);
        }
        for (who, k, v) in &p.set {
            world.set_storage(*who, *k, *v);
        }
        // An account with code sends no transaction: another tells it what to do.
        let (from, to) = if p.from == ACTOR && p.ok { (YOU, ACTOR) } else { (p.from, at) };
        let from = if from == ACTOR { NOBODY } else { from };
        idle.deploy(to, &[0]);
        let (result, profile) = world.transact_to(TxKind::Call(to), from, U256::ZERO, &p.data);
        assert_eq!(result.is_success(), p.ok, "{} {}: {result:?}", BUILDS[build].0, p.name);
        let base = idle.transact_to(TxKind::Call(to), from, U256::ZERO, &p.data).0;
        rows.push(Row {
            name: format!("{}{}", p.name, if p.ok { "" } else { ", reverts" }),
            gas: result.gas().total_gas_spent() - base.gas().total_gas_spent(),
            counts: counts(&profile, at),
            shares: shares(&profile, at, &world.code_at(at)),
        });
    }
    rows
}

fn grouped(x: u64) -> String {
    let digits = x.to_string();
    let groups: Vec<_> = digits.as_bytes().rchunks(3).rev().map(|g| std::str::from_utf8(g).unwrap()).collect();
    groups.join(",")
}

/// A row of a table with the lowest figures in bold, and at its end what ours
/// has over the cheapest of solc.
fn row(name: &str, figures: &[u64]) -> String {
    let least = figures.iter().min().unwrap();
    let cells: Vec<_> = figures.iter().map(|x| if x == least { format!("**{}**", grouped(*x)) } else { grouped(*x) }).collect();
    let (ours, solc) = (figures[0] as i64, *figures[1..].iter().min().unwrap() as i64);
    format!("| {name} | {} | {:+.1}% |", cells.join(" | "), 100.0 * (ours - solc) as f64 / solc as f64)
}

const COUNTED: [(&str, u8); 4] = [("SLOAD", 0x54), ("SSTORE", 0x55), ("KECCAK256", 0x20), ("JUMPI", 0x57)];

/// The tables of the README. What costs the same under both forks has a row
/// under Osaka alone.
fn tables() -> String {
    let names = BUILDS.map(|b| b.0).join(" | ");
    let head = |name: &str| format!("| {name} | {names} | Tarn against solc |\n| --- |{}", " ---: |".repeat(BUILDS.len() + 1));
    let forks = FORKS.map(|(_, fork)| [0, 1, 2, 3].map(|build| figures(build, fork)));
    let gas = |fork: usize, i: usize| forks[fork].each_ref().map(|rows| rows[i].gas);
    let mut out = Vec::new();
    for (fork, (name, _)) in FORKS.iter().enumerate() {
        out.push(format!("\n### Gas under {name}\n\n{}", head(name)));
        for (i, r) in forks[fork][0].iter().enumerate() {
            if fork == 0 || gas(fork, i) != gas(0, i) {
                out.push(row(&r.name, &gas(fork, i)));
            }
        }
    }
    out.push(format!("\n### Bytes\n\n{}", head("Bytes")));
    let runtime = [0, 1, 2, 3].map(|build| {
        let (mut world, at, _) = deployed(build, SpecId::OSAKA);
        world.code_at(at).len() as u64
    });
    out.push(row("runtime", &runtime));
    out.push(row("creation", &BUILDS.map(|b| read(b.1).len() as u64)));
    out.push(format!("\n### Opcodes that Morpho runs\n\n{}", head("Opcode")));
    for path in ["supply, assets", "borrow, assets", "accrueInterest", "accrueInterest, with a fee"] {
        for (name, op) in COUNTED {
            let of = forks[0].each_ref().map(|rows| *rows.iter().find(|r| r.name == path).unwrap().counts.get(&op).unwrap_or(&0));
            out.push(row(&format!("{path}: {name}"), &of));
        }
    }
    out.join("\n").trim_start().to_owned()
}

/// Where the gas of a few paths goes, in our code and in the cheapest of solc.
/// It is Morpho's own, without what its callees spent.
fn split() -> String {
    let all = [0, 1, 2, 3].map(|build| figures(build, SpecId::OSAKA));
    let mut out = vec![format!("| Path, Osaka | Code | Own gas | up to the method | {} |\n| --- | --- |{}", KINDS.join(" | "), " ---: |".repeat(8))];
    for path in ["supply, assets", "borrow, assets", "liquidate, collateral", "DOMAIN_SEPARATOR"] {
        let rows = all.each_ref().map(|rows| rows.iter().find(|r| r.name == path).unwrap());
        let best = (1..BUILDS.len()).min_by_key(|b| rows[*b].gas).unwrap();
        for build in [0, best] {
            let Shares { kinds, dispatch } = rows[build].shares;
            let sum: u64 = kinds.iter().sum();
            let cell = |x: u64| format!("{} ({:.0}%)", grouped(x), 100.0 * x as f64 / sum as f64);
            let kinds = kinds.map(cell).join(" | ");
            out.push(format!("| {path} | {} | {} | {} | {kinds} |", BUILDS[build].0, grouped(sum), cell(dispatch)));
        }
    }
    out.join("\n")
}

/// The lines of a text that are rows of a table with these columns.
fn rows(text: &str) -> Vec<&str> {
    text.lines().filter(|l| l.starts_with("| ") && l.matches(" | ").count() == BUILDS.len() + 1).collect()
}

/// xorshift64
struct Random(u64);

impl Random {
    fn next(&mut self, below: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % below
    }

    fn one<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.next(of.len() as u64) as usize]
    }

    fn who(&mut self) -> Address {
        match self.next(24) {
            0 => Address::ZERO,
            1 => OWNER,
            2 => NOBODY,
            _ => self.one(&[KEY, YOU, ACTOR]),
        }
    }

    /// Mostly of a size that fits, of any order of magnitude.
    fn amount(&mut self) -> U256 {
        match self.next(40) {
            0 => U256::MAX,
            1 => U256::from(1u8) << 128,
            2 => (U256::from(1u8) << 128) - n(1),
            3..=4 => U256::ZERO,
            _ => {
                let bits = self.next(62);
                n(1 << bits) + n(self.next(1 << bits).into())
            }
        }
    }
}

/// Two builds side by side, and what the calls are made of.
struct Pair {
    ours: World,
    theirs: World,
    at: Address,
    random: Random,
    markets: Vec<Market>,
    time: u64,
}

impl Pair {
    fn both<T>(&mut self, mut f: impl FnMut(&mut World) -> T) -> [T; 2] {
        [f(&mut self.ours), f(&mut self.theirs)]
    }

    /// The words that a view of the original answers.
    fn view(&mut self, data: &[u8]) -> Vec<U256> {
        let (answer, _) = self.theirs.transact_to(TxKind::Call(self.at), NOBODY, U256::ZERO, data);
        let _ = self.ours.transact_to(TxKind::Call(self.at), NOBODY, U256::ZERO, data);
        answer.output().unwrap().chunks(32).map(U256::from_be_slice).collect()
    }

    /// Bytes for a callback: none, a few, one that makes it fail, or a call
    /// back into Morpho, which may have a callback of its own.
    fn tail(&mut self, depth: u64) -> Vec<u8> {
        match self.random.next(8) {
            0 => vec![0],
            1 => vec![7; 3],
            2 | 3 if depth < 3 => self.method(depth + 1).0,
            _ => vec![],
        }
    }

    /// A random call and who would make it with success, if someone would.
    fn method(&mut self, depth: u64) -> (Vec<u8>, Option<Address>) {
        let all = self.markets.clone();
        // Half of the markets have a token that fails. They get fewer calls.
        let mut m = if self.random.next(5) == 0 { self.random.one(&all) } else { self.random.one(&all[..4]) };
        if self.random.next(60) == 0 {
            m[4] += n(1);
        }
        let (who, to, x) = (self.random.who(), self.random.who(), self.random.amount());
        let (who_, to_) = (word(who), word(to));
        let held = self.view(&call("position(bytes32,address)", &[id(&m), who_], None));
        let with = |more: &[U256]| [&m[..], more].concat();
        // Assets, shares, or all that the account has; now and then both.
        let sums = |r: &mut Random, all: U256| match r.next(12) {
            0 => [x, x],
            1..=4 => [U256::ZERO, all],
            5..=6 => [U256::ZERO, x * n(1_000_000)],
            _ => [x, U256::ZERO],
        };
        match self.random.next(30) {
            0..=4 => {
                let [a, s] = sums(&mut self.random, x);
                (call(SUPPLY, &with(&[a, s, who_]), Some(&self.tail(depth))), None)
            }
            5..=6 => {
                let [a, s] = sums(&mut self.random, held[0]);
                (call(WITHDRAW, &with(&[a, s, who_, to_]), None), Some(who))
            }
            7..=10 => {
                let fits = if held[2].is_zero() || self.random.next(3) == 0 { x } else { x % held[2] };
                let [a, s] = if self.random.next(3) == 0 { [U256::ZERO, fits * n(900_000)] } else { [fits, U256::ZERO] };
                (call(BORROW, &with(&[a, s, who_, to_]), None), Some(who))
            }
            11..=12 => {
                let [a, s] = sums(&mut self.random, held[1]);
                (call(REPAY, &with(&[a, s, who_]), Some(&self.tail(depth))), None)
            }
            13..=16 => (call(SUPPLY_COLLATERAL, &with(&[x, who_]), Some(&self.tail(depth))), None),
            17 => {
                let some = if self.random.next(2) == 0 { held[2] } else { x };
                (call(WITHDRAW_COLLATERAL, &with(&[some, who_, to_]), None), Some(who))
            }
            18..=21 => {
                // Someone who owes something, if one is soon found.
                let (mut who_, mut held) = (who_, held);
                for _ in 0..6 {
                    if held[1].is_zero() {
                        who_ = word(self.random.one(&[KEY, YOU, ACTOR]));
                        held = self.view(&call("position(bytes32,address)", &[id(&m), who_], None));
                    }
                }
                let [seized, repaid] = match self.random.next(8) {
                    0 => [x, x],
                    1..=2 => [x, U256::ZERO],
                    3..=4 => [held[2], U256::ZERO],
                    5 => [held[2] / n(2), U256::ZERO],
                    6 => [U256::ZERO, held[1] / n(3)],
                    _ => [U256::ZERO, held[1]],
                };
                (call(LIQUIDATE, &with(&[who_, seized, repaid]), Some(&self.tail(depth))), None)
            }
            22 => {
                let token = self.random.one(&[LOAN, COLL, VOID, FALSE, REFUSES, NOBODY]);
                (call(FLASH_LOAN, &[word(token), x], Some(&self.tail(depth))), Some(ACTOR))
            }
            23 => (call("accrueInterest(P)", &m, None), None),
            24 => (call("setAuthorization(address,bool)", &[to_, n(self.random.next(3).into())], None), Some(who)),
            25 | 26 => {
                let nonce = self.view(&call("nonce(address)", &[word(KEY)], None))[0];
                let late = self.random.next(6) == 0;
                let deadline = if late { self.time - 1 } else { self.time + self.random.next(9) };
                let nonce = if self.random.next(6) == 0 { nonce + n(1) } else { nonce };
                let mut message = [word(KEY), to_, n(self.random.next(2).into()), nonce, U256::from(deadline)];
                let mut sig = signed(self.at, &message);
                match self.random.next(12) {
                    0 => sig[self.random.next(3) as usize] = x,
                    1 => sig[0] = n(28),
                    2 => message[1] = who_,
                    3 => message[0] = who_,
                    _ => (),
                }
                sig[0] &= n(255);
                (call(WITH_SIG, &[&message[..], &sig].concat(), None), None)
            }
            27 => {
                let owner = self.view(&call("owner()", &[], None))[0];
                let owner = Some(Address::from_word(owner.to_be_bytes().into()));
                let fee = n(u128::from(self.random.next(6)) * 60_000_000_000_000_000);
                (match self.random.next(8) {
                    0..=3 => call("setFee(P,uint256)", &with(&[fee]), None),
                    4 => call("setFeeRecipient(address)", &[to_], None),
                    5 => call("setOwner(address)", &[word(self.random.one(&[OWNER, KEY, YOU]))], None),
                    6 => call("enableIrm(address)", &[to_], None),
                    _ => call("enableLltv(uint256)", &[x], None),
                }, owner)
            }
            28 => (call("createMarket(P)", &m, None), None),
            _ => {
                let slots: Vec<_> = (0..self.random.next(6)).map(|_| {
                    let start = self.random.one(&[n(0), slot(id(&m), n(3)), position(&m, who)]);
                    start + n(self.random.next(3).into())
                }).collect();
                let views: [(&str, Vec<U256>); 12] = [
                    ("owner()", vec![]), ("feeRecipient()", vec![]), ("DOMAIN_SEPARATOR()", vec![]),
                    ("position(bytes32,address)", vec![id(&m), who_]), ("market(bytes32)", vec![id(&m)]),
                    ("idToMarketParams(bytes32)", vec![id(&m)]), ("isIrmEnabled(address)", vec![m[3]]),
                    ("isLltvEnabled(uint256)", vec![m[4]]), ("isAuthorized(address,address)", vec![who_, to_]),
                    ("nonce(address)", vec![who_]), ("burn()", vec![]),
                    (EXT_SLOADS, [vec![n(32), n(slots.len() as u128)], slots].concat()),
                ];
                let (name, words) = &views[self.random.next(12) as usize];
                (call(name, words, None), None)
            }
        }
    }

    /// The world around the two moves on.
    fn drift(&mut self) {
        if self.random.next(3) == 0 {
            self.time += match self.random.next(40) {
                0 => self.random.next(10_000_000),
                _ => self.random.next(1000),
            };
            let time = self.time;
            self.both(|w| w.warp(time));
        }
        if self.random.next(4) == 0 {
            let price = match self.random.next(30) {
                0 => U256::ZERO,
                1 => U256::MAX,
                2..=5 => scale() * n(self.random.next(1000).into()) / n(1_000_000),
                _ => scale() * n(self.random.next(4000).into()) / n(1000),
            };
            let silent = n(u128::from(self.random.next(30) == 0));
            self.both(|w| {
                w.set_storage(ORACLE, n(0), price);
                w.set_storage(ORACLE, n(1), silent);
            });
        }
        if self.random.next(20) == 0 {
            let rate = match self.random.next(20) {
                0 => U256::MAX,
                k => n(u128::from(k) * 1_000_000_000),
            };
            self.both(|w| w.set_storage(RATE, n(0), rate));
        }
    }
}

/// How often each selector returned and reverted, and how many calls of
/// `liquidate` left a bad debt.
type Ends = (BTreeMap<String, [usize; 2]>, usize);

/// Every random call ends in both builds with the same status, data and logs
/// and leaves the same storage in Morpho and in all that it calls.
fn agree(ours: usize, theirs: usize, fork: SpecId) -> Ends {
    let [(ours, at, _), (theirs, there, _)] = [ours, theirs].map(|b| deployed(b, fork));
    assert_eq!(at, there);
    let most = WAD / 1000 * 945;
    let markets = vec![
        market(LOAN, COLL, RATE, WAD / 10 * 8), market(LOAN, COLL, RATE, most), market(VOID, LOAN, RATE, most),
        market(COLL, VOID, Address::ZERO, WAD / 10 * 8), market(LOAN, VOID, RATE, 0), market(FALSE, LOAN, RATE, most),
        market(LOAN, REFUSES, RATE, most), market(NOBODY, LOAN, RATE, most),
    ];
    let mut pair = Pair { ours, theirs, at, random: Random(0x20a18), markets, time: 1000 };
    pair.both(|w| w.warp(1000));
    let mut first = vec![call("enableIrm(address)", &[word(RATE)], None), call("enableIrm(address)", &[n(0)], None)];
    first.extend([0, WAD / 10 * 8, most].map(|x| call("enableLltv(uint256)", &[U256::from(x)], None)));
    first.extend(pair.markets.iter().map(|m| call("createMarket(P)", m, None)));
    let mut ends = BTreeMap::new();
    let liquidated = hash(b"Liquidate(bytes32,address,address,uint256,uint256,uint256,uint256,uint256)");
    let mut bad = 0;
    for i in 0..first.len() + CALLS {
        let (mut from, mut data) = (OWNER, first.get(i).cloned().unwrap_or_default());
        if i >= first.len() {
            pair.drift();
            let (made, best) = pair.method(0);
            data = made;
            from = best.filter(|_| pair.random.next(8) != 0).unwrap_or_else(|| pair.random.who());
            match pair.random.next(80) {
                // An address with a bit too many and a call cut short.
                0 if data.len() > 4 => data[4] = 1,
                1 => data.truncate(pair.random.next(68) as usize),
                _ => (),
            }
        }
        let name = data.get(..4).map_or("none".into(), evmrun::to_hex);
        let mut to = at;
        if from == ACTOR {
            data = call("run(address,bytes)", &[word(at)], Some(&data));
            (from, to) = (YOU, ACTOR);
        }
        let value = n(u128::from(pair.random.next(200) == 0));
        let [a, b] = pair.both(|world| {
            world.fund(from, n(1));
            world.transact_to(TxKind::Call(to), from, value, &data).0
        });
        let case = format!("call {i} from {from}: 0x{}\n{a:?}\n{b:?}", evmrun::to_hex(&data));
        assert_eq!((a.is_success(), a.output(), a.logs()), (b.is_success(), b.output(), b.logs()), "{case}");
        for account in [at, LOAN, COLL, VOID, FALSE, REFUSES, RATE] {
            assert_eq!(pair.ours.storage(account), pair.theirs.storage(account), "{account} after {case}");
        }
        // The event comes before the callback, so the first is of this call.
        // Its fourth word is the debt that nobody will repay.
        let event = a.logs().iter().find(|l| l.address == at && U256::from_be_bytes(l.topics()[0].0) == liquidated);
        let lost = event.is_some_and(|l| l.data.data[96..128].iter().any(|b| *b != 0));
        bad += usize::from(lost && name == selector(LIQUIDATE));
        ends.entry(name).or_insert([0; 2])[usize::from(!a.is_success())] += 1;
    }
    (ends, bad)
}

fn selector(signature: &str) -> String {
    evmrun::to_hex(&call(signature, &[], None))
}

/// How the random calls end, by method. The eleven views have one row, and so has
/// what names no method.
fn ended((ends, bad): &Ends) -> String {
    let of = |signature: &str| ends.get(&selector(signature)).copied().unwrap_or_default();
    let add = |a: [usize; 2], b: [usize; 2]| [a[0] + b[0], a[1] + b[1]];
    let row = |name: &str, [ok, not]: [usize; 2]| format!("| {name} | {} | {} |", grouped(ok as u64), grouped(not as u64));
    let mut out = vec!["| Random calls | Return | Revert |\n| --- | ---: | ---: |".to_owned()];
    let mut named = [0; 2];
    for method in METHODS {
        named = add(named, of(method));
        out.push(row(method.split('(').next().unwrap(), of(method)));
        if method == LIQUIDATE {
            out.push(format!("| of these, with bad debt | {} | |", grouped(*bad as u64)));
        }
    }
    let views = VIEWS.iter().map(|v| of(v)).fold([0; 2], add);
    let all = ends.values().copied().fold([0; 2], add);
    out.push(row("the eleven views", views));
    out.push(row("no such method", [0, 1].map(|k| all[k] - named[k] - views[k])));
    out.push(row("all", all));
    out.join("\n")
}

fn main() {
    let tables = tables();
    println!("{tables}\n");
    println!("{}\n", split());
    let page = std::env::args().nth(2).map(|page| fs::read_to_string(page).unwrap());
    if let Some(page) = &page {
        assert_eq!(std::env::args().nth(1).unwrap(), "--against");
        assert_eq!(rows(page), rows(&tables), "the tables of the page are not these");
        println!("The page has these {} rows and no other.\n", rows(page).len());
    }
    let mut runs = Vec::new();
    for (name, fork) in FORKS {
        for theirs in 1..BUILDS.len() {
            runs.push(agree(0, theirs, fork));
            println!("{name}: every call of {} agrees with {}", BUILDS[0].0, BUILDS[theirs].0);
        }
    }
    assert!(runs.iter().all(|r| *r == runs[0]), "the same calls end in the same way in every run");
    let ended = ended(&runs[0]);
    println!("\n{ended}");
    if let Some(page) = page {
        assert!(page.contains(&ended), "the page has other counts of the random calls");
    }
}

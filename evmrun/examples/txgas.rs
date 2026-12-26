//! The gas of every method of the Tx projects under tests/, on each path
//! that ends in another way, under Osaka and under Glamsterdam. Prints the
//! table of docs/design/tx-gas.md. `--against <table>` compares with an
//! older one and fails where a call that succeeds costs more, or one that
//! reverts costs more by over `REVERT_ALLOWANCE`. `--stack` says instead what
//! the code itself spends on each path that succeeds, by kind of opcode.
//! Every project has to be built. revm has the prices of both forks: EIP-8037
//! charges Glamsterdam's new slots, accounts and code as state gas, counted
//! here.
use evmrun::{create2_address, from_hex, keccak, load_code, Profile, World, TARGET};
use revm::bytecode::opcode::OpCode;
use revm::context::result::{ExecutionResult, Output};
use revm::primitives::hardfork::SpecId;
use revm::primitives::{address, Address, TxKind, U256};
use std::{collections::BTreeMap, fs, process::exit};

const FORKS: [SpecId; 2] = [SpecId::OSAKA, SpecId::AMSTERDAM];
/// What a byte of deployed code costs under each.
const BYTE: [u64; 2] = [200, 1530];
/// What a call that reverts may cost more under either: as much as the
/// optimizer lets a layout that is better otherwise add to one.
const REVERT_ALLOWANCE: u64 = 16;

const ANN: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const BOB: Address = address!("70997970c51812dc3a010c7d01b50e0d17dc79c8");
const EVE: Address = address!("3c44cdddb6a900fa2b585dd299e03d12fa4293bc");
const ROUTER: Address = address!("000000000000000000000000000000000000b0de");
const OTHER: Address = address!("0000000000000000000000000000000000000309");
/// Takes ether, stores nothing and answers with no data.
const SINK: Address = address!("000000000000000000000000000000000000030a");
/// Reverts with three bytes.
const DEAF: Address = address!("000000000000000000000000000000000000030b");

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

/// Two arrays, or one and a word after its offset.
fn pairs(signature: &str, xs: &[U256], ys: &[U256]) -> Vec<u8> {
    let (a, b) = (n(xs.len() as u64), n(ys.len() as u64));
    encode(signature, &[&[n(64), n(96) + (a << 5), a][..], xs, &[b], ys].concat())
}

/// Words and then a last argument of type `bytes`, `len` of them.
fn tail(signature: &str, args: &[U256], len: usize) -> Vec<u8> {
    let head = [args, &[n(32 * (args.len() as u64 + 1)), n(len as u64)]].concat();
    [encode(signature, &head), vec![0xab; len], vec![0; len.next_multiple_of(32) - len]].concat()
}

/// Kinds of opcodes that only the code decides on, and how to know one.
/// What is left is storage, logs, calls, creations and what a precompile
/// costs: no arrangement of the stack changes it.
const KINDS: [(&str, fn(&str) -> bool); 6] = [
    ("SWAP, POP", |op| op.starts_with("SWAP") || op == "POP"),
    ("DUP", |op| op.starts_with("DUP")),
    ("PUSH", |op| op.starts_with("PUSH")),
    ("Memory", |op| ["MLOAD", "MSTORE", "MSTORE8", "MCOPY"].contains(&op)),
    ("Jumps", |op| op.starts_with("JUMP")),
    ("Computing", |op| !["SLOAD", "SSTORE", "TLOAD", "TSTORE", "CALL", "STATICCALL", "DELEGATECALL", "CALLCODE",
        "CREATE", "CREATE2", "SELFDESTRUCT", "BALANCE", "EXTCODESIZE", "EXTCODECOPY", "EXTCODEHASH"].contains(&op)
        && !op.starts_with("LOG")),
];

struct Row {
    project: String,
    path: String,
    ok: bool,
    /// Gas of each kind in the called contract under Osaka.
    spent: [u64; KINDS.len()],
    /// Execution gas before any refund, state gas included.
    gas: [u64; 2],
}

fn kinds(profile: &Profile, at: Address) -> [u64; KINDS.len()] {
    let mut spent = [0; KINDS.len()];
    let mut turns = profile.contracts.iter().peekable();
    let mut here = Address::ZERO;
    for (i, &(_, op, gas)) in profile.steps.iter().enumerate() {
        while let Some(&(_, next)) = turns.next_if(|t| t.0 <= i) {
            here = next;
        }
        let name = OpCode::new(op).map_or("INVALID", |op| op.as_str());
        if let (true, Some(k)) = (here == at, KINDS.iter().position(|k| k.1(name))) {
            spent[k] += gas;
        }
    }
    spent
}

/// One project in both forks, call by call.
struct Run {
    project: &'static str,
    worlds: [World; 2],
    /// Where a call goes unless it says otherwise.
    at: Address,
    rows: Vec<Row>,
    code: Vec<(&'static str, usize)>,
}

fn root() -> String {
    format!("{}/../tests", env!("CARGO_MANIFEST_DIR"))
}

/// `<project>, for gas` is the build with `opt = "gas"` of a project whose own
/// is for size. `make check` there leaves it beside the other.
fn runtime(project: &str) -> Vec<u8> {
    let (project, file) = project.strip_suffix(", for gas").map_or((project, "Witness"), |project| (project, "Gas"));
    load_code(&format!("{}/{project}/out/{file}.hex", root()))
}

impl Run {
    fn new(project: &'static str) -> Self {
        let code = runtime(project);
        let mut worlds = FORKS.map(|fork| World::new(&code).under(fork));
        for w in &mut worlds {
            for who in [ANN, BOB, EVE] {
                w.fund(who, n(1 << 40));
            }
            w.deploy(SINK, &[0]);
            w.deploy(DEAF, &from_hex("626162635f526003601dfd"));
        }
        Run { project, worlds, at: TARGET, rows: vec![], code: vec![(project, code.len())] }
    }

    /// The same, made by its constructor. The row is the whole transaction.
    fn created(project: &'static str, args: &[U256]) -> Self {
        let mut run = Run::new(project);
        let init = [load_code(&format!("{}/{project}/out/Creation.hex", root())), bytes(args)].concat();
        let made = run.worlds.each_mut().map(|w| w.transact_to(TxKind::Create, ANN, U256::ZERO, &init).0);
        let gas = made.each_ref().map(|r| r.gas().total_gas_spent());
        let ExecutionResult::Success { output: Output::Create(_, Some(at)), .. } = made[0] else { panic!("{made:?}") };
        assert!(made[1].is_success(), "{made:?}");
        run.at = at;
        run.rows.push(Row { project: project.into(), path: "creation transaction".into(), ok: true, spent: [0; KINDS.len()], gas });
        run
    }

    fn set(&mut self, slot: U256, value: U256) {
        let at = self.at;
        self.worlds.iter_mut().for_each(|w| w.set_storage(at, slot, value));
    }

    fn to(&mut self, to: Address, ok: bool, path: &str, from: Address, value: u64, data: &[u8]) -> Vec<u8> {
        let (mut said, mut spent) = (vec![], [0; KINDS.len()]);
        let gas = [0, 1].map(|i| {
            let (result, profile) = self.worlds[i].transact_to(TxKind::Call(to), from, n(value), data);
            if i == 0 {
                spent = kinds(&profile, to);
            }
            assert_eq!(result.is_success(), ok, "{} {path} {:?}: {result:?}", self.project, FORKS[i]);
            said = result.output().map_or(vec![], |out| out.to_vec());
            // What the transaction costs when the account's code is a STOP.
            let mut idle = World::new(&[]).under(FORKS[i]);
            idle.fund(from, n(1 << 40));
            idle.deploy(to, &[0]);
            let base = idle.transact_to(TxKind::Call(to), from, n(value), data).0;
            result.gas().total_gas_spent() - base.gas().total_gas_spent()
        });
        self.rows.push(Row { project: self.project.into(), path: path.into(), ok, spent, gas });
        said
    }

    fn ok(&mut self, path: &str, from: Address, value: u64, data: &[u8]) -> Vec<u8> {
        self.to(self.at, true, path, from, value, data)
    }

    fn fails(&mut self, path: &str, from: Address, value: u64, data: &[u8]) {
        self.to(self.at, false, path, from, value, data);
    }

    /// The ways out that every dispatcher has.
    fn misses(&mut self, data: &[u8]) {
        self.fails("unknown selector", BOB, 0, &[1, 2, 3, 4]);
        self.fails("a byte short", BOB, 0, &data[..data.len() - 1]);
        self.fails("value where none is taken", BOB, 1, data);
    }
}

fn entry(key: U256, base: U256) -> U256 {
    U256::from_be_bytes(keccak(&bytes(&[key, base])))
}

fn erc20() -> Run {
    let mut r = Run::created("erc20", &[word(ANN), n(1000)]);
    let transfer = |to, v| encode("transfer(address,uint256)", &[word(to), v]);
    let from = |a, to, v| encode("transferFrom(address,address,uint256)", &[word(a), word(to), v]);
    let approve = |to, v| encode("approve(address,uint256)", &[word(to), v]);
    r.ok("transfer, new holder", ANN, 0, &transfer(BOB, n(100)));
    r.ok("transfer, old holder", ANN, 0, &transfer(BOB, n(100)));
    r.ok("transfer, to the sender", ANN, 0, &transfer(ANN, n(100)));
    r.ok("transfer, all of it", BOB, 0, &transfer(ANN, n(200)));
    r.fails("transfer, too much", BOB, 0, &transfer(ANN, n(201)));
    r.ok("approve, new", ANN, 0, &approve(BOB, n(500)));
    r.ok("approve, again", ANN, 0, &approve(BOB, n(400)));
    r.ok("transferFrom, new holder", BOB, 0, &from(ANN, EVE, n(100)));
    r.ok("transferFrom, old holder", BOB, 0, &from(ANN, EVE, n(100)));
    r.fails("transferFrom, over the allowance", BOB, 0, &from(ANN, EVE, n(201)));
    r.ok("approve, infinite", ANN, 0, &approve(BOB, U256::MAX));
    r.ok("transferFrom, infinite", BOB, 0, &from(ANN, EVE, n(100)));
    r.fails("transferFrom, infinite, too much", BOB, 0, &from(ANN, EVE, n(5000)));
    r.set(entry(word(EVE), n(2)), U256::MAX);
    r.ok("totalSupply", BOB, 0, &encode("totalSupply()", &[]));
    r.ok("balanceOf", BOB, 0, &encode("balanceOf(address)", &[word(ANN)]));
    r.ok("allowance", BOB, 0, &encode("allowance(address,address)", &[word(ANN), word(BOB)]));
    r.ok("name", BOB, 0, &encode("name()", &[]));
    r.ok("symbol", BOB, 0, &encode("symbol()", &[]));
    r.ok("decimals", BOB, 0, &encode("decimals()", &[]));
    r.fails("initialize, a second time", BOB, 0, &encode("initialize(address,uint256)", &[word(BOB), n(1)]));
    r.misses(&transfer(ANN, n(1)));
    // The same code behind a proxy: nothing is set yet.
    r.at = SINK;
    r.worlds.iter_mut().for_each(|w| w.deploy(SINK, &runtime("erc20")));
    r.ok("initialize", BOB, 0, &encode("initialize(address,uint256)", &[word(BOB), n(1)]));
    r
}

fn vault() -> Run {
    let mut r = Run::created("vault", &[word(ANN), word(BOB), n(1000), n(0)]);
    let deposit = |a, b| encode("deposit(uint256,uint256)", &[a, b]);
    r.ok("deposit, first", BOB, 0, &deposit(n(5), n(7)));
    r.ok("deposit, later", BOB, 0, &deposit(n(6), n(8)));
    r.ok("deposit, the same words", BOB, 0, &deposit(n(6), n(8)));
    r.fails("deposit, over the cap", BOB, 0, &deposit(n(1000), n(1)));
    r.fails("deposit, a sum past 256 bits", BOB, 0, &deposit(U256::MAX, n(1)));
    r.ok("setOwner", ANN, 0, &encode("setOwner(address)", &[word(EVE)]));
    r.ok("setFee", ANN, 0, &encode("setFee(uint256)", &[n(30)]));
    r.ok("setPaused", ANN, 0, &encode("setPaused(bool)", &[n(1)]));
    r.fails("deposit, paused", BOB, 0, &deposit(n(1), n(1)));
    r.fails("setOwner, by another", BOB, 0, &encode("setOwner(address)", &[word(EVE)]));
    r.fails("setFee, by another", BOB, 0, &encode("setFee(uint256)", &[n(1)]));
    r.fails("setPaused, by another", BOB, 0, &encode("setPaused(bool)", &[n(0)]));
    r.ok("admin", BOB, 0, &encode("admin()", &[]));
    r.ok("cap", BOB, 0, &encode("cap()", &[]));
    r.ok("fields", BOB, 0, &encode("fields()", &[]));
    r.misses(&deposit(n(1), n(1)));
    r
}

/// Signed by the key 0xa11ce for the contract at `at`, nonce 0.
const SIGNED: [&str; 3] = ["1c", "cc6b3001bceb6495f842f3c7fbe5dc3acb15fa61e6ffdb9d9542ca1c0cc2095c", "65691a9aab99e7d2b807b8073fcb9b828a53b5b063a3d3fc054f943990a99b49"];
const SIGNER: Address = address!("e05fcc23807536bee418f142d19fa0d21bb0cff7");

fn permit() -> Run {
    let mut r = Run::created("permit", &[word(SIGNER), n(1000)]);
    let hex = |s: &str| U256::from_be_slice(&from_hex(s));
    let [v, rr, s] = SIGNED.map(hex);
    let give = |value: u64, deadline| encode("permit(address,address,uint256,uint256,uint8,bytes32,bytes32)",
        &[word(SIGNER), word(BOB), n(value), deadline, v, rr, s]);
    let from = |to, v| encode("transferFrom(address,address,uint256)", &[word(SIGNER), word(to), v]);
    r.fails("permit, expired", EVE, 0, &give(500, n(0)));
    r.fails("permit, another signer", EVE, 0, &give(501, U256::MAX));
    r.ok("permit", EVE, 0, &give(500, U256::MAX));
    r.fails("permit, used", EVE, 0, &give(500, U256::MAX));
    r.ok("transferFrom, new holder", BOB, 0, &from(EVE, n(100)));
    r.ok("transferFrom, old holder", BOB, 0, &from(EVE, n(100)));
    r.ok("transferFrom, to the owner", BOB, 0, &from(SIGNER, n(100)));
    r.fails("transferFrom, over the allowance", BOB, 0, &from(EVE, n(900)));
    r.ok("totalSupply", BOB, 0, &encode("totalSupply()", &[]));
    r.ok("balanceOf", BOB, 0, &encode("balanceOf(address)", &[word(SIGNER)]));
    r.ok("allowance", BOB, 0, &encode("allowance(address,address)", &[word(SIGNER), word(BOB)]));
    r.ok("nonces", BOB, 0, &encode("nonces(address)", &[word(SIGNER)]));
    r.ok("DOMAIN_SEPARATOR", BOB, 0, &encode("DOMAIN_SEPARATOR()", &[]));
    r.misses(&from(EVE, n(1)));
    r
}

fn erc721() -> Run {
    let mut r = Run::created("erc721", &[word(ANN)]);
    let mint = |to, id| encode("mint(address,uint256)", &[word(to), n(id)]);
    let approve = |to, id| encode("approve(address,uint256)", &[word(to), n(id)]);
    let from = |a, to, id| encode("transferFrom(address,address,uint256)", &[word(a), word(to), n(id)]);
    r.ok("mint, new holder", ANN, 0, &mint(BOB, 1));
    r.ok("mint, old holder", ANN, 0, &mint(BOB, 2));
    r.fails("mint, by another", BOB, 0, &mint(BOB, 3));
    r.fails("mint, a second time", ANN, 0, &mint(BOB, 1));
    r.fails("mint, to nobody", ANN, 0, &mint(Address::ZERO, 3));
    r.ok("transferFrom, by the owner", BOB, 0, &from(BOB, EVE, 1));
    r.ok("transferFrom, to the owner", BOB, 0, &from(BOB, BOB, 2));
    r.ok("approve", BOB, 0, &approve(ANN, 2));
    r.fails("approve, by another", EVE, 0, &approve(ANN, 2));
    r.fails("approve, no token", BOB, 0, &approve(ANN, 9));
    r.ok("getApproved", EVE, 0, &encode("getApproved(uint256)", &[n(2)]));
    r.fails("transferFrom, by another", EVE, 0, &from(BOB, EVE, 2));
    r.ok("transferFrom, approved", ANN, 0, &from(BOB, EVE, 2));
    r.fails("transferFrom, not the owner", BOB, 0, &from(BOB, ANN, 2));
    r.fails("transferFrom, to nobody", EVE, 0, &from(EVE, Address::ZERO, 2));
    r.fails("transferFrom, no token", EVE, 0, &from(EVE, BOB, 9));
    r.ok("ownerOf", BOB, 0, &encode("ownerOf(uint256)", &[n(1)]));
    r.fails("ownerOf, no token", BOB, 0, &encode("ownerOf(uint256)", &[n(9)]));
    r.fails("getApproved, no token", BOB, 0, &encode("getApproved(uint256)", &[n(9)]));
    r.ok("balanceOf", BOB, 0, &encode("balanceOf(address)", &[word(EVE)]));
    r.fails("balanceOf, nobody", BOB, 0, &encode("balanceOf(address)", &[n(0)]));
    r.misses(&from(BOB, EVE, 1));
    r
}

/// The vault and the router, each called directly.
fn router() -> Run {
    let mut r = Run::new("router/vault");
    let deposit = encode("deposit()", &[]);
    let withdraw = |v| encode("withdraw(uint256)", &[n(v)]);
    r.ok("vault deposit, first", ANN, 500, &deposit);
    r.ok("vault deposit, new holder", BOB, 500, &deposit);
    r.ok("vault deposit, old holder", BOB, 500, &deposit);
    r.ok("vault receive", BOB, 5, &[]);
    r.ok("vault receive, no value", BOB, 0, &[]);
    r.ok("vault fallback", BOB, 5, b"hello");
    r.fails("vault fallback, no value", BOB, 0, b"hello");
    r.ok("vault withdraw", BOB, 0, &withdraw(100));
    r.ok("vault withdraw, all of it", ANN, 0, &withdraw(500));
    r.fails("vault withdraw, too much", ANN, 0, &withdraw(1));
    r.ok("vault total", ANN, 0, &encode("total()", &[]));
    r.ok("vault balanceOf", ANN, 0, &encode("balanceOf(address)", &[word(BOB)]));
    let across = |other| encode("across(address,address)", &[word(other), word(BOB)]);
    r.worlds.iter_mut().for_each(|w| w.deploy(OTHER, &runtime("router/vault")));
    r.ok("vault across", ANN, 0, &across(OTHER));
    r.fails("vault across, no code", ANN, 0, &across(EVE));
    r.fails("vault across, a revert", ANN, 0, &across(DEAF));
    r.fails("vault, a byte short", BOB, 0, &withdraw(1)[..35]);
    r.fails("vault, value where none is taken", BOB, 1, &withdraw(1));

    let code = runtime("router/router");
    r.code.push(("router/router", code.len()));
    r.worlds.iter_mut().for_each(|w| w.deploy(ROUTER, &code));
    r.at = ROUTER;
    let init = encode("init(address,address)", &[word(TARGET), word(SINK)]);
    let (put, take) = (encode("put()", &[]), |v| encode("take(uint256)", &[n(v)]));
    r.ok("router init", ANN, 0, &init);
    r.fails("router init, a second time", ANN, 0, &init);
    r.ok("router put, new holder", ANN, 100, &put);
    r.ok("router put, old holder", ANN, 100, &put);
    r.ok("router take", ANN, 0, &take(50));
    r.fails("router take, too much", ANN, 0, &take(500));
    r.ok("router shares", BOB, 0, &encode("shares(address)", &[word(ANN)]));
    r.ok("router backing", BOB, 0, &encode("backing()", &[]));
    r.ok("router proxy", BOB, 0, b"hello");
    r.fails("router receive, by another", BOB, 5, &[]);
    r.fails("router, a byte short", BOB, 0, &take(1)[..35]);
    r.fails("router, value where none is taken", BOB, 1, &take(1));
    r
}

fn factory() -> Run {
    let mut r = Run::new("factory/factory");
    r.code.push(("factory/wallet", runtime("factory/wallet").len()));
    let deploy = |salt, owner| encode("deploy(uint256,address)", &[n(salt), word(owner)]);
    let collect = encode("collect(uint256,address)", &[n(5), word(EVE)]);
    let made = r.ok("deploy, first", BOB, 0, &deploy(1, ANN));
    r.ok("deploy, later", BOB, 0, &deploy(2, ANN));
    r.fails("deploy, a taken address", BOB, 0, &deploy(1, ANN));
    r.fails("deploy, for the factory", BOB, 0, &deploy(1, TARGET));
    r.ok("spawn", BOB, 0, &encode("spawn(address)", &[word(ANN)]));
    let init = [load_code(&format!("{}/factory/wallet/out/Creation.hex", root())), bytes(&[word(TARGET)])].concat();
    let place = create2_address(TARGET, &keccak(&bytes(&[word(ANN), n(5)])), &init);
    r.worlds.iter_mut().for_each(|w| w.fund(place, n(40)));
    r.ok("collect", ANN, 0, &collect);
    r.ok("collect, nothing there", ANN, 0, &collect);
    let wallet = Address::from_word(U256::from_be_slice(&made).into());
    r.ok("inspect, a wallet", BOB, 0, &encode("inspect(address)", &[word(wallet)]));
    r.ok("inspect, nobody", BOB, 0, &encode("inspect(address)", &[word(OTHER)]));
    r.misses(&deploy(1, ANN));

    r.at = wallet;
    let pay = |to, v| encode("pay(address,uint256)", &[word(to), n(v)]);
    r.ok("wallet receive", BOB, 90, &[]);
    r.ok("wallet owner", BOB, 0, &encode("owner()", &[]));
    r.ok("wallet pay", ANN, 0, &pay(SINK, 30));
    r.fails("wallet pay, by another", BOB, 0, &pay(SINK, 30));
    r.fails("wallet pay, a revert", ANN, 0, &pay(DEAF, 1));
    r.fails("wallet close, by another", BOB, 0, &encode("close(address)", &[word(EVE)]));
    r.ok("wallet close", ANN, 0, &encode("close(address)", &[word(EVE)]));
    r.fails("wallet, unknown selector", BOB, 0, &[1, 2, 3, 4]);
    r
}

fn payouts() -> Run {
    let mut r = Run::new("payouts");
    let all = |to: &[Address], v: u64| {
        let (to, v): (Vec<_>, Vec<_>) = to.iter().map(|&a| (word(a), n(v))).unzip();
        pairs("payAll(address[],uint256[])", &to, &v)
    };
    let one = |to, v, tell: bool| encode("payOne(address,uint256,bool)", &[word(to), n(v), n(tell.into())]);
    let make = |count, salt| encode("makeAll(uint256,uint256,uint256)", &[n(count), n(salt), n(77)]);
    r.ok("payAll, none", ANN, 0, &all(&[], 0));
    r.ok("payAll, 1", ANN, 100, &all(&[SINK], 1));
    r.ok("payAll, 4", ANN, 0, &all(&[SINK, BOB, SINK, BOB], 1));
    r.fails("payAll, the second refuses", ANN, 0, &all(&[SINK, DEAF], 1));
    r.fails("payAll, two lengths", ANN, 0, &pairs("payAll(address[],uint256[])", &[word(SINK)], &[]));
    r.ok("payOne", ANN, 0, &one(SINK, 5, false));
    r.ok("payOne, told", ANN, 0, &one(SINK, 5, true));
    // Takes ether and reverts when it is told something.
    r.worlds.iter_mut().for_each(|w| w.deploy(OTHER, &from_hex("36600557005b5f5ffd")));
    r.ok("payOne, told in vain, first", ANN, 0, &one(OTHER, 5, true));
    r.ok("payOne, told in vain, later", ANN, 0, &one(OTHER, 5, true));
    r.fails("payOne, refused", ANN, 0, &one(DEAF, 5, true));
    r.ok("makeAll, none", ANN, 0, &make(0, 1));
    r.ok("makeAll, 1", ANN, 0, &make(1, 1));
    r.ok("makeAll, 3", ANN, 0, &make(3, 5));
    r.ok("makeAll, 8", ANN, 0, &make(8, 100));
    r.ok("makeAll, 20", ANN, 0, &make(20, 200));
    r.fails("makeAll, the second is taken", ANN, 0, &make(2, 4));
    r.fails("unknown selector", ANN, 0, &[1, 2, 3, 4]);
    r
}

fn batch() -> Run {
    let mut r = Run::created("batch", &[word(ANN), n(1 << 30)]);
    let send = |to: &[Address], v: u64| {
        let (to, v): (Vec<_>, Vec<_>) = to.iter().map(|&a| (word(a), n(v))).unzip();
        pairs("batchTransfer(address[],uint256[])", &to, &v)
    };
    r.ok("batchTransfer, none", ANN, 0, &send(&[], 0));
    r.ok("batchTransfer, 1, new holder", ANN, 0, &send(&[BOB], 5));
    r.ok("batchTransfer, 1, old holder", ANN, 0, &send(&[BOB], 5));
    r.ok("batchTransfer, 4, old holder", ANN, 0, &send(&[BOB; 4], 5));
    r.ok("batchTransfer, 20, old holder", ANN, 0, &send(&[BOB; 20], 5));
    r.fails("batchTransfer, over the balance", EVE, 0, &send(&[BOB], 5));
    r.fails("batchTransfer, two lengths", ANN, 0, &pairs("batchTransfer(address[],uint256[])", &[word(BOB)], &[]));
    r.ok("balanceOf", ANN, 0, &encode("balanceOf(address)", &[word(BOB)]));
    r.ok("totalSupply", ANN, 0, &encode("totalSupply()", &[]));
    r.fails("unknown selector", ANN, 0, &[1, 2, 3, 4]);
    r
}

fn errors() -> Run {
    let mut r = Run::new("errors");
    r.set(n(0), word(ANN));
    let deposit = encode("deposit()", &[]);
    let draw = |v| encode("withdraw(uint256)", &[n(v)]);
    let plain = |v| encode("withdrawPlain(uint256)", &[n(v)]);
    let close = |on| encode("close(bool)", &[n(on)]);
    let sum = |xs: &[u64], limit| {
        let xs: Vec<_> = xs.iter().map(|&x| n(x)).collect();
        encode("sum(uint256[],uint256)", &[&[n(64), n(limit), n(xs.len() as u64)], &xs[..]].concat())
    };
    let range = |a, x, b| encode("range(uint256,uint256,uint256)", &[n(a), n(x), n(b)]);
    r.ok("deposit, new holder", ANN, 100, &deposit);
    r.ok("deposit, old holder", ANN, 100, &deposit);
    r.ok("withdraw", ANN, 0, &draw(40));
    r.fails("withdraw, too much", ANN, 0, &draw(500));
    r.ok("withdrawPlain", ANN, 0, &plain(40));
    r.fails("withdrawPlain, too much", ANN, 0, &plain(500));
    r.ok("sum, 1", BOB, 0, &sum(&[3], 9));
    r.ok("sum, 3", BOB, 0, &sum(&[3, 9, 5], 9));
    r.fails("sum, the second is over", BOB, 0, &sum(&[3, 9, 5], 8));
    r.ok("range", BOB, 0, &range(1, 2, 3));
    r.fails("range, low is zero", BOB, 0, &range(0, 2, 3));
    r.fails("range, below", BOB, 0, &range(3, 2, 3));
    r.fails("range, above", BOB, 0, &range(1, 4, 3));
    r.fails("close, by another", BOB, 0, &close(1));
    r.ok("close", ANN, 0, &close(1));
    r.fails("deposit, closed", ANN, 1, &deposit);
    r.fails("withdraw, closed", ANN, 0, &draw(1));
    r.fails("withdrawPlain, closed", ANN, 0, &plain(1));
    r.misses(&draw(1));
    r
}

fn deployer() -> Run {
    let mut r = Run::created("deployer", &[word(ANN), n(3)]);
    let open = |on| encode("open(bool)", &[n(on)]);
    let make = |salt, x| encode("make(uint256,uint256)", &[n(salt), n(x)]);
    r.ok("operator", BOB, 0, &encode("operator()", &[]));
    r.ok("make, by the operator", ANN, 0, &make(1, 5));
    r.fails("make, by another", BOB, 0, &make(2, 5));
    r.fails("make, zero", ANN, 0, &make(2, 0));
    r.fails("make, a taken address", ANN, 0, &make(1, 5));
    r.fails("open, by another", BOB, 0, &open(1));
    r.ok("open", ANN, 0, &open(1));
    r.ok("make, opened", BOB, 0, &make(2, 5));
    r.ok("open, off", ANN, 0, &open(0));
    r.misses(&make(3, 5));
    r
}

/// Checked `*`, `/` and `%`, and the comparisons.
fn checked() -> Run {
    let mut r = Run::new("checked");
    let two = |name: &str, a, b| encode(&format!("{name}(uint256,uint256)"), &[n(a), n(b)]);
    let mix = |a, b, c| encode("mix(uint256,uint256,uint256)", &[n(a), n(b), n(c)]);
    let product = |xs: &[U256]| encode("product(uint256[])", &[&[n(32), n(xs.len() as u64)], xs].concat());
    let within = |x, who| encode("within(uint256,address)", &[n(x), word(who)]);
    let sell = |count| encode("sell(uint256)", &[n(count)]);
    r.set(n(0), word(ANN));
    r.set(n(1), n(30));
    r.fails("average, nothing sold", BOB, 0, &encode("average(uint256)", &[n(900)]));
    r.ok("mul", BOB, 0, &two("mul", 6, 7));
    r.ok("mul, by zero", BOB, 0, &two("mul", 0, 7));
    r.fails("mul, a product past 256 bits", BOB, 0, &encode("mul(uint256,uint256)", &[U256::MAX, n(2)]));
    r.ok("div", BOB, 0, &two("div", 42, 5));
    r.fails("div, by zero", BOB, 0, &two("div", 42, 0));
    r.ok("mod", BOB, 0, &two("mod", 42, 5));
    r.fails("mod, by zero", BOB, 0, &two("mod", 42, 0));
    r.ok("mix", BOB, 0, &mix(5, 6, 7));
    r.fails("mix, by zero", BOB, 0, &mix(5, 0, 7));
    r.ok("literals", BOB, 0, &encode("literals(uint256)", &[n(1000)]));
    r.ok("product, 3", BOB, 0, &product(&[n(2), n(3), n(4)]));
    r.fails("product, the second is over", BOB, 0, &product(&[U256::MAX, n(3), n(4)]));
    r.ok("rank, less", BOB, 0, &two("rank", 1, 2));
    r.ok("rank, equal", BOB, 0, &two("rank", 2, 2));
    r.ok("rank, greater", BOB, 0, &two("rank", 2, 1));
    r.ok("within", BOB, 0, &within(11, BOB));
    r.ok("within, the owner", BOB, 0, &within(11, ANN));
    r.ok("sell, first", ANN, 0, &sell(5));
    r.ok("sell, later", ANN, 0, &sell(5));
    r.fails("sell, too many", ANN, 0, &sell(1001));
    r.fails("sell, by another", BOB, 0, &sell(5));
    r.ok("average", BOB, 0, &encode("average(uint256)", &[n(900)]));
    r.ok("discount", BOB, 0, &encode("discount(uint256)", &[n(15)]));
    r.fails("discount, over a hundred", BOB, 0, &encode("discount(uint256)", &[n(101)]));
    r.misses(&two("mul", 1, 1));
    r
}

/// Words that a `let` names, slots that a method computes, and `throw`.
fn names() -> Run {
    let mut r = Run::new("names");
    let one = |name: &str, x| encode(&format!("{name}(uint256)"), &[n(x)]);
    let two = |signature: &str, x, y| encode(signature, &[n(x), n(y)]);
    r.ok("chain", BOB, 0, &one("chain", 3));
    r.ok("sides, one side", BOB, 0, &two("sides(uint256,uint256)", 3, 100));
    r.ok("sides, the other", BOB, 0, &two("sides(uint256,uint256)", 3, 4));
    r.ok("turns, 3", BOB, 0, &one("turns", 3));
    r.ok("returned", BOB, 0, &one("returned", 3));
    r.fails("returned, refused", BOB, 0, &one("returned", 7));
    r.ok("masked", BOB, 0, &one("masked", 3));
    r.ok("seen", BOB, 0, &one("seen", 3));
    r.ok("signed, below", BOB, 0, &encode("signed(int256,uint256)", &[n(1) << 254, n(9)]));
    r.ok("signed", BOB, 0, &two("signed(int256,uint256)", 3, 100));
    r.ok("digest, one side", BOB, 0, &two("digest(bytes32,uint256)", 3, 100));
    r.ok("digest, the other", BOB, 0, &two("digest(bytes32,uint256)", 3, 4));
    r.ok("put, first", BOB, 0, &two("put(uint256,uint256)", 1, 5));
    r.ok("put, later", BOB, 0, &two("put(uint256,uint256)", 1, 6));
    r.fails("put, past the last slot", BOB, 0, &encode("put(uint256,uint256)", &[U256::MAX, n(5)]));
    r.ok("item", BOB, 0, &one("item", 1));
    r.ok("itemSeen", BOB, 0, &one("itemSeen", 1));
    r.ok("bump", BOB, 0, &one("bump", 1));
    r.ok("brief", BOB, 0, &two("brief(uint256,uint256)", 1, 8));
    r.ok("entry, first", BOB, 0, &two("entry(uint256,uint256)", 1, 2));
    r.ok("entry, later", BOB, 0, &two("entry(uint256,uint256)", 1, 2));
    r.ok("noneThen", BOB, 0, &one("noneThen", 5));
    r.fails("noneThen, thrown", BOB, 0, &one("noneThen", 4));
    r.ok("noneElse", BOB, 0, &one("noneElse", 4));
    r.fails("noneElse, thrown", BOB, 0, &one("noneElse", 5));
    r.ok("lowThen", BOB, 0, &one("lowThen", 5));
    r.fails("lowThen, thrown", BOB, 0, &one("lowThen", 4));
    r.ok("lowElse", BOB, 0, &one("lowElse", 4));
    r.fails("lowElse, thrown", BOB, 0, &one("lowElse", 5));
    r.ok("early", BOB, 0, &one("early", 6));
    r.fails("early, thrown after a write", BOB, 0, &one("early", 101));
    r.ok("nested", BOB, 0, &two("nested(uint256,uint256)", 4, 6));
    r.fails("nested, the inner side", BOB, 0, &two("nested(uint256,uint256)", 4, 4));
    r.fails("nested, the outer side", BOB, 0, &two("nested(uint256,uint256)", 5, 6));
    r.ok("nestedSeen", BOB, 0, &one("nestedSeen", 6));
    r.fails("nestedSeen, thrown", BOB, 0, &one("nestedSeen", 10));
    r.ok("stop, 3", BOB, 0, &one("stop", 3));
    r.fails("stop, thrown in the turn", BOB, 0, &one("stop", 9));
    r.ok("named, one side", BOB, 0, &two("named(uint256,uint256)", 3, 9));
    r.ok("named, the other", BOB, 0, &two("named(uint256,uint256)", 9, 3));
    r.fails("named, thrown", BOB, 0, &two("named(uint256,uint256)", 101, 3));
    r.misses(&one("chain", 3));
    r
}

/// Payments on one side of an `if`, words that both sides compute, and a loop.
fn arms() -> Run {
    let mut r = Run::new("arms");
    for w in &mut r.worlds {
        w.deploy(OTHER, &from_hex("60015f5260205ff3"));
    }
    for (slot, value) in [(0, n(50) | n(70) << 128), (1, word(OTHER)), (2, word(OTHER)), (3, n(9) << 128)] {
        r.set(n(slot), value);
    }
    let both = |x, y| encode("payBoth(address,uint256,uint256)", &[word(BOB), n(x), n(y)]);
    let high = |x| encode("payHigh(address,uint256)", &[word(BOB), n(x)]);
    r.ok("payBoth, first", ANN, 0, &both(6, 7));
    r.ok("payBoth, later", ANN, 0, &both(6, 7));
    r.ok("payBoth, the first alone", ANN, 0, &both(6, 0));
    r.ok("payBoth, the second alone", ANN, 0, &both(0, 7));
    r.ok("payBoth, neither", ANN, 0, &both(0, 0));
    r.ok("payHigh, first", ANN, 0, &high(6));
    r.ok("payHigh, later", ANN, 0, &high(6));
    r.ok("payHigh, no payment", ANN, 0, &high(0));
    r.ok("sum, 3", ANN, 0, &encode("sum(uint256)", &[n(3)]));
    r.set(n(1), word(SINK));
    r.ok("payHigh, the token says nothing", ANN, 0, &high(6));
    r.set(n(1), word(DEAF));
    r.fails("payBoth, the token fails", ANN, 0, &both(6, 7));
    r.misses(&both(6, 7));
    r
}

/// Pools that earn with time, for either build of tests/region. Each method
/// runs where the time has gone on and again in the same block.
fn region(project: &'static str) -> Run {
    let mut r = Run::new(project);
    let (pool, ann) = (n(7), word(ANN));
    let two = |name: &str, x| encode(&format!("{name}(uint256,uint256)"), &[pool, x]);
    let sync = encode("sync(uint256)", &[pool]);
    for (slot, value) in [(n(0), n(10).pow(n(15))), (entry(pool, n(2)), n(1_000_000)), (entry(pool, n(3)), n(5)), (entry(ann, entry(pool, n(5))), n(900))] {
        r.set(slot, value);
    }
    for (name, data) in [("sync", sync.clone()), ("save", two("save", n(50))), ("take", two("take", n(100))), ("setCap", two("setCap", n(9)))] {
        r.set(entry(pool, n(1)), n(0));
        r.ok(&format!("{name}, later"), ANN, 0, &data);
        r.ok(&format!("{name}, same block"), ANN, 0, &data);
    }
    r.fails("save, past 2^256", ANN, 0, &two("save", U256::MAX));
    r.fails("take, too much", ANN, 0, &two("take", n(901)));
    r.misses(&sync);
    r
}

fn pool() -> Run {
    let (one, two) = (OTHER, ROUTER);
    let mut r = Run::created("pool", &[word(one), word(two), word(ANN), n(30)]);
    // Answers every call with 1.
    let token = from_hex("60015f5260205ff3");
    r.worlds.iter_mut().for_each(|w| [one, two].iter().for_each(|t| w.deploy(*t, &token)));
    let seed = encode("seed(uint256,uint256,address)", &[n(5_000_000), n(7_000_000), word(ANN)]);
    let swap = |up, x, least, by| encode("swap(bool,uint256,uint256,address,uint256)",
        &[n(up), n(x), n(least), word(BOB), n(by)]);
    let mint = |x, most: u64| encode("mint(uint256,uint256,uint256,address)", &[n(x), n(most), n(most), word(BOB)]);
    let burn = |x, least| encode("burn(uint256,uint256,uint256,address)", &[n(x), n(least), n(least), word(BOB)]);
    let collect = encode("collect(address)", &[word(BOB)]);
    r.fails("swap, no shares yet", BOB, 0, &swap(1, 9000, 1, 9));
    r.ok("seed", ANN, 0, &seed);
    r.fails("seed, a second time", ANN, 0, &seed);
    // Prices are summed where time went by: a second after a stamp of 0.
    let aged = n(5_000_000) | n(7_000_000) << 112;
    r.set(n(0), aged);
    r.ok("swap, new price sums", BOB, 0, &swap(1, 90_000, 1, 9));
    r.set(n(0), aged);
    r.ok("swap, later", BOB, 0, &swap(1, 90_000, 1, 9));
    r.ok("swap, in the same second", BOB, 0, &swap(1, 90_000, 1, 9));
    r.ok("swap, the other way", BOB, 0, &swap(0, 90_000, 1, 9));
    r.fails("swap, expired", BOB, 0, &swap(1, 9000, 1, 0));
    r.fails("swap, less than asked", BOB, 0, &swap(1, 9000, 90_000, 9));
    r.fails("swap, nothing out", BOB, 0, &swap(1, 0, 0, 9));
    r.ok("mint, new holder", BOB, 0, &mint(50_000, 1 << 40));
    r.ok("mint, old holder", BOB, 0, &mint(50_000, 1 << 40));
    r.fails("mint, more than allowed", BOB, 0, &mint(50_000, 9));
    r.ok("burn", BOB, 0, &burn(40_000, 1));
    r.fails("burn, less than asked", BOB, 0, &burn(1000, 1 << 40));
    r.fails("burn, too much", BOB, 0, &burn(70_000, 1));
    r.ok("burn, all of it", BOB, 0, &burn(60_000, 1));
    r.ok("collect", ANN, 0, &collect);
    r.ok("collect, nothing there", ANN, 0, &collect);
    r.fails("collect, by another", BOB, 0, &collect);
    r.ok("setFee", ANN, 0, &encode("setFee(uint256)", &[n(20)]));
    r.fails("setFee, too high", ANN, 0, &encode("setFee(uint256)", &[n(101)]));
    r.fails("setFee, by another", BOB, 0, &encode("setFee(uint256)", &[n(1)]));
    r.ok("reserves", BOB, 0, &encode("reserves()", &[]));
    r.ok("sharesOf", BOB, 0, &encode("sharesOf(address)", &[word(ANN)]));
    // A token that says no undoes all of it.
    r.worlds.iter_mut().for_each(|w| w.deploy(one, &from_hex("5f5f5260205ff3")));
    r.fails("swap, the token refuses", BOB, 0, &swap(1, 9000, 1, 9));
    r.misses(&swap(1, 9000, 1, 9));
    r
}

/// A lending market with the structs of Morpho Blue. A supplier is an account
/// that sends the call and has code, by EIP-7702, for the callback.
fn market() -> Run {
    let (stops, refuses) = (OTHER, ROUTER);
    let mut r = Run::new("market");
    let delegated = |to: Address| [&from_hex("ef0100")[..], to.as_slice()].concat();
    for w in &mut r.worlds {
        w.deploy(stops, &delegated(SINK));
        w.deploy(refuses, &delegated(DEAF));
    }
    let market = |by: u64| [word(ANN), word(BOB), word(EVE), n(4), n(by)];
    let id = |by| U256::from_be_bytes(keccak(&bytes(&market(by))));
    let create = |by| encode("createMarket((address,address,address,address,uint256))", &market(by));
    let supply = |v, len| tail("supply((address,address,address,address,uint256),uint256,address,bytes)",
        &[&market(1)[..], &[n(v), word(BOB)]].concat(), len);
    let put = |by, v| encode("supplyCollateral((address,address,address,address,uint256),uint256,address)",
        &[&market(by)[..], &[n(v), word(BOB)]].concat());
    r.fails("supply, no market", stops, 0, &supply(70, 0));
    r.ok("createMarket, first", ANN, 0, &create(1));
    r.ok("createMarket, later", ANN, 0, &create(2));
    r.fails("createMarket, a second time", ANN, 0, &create(1));
    r.ok("supply, first", stops, 0, &supply(70, 0));
    r.ok("supply, later", stops, 0, &supply(70, 0));
    r.ok("supply, 32 bytes sent on", stops, 0, &supply(70, 32));
    r.ok("supply, 1000 bytes sent on", stops, 0, &supply(70, 1000));
    r.fails("supply, the supplier refuses", refuses, 0, &supply(70, 32));
    r.fails("supply, the supplier has no code", ANN, 0, &supply(70, 32));
    r.fails("supply, past 128 bits", stops, 0, &tail("supply((address,address,address,address,uint256),uint256,address,bytes)",
        &[&market(1)[..], &[U256::from(1) << 128, word(BOB)]].concat(), 0));
    r.ok("supplyCollateral, first", ANN, 0, &put(1, 5));
    r.ok("supplyCollateral, later", ANN, 0, &put(1, 5));
    r.fails("supplyCollateral, no market", ANN, 0, &put(3, 5));
    r.ok("market", ANN, 0, &encode("market(bytes32)", &[id(1)]));
    r.ok("position", ANN, 0, &encode("position(bytes32,address)", &[id(1), word(BOB)]));
    r.ok("latest", ANN, 0, &encode("latest()", &[]));
    // An oracle that answers with 1, and a rate model that does or reverts.
    let model = address!("000000000000000000000000000000000000030c");
    let one = from_hex("60015f5260205ff3");
    r.worlds.iter_mut().for_each(|w| [EVE, model].iter().for_each(|a| w.deploy(*a, &one)));
    let of = |name: &str, irm: u64| encode(&format!("{name}((address,address,address,address,uint256))"),
        &[&market(1)[..3], &[n(irm), n(1)]].concat());
    r.ok("collateralPrice", ANN, 0, &of("collateralPrice", 0x30c));
    r.ok("borrowRate", ANN, 0, &of("borrowRate", 0x30c));
    r.ok("borrowRate, the model refuses", ANN, 0, &of("borrowRate", 0x30b));
    r.misses(&supply(70, 32));
    r
}

/// A flash lender. The token answers with 1 and the borrower with `MAGIC`.
fn flash() -> Run {
    let (token, borrower, other) = (OTHER, ROUTER, SINK);
    let mut r = Run::new("flash");
    let answering = |x: [u8; 32]| [&[0x7f][..], &x, &from_hex("5f5260205ff3")].concat();
    for w in &mut r.worlds {
        w.deploy(token, &answering(n(1).to_be_bytes()));
        w.deploy(borrower, &answering(keccak(b"ERC3156FlashBorrower.onFlashLoan")));
        w.deploy(other, &answering([7; 32]));
    }
    let loan = |to, of, len| tail("flashLoan(address,address,uint256,bytes)", &[word(to), word(of), n(20_000)], len);
    r.ok("flashFee", ANN, 0, &encode("flashFee(address,uint256)", &[word(token), n(20_000)]));
    r.ok("flashLoan, no bytes", ANN, 0, &loan(borrower, token, 0));
    r.ok("flashLoan, 32 bytes", ANN, 0, &loan(borrower, token, 32));
    r.ok("flashLoan, 1000 bytes", ANN, 0, &loan(borrower, token, 1000));
    r.fails("flashLoan, not accepted", ANN, 0, &loan(other, token, 32));
    r.fails("flashLoan, the borrower refuses", ANN, 0, &loan(DEAF, token, 32));
    r.fails("flashLoan, the token refuses", ANN, 0, &loan(borrower, DEAF, 32));
    r.fails("flashLoan, a token without code", ANN, 0, &loan(borrower, EVE, 32));
    r.misses(&loan(borrower, token, 32));
    r
}

/// The locker of the standard modules, with a token that answers with a true
/// word and one that answers with nothing.
fn std() -> Run {
    let mut r = Run::created("std", &[word(ANN), word(OTHER)]);
    for w in &mut r.worlds {
        w.deploy(OTHER, &from_hex("60015f5260205ff3"));
    }
    let deposit = encode("deposit(uint256)", &[n(100)]);
    let withdraw = |v| encode("withdraw(uint256)", &[n(v)]);
    r.ok("deposit, first", BOB, 0, &deposit);
    r.ok("deposit, later", BOB, 0, &deposit);
    r.ok("withdraw, a part", BOB, 0, &withdraw(50));
    r.ok("withdraw, the rest", BOB, 0, &withdraw(150));
    r.fails("withdraw, more than the credit", BOB, 0, &withdraw(1));
    r.set(n(1), word(SINK));
    r.ok("deposit, the token says nothing", BOB, 0, &deposit);
    r.set(n(1), word(DEAF));
    r.fails("deposit, the token refuses", BOB, 0, &deposit);
    r.set(n(1), word(EVE));
    r.fails("deposit, the token has no code", BOB, 0, &deposit);
    r.ok("owner", BOB, 0, &encode("owner()", &[]));
    r.ok("credit", BOB, 0, &encode("credit(address)", &[word(BOB)]));
    r.fails("setPaused, another caller", BOB, 0, &encode("setPaused(bool)", &[n(1)]));
    r.ok("setPaused", ANN, 0, &encode("setPaused(bool)", &[n(1)]));
    r.fails("deposit, paused", BOB, 0, &deposit);
    r.ok("transferOwnership", ANN, 0, &encode("transferOwnership(address)", &[word(BOB)]));
    r.misses(&deposit);
    r
}

/// A number with a sign, in two's complement.
fn i(x: i64) -> U256 {
    if x < 0 { U256::ZERO.wrapping_sub(n(x.unsigned_abs())) } else { n(x as u64) }
}

/// Every operator on two widths, the casts, and what reads or writes a slot.
fn signed() -> Run {
    let mut r = Run::new("signed");
    let least = U256::from(1) << 255;
    for (name, code) in [("add", 0), ("sub", 0), ("mul", 0), ("div", 1), ("mod", 1)] {
        let (small, word) = (format!("{name}24(int24,int24)"), format!("{name}256(int256,int256)"));
        r.ok(&format!("{name}, int24"), ANN, 0, &encode(&small, &[i(-70), i(7)]));
        r.ok(&format!("{name}, int256"), ANN, 0, &encode(&word, &[i(-70), i(7)]));
        if code == 0 {
            r.fails(&format!("{name}, int24, too large"), ANN, 0, &encode(&small, &[i(-(1 << 23)), i(if name == "add" { -1 } else { 2 })]));
            r.fails(&format!("{name}, int256, too large"), ANN, 0, &encode(&word, &[least, i(if name == "add" { -1 } else { 2 })]));
        } else {
            r.fails(&format!("{name}, int256, by zero"), ANN, 0, &encode(&word, &[least, n(0)]));
        }
    }
    r.fails("div, int256, the least by -1", ANN, 0, &encode("div256(int256,int256)", &[least, i(-1)]));
    r.fails("add, no int24", ANN, 0, &encode("add24(int24,int24)", &[n(0xffffff), n(7)]));
    r.ok("toI24", ANN, 0, &encode("toI24(int256)", &[i(-70)]));
    r.fails("toI24, too large", ANN, 0, &encode("toI24(int256)", &[n(1 << 23)]));
    r.ok("toU160", ANN, 0, &encode("toU160(int256)", &[n(70)]));
    let set = |net| encode("setTick(int24,int128,int56,int24,int8)", &[i(-60), i(net), i(-5), i(60), i(-1)]);
    r.ok("setTick, first", ANN, 0, &set(-70));
    r.ok("setTick, later", ANN, 0, &set(7));
    r.ok("ticks", ANN, 0, &encode("ticks(int24)", &[i(-60)]));
    let owe = encode("owe(address,int256)", &[word(ANN), i(-70)]);
    r.ok("owe, first", ANN, 0, &owe);
    r.ok("owe, later", ANN, 0, &owe);
    r.ok("move", ANN, 0, &encode("move((int24,int24,uint24),int128)", &[i(-60), i(60), n(3000), i(-7)]));
    r.fails("move, no range", ANN, 0, &encode("move((int24,int24,uint24),int128)", &[i(60), i(60), n(3000), i(-7)]));
    let store = encode("store(bytes32,(uint128,uint128,uint128,uint128,uint128,uint128))", &[n(1), n(1), n(2), n(3), n(4), n(5), n(6)]);
    r.ok("store, first", ANN, 0, &store);
    let one = from_hex("60015f5260205ff3");
    r.worlds.iter_mut().for_each(|w| w.deploy(OTHER, &one));
    r.ok("rate", ANN, 0, &encode("rate(address,bytes32)", &[word(OTHER), n(1)]));
    r.ok("spacing", ANN, 0, &encode("spacing(address,int24)", &[word(OTHER), i(-60)]));
    r.misses(&owe);
    r
}

/// A pool whose swap crosses ticks in a loop. The sender of `settle` has the
/// code of an account that only stops, by EIP-7702.
fn ticks() -> Run {
    let mut r = Run::new("ticks");
    let stops = OTHER;
    for w in &mut r.worlds {
        w.deploy(stops, &[&from_hex("ef0100")[..], SINK.as_slice()].concat());
    }
    let mint = |low, high, amount| encode("mint(int24,int24,int128)", &[i(low), i(high), i(amount)]);
    let swap = |down: bool, amount| encode("swap(bool,int256)", &[n(down.into()), i(amount)]);
    r.fails("swap, locked", stops, 0, &swap(true, 500));
    r.ok("initialize", ANN, 0, &encode("initialize(int24)", &[i(-60)]));
    r.ok("mint, new ticks", ANN, 0, &mint(-180, 120, 1000));
    r.ok("mint, old ticks", ANN, 0, &mint(-180, 120, 1000));
    r.fails("mint, no multiple of the spacing", ANN, 0, &mint(-180, 121, 1000));
    r.ok("swap, no tick", stops, 0, &swap(true, 500));
    r.ok("swap, one tick, a new account", stops, 0, &swap(true, 2000));
    r.ok("swap, back", stops, 0, &swap(false, 2000));
    r.ok("swap, four ticks, one initialized", stops, 0, &swap(false, 7000));
    r.fails("swap, nothing", stops, 0, &swap(true, 0));
    r.ok("settle, no bytes", stops, 0, &tail("settle(int256,bytes)", &[i(7)], 0));
    r.ok("settle, 32 bytes sent on", stops, 0, &tail("settle(int256,bytes)", &[i(7)], 32));
    r.fails("settle, more than is owed", stops, 0, &tail("settle(int256,bytes)", &[i(1 << 40)], 32));
    for len in [1, 10] {
        let who: Vec<_> = (0..len).map(|k| if k == 0 { word(stops) } else { n(k) }).collect();
        r.ok(&format!("richest of {len}"), ANN, 0, &encode("richest(address[])", &[&[n(32), n(len)][..], &who].concat()));
    }
    r.misses(&mint(-180, 120, 1000));
    r
}

const HEAD: &str = "| Project | Path | Ends | Osaka | Glamsterdam |\n| --- | --- | --- | --- | --- |";
const SIZES: &str = "| Project | Runtime bytes | Deposit, Osaka | Deposit, Glamsterdam |\n| --- | --- | --- | --- |";

/// Arrays and bytes of any length. `ask` calls a contract that is only a STOP.
fn dynamic() -> Run {
    let mut r = Run::new("dynamic");
    let list = |signature: &str, count: u64| {
        let words: Vec<U256> = (1..=count).map(n).collect();
        encode(signature, &[&[n(32), n(count)][..], &words].concat())
    };
    let pair = |signature: &str, before: &[U256], len: usize| {
        let at = n(32 * (before.len() as u64 + 2));
        let one = [bytes(&[n(len as u64)]), vec![0xab; len], vec![0; len.next_multiple_of(32) - len]].concat();
        [encode(signature, &[before, &[at, at + n(one.len() as u64)]].concat()), one.clone(), one].concat()
    };
    let part = |signature: &str, more: &[U256]| {
        let head = [&[n(32 * (more.len() as u64 + 1))], more, &[n(100)]].concat();
        [encode(signature, &head), vec![0xab; 100], vec![0; 28]].concat()
    };
    for slot in 2..=10 {
        r.set(n(slot), n(slot));
    }
    for count in [0, 1, 10] {
        r.ok(&format!("extSloads, {count}"), ANN, 0, &list("extSloads(bytes32[])", count));
        r.ok(&format!("announce, {count}"), ANN, 0, &list("announce(address[])", count));
        r.ok(&format!("balances, {count}"), ANN, 0, &list("balances(address[])", count));
    }
    r.ok("total, 10", ANN, 0, &list("total(bytes32[])", 10));
    r.ok("fill, 2", ANN, 0, &pairs("fill(bytes32[],uint256)", &[n(11), n(12)], &[])[..4 + 32 * 5]);
    let owners = [1, 70, 80, 90, 1];
    for two in owners.windows(2) {
        r.set(entry(n(two[0]), n(0)), n(two[1]));
    }
    for count in [3, 5] {
        r.set(n(1), n(count));
        r.ok(&format!("getOwners, 3 of {count}"), ANN, 0, &encode("getOwners()", &[]));
    }
    r.set(n(1), n(2));
    r.fails("getOwners, more than it says", ANN, 0, &encode("getOwners()", &[]));
    for len in [32, 1024] {
        r.ok(&format!("note, {len} bytes"), ANN, 0, &tail("note(bytes)", &[], len));
        r.ok(&format!("digest, {len} bytes"), ANN, 0, &tail("digest(bytes)", &[], len));
        r.ok(&format!("twice, {len} bytes each"), ANN, 0, &pair("twice(bytes,bytes)", &[], len));
        r.ok(&format!("ask, {len} bytes each"), ANN, 0, &pair("ask(address,bytes,bytes)", &[word(SINK)], len));
    }
    r.ok("part, 50 of 100 bytes", ANN, 0, &part("part(bytes,uint256,uint256)", &[n(25), n(50)]));
    r.ok("digestPart, 50 of 100 bytes", ANN, 0, &part("digestPart(bytes,uint256,uint256)", &[n(25), n(50)]));
    r.ok("wordOf, 100 bytes", ANN, 0, &part("wordOf(bytes,uint256)", &[n(60)]));
    r.fails("wordOf, past the end", ANN, 0, &part("wordOf(bytes,uint256)", &[n(69)]));
    r.fails("announce, a word that is no address", ANN, 0, &encode("announce(address[])", &[n(32), n(1), U256::MAX]));
    r.misses(&list("extSloads(bytes32[])", 1));
    r
}

/// The methods of tests/region/bytes that share a region, and beside them
/// those that write a buffer.
fn beside() -> Run {
    let mut r = Run::new("region/bytes");
    let (id, sync) = (n(7), encode("sync(uint256)", &[n(7)]));
    let two = |name: &str, x| encode(&format!("{name}(uint256,uint256)"), &[id, x]);
    r.set(entry(id, n(2)), n(1000));
    for (name, data) in [("sync", sync.clone()), ("save", two("save", n(50))), ("take", two("take", n(100)))] {
        r.set(entry(id, n(0)), n(0));
        r.ok(&format!("{name}, later"), ANN, 0, &data);
        r.ok(&format!("{name}, same block"), ANN, 0, &data);
    }
    r.fails("save, past 2^256", ANN, 0, &two("save", U256::MAX));
    r.fails("take, too much", ANN, 0, &two("take", n(5000)));
    r.ok("digest, 32 bytes", ANN, 0, &tail("digest(bytes)", &[], 32));
    r.ok("extSloads, 2", ANN, 0, &encode("extSloads(bytes32[])", &[n(32), n(2), n(1), n(2)]));
    r.misses(&sync);
    r
}

/// The figures of each row of a table that this program printed.
fn parse(text: &str) -> BTreeMap<(String, String), Vec<u64>> {
    text.lines().filter_map(|line| {
        let cells: Vec<_> = line.trim_matches(['|', ' ']).split('|').map(str::trim).collect();
        let (names, figures) = match cells.len() {
            5 => ((cells[0], cells[1]), &cells[3..]),
            4 => ((cells[0], "runtime bytes"), &cells[1..2]),
            _ => return None,
        };
        let figures = figures.iter().map(|x| x.parse().ok()).collect::<Option<_>>()?;
        Some(((names.0.into(), names.1.into()), figures))
    }).collect()
}

/// Whether a row costs more than it may, under either fork.
fn too_dear(ok: bool, was: &[u64], is: &[u64]) -> bool {
    let allowed = if ok { 0 } else { REVERT_ALLOWANCE };
    was.iter().zip(is).any(|(was, is)| *is > was + allowed)
}

/// Prints each row beside the table `old`, and gives those that fail.
fn compare(old: &str, runs: &[Run]) -> Vec<String> {
    let old = parse(old);
    let mut worse = vec![];
    let mut reverts = vec![];
    println!("| Project | Path | Ends | Osaka | Glamsterdam |\n| --- | --- | --- | --- | --- |");
    let change = |was: u64, is: u64| if was == is { format!("{is}") } else { format!("{was} → {is} ({:+})", is as i64 - was as i64) };
    for row in runs.iter().flat_map(|r| &r.rows) {
        let Some(was) = old.get(&(row.project.clone(), row.path.clone())) else {
            println!("| {} | {} | new | {} | {} |", row.project, row.path, row.gas[0], row.gas[1]);
            continue;
        };
        let ends = if row.ok { "ok" } else { "reverts" };
        let line = format!("| {} | {} | {ends} | {} | {} |", row.project, row.path, change(was[0], row.gas[0]), change(was[1], row.gas[1]));
        println!("{line}");
        if !row.ok && was.iter().zip(&row.gas).any(|(was, is)| is > was) { reverts.push(line.clone()); }
        if too_dear(row.ok, was, &row.gas) { worse.push(line); }
    }
    if !reverts.is_empty() {
        println!("\nReverts that cost more, allowed up to +{REVERT_ALLOWANCE}:\n{}", reverts.join("\n"));
    }
    println!("\n{SIZES}");
    for &(name, size) in runs.iter().flat_map(|r| &r.code) {
        let was = old.get(&(name.into(), "runtime bytes".into())).map_or(size as u64, |x| x[0]);
        let cost = BYTE.map(|b| change(b * was, b * size as u64));
        println!("| {name} | {} | {} | {} |", change(was, size as u64), cost[0], cost[1]);
    }
    worse
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let runs = [erc20(), vault(), permit(), erc721(), router(), factory(), batch(), payouts(), errors(), deployer(),
        checked(), pool(), market(), flash(), signed(), ticks(), std(), names(), arms(),
        region("region"), region("region, for gas"), beside(), dynamic()];
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [] => {
            println!("{HEAD}");
            for row in runs.iter().flat_map(|r| &r.rows) {
                let ends = if row.ok { "ok" } else { "reverts" };
                println!("| {} | {} | {ends} | {} | {} |", row.project, row.path, row.gas[0], row.gas[1]);
            }
            println!("\n{SIZES}");
            for (name, size) in runs.iter().flat_map(|r| &r.code) {
                println!("| {name} | {size} | {} | {} |", BYTE[0] * *size as u64, BYTE[1] * *size as u64);
            }
        }
        ["--against", file] => {
            let worse = compare(&fs::read_to_string(file).expect("a table"), &runs);
            if !worse.is_empty() {
                eprintln!("dearer than in {file}, where a call that succeeds may cost no more and one that reverts {REVERT_ALLOWANCE} more:\n{}", worse.join("\n"));
                exit(1);
            }
        }
        ["--stack"] => {
            let names = KINDS.map(|k| k.0).join(" | ");
            println!("| Project | Path | Gas | Fixed | The rest | {names} | SWAP, POP of the rest |");
            println!("|{}", " --- |".repeat(KINDS.len() + 6));
            for row in runs.iter().flat_map(|r| &r.rows).filter(|r| r.ok && r.path != "creation transaction") {
                let rest: u64 = row.spent.iter().sum();
                let cells = row.spent.map(|x| x.to_string()).join(" | ");
                let share = 100.0 * row.spent[0] as f64 / rest as f64;
                println!("| {} | {} | {} | {} | {rest} | {cells} | {share:.1}% |", row.project, row.path, row.gas[0], row.gas[0] - rest);
            }
        }
        _ => panic!("expected nothing, --stack or --against <table>"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_revert_may_cost_a_little_more_and_a_success_nothing() {
        for (ok, is, refused) in [
            (true, [100, 900], false),
            (true, [101, 900], true),
            (true, [100, 901], true),
            (false, [116, 916], false),
            (false, [117, 900], true),
            (false, [100, 917], true),
            (false, [90, 890], false),
        ] {
            assert_eq!(too_dear(ok, &[100, 900], &is), refused, "{ok} {is:?}");
        }
    }

    #[test]
    fn rows_beside_an_older_table() {
        // Arrange
        let row = |path: &str, ok, gas| Row { project: "p".into(), path: path.into(), ok, gas, spent: Default::default() };
        let old = format!("{HEAD}\n| p | pay | ok | 100 | 900 |\n| p | low | reverts | 100 | 900 |\n| p | high | reverts | 100 | 900 |");
        let rows = vec![row("pay", true, [100, 899]), row("low", false, [116, 900]), row("high", false, [100, 917]), row("new", true, [1, 1])];
        let run = Run { project: "p", worlds: FORKS.map(|fork| World::new(&[]).under(fork)), at: TARGET, rows, code: vec![] };

        // Act
        let worse = compare(&old, &[run]);

        // Assert
        assert_eq!(worse, ["| p | high | reverts | 100 | 900 → 917 (+17) |"]);
    }
}

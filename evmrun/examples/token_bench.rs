//! `benchmarks/erc20` beside the tokens of OpenZeppelin, Solmate and Solady:
//! the gas of each path under Osaka and Glamsterdam, then random calls that
//! have to end as OpenZeppelin's do. `make compare` there builds what this
//! reads. With `--against <page>` the tables of that page have to be these. It
//! proves nothing.
use evmrun::{from_hex, keccak, World};
use revm::{
    context::result::{ExecutionResult, Output},
    primitives::{address, hardfork::SpecId, Address, TxKind, U256},
};
use std::fs;

const FORKS: [(&str, SpecId); 2] = [("Osaka", SpecId::OSAKA), ("Glamsterdam", SpecId::AMSTERDAM)];
const RUNS: [u32; 2] = [200, 2000];
const TOKENS: [&str; 4] = ["Tarn", "OpenZeppelin", "Solmate", "Solady"];

const OWNER: Address = address!("00000000000000000000000000000000000a11ce");
const BOB: Address = address!("0000000000000000000000000000000000000b0b");
const EVE: Address = address!("00000000000000000000000000000000000000e5");
const CALLS: usize = 5000;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

fn transfer(to: Address, v: U256) -> Vec<u8> {
    encode("transfer(address,uint256)", &[word(to), v])
}

fn spend(from: Address, to: Address, v: U256) -> Vec<u8> {
    encode("transferFrom(address,address,uint256)", &[word(from), word(to), v])
}

fn approve(to: Address, v: U256) -> Vec<u8> {
    encode("approve(address,uint256)", &[word(to), v])
}

fn mint(to: Address, v: U256) -> Vec<u8> {
    encode("mint(address,uint256)", &[word(to), v])
}

/// The creation code of a token, without arguments.
fn creation(token: &str, runs: u32) -> Vec<u8> {
    let project = format!("{}/../benchmarks/erc20", env!("CARGO_MANIFEST_DIR"));
    let read = |path: String| fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}. Run `make compare`"));
    if token == "Tarn" {
        return from_hex(read(format!("{project}/out/tarn-{runs}/Creation.hex")).trim());
    }
    let json = read(format!("{project}/reference/build-{runs}/{token}.sol/{token}Token.json"));
    let json: serde_json::Value = serde_json::from_str(&json).unwrap();
    from_hex(json["bytecode"]["object"].as_str().unwrap().trim_start_matches("0x"))
}

/// A token of which `OWNER` has `supply`, and the gas of making it.
fn deployed(token: &str, runs: u32, fork: SpecId, supply: U256) -> (World, Address, u64) {
    let mut world = World::new(&[]).under(fork);
    let args = [word(OWNER), supply].iter().flat_map(|w| w.to_be_bytes::<32>()).collect::<Vec<_>>();
    let init = [creation(token, runs), args].concat();
    let (made, _) = world.transact_to(TxKind::Create, OWNER, U256::ZERO, &init);
    let gas = made.gas().total_gas_spent();
    let ExecutionResult::Success { output: Output::Create(_, Some(at)), .. } = made else { panic!("{token}: {made:?}") };
    (world, at, gas)
}

/// One token through every path. The gas is before refunds and less that of
/// the same transaction to a code that is only STOP.
fn paths(token: &str, runs: u32, fork: SpecId) -> Vec<(&'static str, bool, u64)> {
    let (mut world, at, made) = deployed(token, runs, fork, n(1_000_000));
    let mut idle = World::new(&[]).under(fork);
    idle.deploy(at, &[0]);
    let mut rows = vec![("creation transaction", true, made)];
    let mut call = |path, ok, from, data: Vec<u8>| {
        let (result, _) = world.transact_to(TxKind::Call(at), from, U256::ZERO, &data);
        assert_eq!(result.is_success(), ok, "{token} {path}: {result:?}");
        let base = idle.transact_to(TxKind::Call(at), from, U256::ZERO, &data).0;
        rows.push((path, ok, result.gas().total_gas_spent() - base.gas().total_gas_spent()));
    };
    call("transfer, new holder", true, OWNER, transfer(BOB, n(100)));
    call("transfer, old holder", true, OWNER, transfer(BOB, n(100)));
    call("transfer, whole balance", true, BOB, transfer(OWNER, n(200)));
    call("approve, new", true, OWNER, approve(BOB, n(500)));
    call("approve, again", true, OWNER, approve(BOB, n(400)));
    call("transferFrom, new holder", true, BOB, spend(OWNER, EVE, n(100)));
    call("transferFrom, old holder", true, BOB, spend(OWNER, EVE, n(100)));
    call("transferFrom, over the allowance", false, BOB, spend(OWNER, EVE, n(201)));
    call("approve, infinite", true, OWNER, approve(BOB, U256::MAX));
    call("transferFrom, infinite", true, BOB, spend(OWNER, EVE, n(100)));
    call("transfer, over the balance", false, EVE, transfer(BOB, n(10_000)));
    call("mint, new holder", true, OWNER, mint(BOB, n(100)));
    call("mint, old holder", true, OWNER, mint(BOB, n(100)));
    call("mint, not the owner", false, BOB, mint(BOB, n(100)));
    call("balanceOf", true, BOB, encode("balanceOf(address)", &[word(OWNER)]));
    call("allowance", true, BOB, encode("allowance(address,address)", &[word(OWNER), word(BOB)]));
    call("totalSupply", true, BOB, encode("totalSupply()", &[]));
    call("name", true, BOB, encode("name()", &[]));
    call("symbol", true, BOB, encode("symbol()", &[]));
    call("decimals", true, BOB, encode("decimals()", &[]));
    rows
}

/// A row of a table, with the lowest figures in bold.
fn row(name: &str, figures: [u64; 4]) -> String {
    let least = figures.iter().min().unwrap();
    let cells = figures.map(|x| {
        let digits = x.to_string();
        let groups: Vec<_> = digits.as_bytes().rchunks(3).rev().map(|g| std::str::from_utf8(g).unwrap()).collect();
        let text = groups.join(",");
        if x == *least { format!("**{text}**") } else { text }
    });
    format!("| {name} | {} |", cells.join(" | "))
}

/// The tables of the README. What costs the same under both forks has a row
/// under Osaka alone.
fn tables() -> String {
    let head = |name: &str| format!("| {name} | {} |\n| --- |{}", TOKENS.join(" | "), " ---: |".repeat(TOKENS.len()));
    let mut out = Vec::new();
    for runs in RUNS {
        out.push(format!("\n### {runs} optimizer runs"));
        let forks = FORKS.map(|(_, fork)| TOKENS.map(|token| paths(token, runs, fork)));
        let figures = |fork: usize, i: usize| forks[fork].each_ref().map(|rows| rows[i].2);
        for (fork, (name, _)) in FORKS.iter().enumerate() {
            out.push(format!("\n{}", head(name)));
            for (i, &(path, ok, _)) in forks[fork][0].iter().enumerate() {
                if fork == 0 || figures(fork, i) != figures(0, i) {
                    out.push(row(&format!("{path}{}", if ok { "" } else { ", reverts" }), figures(fork, i)));
                }
            }
        }
    }
    out.push(format!("\n### Bytes of the runtime\n\n{}", head("Runs")));
    for runs in RUNS {
        let sizes = TOKENS.map(|token| {
            let (mut world, at, _) = deployed(token, runs, SpecId::OSAKA, n(1));
            world.code_at(at).len() as u64
        });
        out.push(row(&runs.to_string(), sizes));
    }
    out.join("\n").trim_start().to_owned()
}

/// The lines of a text that are rows of a table with a column for each token.
fn rows(text: &str) -> Vec<&str> {
    text.lines().filter(|l| l.starts_with("| ") && l.matches(" | ").count() == 4).collect()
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

    fn who(&mut self) -> Address {
        [OWNER, BOB, EVE, Address::ZERO][self.next(4) as usize]
    }

    fn amount(&mut self) -> U256 {
        match self.next(8) {
            0 => U256::MAX,
            1 => U256::MAX - n(self.next(2000)),
            2 => U256::ZERO,
            _ => n(self.next(1500)),
        }
    }

    fn call(&mut self) -> Vec<u8> {
        let (a, b, v) = (self.who(), self.who(), self.amount());
        let mut data = match self.next(12) {
            0..=2 => transfer(a, v),
            3..=5 => spend(a, b, v),
            6..=7 => approve(a, v),
            8 => mint(a, v),
            9 => encode("balanceOf(address)", &[word(a)]),
            10 => encode("allowance(address,address)", &[word(a), word(b)]),
            _ => encode(["totalSupply()", "name()", "symbol()", "decimals()", "owner()", "burn()"][self.next(6) as usize], &[]),
        };
        match self.next(24) {
            // An address with a bit too many, a call cut short and one too long.
            0 if data.len() > 4 => data[4] = 1,
            1 => data.truncate(self.next(data.len() as u64 + 1) as usize),
            2 => data.push(7),
            _ => (),
        }
        data
    }
}

/// Every random call ends in both tokens with the same status, data and logs
/// and leaves the same storage. Only OpenZeppelin keeps its two names there.
fn agree(runs: u32, fork: SpecId) -> [usize; 2] {
    let [(mut ours, at, _), (mut theirs, there, _)] = ["Tarn", "OpenZeppelin"].map(|t| deployed(t, runs, fork, n(5000)));
    assert_eq!(at, there);
    let mut random = Random(0x20a11 + u64::from(runs));
    let mut ends = [0; 2];
    for i in 0..CALLS {
        let (from, data, value) = (random.who(), random.call(), n(u64::from(random.next(40) == 0)));
        let [a, b] = [&mut ours, &mut theirs].map(|world| {
            world.fund(from, n(1));
            world.transact_to(TxKind::Call(at), from, value, &data).0
        });
        let case = format!("call {i} from {from}: 0x{}\n{a:?}\n{b:?}", evmrun::to_hex(&data));
        assert_eq!((a.is_success(), a.output(), a.logs()), (b.is_success(), b.output(), b.logs()), "{case}");
        let mut kept = theirs.storage(at);
        kept.remove(&n(3));
        kept.remove(&n(4));
        kept.retain(|_, v| !v.is_zero());
        let mut own = ours.storage(at);
        own.retain(|_, v| !v.is_zero());
        assert_eq!(own, kept, "{case}");
        ends[usize::from(!a.is_success())] += 1;
    }
    ends
}

fn main() {
    let tables = tables();
    println!("{tables}\n");
    if let [flag, page] = &std::env::args().skip(1).collect::<Vec<_>>()[..] {
        assert_eq!(flag, "--against");
        let page = fs::read_to_string(page).unwrap();
        assert_eq!(rows(&page), rows(&tables), "the tables of the page are not these");
        println!("The page has these {} rows and no other.\n", rows(&page).len());
    }
    for runs in RUNS {
        for (name, fork) in FORKS {
            let [ok, reverts] = agree(runs, fork);
            println!("{name}, {runs} runs: {CALLS} random calls agree with OpenZeppelin, {ok} that return and {reverts} that revert");
        }
    }
}

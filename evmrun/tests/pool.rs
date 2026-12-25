//! The runtime of tests/pool against a model of it: random calls, their
//! answers, the calls and logs in order, and the whole storage after each.
//! The builds of its graph for limits that it does not fit do the same.
//! Run by `make -C tests/pool check`.
mod build;

use build::lean;
use evmrun::{from_hex, keccak, load_code, to_hex, World, TARGET};
use revm::context::result::{ExecutionResult, Output};
use revm::primitives::{address, Address, TxKind, U256};
use std::collections::BTreeMap;

const OWNER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const BOB: Address = address!("70997970c51812dc3a010c7d01b50e0d17dc79c8");
const EVE: Address = address!("3c44cdddb6a900fa2b585dd299e03d12fa4293bc");
const T0: Address = address!("00000000000000000000000000000000000030a0");
const T1: Address = address!("00000000000000000000000000000000000030b1");
/// Logs what it is told and answers with 1.
const TOKEN: &str = "365f5f37365fa060015f5260205ff3";
/// What revm has for the time.
const NOW: u64 = 1;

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

fn topic(signature: &str) -> U256 {
    U256::from_be_bytes(keccak(signature.as_bytes()))
}

fn panic() -> Vec<u8> {
    encode("Panic(uint256)", &[n(0x11)])
}

/// The account, its topics and its data.
type Entry = (Address, Vec<U256>, Vec<u8>);
type Answer = Result<Vec<U256>, Vec<u8>>;

#[derive(Clone, Default, Debug)]
struct Pool {
    reserve: [U256; 2],
    stamp: U256,
    price: [U256; 2],
    supply: U256,
    owed: [U256; 2],
    fee: U256,
    shares: BTreeMap<Address, U256>,
    logs: Vec<Entry>,
}

#[derive(Clone, Copy, Debug)]
enum Call {
    SetFee(U256),
    Swap(bool, U256, U256, Address, U256),
    Seed(U256, U256, Address),
    Mint(U256, U256, U256, Address),
    Burn(U256, U256, U256, Address),
    Collect(Address),
}

fn need(ok: bool, name: &str, args: &[U256]) -> Result<(), Vec<u8>> {
    if ok { Ok(()) } else { Err(encode(name, args)) }
}

fn times(a: U256, b: U256) -> Result<U256, Vec<u8>> {
    a.checked_mul(b).ok_or_else(|| encode("Overflow()", &[]))
}

fn plus(a: U256, b: U256) -> Result<U256, Vec<u8>> {
    a.checked_add(b).ok_or_else(panic)
}

fn less(a: U256, b: U256) -> Result<U256, Vec<u8>> {
    a.checked_sub(b).ok_or_else(panic)
}

fn over(a: U256, b: U256) -> U256 {
    a.checked_div(b).unwrap_or_default()
}

/// A value that has to fit a field of 112 bits.
fn half(x: U256) -> Result<U256, Vec<u8>> {
    if x.bit_len() <= 112 { Ok(x) } else { Err(vec![]) }
}

impl Pool {
    fn accrue(&mut self) {
        let gone = n(NOW).wrapping_sub(self.stamp) & n(u32::MAX.into());
        for i in 0..2 {
            let price = over(self.reserve[1 - i] << 112, self.reserve[i]);
            self.price[i] = self.price[i].wrapping_add(price.wrapping_mul(gone));
        }
        self.stamp = n(NOW);
    }

    fn token(&mut self, i: usize, signature: &str, args: &[U256]) {
        self.logs.push(([T0, T1][i], vec![], encode(signature, args)));
    }

    fn push(&mut self, i: usize, dst: Address, x: U256) {
        self.token(i, "transfer(address,uint256)", &[word(dst), x]);
    }

    fn pull(&mut self, at: Address, i: usize, from: Address, x: U256) {
        self.token(i, "transferFrom(address,address,uint256)", &[word(from), word(at), x]);
    }

    fn log(&mut self, at: Address, signature: &str, who: &[Address], data: &[U256]) {
        let topics = [topic(signature)].into_iter().chain(who.iter().map(|a| word(*a))).collect();
        self.logs.push((at, topics, bytes(data)));
    }

    fn join(&mut self, at: Address, from: Address, dst: Address, x: [U256; 2], minted: U256) -> Result<(), Vec<u8>> {
        let new = [plus(self.reserve[0], x[0])?, plus(self.reserve[1], x[1])?];
        self.reserve = [half(new[0])?, half(new[1])?];
        self.supply = plus(self.supply, minted)?;
        let held = self.shares.entry(dst).or_default();
        *held = plus(*held, minted)?;
        self.pull(at, 0, from, x[0]);
        self.pull(at, 1, from, x[1]);
        self.log(at, "Mint(address,address,uint256,uint256,uint256)", &[from, dst], &[x[0], x[1], minted]);
        Ok(())
    }

    /// One call to the pool at `at`. An error leaves a half-changed model.
    fn run(&mut self, at: Address, from: Address, call: Call) -> Answer {
        let slip = "Slippage(uint256,uint256)";
        match call {
            Call::SetFee(fee) => {
                need(from == OWNER, "NotOwner(address)", &[word(from)])?;
                if fee > n(100) {
                    return Err(vec![]);
                }
                self.fee = fee;
                self.log(at, "FeeSet(uint256)", &[], &[fee]);
                Ok(vec![])
            }
            Call::Swap(up, x, least, dst, deadline) => {
                need(n(NOW) <= deadline, "Expired(uint256)", &[deadline])?;
                need(self.reserve.iter().all(|r| !r.is_zero()), "Dry()", &[])?;
                self.accrue();
                let (i, o) = if up { (0, 1) } else { (1, 0) };
                let fee = times(x, self.fee)? / n(10_000);
                let net = less(x, fee)?;
                let cut = fee / n(6);
                let kept = less(x, cut)?;
                let out = times(self.reserve[o], net)?;
                let out = over(out, plus(self.reserve[i], net)?);
                need(least <= out, slip, &[out, least])?;
                need(!out.is_zero(), "Dry()", &[])?;
                self.reserve[i] = half(plus(self.reserve[i], kept)?)?;
                self.reserve[o] = less(self.reserve[o], out)?;
                self.owed[i] = half(plus(self.owed[i], cut)?)?;
                self.pull(at, i, from, x);
                self.push(o, dst, out);
                self.log(at, "Swap(address,address,bool,uint256,uint256)", &[from, dst], &[n(up.into()), x, out]);
                Ok(vec![out])
            }
            Call::Seed(x, y, dst) => {
                if !self.supply.is_zero() {
                    return Err(vec![]);
                }
                need(!x.is_zero() && !y.is_zero(), "Dry()", &[])?;
                self.stamp = n(NOW);
                self.join(at, from, dst, [x, y], x)?;
                Ok(vec![x])
            }
            Call::Mint(minted, max0, max1, dst) => {
                self.accrue();
                need(!self.supply.is_zero(), "Dry()", &[])?;
                let parts = [times(minted, self.reserve[0])?, times(minted, self.reserve[1])?];
                let x = [plus(parts[0] / self.supply, n(1))?, plus(parts[1] / self.supply, n(1))?];
                need(x[0] <= max0, slip, &[x[0], max0])?;
                need(x[1] <= max1, slip, &[x[1], max1])?;
                self.join(at, from, dst, x, minted)?;
                Ok(x.to_vec())
            }
            Call::Burn(burned, min0, min1, dst) => {
                self.accrue();
                let held = self.shares.entry(from).or_default();
                *held = less(*held, burned)?;
                let parts = [times(burned, self.reserve[0])?, times(burned, self.reserve[1])?];
                let x = parts.map(|p| over(p, self.supply));
                need(min0 <= x[0], slip, &[x[0], min0])?;
                need(min1 <= x[1], slip, &[x[1], min1])?;
                self.supply = less(self.supply, burned)?;
                self.reserve = [less(self.reserve[0], x[0])?, less(self.reserve[1], x[1])?];
                self.push(0, dst, x[0]);
                self.push(1, dst, x[1]);
                self.log(at, "Burn(address,address,uint256,uint256,uint256)", &[from, dst], &[x[0], x[1], burned]);
                Ok(x.to_vec())
            }
            Call::Collect(dst) => {
                need(from == OWNER, "NotOwner(address)", &[word(from)])?;
                let owed = std::mem::take(&mut self.owed);
                self.push(0, dst, owed[0]);
                self.push(1, dst, owed[1]);
                Ok(owed.to_vec())
            }
        }
    }

    fn storage(&self) -> BTreeMap<U256, U256> {
        let mut all = BTreeMap::from([
            (n(0), self.reserve[0] | self.reserve[1] << 112 | self.stamp << 224),
            (n(1), self.price[0]),
            (n(2), self.price[1]),
            (n(3), self.supply),
            (n(4), self.owed[0] | self.owed[1] << 112 | self.fee << 224),
        ]);
        all.extend(self.shares.iter().map(|(a, x)| (entry(*a), *x)));
        all.retain(|_, x| !x.is_zero());
        all
    }
}

fn entry(who: Address) -> U256 {
    U256::from_be_bytes(keccak(&bytes(&[word(who), n(5)])))
}

fn data(call: Call) -> Vec<u8> {
    match call {
        Call::SetFee(x) => encode("setFee(uint256)", &[x]),
        Call::Swap(up, x, least, dst, by) =>
            encode("swap(bool,uint256,uint256,address,uint256)", &[n(up.into()), x, least, word(dst), by]),
        Call::Seed(x, y, dst) => encode("seed(uint256,uint256,address)", &[x, y, word(dst)]),
        Call::Mint(m, x, y, dst) => encode("mint(uint256,uint256,uint256,address)", &[m, x, y, word(dst)]),
        Call::Burn(b, x, y, dst) => encode("burn(uint256,uint256,uint256,address)", &[b, x, y, word(dst)]),
        Call::Collect(dst) => encode("collect(address)", &[word(dst)]),
    }
}

fn create(fee: u64) -> (World, Address) {
    let mut world = World::new(&[]);
    [T0, T1].iter().for_each(|t| world.deploy(*t, &from_hex(TOKEN)));
    let args = bytes(&[word(T0), word(T1), word(OWNER), n(fee)]);
    let init = [load_code("../tests/pool/out/Creation.hex"), args].concat();
    let made = world.transact_to(TxKind::Create, BOB, U256::ZERO, &init).0;
    let ExecutionResult::Success { output: Output::Create(code, Some(at)), .. } = made else { panic!("{made:?}") };
    let runtime = load_code("../tests/pool/out/Witness.hex");
    assert_eq!(code[..], [runtime, bytes(&[word(T0), word(T1), word(OWNER)])].concat());
    (world, at)
}

/// A runtime put in place with its immutable words, as the constructor leaves it.
fn placed(runtime: &[u8], fee: u64) -> (World, Address) {
    let mut world = World::new(&[runtime, &bytes(&[word(T0), word(T1), word(OWNER)])].concat());
    [T0, T1].iter().for_each(|t| world.deploy(*t, &from_hex(TOKEN)));
    world.set_storage(TARGET, n(4), n(fee) << 224);
    (world, TARGET)
}

fn send(world: &mut World, at: Address, from: Address, data: &[u8]) -> (Answer, Vec<Entry>, u64) {
    let result = world.transact_to(TxKind::Call(at), from, U256::ZERO, data).0;
    let gas = result.tx_gas_used();
    match result {
        ExecutionResult::Success { output, logs, .. } => {
            let logs = logs.iter().map(|l| {
                let topics = l.data.topics().iter().map(|t| U256::from_be_bytes(t.0)).collect();
                (l.address, topics, l.data.data.to_vec())
            });
            (Ok(output.data().chunks(32).map(U256::from_be_slice).collect()), logs.collect(), gas)
        }
        ExecutionResult::Revert { output, .. } => (Err(output.to_vec()), vec![], gas),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

/// Sends the call to both and compares all that can be seen. Whether it ended well.
fn both(world: &mut World, at: Address, model: &mut Pool, from: Address, call: Call) -> bool {
    spent(world, at, model, from, call).is_some()
}

/// The same, with the gas of a call that ended well.
fn spent(world: &mut World, at: Address, model: &mut Pool, from: Address, call: Call) -> Option<u64> {
    let mut next = Pool { logs: vec![], ..model.clone() };
    let said = next.run(at, from, call);
    let ok = said.is_ok();
    if ok {
        *model = next;
    } else {
        model.logs.clear();
    }
    let (answer, logs, gas) = send(world, at, from, &data(call));
    assert_eq!((answer, &logs), (said, &model.logs), "{from} {call:?} {model:?}");
    let mut stored = world.storage(at);
    stored.retain(|_, x| !x.is_zero());
    assert_eq!(stored, model.storage(), "{call:?}");
    ok.then_some(gas)
}

struct Dice(u64);

impl Dice {
    fn roll(&mut self, sides: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % sides
    }

    /// A word of at most `bits` bits, every size as likely.
    fn word(&mut self, bits: usize) -> U256 {
        let all = U256::from_limbs([(); 4].map(|_| self.roll(u64::MAX)));
        all >> (256 - self.roll(bits as u64 + 1) as usize).min(255)
    }

    fn who(&mut self) -> Address {
        [OWNER, BOB, EVE][self.roll(3) as usize]
    }

    fn call(&mut self, pool: &Pool) -> Call {
        let dst = self.who();
        // Mostly no limit, and now and then one that is close.
        let least = if self.roll(4) == 0 { self.word(112) } else { U256::ZERO };
        let most = if self.roll(4) == 0 { self.word(112) } else { U256::MAX };
        match self.roll(12) {
            0 => Call::SetFee(n(self.roll(110))),
            1 => Call::Collect(dst),
            2 => Call::Seed(self.word(113), self.word(112), dst),
            3..=4 => {
                let wide = if self.roll(9) == 0 { 256 } else { 112 };
                Call::Mint(self.word(wide), most, most, dst)
            }
            5..=6 => {
                let held = pool.shares.values().max().copied().unwrap_or_default();
                Call::Burn(held >> self.roll(9) as usize, least, least, dst)
            }
            _ => {
                let wide = if self.roll(9) == 0 { 256 } else { 112 };
                Call::Swap(self.roll(2) == 0, self.word(wide), least, dst, n(self.roll(12)))
            }
        }
    }
}

/// 5,000 calls to pools that `make` puts up, each compared with the model.
/// The method of each, and its gas if it returned.
fn series(make: impl Fn(u64) -> (World, Address)) -> Vec<(u32, Option<u64>)> {
    let mut dice = Dice(0x5eed_0000_a3a3);
    let mut sent = Vec::new();
    for round in 0..40 {
        let fee = dice.roll(101);
        let (mut world, at) = make(fee);
        let mut model = Pool { fee: n(fee), ..Default::default() };
        let first = Call::Seed(dice.word(90) + n(1000), dice.word(90) + n(1000), BOB);
        // Every other pool starts empty and waits for a seed.
        assert!(round % 2 == 0 || both(&mut world, at, &mut model, BOB, first));
        for _ in 0..125 {
            // Time only goes by if the last change was at another one.
            model.stamp = n(dice.roll(1 << 32));
            let shared = model.storage().get(&U256::ZERO).copied().unwrap_or_default();
            world.set_storage(at, U256::ZERO, shared);
            let (from, call) = (dice.who(), dice.call(&model));
            let gas = spent(&mut world, at, &mut model, from, call);
            sent.push((u32::from_be_bytes(data(call)[..4].try_into().expect("a selector")), gas));
        }
    }
    let mut good = BTreeMap::<String, [u64; 2]>::new();
    sent.iter().for_each(|(id, gas)| good.entry(format!("{id:08x}")).or_default()[usize::from(gas.is_none())] += 1);
    println!("{} calls, [successes, reverts] of each: {good:?}", sent.len());
    assert!(good.len() == 6 && good.values().all(|c| c[0] > 10 && c[1] > 10), "{good:?}");
    sent
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pool check"]
fn random_calls_agree_with_the_model() {
    series(create);
}

/// The limit is made up: the one of EIP-170 is far above 3,211 B. Under the
/// first the layouts for gas fit once they share code that calls run through,
/// and under the second only those for size do. What such a layout costs a call,
/// the masks that it computes included, is part of what the build says.
#[test]
#[ignore = "requires the generated witness, run make -C tests/pool check"]
fn a_pool_over_its_limit_agrees_with_the_model_for_the_gas_it_says() {
    let runtime = load_code("../tests/pool/out/Witness.hex");
    let plain = series(|fee| placed(&runtime, fee));
    let build = |limit: usize| lean("pool", &format!("under-{limit}"), &format!("--runs 2000 --fit {limit}"));
    let [first, second] = std::thread::scope(|s| {
        [3040, 2950].map(|limit| s.spawn(move || build(limit))).map(|built| built.join().expect("a build"))
    });
    assert!(!first.said.contains("layouts for size") && second.said.contains("again from the layouts for size"));
    assert!(!first.said.contains("of it for the layout") && second.said.contains("of it for the layout"), "{}", second.said);

    for (built, limit) in [(first, 3040), (second, 2950)] {
        let shared = series(|fee| placed(&built.code, fee));

        assert!(runtime.len() > limit && built.code.len() <= limit, "{}", built.said);
        let mut most = BTreeMap::<u32, i64>::new();
        for ((id, old), (_, new)) in plain.iter().zip(&shared) {
            let (Some(old), Some(new)) = (old, new) else { continue };
            let more = *new as i64 - *old as i64;
            let may = built.pays.get(id).copied().unwrap_or(0);
            assert!(more <= may, "0x{id:08x}: {more} gas, where the build says {may}");
            most.entry(*id).and_modify(|m| *m = more.max(*m)).or_insert(more);
        }
        println!("{} B for {} B, by method the most gas over the build for gas, and what the build says:", built.code.len(), runtime.len());
        most.iter().for_each(|(id, more)| println!("  0x{id:08x}: {more} of {}", built.pays.get(id).unwrap_or(&0)));
        assert!(most.values().any(|&more| more > 0));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pool check"]
fn views_read_the_packed_fields() {
    let (mut world, at) = create(30);
    let mut model = Pool { fee: n(30), ..Default::default() };
    let top = (n(1) << 112) - n(1);
    assert!(both(&mut world, at, &mut model, BOB, Call::Seed(top, top - n(1), EVE)));
    let mut view = |data: Vec<u8>| send(&mut world, at, BOB, &data).0;
    assert_eq!(view(encode("reserves()", &[])), Ok(vec![top, top - n(1), n(NOW)]));
    assert_eq!(view(encode("sharesOf(address)", &[word(EVE)])), Ok(vec![top]));
    assert_eq!(view(encode("sharesOf(address)", &[word(BOB)])), Ok(vec![n(0)]));
    // One more of either token does not fit.
    assert!(!both(&mut world, at, &mut model, BOB, Call::Swap(true, n(1000), n(0), BOB, n(9))));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pool check"]
fn a_token_that_refuses_or_calls_back_undoes_the_call() {
    let refused = Err(encode("Refused(address)", &[word(T0)]));
    let swap = data(Call::Swap(true, n(100), n(0), BOB, n(9)));
    // A burn of nothing, sent by the token, which answers whether it went through.
    let back = data(Call::Burn(n(0), n(0), n(0), EVE));
    let answers = [
        ("60025f5260205ff3", &refused),
        ("60015f52601f5ff3", &refused),
        ("00", &refused),
        ("626162635f526003601dfd", &Err(b"abc".to_vec())),
    ];
    for (code, said) in answers {
        let (mut world, at) = create(30);
        let mut model = Pool { fee: n(30), ..Default::default() };
        assert!(both(&mut world, at, &mut model, BOB, Call::Seed(n(5000), n(7000), BOB)));
        world.deploy(T0, &from_hex(code));
        assert_eq!(&send(&mut world, at, BOB, &swap).0, said, "{code}");
        assert_eq!(world.storage(at), model.storage());
    }
    let (mut world, at) = create(30);
    let mut model = Pool { fee: n(30), ..Default::default() };
    assert!(both(&mut world, at, &mut model, BOB, Call::Seed(n(5000), n(7000), BOB)));
    let store: String = back.chunks(32).enumerate().map(|(i, c)| {
        let word = [c, &vec![0; 32 - c.len()]].concat();
        format!("7f{}60{:02x}52", to_hex(&word), 32 * i)
    }).collect();
    let call = format!("5f5f60845f5f73{}5af15f5260205ff3", to_hex(at.as_slice()));
    world.deploy(T0, &from_hex(&(store + &call)));
    // The token can burn nothing by itself. Inside a swap the lock is held.
    assert!(send(&mut world, at, BOB, &back).0.is_err());
    assert_eq!(send(&mut world, at, BOB, &swap).0, refused);
    world.deploy(T0, &from_hex(TOKEN));
    assert!(both(&mut world, at, &mut model, EVE, Call::Burn(n(0), n(0), n(0), EVE)));
}

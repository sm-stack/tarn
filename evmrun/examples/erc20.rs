//! Stateful Osaka differential runner. Invoke via tests/erc20/Makefile after
//! regenerating the checked runtime. Only the optional comparison needs solc.
use evmrun::{keccak, load_code, to_hex, World, TARGET};
use revm::context::result::{ExecutionResult, Output};
use revm::primitives::{address, Address, Bytes, Log, TxKind, U256};
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs};

const PEOPLE: [Address; 4] = [
    address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266"),
    address!("70997970c51812dc3a010c7d01b50e0d17dc79c8"),
    address!("3c44cdddb6a900fa2b585dd299e03d12fa4293bc"),
    address!("90f79bf6eb2c4f870365e785982e1f101e93b906"),
];
const UNIT: U256 = U256::from_limbs([1_000_000_000_000_000_000, 0, 0, 0]);
const SEED: u64 = 0x20a11;
const COUNT: usize = 5000;
const ZERO: U256 = U256::ZERO;
const ONE: U256 = U256::ONE;
const MAX: U256 = U256::MAX;

#[derive(Clone, Copy, Debug)]
enum Call {
    Init(Address, U256),
    Name,
    Symbol,
    Decimals,
    Supply,
    Balance(Address),
    Allowance(Address, Address),
    Transfer(Address, U256),
    Approve(Address, U256),
    Spend(Address, Address, U256),
}
use Call::*;

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

impl Call {
    fn encode(self) -> Vec<u8> {
        let (signature, args) = match self {
            Init(a, n) => ("initialize(address,uint256)", vec![word(a), n]),
            Name => ("name()", vec![]),
            Symbol => ("symbol()", vec![]),
            Decimals => ("decimals()", vec![]),
            Supply => ("totalSupply()", vec![]),
            Balance(a) => ("balanceOf(address)", vec![word(a)]),
            Allowance(a, b) => ("allowance(address,address)", vec![word(a), word(b)]),
            Transfer(b, n) => ("transfer(address,uint256)", vec![word(b), n]),
            Approve(b, n) => ("approve(address,uint256)", vec![word(b), n]),
            Spend(a, b, n) => (
                "transferFrom(address,address,uint256)",
                vec![word(a), word(b), n],
            ),
        };
        let mut bytes = keccak(signature.as_bytes())[..4].to_vec();
        for arg in args {
            bytes.extend(arg.to_be_bytes::<32>());
        }
        bytes
    }
}

#[derive(Debug, Clone)]
struct Tx {
    label: &'static str,
    from: Address,
    call: Option<Call>, // None for deliberately malformed ABI vectors
    value: U256,
    data: Vec<u8>,
}

fn tx(label: &'static str, from: Address, call: Call) -> Tx {
    Tx {
        label,
        from,
        call: Some(call),
        value: ZERO,
        data: call.encode(),
    }
}

fn invalid(label: &'static str, from: Address, data: Vec<u8>) -> Tx {
    Tx {
        label,
        from,
        call: None,
        value: ZERO,
        data,
    }
}

struct Model {
    at: Address,
    initialized: bool,
    supply: U256,
    balances: BTreeMap<Address, U256>,
    allowances: BTreeMap<(Address, Address), U256>,
}

#[derive(Debug)]
enum Failure {
    Reject,
    Arithmetic,
}
use Failure::*;

type Expected = Result<(U256, Option<Log>), Failure>;

fn event(at: Address, signature: &str, from: Address, to: Address, amount: U256) -> Expected {
    let topics = vec![
        keccak(signature.as_bytes()).into(),
        from.into_word(),
        to.into_word(),
    ];
    let data = Bytes::from(amount.to_be_bytes::<32>());
    Ok((ONE, Some(Log::new(at, topics, data).unwrap())))
}

impl Model {
    fn new(at: Address) -> Self {
        Model {
            at,
            initialized: false,
            supply: ZERO,
            balances: BTreeMap::new(),
            allowances: BTreeMap::new(),
        }
    }

    fn balance(&self, a: Address) -> U256 {
        self.balances.get(&a).copied().unwrap_or_default()
    }

    fn limit(&self, a: Address, b: Address) -> U256 {
        self.allowances.get(&(a, b)).copied().unwrap_or_default()
    }

    // Validate all arithmetic before committing anything. The EVM instead
    // writes the allowance and debit eagerly and must roll them back on error.
    fn apply(&mut self, t: &Tx) -> Expected {
        if t.value != ZERO {
            return Err(Reject);
        }
        let caller = t.from;
        let (src, dst, n) = match t.call.ok_or(Reject)? {
            Init(owner, n) => {
                if self.initialized {
                    return Err(Reject);
                }
                self.initialized = true;
                self.supply = n;
                self.balances.insert(owner, n);
                (Address::ZERO, owner, n)
            }
            Name | Symbol => return Ok((U256::from(32), None)),
            Decimals => return Ok((U256::from(18), None)),
            Supply => return Ok((self.supply, None)),
            Balance(a) => return Ok((self.balance(a), None)),
            Allowance(a, b) => return Ok((self.limit(a, b), None)),
            Approve(b, n) => {
                self.allowances.insert((caller, b), n);
                return event(self.at, "Approval(address,address,uint256)", caller, b, n);
            }
            op @ (Transfer(b, n) | Spend(_, b, n)) => {
                let a = if let Spend(a, _, _) = op { a } else { caller };
                let delegated = matches!(op, Spend(..));
                let limit = self.limit(a, caller);
                if delegated && limit < n || self.balance(a) < n {
                    return Err(Arithmetic);
                }
                if a != b {
                    let credit = self.balance(b).checked_add(n).ok_or(Arithmetic)?;
                    self.balances.insert(a, self.balance(a) - n);
                    self.balances.insert(b, credit);
                }
                if delegated && limit != MAX {
                    self.allowances.insert((a, caller), limit - n);
                }
                (a, b, n)
            }
        };
        event(self.at, "Transfer(address,address,uint256)", src, dst, n)
    }

    // Equality of the complete sparse maps checks zeros as well as all
    // populated words and catches stray writes outside the modeled keys.
    fn storage(&self, solady: bool) -> BTreeMap<U256, U256> {
        let mut slots = BTreeMap::new();
        let mut put = |k, v| {
            if v != ZERO {
                assert_eq!(slots.insert(k, v), None);
            }
        };
        put(
            if solady {
                U256::from(0x05345cdf77eb68f44c_u128)
            } else {
                ZERO
            },
            self.supply,
        );
        put(
            if solady { ZERO } else { ONE },
            U256::from(self.initialized),
        );
        for (&a, &v) in &self.balances {
            put(
                if solady {
                    seeded(a, 0x87a211a2, None)
                } else {
                    slot(a, U256::from(2))
                },
                v,
            );
        }
        for (&(a, b), &v) in &self.allowances {
            put(
                if solady {
                    seeded(a, 0x7f5e9f20, Some(b))
                } else {
                    slot(b, slot(a, U256::from(3)))
                },
                v,
            );
        }
        slots
    }
}

fn slot(a: Address, base: U256) -> U256 {
    U256::from_be_bytes(keccak(
        &[a.into_word().0, base.to_be_bytes::<32>()].concat(),
    ))
}

fn seeded(a: Address, seed: u32, b: Option<Address>) -> U256 {
    let mut data = a.as_slice().to_vec();
    data.extend([0; 8]);
    data.extend(seed.to_be_bytes());
    if let Some(b) = b {
        data.extend(b.as_slice());
    }
    U256::from_be_bytes(keccak(&data))
}

fn world(code: &[u8]) -> World {
    let mut w = World::new(code);
    for a in PEOPLE {
        w.fund(a, UNIT);
    }
    w
}

fn run(
    code: &[u8],
    w: &mut World,
    t: &Tx,
    expected: &Expected,
    model: &Model,
    solady: bool,
) -> Value {
    let (result, profile) = w.transact_to(TxKind::Call(model.at), t.from, t.value, &t.data);
    match (&result, expected) {
        (ExecutionResult::Success { .. }, Ok((n, log))) => {
            let output = result.output().unwrap().as_ref();
            if let Some(method @ (Name | Symbol)) = t.call {
                let text = if matches!(method, Name) {
                    "Reference"
                } else {
                    "REF"
                };
                assert_eq!(output.len(), 96);
                assert_eq!(U256::from_be_slice(&output[..32]), *n);
                assert_eq!(U256::from_be_slice(&output[32..64]), U256::from(text.len()));
                assert_eq!(&output[64..64 + text.len()], text.as_bytes());
                assert!(output[64 + text.len()..].iter().all(|&x| x == 0));
            } else {
                assert_eq!(output, n.to_be_bytes::<32>(), "{t:?}");
            }
            assert_eq!(result.logs(), log.as_slice(), "{t:?}");
        }
        (ExecutionResult::Revert { output, .. }, Err(error)) => {
            assert!(result.logs().is_empty(), "{t:?}");
            // Solady has different custom errors.
            if !solady {
                let mut payload = vec![];
                if matches!(error, Arithmetic) {
                    payload.extend(&keccak(b"Panic(uint256)")[..4]);
                    payload.extend(U256::from(17).to_be_bytes::<32>());
                }
                assert_eq!(output.as_ref(), payload, "{t:?}");
            }
        }
        _ => panic!("{t:?} expected {expected:?}, got {result:?}"),
    }
    assert_eq!(w.storage(model.at), model.storage(solady), "{t:?}");
    let mut floor = 0;
    let mut overhead = 0;
    // Include all instructions through the matching selector JUMPI.
    // A miss includes the fallback. Report the residual separately so
    // calldata floors and refunds remain visible in the charged total.
    let mut dispatcher = 0;
    let mut matching = false;
    let mut selected = false;
    for (pc, op, gas) in profile.steps {
        if !selected && !solady {
            dispatcher += gas;
            if op == 0x63 && t.data.len() >= 4 && code.get(pc + 1..pc + 5) == t.data.get(..4) {
                matching = true;
            }
            selected = matching && op == 0x57;
        }
        match op {
            0x54 | 0x55 | 0xa0..=0xa4 => floor += gas,
            _ => overhead += gas,
        }
    }
    json!({"dispatcher": dispatcher, "gasUsed":result.tx_gas_used(),"floor":floor,"overhead":overhead})
}

// Same order, accounts and inputs for both runtimes. Each row commits.
fn cases() -> Vec<Tx> {
    let [a, b, c, d] = PEOPLE;
    let supply = UNIT * U256::from(1000);
    let transfer = Transfer(b, UNIT);
    let mut high = transfer.encode();
    high[15] = 1;
    let mut short = transfer.encode();
    short.pop();
    vec![
        tx("initialize", a, Init(a, supply)),
        tx("repeat-init", b, Init(b, ONE)),
        tx("totalSupply", a, Supply),
        tx("transfer-new", a, transfer),
        tx("transfer-existing", a, transfer),
        tx("transfer-self", a, Transfer(a, UNIT)),
        tx("transfer-zero", a, Transfer(b, ZERO)),
        tx("balanceOf", a, Balance(b)),
        tx("approve-new", a, Approve(c, UNIT * U256::from(8))),
        tx("approve-existing", a, Approve(c, UNIT * U256::from(10))),
        tx("allowance", a, Allowance(a, c)),
        tx("transferFrom-finite", c, Spend(a, b, UNIT)),
        tx("low-allowance", c, Spend(a, b, UNIT * U256::from(10))),
        tx("approve-max", a, Approve(c, MAX)),
        tx("transferFrom-infinite", c, Spend(a, b, UNIT)),
        tx("low-balance", b, Transfer(a, supply)),
        tx("approve-unfunded", d, Approve(c, UNIT)),
        tx("rollback-allowance", c, Spend(d, b, UNIT)),
        tx("approve-clear", d, Approve(c, ZERO)),
        tx("transferFrom-self", c, Spend(a, a, UNIT)),
        tx("transferFrom-new", c, Spend(a, d, UNIT)),
        tx("transfer-empty-sender", d, Transfer(a, UNIT)),
        invalid("unknown", a, vec![0xde, 0xad, 0xbe, 0xef]),
        Tx {
            value: ONE,
            ..tx("nonpayable", a, transfer)
        },
        invalid("high-address", a, high),
        invalid("short", a, short),
    ]
}

// Before initialization, so that its one-shot guard cannot hide a bad decoder.
// Zero-value spends also succeed with no prior balance or approval.
fn abi_cases() -> Vec<Tx> {
    let [a, b, ..] = PEOPLE;
    let mut cases = vec![
        Tx {
            value: ONE,
            ..invalid("empty-value", a, vec![])
        },
        tx("name", a, Name),
        tx("symbol", a, Symbol),
        tx("decimals", a, Decimals),
    ];
    for (call, addresses) in [
        (Init(a, ONE), 1),
        (Name, 0),
        (Symbol, 0),
        (Decimals, 0),
        (Supply, 0),
        (Balance(a), 1),
        (Allowance(a, b), 2),
        (Transfer(b, ZERO), 1),
        (Approve(b, ONE), 1),
        (Spend(a, b, ZERO), 2),
    ] {
        let data = call.encode();
        cases.push(Tx {
            value: ONE,
            ..tx("payment", a, call)
        });
        cases.push(invalid("short", a, data[..data.len() - 1].to_vec()));
        if matches!(call, Name | Supply | Balance(_) | Allowance(..)) {
            cases.push(Tx {
                data: [&data[..], &[0]].concat(),
                ..tx("trailing", a, call)
            });
        }
        for i in 0..addresses {
            let mut bad = data.clone();
            bad[4 + i * 32] = 0x80;
            cases.push(invalid("high-address", a, bad));
        }
    }
    cases
}

fn random_call(seed: &mut u64, m: &Model) -> Tx {
    let mut draw = || {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    };
    let who = |n: u64| PEOPLE[n as usize % PEOPLE.len()];
    let sender = who(draw());
    let kind = draw() % 12;
    let src = if kind < 4 { sender } else { who(draw()) };
    let dst = match draw() % 10 {
        0 => Address::ZERO,
        1 => src,
        _ => who(draw()),
    };
    let n = match draw() % 9 {
        0 => ZERO,
        1 => ONE,
        2 => UNIT,
        3 => MAX,
        4 => m.balance(src),
        5 => m.balance(src) + ONE,
        6 => m.limit(src, sender),
        7 => U256::from_limbs([draw(), draw(), draw(), draw()]),
        _ => U256::from(draw()),
    };
    let call = match kind {
        0..=3 => Transfer(dst, n),
        4..=6 => Spend(src, dst, n),
        7..=8 => Approve(dst, n),
        9 => Balance(dst),
        10 => Allowance(src, dst),
        _ => Supply,
    };
    tx("random", sender, call)
}

// Step 2 (9230fe51), same Osaka schedule, pre-state and calldata.
// Keep the gate offline, including the revert paths and gas floor.
const GAS_LIMITS: [(&str, u64); 26] = [
    ("initialize", 89987),
    // 4 more than in Step 2, which asked for `initialize` first. The build
    // now finds it by halves of the selectors, like the others.
    ("repeat-init", 23827),
    ("totalSupply", 23320),
    ("transfer-new", 50985),
    ("transfer-existing", 33885),
    ("transfer-self", 26285),
    ("transfer-zero", 28213),
    ("balanceOf", 23804),
    ("approve-new", 45911),
    ("approve-existing", 28811),
    ("allowance", 24278),
    ("transferFrom-finite", 39485),
    ("low-allowance", 24599),
    ("approve-max", 29123),
    ("transferFrom-infinite", 36552),
    ("low-balance", 24100),
    ("approve-unfunded", 45911),
    ("rollback-allowance", 29704),
    ("approve-clear", 23939),
    ("transferFrom-self", 28952),
    ("transferFrom-new", 53652),
    ("transfer-empty-sender", 29085),
    // A miss now tests name, symbol and decimals as well. Linear dispatch
    // saves 26 gas on each successful metadata call versus the range guard.
    ("unknown", 21305),
    ("nonpayable", 22580),
    ("high-address", 22610),
    ("short", 22570),
];

fn differential(code: &[u8]) {
    let mut w = world(code);
    let mut model = Model::new(TARGET);
    let mut seed = SEED;
    let abi = abi_cases();
    let offset = abi.len();
    let directed = abi.into_iter().chain(cases()).collect::<Vec<_>>();
    assert_eq!(directed.len() - offset, GAS_LIMITS.len());
    let (mut ok, mut arithmetic, mut logs) = (0, 0, 0);
    for i in 0..COUNT {
        let t = directed
            .get(i)
            .cloned()
            .unwrap_or_else(|| random_call(&mut seed, &model));
        let expected = model.apply(&t);
        let result = run(code, &mut w, &t, &expected, &model, false);
        if (offset..directed.len()).contains(&i) {
            let (label, limit) = GAS_LIMITS[i - offset];
            assert_eq!(t.label, label);
            let gas = result["gasUsed"].as_u64().unwrap();
            assert!(gas <= limit, "{label} used {gas} gas, above {limit}");
        }
        ok += usize::from(expected.is_ok());
        arithmetic += usize::from(matches!(expected, Err(Arithmetic)));
        logs += usize::from(matches!(expected, Ok((_, Some(_)))));
        assert_eq!(model.balances.values().copied().sum::<U256>(), model.supply);
    }
    println!("All {} directed gas limits passed", GAS_LIMITS.len());
    println!("{COUNT} sequential Osaka tx, {} directed, {} random (seed {SEED:#x}), {ok} success, {} revert ({arithmetic} panics), {logs} logs",directed.len(),COUNT-directed.len(),COUNT-ok);
    // A credit overflow cannot arise with conserved, word-sized supply.
    // Probe it separately, without resetting or perturbing the 5,000-tx chain.
    let [a, b, ..] = PEOPLE;
    model.balances.insert(a, ONE);
    model.balances.insert(b, MAX);
    w.set_storage(TARGET, slot(a, U256::from(2)), ONE);
    w.set_storage(TARGET, slot(b, U256::from(2)), MAX);
    let t = tx("credit-overflow", a, Transfer(b, ONE));
    let expected = model.apply(&t);
    assert!(matches!(expected, Err(Arithmetic)));
    run(code, &mut w, &t, &expected, &model, false);
    println!(
        "Additional inconsistent-state overflow probe reverted with Panic(0x11), debit rolled back"
    );
}

/// Creation transactions with the init code and the ABI words after it. The
/// account must hold the checked runtime and what `initialize` would leave,
/// and the calls that follow must agree with the model as before.
fn creation(init: &[u8], runtime: &[u8]) {
    let [a, b, ..] = PEOPLE;
    let supply = UNIT * U256::from(1000);
    let send = |w: &mut World, value: U256, args: &[u8]| {
        w.transact_to(TxKind::Create, a, value, &[init, args].concat()).0
    };
    let words = |owner: Address, n: U256| Init(owner, n).encode()[4..].to_vec();
    let created = |owner: Address, n: U256, args: &[u8]| {
        let mut w = world(&[]);
        let result = send(&mut w, ZERO, args);
        let ExecutionResult::Success { output: Output::Create(code, Some(at)), .. } = &result else {
            panic!("creation failed {result:?}")
        };
        let at = *at;
        let mut model = Model::new(at);
        let expected = model.apply(&tx("create", a, Init(owner, n)));
        assert_eq!(code.as_ref(), runtime);
        assert_eq!(w.code_at(at), runtime);
        assert_eq!(result.logs(), expected.unwrap().1.as_slice());
        assert_eq!(w.storage(at), model.storage(false));
        (w, model, result.tx_gas_used())
    };

    let (mut w, mut model, gas) = created(b, supply, &words(b, supply));
    // The one-shot initializer is spent before anybody can call it.
    for t in [
        tx("initialize", a, Init(a, supply)),
        tx("transfer", b, Transfer(a, supply)),
    ]
    .into_iter()
    .chain(abi_cases())
    .chain(cases())
    {
        let expected = model.apply(&t);
        run(runtime, &mut w, &t, &expected, &model, false);
    }
    created(b, ZERO, &words(b, ZERO));
    created(Address::ZERO, MAX, &words(Address::ZERO, MAX));
    created(b, ONE, &[words(b, ONE), vec![0xff; 40]].concat());
    // Words past the end of the code read as zero, where solc reverts.
    created(b, ZERO, &words(b, ZERO)[..32]);

    let mut dirty = words(b, ONE);
    dirty[11] = 1;
    for (value, args) in [(ONE, words(b, ONE)), (ZERO, dirty)] {
        let mut w = world(&[]);
        let result = send(&mut w, value, &args);
        let ExecutionResult::Revert { output, .. } = &result else {
            panic!("expected a revert, got {result:?}")
        };
        assert!(output.is_empty() && result.logs().is_empty());
        let at = a.create(0);
        assert!(w.code_at(at).is_empty() && w.storage(at).is_empty());
    }
    println!(
        "Creation of {} B from {} B init code passed, {gas} gas with its arguments",
        runtime.len(),
        init.len()
    );
}

fn artifact(name: &str) -> Value {
    let file = format!("out/reference/out/Reference.sol/{name}.json");
    serde_json::from_str(&fs::read_to_string(file).unwrap()).unwrap()
}

fn compare(code: &[u8]) {
    let probe = artifact("LayoutProbe");
    let layout = &probe["storageLayout"];
    let fields: Vec<_> = layout["storage"]
        .as_array()
        .unwrap()
        .iter()
        .map(|field| {
            let ty = &layout["types"][field["type"].as_str().unwrap()];
            let slot = field["slot"].as_str().unwrap().parse::<usize>().unwrap();
            json!({
                "slot":slot, "name":field["label"], "offset":field["offset"],
                "type":ty["label"].as_str().unwrap().replace(' ', ""),
                "bytes":ty["numberOfBytes"].as_str().unwrap().parse::<usize>().unwrap(),
                "mappingBase":(ty["encoding"]=="mapping").then_some(slot)
            })
        })
        .collect();
    let lock: Value =
        serde_json::from_str(&fs::read_to_string("storage.lock.json").unwrap()).unwrap();
    assert_eq!(lock, json!({"version":1,"fields":fields}));
    let reference = artifact("Reference");
    let other = evmrun::from_hex(reference["deployedBytecode"]["object"].as_str().unwrap());
    println!(
        "Tarn {} B, Solady {} B ({} selectors), solc layout matches",
        code.len(),
        other.len(),
        reference["methodIdentifiers"].as_object().unwrap().len()
    );
    let (mut tarn, mut solady) = (world(code), world(&other));
    let mut model = Model::new(TARGET);
    let mut rows = vec![];
    for t in cases().into_iter().chain([
        tx("name", PEOPLE[0], Name),
        tx("symbol", PEOPLE[0], Symbol),
        tx("decimals", PEOPLE[0], Decimals),
    ]) {
        let expected = model.apply(&t);
        let x = run(code, &mut tarn, &t, &expected, &model, false);
        let y = run(&other, &mut solady, &t, &expected, &model, true);
        assert_eq!(x["floor"], y["floor"], "{}", t.label);
        println!(
            "| {} | {} | {} | {} | {} | {} |",
            t.label, x["gasUsed"], y["gasUsed"], x["floor"], x["overhead"], y["overhead"]
        );
        rows.push(
            json!({"case":t.label, "from":t.from.to_string(),"data":format!("0x{}",to_hex(&t.data)),
            "value":format!("{:#x}",t.value),"success":expected.is_ok(),"tarn":x,"solady":y}),
        );
    }
    fs::write("out/gas.json", serde_json::to_string_pretty(&rows).unwrap()).unwrap();
    let [a, b, ..] = PEOPLE;
    let mut trailing = Transfer(b, UNIT).encode();
    trailing.push(0);
    assert!(solady.transact(a, ZERO, &trailing).0.is_success());
}

fn main() {
    let code = load_code("formal/Witness.hex");
    match std::env::args().nth(1).as_deref() {
        None => {
            differential(&code);
            creation(&load_code("out/Creation.hex"), &code);
        }
        Some("--solady") => compare(&code),
        _ => panic!("expected no arguments or --solady"),
    }
}

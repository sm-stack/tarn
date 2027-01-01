//! Differential tests for generated source graphs. A recursive generator
//! writes kernels of words, arrays, tables, hashes, precompiles, loops that
//! stop or fail and functions that call them; an interpreter here follows
//! `Kernel.lean`; and revm runs the code each choice of optimizer flags
//! gives. Every code must do what the interpreter says, so any two flag
//! choices agree. Nothing here checks a Lean proof. A kernel the optimizer
//! refuses compares nothing and is counted. Reproduce with
//! TARN_FUZZ_START=<seed> TARN_FUZZ_SEEDS=1 cargo test --release --features project-tests --test differential
//! and run longer with TARN_FUZZ_BUDGET=<seconds>, TARN_FUZZ_PAIRS=<flag
//! pairs a seed> and TARN_FUZZ_LIMIT=<seconds a build>; TARN_FUZZ_KEEP=<dir>
//! keeps the graph of each seed that fails, panics or is refused aloud.
use ruint::aliases::U256;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, process::Command};

struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^ (x >> 31)
    }
    fn word(&mut self) -> U256 {
        U256::from_limbs([self.next(), self.next(), self.next(), self.next()])
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }
}

#[derive(Clone, Copy, Debug)]
enum Out {
    W(u32),
    A(u32),
}

/// A node of the text form, by the positions of what it reads.
#[derive(Clone, Debug)]
enum N {
    Word(u32),
    Num(U256),
    Size,
    Value,
    Read(u32),
    Op(&'static str, Vec<u32>),
    Keccak(Vec<u32>),
    Hash(Vec<(u32, u8, u8)>),
    HData(u32, u32, Option<u32>),
    HArr(u32, u32, u32, u32),
    /// Address, projection, input mode, arguments.
    Pre(u32, u32, u32, Vec<u32>),
    WVar(u32),
    AVar(u32),
    /// A result of the unit's run of that number.
    Run(usize, Out),
    ANew(u32, u32),
    ALit(Vec<U256>),
    ASet(u32, u32, u32),
    AIte(u32, u32, u32),
    AGet(u32, u32),
    ALen(u32),
}

impl N {
    fn is_array(&self) -> bool {
        matches!(self, N::AVar(_) | N::Run(_, Out::A(_)) | N::ANew(..) | N::ALit(_) | N::ASet(..) | N::AIte(..))
    }
}

/// A loop over a body, or a call of one.
#[derive(Clone, Debug)]
struct Spec {
    body: usize,
    count: Option<u32>,
    init: Vec<u32>,
    ainit: Vec<u32>,
}

#[derive(Clone, Debug)]
enum Req {
    Nonzero(u32, Vec<u8>, Vec<u32>),
    Ran(u32),
}

/// The kernel's own nodes or a body's: `next` is the kernel's outputs.
#[derive(Clone, Debug, Default)]
struct Unit {
    nodes: Vec<N>,
    runs: Vec<Spec>,
    next: Vec<u32>,
    anext: Vec<u32>,
    reqs: Vec<Req>,
    stop: Option<u32>,
}

/// What a body takes and gives, and whether it can fail.
#[derive(Clone, Copy, Debug)]
struct Sig {
    counted: bool,
    words: usize,
    arrays: usize,
    wout: usize,
    aout: usize,
    fails: bool,
}

struct Program {
    bodies: Vec<Unit>,
    sigs: Vec<Sig>,
    main: Unit,
}

fn list(xs: &[u32]) -> String {
    xs.iter().map(|x| format!(" {x}")).collect()
}

impl Program {
    fn unit(&self, u: &Unit, body: bool) -> String {
        let mut s = String::new();
        for n in &u.nodes {
            s += &match n {
                N::Word(o) => format!("W {o}"),
                N::Num(c) => format!("U {c:x}"),
                N::Size => "size".into(),
                N::Value => "value".into(),
                N::Read(x) => format!("read {x}"),
                N::Op(name, xs) => format!("{name}{}", list(xs)),
                N::Keccak(xs) => format!("keccak{}", list(xs)),
                N::Hash(parts) => {
                    format!("hash{}", parts.iter().map(|(x, a, n)| format!(" {x}:{a}:{n}")).collect::<String>())
                }
                N::HData(o, n, p) => format!("hdata {o} {n}{}", p.map_or(String::new(), |p| format!(" {p}"))),
                N::HArr(a, start, count, width) => format!("harr {a} {start} {count} {width}"),
                N::Pre(addr, out, mode, xs) => format!("pre {addr} {out} {mode}{}", list(xs)),
                N::WVar(j) => format!("WV {j}"),
                N::AVar(j) => format!("AV {j}"),
                N::Run(l, out) => {
                    let spec = &u.runs[*l];
                    let sig = self.sigs[spec.body];
                    let (kind, j) = match out {
                        Out::W(j) => ("w", j),
                        Out::A(j) => ("a", j),
                    };
                    let (b, init, ainit) = (spec.body, list(&spec.init), list(&spec.ainit));
                    match (spec.count, sig.arrays + sig.aout > 0) {
                        (Some(c), false) => format!("WL {b} {c} {j}{init}"),
                        (None, false) => format!("wcall {b} {j}{init}"),
                        (Some(c), true) => format!("XL {b} {c} {kind} {j}{init} |{ainit}"),
                        (None, true) => format!("xcall {b} {kind} {j}{init} |{ainit}"),
                    }
                }
                N::ANew(n, v) => format!("anew {n} {v}"),
                N::ALit(xs) => format!("alit{}", xs.iter().map(|x| format!(" {x:x}")).collect::<String>()),
                N::ASet(a, i, v) => format!("aset {a} {i} {v}"),
                N::AIte(c, x, y) => format!("aite {c} {x} {y}"),
                N::AGet(a, i) => format!("aget {a} {i}"),
                N::ALen(a) => format!("alen {a}"),
            };
            s.push('\n');
        }
        let asks = || {
            let mut q = String::from("Q");
            for req in &u.reqs {
                q += &match req {
                    Req::Ran(x) => format!(" ran:{x}"),
                    Req::Nonzero(x, data, args) => {
                        let mut entry = format!(" {x}");
                        if !data.is_empty() {
                            entry += &format!(":{}", evmrun::to_hex(data));
                            for a in args {
                                entry += &format!(":{a}");
                            }
                        }
                        entry
                    }
                };
            }
            q + "\n"
        };
        if body {
            if !u.reqs.is_empty() {
                s += &asks();
            }
            if let Some(x) = u.stop {
                s += &format!("stop {x}\n");
            }
            if !u.anext.is_empty() {
                s += &format!("AN{}\n", list(&u.anext));
            }
            s += &format!("N{}\n", list(&u.next));
        } else {
            s += &format!("O{}\n", list(&u.next));
            if !u.reqs.is_empty() {
                s += &asks();
            }
        }
        s
    }

    fn text(&self) -> String {
        let mut s = String::new();
        for body in &self.bodies {
            s += "B\n";
            s += &self.unit(body, true);
        }
        s + &self.unit(&self.main, false)
    }
}

// ---- The generator ----

const SMALL: u64 = 7;

struct Gen<'a> {
    r: &'a mut Random,
    sigs: &'a [Sig],
    u: Unit,
    words: Vec<u32>,
    /// Arrays that stand: one a store, a choice or a run took stands no
    /// longer, as the code keeps one copy of each.
    arrays: Vec<u32>,
    /// Literal arrays, and a loop's own before its turn ends: read only.
    tables: Vec<u32>,
    /// Words known to be at most `SMALL`: counts, lengths and indices.
    small: Vec<u32>,
    /// A loop's body calls functions; it holds no loop of its own.
    turn: bool,
    /// The one body the next run is of, where one is owed a run.
    only: Option<usize>,
    left: usize,
    /// The words the statements so far made, in one.
    thread: Option<u32>,
    fails: bool,
    seen: &'a mut BTreeMap<&'static str, u64>,
}

impl Gen<'_> {
    fn push(&mut self, n: N) -> u32 {
        let id = self.u.nodes.len() as u32;
        if matches!(n, N::ALit(_)) {
            self.tables.push(id)
        } else if n.is_array() {
            self.arrays.push(id)
        } else {
            self.words.push(id)
        }
        self.u.nodes.push(n);
        self.left = self.left.saturating_sub(1);
        id
    }

    fn note(&mut self, what: &'static str) {
        *self.seen.entry(what).or_default() += 1;
    }

    fn num(&mut self, c: u64) -> u32 {
        self.push(N::Num(U256::from(c)))
    }

    fn leaf(&mut self) -> u32 {
        match self.r.below(8) {
            0..=3 if !self.words.is_empty() => {
                // Lean towards what was made last.
                let n = self.words.len();
                let back = self.r.below(n.min(6));
                self.words[n - 1 - back]
            }
            4 | 5 => {
                let offset = self.r.pick(&[0, 32, 64, 64, 96, 128, 4]);
                self.push(N::Word(offset))
            }
            6 => self.small(),
            _ => {
                let c = match self.r.below(4) {
                    0 => U256::from(self.r.below(300)),
                    1 => U256::MAX - U256::from(self.r.below(3)),
                    2 => U256::from(1u64) << self.r.below(256),
                    _ => self.r.word(),
                };
                self.push(N::Num(c))
            }
        }
    }

    fn small(&mut self) -> u32 {
        if !self.small.is_empty() && self.r.chance(55) {
            return self.r.pick(&self.small);
        }
        let id = match self.r.below(4) {
            0 => {
                let c = self.r.below(SMALL as usize + 1) as u64;
                self.num(c)
            }
            1 => {
                let x = self.leaf();
                let m = self.r.below(SMALL as usize) as u64 + 1;
                let m = self.num(m);
                self.push(N::Op("wmod", vec![x, m]))
            }
            _ => {
                let x = self.push(N::Word(64));
                let m = self.r.pick(&[1, 3, 7]);
                let m = self.num(m);
                self.push(N::Op("D", vec![x, m]))
            }
        };
        self.small.push(id);
        id
    }

    /// A test that goes either way over the inputs a seed is run on.
    fn cond(&mut self) -> u32 {
        let x = self.small();
        let k = self.r.below(5) as u64;
        let k = self.num(k);
        let test = match self.r.below(5) {
            0 => self.push(N::Op("E", vec![x, k])),
            1 => self.push(N::Op("S", vec![x, k])),
            2 => self.push(N::Op("S", vec![k, x])),
            3 => x,
            _ => {
                let e = self.push(N::Op("E", vec![x, k]));
                self.push(N::Op("Z", vec![e]))
            }
        };
        if self.r.chance(15) {
            let other = self.leaf();
            let name = self.r.pick(&["D", "or"]);
            return self.push(N::Op(name, vec![test, other]));
        }
        test
    }

    /// Mostly true: a requirement that fails on some inputs only.
    fn asked(&mut self) -> u32 {
        let x = self.small();
        let k = self.r.below(6) as u64;
        let k = self.num(k);
        let e = self.push(N::Op("E", vec![x, k]));
        self.push(N::Op("Z", vec![e]))
    }

    fn offset(&mut self) -> u32 {
        match self.r.below(4) {
            0 => {
                let s = self.small();
                let k = self.num(32);
                self.push(N::Op("wmul", vec![s, k]))
            }
            1 => self.small(),
            _ => {
                let c = self.r.pick(&[0, 4, 32, 36, 64, 100, 160, 200]);
                self.num(c)
            }
        }
    }

    fn length(&mut self) -> u32 {
        if self.r.chance(50) {
            let c = self.r.pick(&[0, 1, 31, 32, 33, 64, 65, 150]);
            return self.num(c);
        }
        let x = self.leaf();
        let m = self.num(0x7f);
        self.push(N::Op("D", vec![x, m]))
    }

    fn word(&mut self, depth: usize) -> u32 {
        if depth == 0 || self.left == 0 {
            return self.leaf();
        }
        let d = depth - 1;
        match self.r.below(40) {
            0..=11 => {
                let name = self.r.pick(&[
                    "wadd", "wsub", "wmul", "wdiv", "wmod", "or", "xor", "D", "E", "S", "shlby", "shrby", "sar",
                    "sdiv", "smod", "slt", "wexp", "byte",
                ]);
                let a = self.word(d);
                let b = if matches!(name, "shlby" | "shrby" | "sar" | "byte") && self.r.chance(70) {
                    // The amount comes first.
                    let s = self.small();
                    return self.push(N::Op(name, vec![s, a]));
                } else {
                    let depth = self.r.below(depth);
                    self.word(depth)
                };
                self.push(N::Op(name, vec![a, b]))
            }
            12 | 13 => {
                let a = self.word(d);
                let name = self.r.pick(&["Z", "not", "clz"]);
                self.push(N::Op(name, vec![a]))
            }
            14 | 15 => {
                let (a, b, m) = (self.word(d), self.leaf(), self.leaf());
                let name = self.r.pick(&["waddmod", "wmulmod"]);
                self.push(N::Op(name, vec![a, b, m]))
            }
            16..=18 => {
                let c = self.cond();
                let (x, y) = (self.word(d), self.word(d));
                self.push(N::Op("T", vec![c, x, y]))
            }
            19 => {
                // By a fixed amount: a number, as the reader writes one.
                let a = self.word(d);
                let k = self.r.below(256) as u64;
                let k = self.num(k);
                let name = self.r.pick(&["shlby", "shrby"]);
                self.push(N::Op(name, vec![k, a]))
            }
            20 | 21 => {
                let xs = (0..1 + self.r.below(4)).map(|_| self.word(d.min(1))).collect();
                self.note("keccak");
                self.push(N::Keccak(xs))
            }
            22 => {
                // The parts are all first bytes or all last ones, or one
                // part of any bytes: codegen stores a whole word for each,
                // and panics where no order of the stores keeps every part.
                let many = self.r.below(3);
                let side = self.r.below(3);
                let parts = (0..1 + many)
                    .map(|_| {
                        let len = 1 + self.r.below(32) as u8;
                        let start = match side {
                            0 => 0,
                            1 => 32 - len,
                            _ if many == 0 => self.r.below(33 - len as usize) as u8,
                            _ => 0,
                        };
                        (self.word(d.min(1)), start, len)
                    })
                    .collect();
                self.note("hash of cuts");
                self.push(N::Hash(parts))
            }
            23 | 24 => {
                let (o, n) = (self.offset(), self.length());
                let prefix = self.r.chance(40).then(|| self.leaf());
                self.note("HashData");
                self.push(N::HData(o, n, prefix))
            }
            25 => {
                let o = if self.r.chance(80) { self.offset() } else { self.leaf() };
                self.push(N::Read(o))
            }
            26 => {
                let node = if self.r.chance(50) { N::Size } else { N::Value };
                self.push(node)
            }
            27 | 28 => {
                let a = self.array(d);
                let (start, count) = (self.small(), self.small());
                let width = self.r.pick(&[1, 4, 8, 20, 31, 32]);
                self.note("HashArr");
                self.push(N::HArr(a, start, count, width))
            }
            29..=32 => {
                let a = self.read(d);
                let i = if self.r.chance(85) { self.small() } else { self.leaf() };
                if matches!(self.u.nodes[a as usize], N::ALit(_)) {
                    self.note("Rom");
                }
                self.push(N::AGet(a, i))
            }
            33 => {
                let a = self.read(d);
                self.push(N::ALen(a))
            }
            34 | 35 => self.pre(d),
            _ => self.run(false, d).unwrap_or_else(|| self.leaf()),
        }
    }

    fn pre(&mut self, d: usize) -> u32 {
        self.note("Pre");
        match self.r.below(4) {
            0 => {
                let xs = (0..1 + self.r.below(3)).map(|_| self.word(d.min(1))).collect();
                let out = self.r.below(2) as u32;
                self.push(N::Pre(2, out, 0, xs))
            }
            1 => {
                let (o, n) = (self.offset(), self.length());
                let out = self.r.below(2) as u32;
                self.push(N::Pre(2, out, 1, vec![o, n]))
            }
            2 => {
                let a = self.array(d.min(1));
                let (start, count) = (self.num(0), self.push(N::ALen(a)));
                let out = self.r.below(2) as u32;
                self.push(N::Pre(2, out, 2, vec![a, start, count]))
            }
            _ => {
                // A source asks that the copy succeeded before it reads it.
                let (o, n) = (self.offset(), self.length());
                let status = self.push(N::Pre(4, 1, 1, vec![o, n]));
                self.u.reqs.push(Req::Nonzero(status, vec![], vec![]));
                let out = self.r.pick(&[0, 2, 3, 4]);
                self.push(N::Pre(4, out, 1, vec![o, n]))
            }
        }
    }

    fn table(&mut self) -> u32 {
        let n = 2 + self.r.below(7);
        let xs =
            (0..n).map(|_| if self.r.chance(70) { U256::from(self.r.below(70000)) } else { self.r.word() }).collect();
        self.push(N::ALit(xs))
    }

    fn fresh(&mut self) -> u32 {
        let (n, v) = (self.small(), self.leaf());
        self.push(N::ANew(n, v))
    }

    /// An array to read: one that stands, or a literal.
    fn read(&mut self, depth: usize) -> u32 {
        match self.r.below(10) {
            0..=2 => self.array(depth),
            3..=6 if !self.arrays.is_empty() => self.r.pick(&self.arrays),
            7 | 8 if !self.tables.is_empty() => self.r.pick(&self.tables),
            _ => self.table(),
        }
    }

    /// An array taken: it stands no longer.
    fn taken(&mut self, depth: usize) -> u32 {
        let a = self.array(depth);
        self.arrays.retain(|&x| x != a);
        a
    }

    /// An array that stands, made of ones that then no longer do.
    fn array(&mut self, depth: usize) -> u32 {
        if depth == 0 || self.left == 0 {
            if !self.arrays.is_empty() && self.r.chance(65) {
                return self.r.pick(&self.arrays);
            }
            return self.fresh();
        }
        let d = depth - 1;
        match self.r.below(10) {
            0..=4 => {
                let i = if self.r.chance(85) { self.small() } else { self.leaf() };
                let v = self.word(d);
                let a = self.taken(d);
                self.push(N::ASet(a, i, v))
            }
            5 | 6 => {
                let c = self.cond();
                let x = self.taken(d);
                // Mostly two versions of one array, as a source's `if` leaves.
                let y = if self.r.chance(70) {
                    let (i, v) = (self.small(), self.word(d));
                    let set = self.push(N::ASet(x, i, v));
                    self.arrays.retain(|&a| a != set);
                    set
                } else {
                    self.taken(d)
                };
                self.note("AIte");
                let node = if self.r.chance(50) { N::AIte(c, x, y) } else { N::AIte(c, y, x) };
                self.push(node)
            }
            7 | 8 => self.run(true, d).unwrap_or_else(|| self.fresh()),
            _ => self.array(0),
        }
    }

    /// A loop over an earlier body or a call of one: the node of one of
    /// its results, a word or an array as asked.
    fn run(&mut self, array: bool, depth: usize) -> Option<u32> {
        let turn = self.turn;
        let fits = |s: &Sig| (!turn || !s.counted) && if array { s.aout > 0 } else { s.wout > 0 };
        let choices: Vec<usize> =
            (0..self.sigs.len()).filter(|&b| self.only.map_or(true, |only| only == b) && fits(&self.sigs[b])).collect();
        if choices.is_empty() || self.left == 0 {
            return None;
        }
        let body = self.r.pick(&choices);
        let sig = self.sigs[body];
        let d = depth.min(1);
        let init = (0..sig.words).map(|_| self.word(d)).collect();
        let ainit = (0..sig.arrays).map(|_| self.taken(d)).collect();
        let count = sig.counted.then(|| self.small());
        let l = self.u.runs.len();
        self.u.runs.push(Spec { body, count, init, ainit });
        self.note(match (sig.counted, sig.arrays + sig.aout > 0, self.turn) {
            (true, true, _) => "ALoop",
            (true, false, _) => "word loop",
            (false, _, true) => "frame in a turn",
            (false, true, false) => "array frame",
            (false, false, false) => "word frame",
        });
        let mut made = None;
        for j in 0..sig.wout {
            if (!array && made.is_none()) || !sig.counted || self.r.chance(35) {
                let id = self.push(N::Run(l, Out::W(j as u32)));
                if !array {
                    made.get_or_insert(id);
                }
                if j == 0 && sig.fails {
                    self.ask(id);
                }
            }
        }
        for j in 0..sig.aout {
            if (array && made.is_none()) || !sig.counted || self.r.chance(35) {
                let id = self.push(N::Run(l, Out::A(j as u32)));
                if array {
                    made.get_or_insert(id);
                }
            }
        }
        // Whoever can fail is asked about once, by any of its results.
        if sig.fails && !self.u.reqs.iter().any(|q| matches!(q, Req::Ran(x) if matches!(self.u.nodes[*x as usize], N::Run(k, _) if k == l))) {
            self.ask(made.unwrap());
        }
        made
    }

    fn ask(&mut self, node: u32) {
        self.fails = true;
        self.u.reqs.push(Req::Ran(node));
    }

    fn require(&mut self) {
        let test = self.asked();
        let (data, args) = match self.r.below(3) {
            0 => (vec![], vec![]),
            1 => (vec![7], vec![]),
            _ => {
                let args = (0..self.r.below(3)).map(|_| self.leaf()).collect();
                (vec![0xab, 0xcd, self.r.below(256) as u8, 1], args)
            }
        };
        self.fails = true;
        self.u.reqs.push(Req::Nonzero(test, data, args));
    }

    fn statements(&mut self, n: usize) {
        for _ in 0..n {
            match self.r.below(10) {
                0..=5 => {
                    // Each word made goes into the next, so that few
                    // are held at once: the stack is sixteen deep.
                    let depth = 1 + self.r.below(3);
                    let made = self.word(depth);
                    self.thread = Some(match self.thread {
                        Some(before) if before != made => self.push(N::Op("xor", vec![before, made])),
                        _ => made,
                    });
                }
                6..=8 => {
                    let depth = 1 + self.r.below(2);
                    self.array(depth);
                }
                _ => self.require(),
            }
        }
    }
}

fn body(r: &mut Random, sigs: &[Sig], seen: &mut BTreeMap<&'static str, u64>) -> (Unit, Sig) {
    let counted = r.chance(55);
    let arrays = if r.chance(45) { 0 } else { 1 + r.below(2) };
    let words = if counted { 1 + r.below(3) } else { r.below(4) };
    let mut g = Gen {
        r,
        sigs,
        u: Unit::default(),
        words: vec![],
        arrays: vec![],
        tables: vec![],
        small: vec![],
        turn: counted,
        only: None,
        left: 14,
        thread: None,
        fails: false,
        seen,
    };
    for j in 0..words {
        g.push(N::WVar(j as u32));
    }
    if counted && g.r.chance(60) {
        // The turns left: at most the count, which is small.
        let left = g.push(N::WVar(words as u32));
        g.small.push(left);
    }
    for j in 0..arrays {
        g.push(N::AVar(j as u32));
    }
    if counted {
        // What a turn makes of each is said at its end.
        g.tables = std::mem::take(&mut g.arrays);
    }
    let n = 1 + g.r.below(3);
    g.statements(n);
    if !counted {
        let wout = 1 + g.r.below(2);
        let aout = if arrays > 0 || g.r.chance(30) { g.r.below(2) } else { 0 };
        g.u.next = (0..wout).map(|_| g.word(2)).collect();
        g.u.anext = (0..aout).map(|_| g.taken(1)).collect();
        settle(&mut g, 0);
        let sig = Sig { counted, words, arrays, wout, aout, fails: g.fails };
        return (g.u, sig);
    }
    let stop = g.r.chance(35).then(|| g.cond());
    // A source's `break` leaves the state as the turn found it.
    let held = stop.filter(|_| g.r.chance(60));
    for j in 0..words as u32 {
        let old = g.u.nodes.iter().position(|n| matches!(n, N::WVar(k) if *k == j)).unwrap() as u32;
        let mut next = if g.r.chance(25) {
            old
        } else {
            let other = g.word(2);
            let name = g.r.pick(&["wadd", "xor", "wmul", "wsub"]);
            g.push(N::Op(name, vec![old, other]))
        };
        if let Some(c) = held {
            next = g.push(N::Op("T", vec![c, old, next]));
        }
        g.u.next.push(next);
    }
    for j in 0..arrays as u32 {
        let old = g.u.nodes.iter().position(|n| matches!(n, N::AVar(k) if *k == j)).unwrap() as u32;
        let mut next = match g.r.below(10) {
            0..=2 => old,
            3..=7 => {
                let (i, v) = (if g.r.chance(60) { old_index(&mut g, words) } else { g.small() }, g.word(2));
                g.tables.retain(|&a| a != old);
                g.push(N::ASet(old, i, v))
            }
            8 => {
                let (c, i, v) = (g.cond(), g.small(), g.word(1));
                g.tables.retain(|&a| a != old);
                let set = g.push(N::ASet(old, i, v));
                g.note("AIte");
                g.push(N::AIte(c, set, old))
            }
            _ => g.taken(1),
        };
        g.tables.retain(|&a| a != old);
        g.arrays.retain(|&a| a != next);
        if let Some(c) = held.filter(|_| next != old) {
            g.note("AIte");
            next = g.push(N::AIte(c, old, next));
            g.arrays.retain(|&a| a != next);
        }
        g.u.anext.push(next);
    }
    g.u.stop = stop;
    if stop.is_some() {
        g.note("stop");
    }
    settle(&mut g, 0);
    let sig = Sig { counted, words, arrays, wout: words, aout: arrays, fails: g.fails };
    (g.u, sig)
}

/// The nodes of each kind that nothing reads.
fn idle(u: &Unit) -> (Vec<u32>, Vec<u32>) {
    let mut read = vec![false; u.nodes.len()];
    let mut mark = |xs: &[u32]| xs.iter().for_each(|&x| read[x as usize] = true);
    for n in &u.nodes {
        match n {
            N::Read(x) | N::ALen(x) => mark(&[*x]),
            N::Op(_, xs) | N::Keccak(xs) | N::Pre(_, _, _, xs) => mark(xs),
            N::Hash(parts) => parts.iter().for_each(|p| mark(&[p.0])),
            N::HData(o, n, p) => {
                mark(&[*o, *n]);
                p.iter().for_each(|p| mark(&[*p]));
            }
            N::HArr(a, s, c, _) => mark(&[*a, *s, *c]),
            N::ANew(a, b) | N::AGet(a, b) => mark(&[*a, *b]),
            N::ASet(a, b, c) | N::AIte(a, b, c) => mark(&[*a, *b, *c]),
            _ => (),
        }
    }
    for spec in &u.runs {
        mark(&spec.init);
        mark(&spec.ainit);
        spec.count.iter().for_each(|c| mark(&[*c]));
    }
    mark(&u.next);
    mark(&u.anext);
    u.stop.iter().for_each(|s| mark(&[*s]));
    for req in &u.reqs {
        match req {
            Req::Nonzero(x, _, args) => {
                mark(&[*x]);
                mark(args);
            }
            Req::Ran(x) => mark(&[*x]),
        }
    }
    let of = |array: bool| (0..u.nodes.len() as u32).filter(|&x| !read[x as usize] && u.nodes[x as usize].is_array() == array).collect();
    (of(false), of(true))
}

/// Leaves no node dead, as a source's reader leaves none: an array
/// nothing reads is read, and the words nothing reads are given, the
/// last `apart` each as a result of its own and the rest in one word.
fn settle(g: &mut Gen, apart: usize) {
    g.left = usize::MAX;
    for a in idle(&g.u).1 {
        let i = g.small();
        g.push(N::AGet(a, i));
        g.push(N::ALen(a));
    }
    let mut words = idle(&g.u).0;
    let own = words.split_off(words.len().saturating_sub(apart));
    let rest = words.into_iter().reduce(|x, y| g.push(N::Op("xor", vec![x, y])));
    if apart > 0 {
        g.u.next = own;
        g.u.next.extend(rest);
        if g.u.next.is_empty() {
            g.u.next.push(*g.words.last().unwrap());
        }
    } else if let Some(rest) = rest {
        let first = g.u.next[0];
        g.u.next[0] = g.push(N::Op("wadd", vec![first, rest]));
    }
}

/// The turns left where the body reads them, else a small index.
fn old_index(g: &mut Gen, words: usize) -> u32 {
    match g.u.nodes.iter().position(|n| matches!(n, N::WVar(k) if *k as usize == words)) {
        Some(left) => left as u32,
        None => g.small(),
    }
}

fn generate(r: &mut Random, seen: &mut BTreeMap<&'static str, u64>) -> Program {
    let mut bodies = vec![];
    let mut sigs: Vec<Sig> = vec![];
    for _ in 0..r.pick(&[0, 1, 1, 2, 2, 2, 3, 3]) {
        let (unit, sig) = body(r, &sigs, seen);
        bodies.push(unit);
        sigs.push(sig);
    }
    let mut g = Gen {
        r,
        sigs: &sigs,
        u: Unit::default(),
        words: vec![],
        arrays: vec![],
        tables: vec![],
        small: vec![],
        turn: false,
        only: None,
        left: 16,
        thread: None,
        fails: false,
        seen,
    };
    for offset in [0, 32, 64] {
        g.push(N::Word(offset));
    }
    let n = 2 + g.r.below(4);
    g.statements(n);
    // Every body not yet run is run once, so that none is dead.
    for b in 0..sigs.len() {
        if !g.u.runs.iter().any(|s| s.body == b) {
            (g.only, g.left) = (Some(b), 12);
            let _ = g.run(sigs[b].wout == 0, 1);
            g.only = None;
        }
    }
    settle(&mut g, 3);
    let main = g.u;
    Program { bodies, sigs, main }
}

// ---- The interpreter: `Kernel.lean`, on concrete words ----

struct Call<'a> {
    data: &'a [u8],
    value: U256,
}

impl Call<'_> {
    fn bytes(&self, offset: U256, len: usize) -> Vec<u8> {
        let start = usize::try_from(offset).unwrap_or(usize::MAX);
        (0..len).map(|i| start.checked_add(i).and_then(|at| self.data.get(at)).copied().unwrap_or(0)).collect()
    }
    fn word(&self, offset: U256) -> U256 {
        U256::from_be_slice(&self.bytes(offset, 32))
    }
}

enum Ended {
    Done(Vec<U256>, Vec<Vec<U256>>),
    Failed(Vec<u8>),
}

struct Values {
    w: Vec<U256>,
    a: Vec<Vec<U256>>,
    runs: Vec<Option<Ended>>,
}

fn signed_shift(s: U256, x: U256) -> U256 {
    let negative = x.bit(255);
    match usize::try_from(s) {
        Ok(s) if s < 256 => {
            let shifted = x >> s;
            if negative && s > 0 { shifted | (U256::MAX << (256 - s)) } else { shifted }
        }
        _ if negative => U256::MAX,
        _ => U256::ZERO,
    }
}

fn magnitude(x: U256) -> U256 {
    if x.bit(255) { x.wrapping_neg() } else { x }
}

fn op(name: &str, x: &[U256]) -> U256 {
    let flag = |b: bool| U256::from(b);
    let shift = |s: U256| usize::try_from(s).ok().filter(|&s| s < 256);
    match name {
        "wadd" => x[0].wrapping_add(x[1]),
        "wsub" => x[0].wrapping_sub(x[1]),
        "wmul" => x[0].wrapping_mul(x[1]),
        "wdiv" => x[0].checked_div(x[1]).unwrap_or_default(),
        "wmod" => x[0].checked_rem(x[1]).unwrap_or_default(),
        "or" => x[0] | x[1],
        "xor" => x[0] ^ x[1],
        "D" => x[0] & x[1],
        "E" => flag(x[0] == x[1]),
        "S" => flag(x[0] < x[1]),
        "Z" => flag(x[0].is_zero()),
        "not" => !x[0],
        "clz" => U256::from(x[0].leading_zeros()),
        "shlby" => shift(x[0]).map_or(U256::ZERO, |s| x[1] << s),
        "shrby" => shift(x[0]).map_or(U256::ZERO, |s| x[1] >> s),
        "sar" => signed_shift(x[0], x[1]),
        "sdiv" => {
            let q = magnitude(x[0]).checked_div(magnitude(x[1])).unwrap_or_default();
            if x[0].bit(255) != x[1].bit(255) { q.wrapping_neg() } else { q }
        }
        "smod" => {
            let m = magnitude(x[0]).checked_rem(magnitude(x[1])).unwrap_or_default();
            if x[0].bit(255) { m.wrapping_neg() } else { m }
        }
        "slt" => flag(if x[0].bit(255) == x[1].bit(255) { x[0] < x[1] } else { x[0].bit(255) }),
        "wexp" => x[0].wrapping_pow(x[1]),
        "byte" => shift(x[0]).filter(|&i| i < 32).map_or(U256::ZERO, |i| (x[1] >> (248 - 8 * i)) & U256::from(0xffu64)),
        "waddmod" => x[0].add_mod(x[1], x[2]),
        "wmulmod" => x[0].mul_mod(x[1], x[2]),
        "T" => if x[0].is_zero() { x[2] } else { x[1] },
        other => panic!("no meaning for {other}"),
    }
}

fn entries(a: &[U256], start: U256, count: U256) -> &[U256] {
    let start = usize::try_from(start).unwrap_or(usize::MAX).min(a.len());
    let count = usize::try_from(count).unwrap_or(usize::MAX).min(a.len() - start);
    &a[start..start + count]
}

fn padded(out: &[u8], word: usize) -> U256 {
    let mut bytes = [0u8; 32];
    for (i, b) in bytes.iter_mut().enumerate() {
        *b = out.get(32 * word + i).copied().unwrap_or(0);
    }
    U256::from_be_bytes(bytes)
}

fn run(p: &Program, spec: &Spec, cd: &Call, v: &Values) -> Ended {
    let b = &p.bodies[spec.body];
    let mut words: Vec<U256> = spec.init.iter().map(|&x| v.w[x as usize]).collect();
    let mut arrays: Vec<Vec<U256>> = spec.ainit.iter().map(|&x| v.a[x as usize].clone()).collect();
    let step = |words: &[U256], arrays: &[Vec<U256>]| -> Result<(Vec<U256>, Vec<Vec<U256>>, bool), Vec<u8>> {
        let t = eval(p, b, cd, words, arrays);
        if let Some(data) = failure(b, &t) {
            return Err(data);
        }
        Ok((
            b.next.iter().map(|&x| t.w[x as usize]).collect(),
            b.anext.iter().map(|&x| t.a[x as usize].clone()).collect(),
            b.stop.is_some_and(|s| !t.w[s as usize].is_zero()),
        ))
    };
    let Some(count) = spec.count else {
        return match step(&words, &arrays) {
            Ok((w, a, _)) => Ended::Done(w, a),
            Err(data) => Ended::Failed(data),
        };
    };
    let count = u64::try_from(v.w[count as usize]).expect("a generated count is small");
    assert!(count <= SMALL);
    for left in (1..=count).rev() {
        // The turns left follow the words of the state.
        let mut env = words.clone();
        env.push(U256::from(left));
        match step(&env, &arrays) {
            Ok((w, a, stop)) => {
                (words, arrays) = (w, a);
                if stop {
                    break;
                }
            }
            Err(data) => return Ended::Failed(data),
        }
    }
    Ended::Done(words, arrays)
}

fn eval(p: &Program, u: &Unit, cd: &Call, words: &[U256], arrays: &[Vec<U256>]) -> Values {
    let mut v = Values { w: vec![], a: vec![], runs: u.runs.iter().map(|_| None).collect() };
    for n in &u.nodes {
        let w = |x: &u32| v.w[*x as usize];
        let mut array = vec![];
        let word = match n {
            N::Word(o) => cd.word(U256::from(*o)),
            N::Num(c) => *c,
            N::Size => U256::from(cd.data.len()),
            N::Value => cd.value,
            N::Read(x) => cd.word(w(x)),
            N::Op(name, xs) => op(name, &xs.iter().map(w).collect::<Vec<_>>()),
            N::Keccak(xs) => {
                let bytes: Vec<u8> = xs.iter().flat_map(|x| w(x).to_be_bytes::<32>()).collect();
                U256::from_be_bytes(evmrun::keccak(&bytes))
            }
            N::Hash(parts) => {
                let bytes: Vec<u8> = parts
                    .iter()
                    .flat_map(|(x, start, len)| w(x).to_be_bytes::<32>()[*start as usize..][..*len as usize].to_vec())
                    .collect();
                U256::from_be_bytes(evmrun::keccak(&bytes))
            }
            N::HData(o, n, prefix) => {
                let mut bytes = prefix.map_or(vec![], |x| w(&x).to_be_bytes::<32>().to_vec());
                bytes.extend(cd.bytes(w(o), w(n).to::<usize>()));
                U256::from_be_bytes(evmrun::keccak(&bytes))
            }
            N::HArr(a, start, count, width) => {
                let bytes: Vec<u8> = entries(&v.a[*a as usize], w(start), w(count))
                    .iter()
                    .flat_map(|e| e.to_be_bytes::<32>()[32 - *width as usize..].to_vec())
                    .collect();
                U256::from_be_bytes(evmrun::keccak(&bytes))
            }
            N::Pre(addr, out, mode, xs) => {
                let input: Vec<u8> = match mode {
                    0 => xs.iter().flat_map(|x| w(x).to_be_bytes::<32>()).collect(),
                    1 => cd.bytes(w(&xs[0]), w(&xs[1]).to::<usize>()),
                    _ => entries(&v.a[xs[0] as usize], w(&xs[1]), w(&xs[2]))
                        .iter()
                        .flat_map(|e| e.to_be_bytes::<32>())
                        .collect(),
                };
                let output = if *addr == 2 { Sha256::digest(&input).to_vec() } else { input };
                match out {
                    0 => padded(&output, 0),
                    // Neither of the two fails on any input.
                    1 => U256::from(1u64),
                    lane => padded(&output, *lane as usize - 2),
                }
            }
            N::WVar(j) => words.get(*j as usize).copied().unwrap_or_default(),
            N::AVar(j) => {
                array = arrays.get(*j as usize).cloned().unwrap_or_default();
                U256::ZERO
            }
            N::Run(l, out) => {
                if v.runs[*l].is_none() {
                    v.runs[*l] = Some(run(p, &u.runs[*l], cd, &v));
                }
                // One that failed is the word 0 and the empty array.
                match (v.runs[*l].as_ref().unwrap(), out) {
                    (Ended::Done(ws, _), Out::W(j)) => ws.get(*j as usize).copied().unwrap_or_default(),
                    (Ended::Done(_, arrays), Out::A(j)) => {
                        array = arrays.get(*j as usize).cloned().unwrap_or_default();
                        U256::ZERO
                    }
                    _ => U256::ZERO,
                }
            }
            N::ANew(n, x) => {
                array = vec![w(x); w(n).to::<usize>()];
                U256::ZERO
            }
            N::ALit(xs) => {
                array = xs.clone();
                U256::ZERO
            }
            N::ASet(a, i, x) => {
                array = v.a[*a as usize].clone();
                if let Some(slot) = usize::try_from(w(i)).ok().and_then(|i| array.get_mut(i)) {
                    *slot = w(x);
                }
                U256::ZERO
            }
            N::AIte(c, x, y) => {
                array = v.a[if w(c).is_zero() { *y } else { *x } as usize].clone();
                U256::ZERO
            }
            N::AGet(a, i) => {
                usize::try_from(w(i)).ok().and_then(|i| v.a[*a as usize].get(i)).copied().unwrap_or_default()
            }
            N::ALen(a) => U256::from(v.a[*a as usize].len()),
        };
        v.w.push(word);
        v.a.push(array);
    }
    v
}

/// The bytes of the first requirement that fails.
fn failure(u: &Unit, v: &Values) -> Option<Vec<u8>> {
    for req in &u.reqs {
        match req {
            Req::Nonzero(x, data, args) if v.w[*x as usize].is_zero() => {
                return Some(
                    data.iter().copied().chain(args.iter().flat_map(|a| v.w[*a as usize].to_be_bytes::<32>())).collect(),
                );
            }
            Req::Ran(x) => {
                let N::Run(l, _) = &u.nodes[*x as usize] else { panic!("asked of what is no run") };
                if let Some(Ended::Failed(data)) = &v.runs[*l] {
                    return Some(data.clone());
                }
            }
            _ => (),
        }
    }
    None
}

fn interpret(p: &Program, data: &[u8], value: U256) -> (bool, Vec<u8>) {
    let v = eval(p, &p.main, &Call { data, value }, &[], &[]);
    match failure(&p.main, &v) {
        Some(data) => (true, data),
        None => (false, p.main.next.iter().flat_map(|&x| v.w[x as usize].to_be_bytes::<32>()).collect()),
    }
}

/// Calldata and value: two words, a small index, and two more for what reads
/// further.
fn inputs(r: &mut Random) -> Vec<(Vec<u8>, u64)> {
    let call = |words: &[U256]| words.iter().flat_map(|x| x.to_be_bytes::<32>()).collect::<Vec<u8>>();
    let mut inputs = vec![
        (call(&[U256::MAX, U256::ZERO, U256::ZERO, U256::MAX, U256::ZERO]), 0),
        (call(&[U256::ZERO, U256::ONE, U256::ONE, r.word(), r.word()]), 0),
        (call(&[r.word(), r.word(), U256::from(2), r.word(), r.word()]), 5),
        (call(&[r.word(), U256::MAX, U256::from(3), r.word(), r.word()]), 0),
        (call(&[r.word(), r.word()]), 0),
        (vec![], 0),
    ];
    for index in [4u64, 5, 6, 7] {
        inputs.push((call(&[r.word(), r.word(), U256::from(index), r.word(), r.word()]), 0));
    }
    inputs
}

/// The interpreter that a failed `tarn test` asks (`src/interpret.rs`) reads
/// the text form and computes on demand. It shares nothing with the one here.
#[test]
fn a_backtrace_follows_the_kernel() {
    use tarn::interpret::{run, Asked, Call as Asks, Ended::*};
    let (mut seen, mut deep, mut refused) = (BTreeMap::new(), 0, 0);
    for seed in 0..400 {
        // Arrange
        let mut r = Random(seed);
        let p = generate(&mut r, &mut seen);
        let text = p.text();
        let parsed = tarn::graph::parse(&text);
        for (data, value) in inputs(&mut r) {
            let value = U256::from(value);
            let want = interpret(&p, &data, value);

            // Act
            let call = Asks { data: &data, value, precompile: &evmrun::precompile };
            let got = run(&parsed, &call, 10_000_000).unwrap_or_else(|why| panic!("seed {seed}: {why:?}\n{text}"));

            // Assert
            let bytes = match got {
                Returned(words) => (false, words.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()),
                Refused(why) => {
                    let (last, before) = why.path.split_last().expect("a way");
                    assert!(matches!(last.asked, Asked::Check(_)) && before.iter().all(|l| matches!(l.asked, Asked::Ran(_))));
                    refused += 1;
                    deep += usize::from(!before.is_empty());
                    (true, why.data)
                }
            };
            assert_eq!(bytes, want, "seed {seed} on 0x{}\n{text}", evmrun::to_hex(&data));
        }
    }
    assert!(refused > 100 && deep > 20, "{refused} refused, {deep} of them inside a loop or a function");
}

// ---- The run ----

/// The search every build here is held to, so that a seed is quick.
const QUICK: &str = "--beam 1 --moves 3 --swap 6 --again 0";
/// The wider of the searches a project's build makes, once a seed.
const DEEP: &str = "--beam 6 --moves 4 --swap 6 --again 0";

/// Each is tried with each other: where a default is on, it is turned off.
const TOGGLES: [&str; 33] = [
    "--simplify 0",
    "--share 0",
    "--fold 0",
    "--stop-only 0",
    "--land 0",
    "--shapes 0",
    "--hot 1",
    "--forward 1",
    "--expand 2",
    "--factor 1",
    "--word-bounds 1",
    "--stride-bounds 1",
    "--reduce-words 1",
    "--lazy-mod 1",
    "--lanes 1",
    "--cascade 1",
    "--pin 1",
    "--align-turns 1",
    "--deep-operands 1",
    "--bounded-joins 1",
    "--read-schedule 1",
    "--immediate-offsets 1",
    "--literal-turns 1",
    "--turn-jumps 1",
    "--fuse-count 1",
    "--keep-spills 1",
    "--fall-cheap 1",
    "--deep-hot 1",
    "--static-entries 1",
    "--entry-cost 1",
    "--spill 2",
    "--places 2",
    "--frame-order 1",
];

/// Pair number `k` of the toggles, each pair once as `k` goes round.
fn pair(k: usize) -> (usize, usize) {
    let n = TOGGLES.len();
    let mut k = k % (n * (n - 1) / 2);
    for i in 0..n {
        if k < n - 1 - i {
            return (i, i + 1 + k);
        }
        k -= n - 1 - i;
    }
    unreachable!()
}

#[test]
fn pairs_cover_every_two_toggles() {
    let n = TOGGLES.len();
    let all: std::collections::BTreeSet<_> = (0..n * (n - 1) / 2).map(pair).collect();
    assert_eq!(all.len(), n * (n - 1) / 2);
    assert!(all.iter().all(|&(i, j)| i < j && j < n));
}

#[test]
fn interpreter_follows_the_kernel() {
    // Arrange: a loop that stops, one that fails, and what asks of it.
    let stop = Unit {
        nodes: vec![N::WVar(0), N::WVar(1), N::Num(U256::from(2u64)), N::Op("E", vec![1, 2]), N::Op("wadd", vec![0, 1])],
        next: vec![4],
        stop: Some(3),
        ..Unit::default()
    };
    let fail = Unit {
        nodes: vec![N::WVar(0), N::Num(U256::from(3u64)), N::Op("S", vec![0, 1])],
        next: vec![0],
        reqs: vec![Req::Nonzero(2, vec![0xab, 0xcd, 0, 1], vec![0])],
        ..Unit::default()
    };
    let sig = |counted, fails| Sig { counted, words: 1, arrays: 0, wout: 1, aout: 0, fails };
    let main = Unit {
        nodes: vec![N::Word(0), N::Num(U256::from(4u64)), N::Run(0, Out::W(0)), N::Run(1, Out::W(0))],
        runs: vec![
            Spec { body: 0, count: Some(1), init: vec![0], ainit: vec![] },
            Spec { body: 1, count: None, init: vec![0], ainit: vec![] },
        ],
        next: vec![2],
        reqs: vec![Req::Ran(3)],
        ..Unit::default()
    };
    let p = Program { bodies: vec![stop, fail], sigs: vec![sig(true, false), sig(false, true)], main };
    let call = |x: u64| interpret(&p, &U256::from(x).to_be_bytes::<32>(), U256::ZERO);

    // Act and assert: turns 4, 3 and 2 run, the last of them stops.
    assert_eq!(call(1), (false, U256::from(1 + 4 + 3 + 2).to_be_bytes::<32>().to_vec()));
    // The call fails with its byte and then its argument.
    let mut data = vec![0xab, 0xcd, 0, 1];
    data.extend(U256::from(5u64).to_be_bytes::<32>());
    assert_eq!(call(5), (true, data));
    assert_eq!(p.text(), "B\nWV 0\nWV 1\nU 2\nE 1 2\nwadd 0 1\nstop 3\nN 4\nB\nWV 0\nU 3\nS 0 1\nQ 2:abcd0001:0\nN 0\nW 0\nU 4\nWL 0 1 0 0\nwcall 1 0 0\nO 2\nQ ran:3\n");
}

/// With `TARN_FUZZ_KEEP=<dir>`, the graph of a seed that panics or differs.
fn keep(seed: u64, text: &str) {
    if let Some(dir) = env::var_os("TARN_FUZZ_KEEP") {
        fs::create_dir_all(&dir).unwrap();
        fs::write(std::path::Path::new(&dir).join(format!("seed-{seed}.graph")), text).unwrap();
    }
}

#[derive(Default)]
struct Tally {
    built: u64,
    refused: u64,
    variants: u64,
    variant_refused: u64,
    calls: u64,
    reverts: u64,
    refusals: BTreeMap<String, u64>,
    panics: Vec<String>,
}

#[test]
fn differential() {
    let count = |name, default| env::var(name).map_or(default, |s| s.parse::<u64>().unwrap());
    let start = count("TARN_FUZZ_START", 0);
    let n = count("TARN_FUZZ_SEEDS", 100);
    let pairs = count("TARN_FUZZ_PAIRS", 3) as usize;
    let limit = count("TARN_FUZZ_LIMIT", 8);
    // A build is a search of seconds: the run starts no seed past its
    // budget, so that the default stays near a minute.
    let budget = count("TARN_FUZZ_BUDGET", 60);
    assert!(n > 0);
    let tmp = tempfile::tempdir().unwrap();
    let began = std::time::Instant::now();
    let (mut seen, mut ran) = (BTreeMap::new(), BTreeMap::new());
    let mut tally = Tally::default();
    let mut failures: Vec<String> = vec![];
    let mut seeds = 0;
    for seed in start..start + n {
        if began.elapsed().as_secs() >= budget {
            break;
        }
        seeds += 1;
        let mut r = Random(seed);
        let before = seen.clone();
        let p = generate(&mut r, &mut seen);
        let text = p.text();
        let parsed = tarn::graph::parse(&text);
        tarn::verify_ir::parsed(&parsed).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        fs::write(tmp.path().join("input.graph"), &text).unwrap();
        let inputs = inputs(&mut r);
        let expected: Vec<_> = inputs.iter().map(|(data, value)| interpret(&p, data, U256::from(*value))).collect();
        let mut flags = vec![format!("{QUICK} --hot 0 --simplify 0"), format!("{DEEP} --hot 1 --simplify 1")];
        for k in 0..pairs {
            let (i, j) = pair(seed as usize * pairs + k);
            flags.push(format!("{QUICK} {} {}", TOGGLES[i], TOGGLES[j]));
        }
        for (at, flags) in flags.iter().enumerate() {
            let log = tmp.path().join("log");
            let mut child = Command::new(env!("CARGO_BIN_EXE_tarn"))
                .current_dir(tmp.path())
                .args(["lean", "input.graph", ".", "result", "--verify-ir"])
                .args(flags.split_whitespace())
                .stdout(std::process::Stdio::null())
                .stderr(fs::File::create(&log).unwrap())
                .spawn()
                .unwrap();
            // A search that goes on is stopped: the seed is then as one refused.
            let started = std::time::Instant::now();
            let status = loop {
                if let Some(status) = child.try_wait().unwrap() {
                    break Some(status);
                }
                if started.elapsed().as_secs() >= limit {
                    child.kill().unwrap();
                    child.wait().unwrap();
                    break None;
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            };
            if !status.is_some_and(|s| s.success()) {
                let log = if status.is_some() { fs::read_to_string(&log).unwrap() } else { format!("no build within {limit} s") };
                // A layout the optimizer does not find is no wrong code;
                // a panic is a defect, and is told apart below.
                let why = log.lines().find(|l| l.contains("panicked") || l.contains("error") || l.contains("cannot"))
                    .or(log.lines().last()).unwrap_or("no message");
                if log.contains("panicked") {
                    let said = log.lines().skip_while(|l| !l.contains("panicked")).nth(1).unwrap_or("");
                    tally.panics.push(format!("seed {seed} [{flags}] {why} {said}"));
                    keep(seed, &text);
                } else if env::var_os("TARN_FUZZ_VERBOSE").is_some() {
                    println!("seed {seed} [{flags}] refused: {why}");
                    keep(seed, &text);
                }
                let why: String = why.chars().filter(|c| !c.is_ascii_digit()).take(90).collect();
                *tally.refusals.entry(why).or_default() += 1;
                if at == 0 {
                    tally.refused += 1;
                    break;
                }
                tally.variant_refused += 1;
                continue;
            }
            if at == 0 {
                tally.built += 1;
                // What the generator made in a kernel that was built.
                for (&what, &times) in &seen {
                    *ran.entry(what).or_insert(0u64) += times - before.get(what).copied().unwrap_or(0);
                }
            }
            tally.variants += 1;
            let code = evmrun::from_hex(&fs::read_to_string(tmp.path().join("result.hex")).unwrap());
            for ((data, value), want) in inputs.iter().zip(&expected) {
                let out = evmrun::World::new(&code).sending(U256::from(*value)).call(data);
                tally.calls += 1;
                tally.reverts += out.reverted as u64;
                if (!out.reverted && out.error.is_some()) || (out.reverted, &out.output) != (want.0, &want.1) {
                    keep(seed, &text);
                }
                if !out.reverted && out.error.is_some() {
                    failures.push(format!("seed {seed} [{flags}] halted {:?} on 0x{}", out.error, evmrun::to_hex(data)));
                } else if (out.reverted, &out.output) != (want.0, &want.1) {
                    failures.push(format!(
                        "seed {seed} [{flags}] on 0x{} value {value}: code {} 0x{}, kernel {} 0x{}",
                        evmrun::to_hex(data),
                        if out.reverted { "reverts" } else { "returns" },
                        evmrun::to_hex(&out.output),
                        if want.0 { "reverts" } else { "returns" },
                        evmrun::to_hex(&want.1),
                    ));
                }
            }
        }
    }
    println!(
        "{seeds} of {n} seeds from {start} in {} s: {} built, {} refused; {} flag choices ran ({} refused), {} calls, {} reverted",
        began.elapsed().as_secs(), tally.built, tally.refused, tally.variants, tally.variant_refused, tally.calls, tally.reverts
    );
    println!("generated: {seen:?}");
    println!("in kernels built: {ran:?}");
    for (why, times) in &tally.refusals {
        println!("refused {times}: {why}");
    }
    for panic in &tally.panics {
        println!("{panic}");
    }
    assert!(failures.is_empty(), "{} differences\n{}", failures.len(), failures.join("\n"));
    assert!(tally.built > 0, "no generated kernel was built: the run compared nothing");
}

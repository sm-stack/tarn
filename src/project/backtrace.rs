//! Where in the Lean source a call reverted. For a test that failed, the
//! exported graph runs once on its calldata (`src/interpret.rs`), which gives
//! the requirement that refused and the loops and functions around it. The
//! rows of `Export.source` then give each its line.
//!
//! A line is named only if the graph reverts with the very bytes that the
//! runtime gave, and only where the requirements and the rows of one kind
//! correspond one to one. Else it says which lines it can be, or falls back
//! to the frame that holds the byte of the REVERT. Nothing here is proved,
//! and nothing depends on it.
use super::*;
use ruint::aliases::U256;
use std::collections::{BTreeSet, HashMap};
use tarn::graph::{FGraph, FNode, Parsed, Requirement};
use tarn::interpret::{self, Asked, Ended, Refused};
use tarn::pack::Signature;

/// Nodes the graph may compute for one call: a second or two.
const LIMIT: u64 = 10_000_000;

/// What a requirement or a row of the source tests, by the bytes it reverts
/// with. The three of `Panic(0x11)` are told apart by what they compute.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Kind {
    Bounds,
    Add,
    Sub,
    Mul,
    Divisor,
    Empty,
    Error(u32),
    /// Other bytes, by their hash.
    Data(u64),
    /// A row whose bytes its text does not give.
    Other,
}

impl Kind {
    fn data(bytes: &[u8]) -> Self {
        let mut hash = std::hash::DefaultHasher::new();
        std::hash::Hash::hash(bytes, &mut hash);
        if bytes.is_empty() { Self::Empty } else { Self::Data(std::hash::Hasher::finish(&hash)) }
    }

    pub(super) fn overflows(self) -> bool {
        matches!(self, Self::Add | Self::Sub | Self::Mul)
    }
}

/// A place in the source that can revert, or that calls or repeats.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Row {
    pub(super) op: String,
    /// `src/Main.lean:8:2`.
    at: String,
    /// The function whose text it is in.
    pub(super) within: String,
    /// The function it calls, the scope of its loop, or an error's selector.
    child: String,
    /// The bytes that it reverts with, in hex, if the text gives them.
    data: Option<String>,
    /// The calls of functions written out in place on the way to it, from
    /// the outermost, each with the function that makes it.
    through: Vec<(String, String)>,
    /// The comparisons written since the row before.
    compares: BTreeSet<String>,
}

impl Row {
    pub(super) fn kind(&self) -> Option<Kind> {
        Some(match self.op.as_str() {
            "site.aget" | "site.aset" => Kind::Bounds,
            "site.wadd" => Kind::Add,
            "site.wsub" => Kind::Sub,
            "site.wmul" => Kind::Mul,
            "site.wdiv" | "site.wmod" => Kind::Divisor,
            "site.require" | "site.cast" | "site.item" => Kind::Empty,
            "site.raise" => self.data.as_ref().map_or(Kind::Other, |hex| Kind::data(&evmrun::from_hex(hex))),
            "error" => Kind::Error(self.child.parse::<U256>().ok()?.to::<u128>() as u32),
            _ => return None,
        })
    }
}

/// What is known of where a test is written.
#[derive(Debug, PartialEq)]
pub(super) enum Found<'a> {
    Here(&'a Row),
    OneOf(Vec<&'a Row>),
    /// Of these, or of the library, which has no line.
    Likely(Vec<&'a Row>),
    Nowhere,
}

/// Which of `rows` a revert of this `kind` can be of, by its bytes alone.
pub(super) fn guess(kind: Kind, rows: &[Row]) -> Found<'_> {
    let alike = |k: Kind| k == kind || k.overflows() && kind.overflows();
    let maybe: Vec<_> = rows.iter().filter(|r| r.kind().is_some_and(alike)).collect();
    match maybe[..] {
        [] => Found::Nowhere,
        [row] if matches!(kind, Kind::Error(_) | Kind::Data(_)) => Found::Here(row),
        // The library can panic too, and has no rows.
        _ => Found::Likely(maybe),
    }
}

/// The rows of `.source` by the scope they are in: a function or its loop.
pub(super) struct Rows(HashMap<String, Vec<[String; 4]>>);

impl Rows {
    fn read(text: &str) -> Self {
        let mut rows = HashMap::<_, Vec<_>>::new();
        for line in text.lines() {
            let fields: Vec<_> = line.splitn(4, ' ').map(str::to_owned).collect();
            if let Ok(row) = <[String; 4]>::try_from(fields) {
                rows.entry(row[0].clone()).or_default().push(row);
            }
        }
        Self(rows)
    }

    /// The rows of `scope` in the order they are evaluated in, with those of
    /// each function that has no frame where it is called. A loop's own are
    /// left out: they are of another unit.
    pub(super) fn walk(&self, scope: &str, frames: &[String]) -> Vec<Row> {
        self.rows(scope, Some(frames))
    }

    /// The same where no function has a frame and a loop's rows stand where
    /// the loop does.
    pub(super) fn inline(&self, scope: &str) -> Vec<Row> {
        self.rows(scope, None)
    }

    fn rows(&self, scope: &str, frames: Option<&[String]>) -> Vec<Row> {
        let mut found = vec![];
        self.enter(scope, frames, &mut vec![], &mut vec![], &mut found);
        found
    }

    fn enter(&self, scope: &str, frames: Option<&[String]>, open: &mut Vec<String>, through: &mut Vec<(String, String)>, found: &mut Vec<Row>) {
        if open.iter().any(|s| s == scope) {
            return;
        }
        open.push(scope.into());
        let (mut site, mut data, mut compares): (Option<(&str, &str, &str)>, _, _) = (None, None, BTreeSet::new());
        for [_, op, at, child] in self.0.get(scope).into_iter().flatten() {
            // A site stands before the row of the same operation, and has
            // the column and the function that the row lacks.
            if let Some(kind) = op.strip_prefix("site.") {
                site = Some((kind, at, child));
            } else if matches!(op.as_str(), "eq" | "lt") {
                compares.insert(op.clone());
                continue;
            } else if op == "says" {
                data = Some(child.trim_start_matches('-').to_string());
                continue;
            }
            let near = site.filter(|s| s.0 == op);
            let row = Row {
                op: op.clone(),
                at: near.map_or(at.as_str(), |s| s.1).to_string(),
                within: match (op.starts_with("site."), near) {
                    (true, _) => child.clone(),
                    (_, Some(s)) => s.2.to_owned(),
                    _ => scope.split('@').next().unwrap_or(scope).to_owned(),
                },
                child: child.clone(),
                data: if op == "site.raise" { data.take() } else { None },
                through: through.clone(),
                compares: BTreeSet::new(),
            };
            if op == "loop" && frames.is_none() {
                self.enter(child, frames, open, through, found);
            } else if op == "apply" && !frames.is_some_and(|f| f.contains(child)) {
                through.push((row.within, row.at));
                self.enter(child, frames, open, through, found);
                through.pop();
            } else if matches!(op.as_str(), "apply" | "loop" | "return") || row.kind().is_some() {
                found.push(Row { compares: std::mem::take(&mut compares), ..row });
            }
        }
        open.pop();
    }
}

/// The selectors of the entry's methods.
pub(super) type Routes = HashMap<u32, (String, Signature)>;

/// The side of a choice by the method that this node is, for a call of the
/// method `selector`. None if it is the 1 that stands for every other one.
fn chosen(g: &FGraph, mut node: u32, routes: &Routes, selector: Option<u32>) -> Option<u32> {
    let mut past = false;
    while let FNode::Ite(c, x, y) = g.nodes[node as usize] {
        let Some(id) = selector_test(g, c, routes) else { break };
        node = if Some(id) == selector { x } else { y };
        past = true;
    }
    (!past || g.nodes[node as usize] != FNode::Num(U256::from(1))).then_some(node)
}

/// The method whose selector `node` compares a word with.
pub(super) fn selector_test(g: &FGraph, node: u32, routes: &Routes) -> Option<u32> {
    let FNode::Eq(a, b) = g.nodes[node as usize] else { return None };
    [b, a].into_iter()
        .find_map(|x| if let FNode::Num(n) = g.nodes[x as usize] { u32::try_from(n).ok() } else { None })
        .filter(|id| routes.contains_key(id))
}

/// A loop that is none of the source: its count is a truth value, and it holds
/// a method or one side of an `if`.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Branch {
    Method,
    If,
}

fn branch(g: &FGraph, count: Option<u32>, routes: &Routes) -> Option<Branch> {
    let count = count.filter(|&n| matches!(g.nodes[n as usize], FNode::Eq(..) | FNode::Lt(..) | FNode::SLt(..) | FNode::IsZero(_) | FNode::And(..)))?;
    let method = tests(g, count).into_iter().any(|n| selector_test(g, n, routes).is_some());
    Some(if method { Branch::Method } else { Branch::If })
}

/// Whether two nodes compute the same, written out twice.
pub(super) fn same(g: &FGraph, a: u32, b: u32, depth: usize) -> bool {
    let (x, y) = (g.nodes[a as usize], g.nodes[b as usize]);
    a == b || depth > 0 && x.reading(|_| 0) == y.reading(|_| 0)
        && !matches!(x, FNode::Loop(..) | FNode::WLoop(..) | FNode::ALoop(..))
        && x.reads().into_iter().zip(y.reads()).all(|(a, b)| same(g, a, b, depth - 1))
}

/// The nodes that a test is put together from: through every connective, and
/// not into what is compared.
fn tests(g: &FGraph, node: u32) -> Vec<u32> {
    let (mut found, mut work) = (vec![], vec![(node, 0)]);
    while let Some((node, depth)) = work.pop() {
        found.push(node);
        if depth == 12 {
            continue;
        }
        match g.nodes[node as usize] {
            FNode::Ite(c, x, y) => work.extend([y, x, c].map(|n| (n, depth + 1))),
            FNode::And(a, b) | FNode::Or(a, b) => work.extend([b, a].map(|n| (n, depth + 1))),
            FNode::IsZero(a) => work.push((a, depth + 1)),
            // A flag compared with a flag or with 0.
            FNode::Eq(a, b) => work.extend([b, a].into_iter()
                .filter(|&n| matches!(g.nodes[n as usize], FNode::Eq(..) | FNode::Lt(..) | FNode::IsZero(_) | FNode::SLt(..) | FNode::WDiv(..)))
                .map(|n| (n, depth + 1))),
            _ => {}
        }
    }
    found
}

/// What checked arithmetic a test is of, with its operands.
pub(super) fn arithmetic(g: &FGraph, node: u32) -> Option<(Kind, u32, u32)> {
    let all = tests(g, node);
    let at = |n: u32| g.nodes[n as usize];
    let product = all.iter().find_map(|&n| match at(n) {
        FNode::WDiv(p, _) => if let FNode::WMul(a, b) = at(p) { Some((Kind::Mul, a, b)) } else { None },
        _ => None,
    });
    product.or_else(|| all.iter().find_map(|&n| {
        let FNode::Lt(a, b) = at(n) else { return None };
        Some(match at(a) {
            FNode::WAdd(x, y) if same(g, x, b, 6) || same(g, y, b, 6) => (Kind::Add, x, y),
            _ => (Kind::Sub, a, b),
        })
    }))
}

fn kind(g: &FGraph, (node, data, _): &Requirement, errors: &BTreeSet<u32>) -> Kind {
    match kind_of(data, errors) {
        kind if kind.overflows() => arithmetic(g, *node).map_or(kind, |a| a.0),
        kind => kind,
    }
}

/// The kind of a revert by its bytes alone. `errors` has the selectors that
/// the source reverts with by number.
pub(super) fn kind_of(data: &[u8], errors: &BTreeSet<u32>) -> Kind {
    match panic(data) {
        Some(0x32) => return Kind::Bounds,
        Some(0x12) => return Kind::Divisor,
        Some(0x11) => return Kind::Sub,
        _ => {}
    }
    match data.first_chunk::<4>() {
        None if data.is_empty() => Kind::Empty,
        Some(id) if errors.contains(&u32::from_be_bytes(*id)) => Kind::Error(u32::from_be_bytes(*id)),
        _ => Kind::data(data),
    }
}

/// The code of a `Panic(uint256)`.
fn panic(data: &[u8]) -> Option<u64> {
    let word = data.strip_prefix(&[0x4e, 0x48, 0x7b, 0x71])?;
    (word.len() == 32).then(|| u64::try_from(U256::from_be_slice(word)).ok())?
}

/// The test of `node` and the ways around it: a requirement on one path holds
/// on each other one.
fn guarded(g: &FGraph, mut node: u32) -> (u32, Vec<(u32, bool)>) {
    let one = |x: u32| g.nodes[x as usize] == FNode::Num(U256::from(1));
    let mut ways = vec![];
    while let FNode::Ite(c, x, y) = g.nodes[node as usize] {
        if one(x) == one(y) { break }
        ways.push((c, one(y)));
        node = if one(x) { y } else { x };
    }
    (node, ways)
}

/// Whether two of `checks` are one test on two paths. What follows a branch
/// is written out for each side, and then the order says nothing.
fn repeated(g: &FGraph, checks: &[&Check]) -> bool {
    let tests: Vec<_> = checks.iter().map(|c| guarded(g, c.2)).collect();
    tests.iter().enumerate().any(|(i, (a, on))| tests[..i].iter().any(|(b, other)| same(g, *a, *b, 6)
        && on.iter().any(|&(c, side)| other.iter().any(|&(d, way)| side != way && same(g, c, d, 6)))))
}

/// A requirement of one unit: its number, its kind and the node it tests.
pub(super) type Check = (usize, Kind, u32);

/// The row of requirement `at` among `checks`. `decoded` says that those of
/// the ABI decoder, which have no row, can come first, and `part` that there
/// are rows whose requirements are in another unit.
pub(super) fn row<'a>(g: &FGraph, checks: &[Check], at: usize, rows: &'a [Row], decoded: bool, part: bool) -> Found<'a> {
    let Some(&(_, kind, _)) = checks.iter().find(|c| c.0 == at) else { return Found::Nowhere };
    // The bytes of a declared error are a kind of their own.
    let declared = |r: &Row| rows.iter().any(|e| e.op == "error" && line(&e.at) == line(&r.at));
    let (mut maybe, mut peers) = (vec![], vec![]);
    // Bytes that no row gives can be those of a row that does not tell.
    let known = rows.iter().any(|r| r.kind() == Some(kind));
    // The three of Panic(0x11) apart, and then as one.
    for wide in [false, true] {
        let other = matches!(kind, Kind::Data(_)) && !known;
        let alike = |k: Kind| k == kind || wide && k.overflows() && kind.overflows() || other && k == Kind::Other;
        maybe = rows.iter().filter(|r| r.kind().is_some_and(alike) && !(other && declared(r))).collect();
        let stands = |k: Kind| alike(k) || other && matches!(k, Kind::Data(_)) && !rows.iter().any(|r| r.kind() == Some(k));
        peers = checks.iter().filter(|c| stands(c.1)).collect::<Vec<_>>();
        let place = peers.iter().position(|c| c.0 == at).expect("one of its kind");
        let decoded = if decoded && kind == Kind::Empty { peers.len().saturating_sub(maybe.len()) } else { 0 };
        if place < decoded {
            return Found::Nowhere;
        }
        if peers.len() == maybe.len() + decoded && !part && !repeated(g, &peers[decoded..]) {
            // A requirement that was folded away moves the others. What each
            // compares then tells.
            if kind != Kind::Empty || maybe.iter().zip(&peers[decoded..]).all(|(r, c)| compares(g, c.2, &r.compares)) {
                return Found::Here(maybe[place - decoded]);
            }
            break;
        }
    }
    // More tests than rows: paths that repeat a line, or a test of the library
    // that has none. Bytes that are known to be a row's are of it.
    let told = known && matches!(kind, Kind::Data(_) | Kind::Error(_));
    match maybe.as_slice() {
        [_, ..] if maybe.len() < peers.len() && !told => Found::Likely(maybe),
        [] => Found::Nowhere,
        [one] => Found::Here(one),
        _ => Found::OneOf(maybe),
    }
}

/// Whether the test `node` has a comparison of each kind that the source has.
fn compares(g: &FGraph, node: u32, written: &BTreeSet<String>) -> bool {
    let all = tests(g, node);
    written.iter().all(|op| all.iter().any(|&n| match g.nodes[n as usize] {
        FNode::Eq(..) | FNode::IsZero(_) => op == "eq",
        FNode::Lt(..) | FNode::SLt(..) => op == "lt",
        _ => false,
    }))
}

/// `src/Main.lean:8` of `src/Main.lean:8:2`.
fn line(at: &str) -> &str {
    let colons: Vec<_> = at.match_indices(':').map(|c| c.0).collect();
    if let [_, .., last] = colons[..] { &at[..last] } else { at }
}

/// One line of the backtrace.
pub(super) struct Place {
    within: String,
    /// `src/Main.lean:8:2`, or what is known instead.
    at: std::result::Result<String, String>,
    /// The turns of the loops around it in this function.
    turns: Vec<String>,
}

impl Place {
    /// The line of the backtrace, and below it the source's.
    pub(super) fn text(&self) -> String {
        let turns: String = self.turns.iter().rev().map(|turn| format!(", {turn}")).collect();
        match &self.at {
            Ok(at) => {
                let code = diag::snippet(Path::new(".."), at).filter(|code| !code.is_empty());
                format!("at {} ({at}){turns}{}", self.within, code.map_or(String::new(), |code| format!("\n       | {code}")))
            }
            Err(what) => format!("at {} ({what}){turns}", self.within),
        }
    }
}

/// The calls written out in place on the way to `row`, from the outermost.
fn way<'a>(row: &'a Row, entry: &'a str) -> impl Iterator<Item = Place> + 'a {
    row.through.iter().filter(move |t| t.0 != entry)
        .map(|(within, at)| Place { within: within.clone(), at: Ok(at.clone()), turns: vec![] })
}

/// Where a test is written, in the function `within` or one that it calls.
/// The last is the innermost.
pub(super) fn places(found: &Found, within: &str, declared: impl Fn(&str) -> String) -> Vec<Place> {
    let lines = |rows: &[&Row]| {
        let all: BTreeSet<_> = rows.iter().map(|r| r.at.as_str()).collect();
        all.into_iter().collect::<Vec<_>>().join(", ")
    };
    let here = |at| vec![Place { within: within.into(), at: Err(at), turns: vec![] }];
    match found {
        Found::Here(row) => way(row, "").chain([Place { within: row.within.clone(), at: Ok(row.at.clone()), turns: vec![] }]).collect(),
        Found::OneOf(rows) => here(format!("one of {}", lines(rows))),
        Found::Likely(rows) => match rows[..] {
            [row] => way(row, "").chain([Place { within: format!("{}, likely", row.within), at: Ok(row.at.clone()), turns: vec![] }]).collect(),
            _ => here(format!("likely one of {}", lines(rows))),
        },
        Found::Nowhere => here(declared(within)),
    }
}

/// The line and the column of the string `sig` in `text`, from line `first`.
fn place_of(text: &str, first: usize, sig: &str) -> Option<(usize, usize)> {
    let quoted = format!("\"{sig}\"");
    text.lines().enumerate().skip(first.checked_sub(1)?)
        .find_map(|(i, line)| Some((i + 1, line[..line.find(&quoted)?].chars().count())))
}

/// What the rows of a source say.
pub(super) struct Text {
    pub(super) rows: Rows,
    pub(super) errors: Vec<Signature>,
    /// The selectors of these and of each `customError`.
    pub(super) thrown: BTreeSet<u32>,
    pub(super) routes: Routes,
    pub(super) entry: String,
}

impl Text {
    pub(super) fn read(text: &str, entry: &str) -> Result<Self> {
        let mut routes = Routes::new();
        for line in text.lines() {
            let fields: Vec<_> = line.splitn(6, ' ').collect();
            if let [_, "abi", _, id, _, sig] = fields[..] {
                let sig = Signature::parse(sig)?;
                routes.insert(id.parse()?, (String::new(), sig));
            }
        }
        // Each route is followed by the function that it applies.
        let mut last = None;
        for line in text.lines() {
            match line.splitn(6, ' ').collect::<Vec<_>>()[..] {
                [_, "abi", _, id, ..] => last = id.parse::<u32>().ok(),
                [_, "apply", _, name] => {
                    if let Some(route) = last.take().and_then(|id| routes.get_mut(&id)) {
                        route.0 = name.into();
                    }
                }
                _ => last = None,
            }
        }
        let rows = Rows::read(text);
        let thrown = rows.0.values().flatten().filter(|r| r[1] == "error").filter_map(|r| r[3].parse().ok()).collect();
        Ok(Self { errors: revert::errors(text)?, thrown, entry: spans::wrapper(text).unwrap_or(entry).into(), rows, routes })
    }

    pub(super) fn says(&self, output: &[u8]) -> String {
        revert::says(output, &self.errors)
    }

    /// Where the signature of the method `id` is written. Its row has the line
    /// on which the declaration starts, a comment included.
    pub(super) fn signed(&self, id: u32) -> String {
        let row = self.rows.0.values().flatten().find(|r| r[1] == "abi" && r[3].split(' ').next() == Some(&id.to_string()));
        let Some((at, sig)) = row.and_then(|r| Some((&r[2], r[3].splitn(3, ' ').nth(2)?))) else { return "no line is known".into() };
        let exact = at.rsplit_once(':').and_then(|(file, first)| {
            let (first, text) = (first.parse::<usize>().ok()?, fs::read_to_string(Path::new("..").join(file)).ok()?);
            place_of(&text, first, sig).map(|(line, column)| format!("{file}:{line}:{column}"))
        });
        format!("signature at {}", exact.as_ref().unwrap_or(at))
    }

    pub(super) fn declared(&self, name: &str) -> String {
        let rows = self.rows.0.get(name).into_iter().flatten();
        rows.into_iter().find(|r| r[1] == "site.def").map_or("no line is known".into(), |r| format!("somewhere in {}", r[2]))
    }
}

/// What `.tarn` has of the source that a runtime was built from.
pub(super) struct Source {
    text: Text,
    graph: Parsed,
    /// The name of each body that is a function.
    frames: Vec<String>,
    /// Where the runtime's witness is, for the frame of a byte.
    base: PathBuf,
}

/// A call and how the runtime ended it.
pub(super) struct Reverted<'a> {
    pub(super) data: &'a [u8],
    pub(super) value: U256,
    pub(super) output: &'a [u8],
    /// The REVERT, where it is in the entry's own code.
    pub(super) pc: Option<usize>,
}

impl Source {
    pub(super) fn load(entry: &str, base: &Path) -> Result<Self> {
        let graph = crate::read_graph("Export.graph");
        let text = Text::read(&fs::read_to_string("Export.source")?, entry)?;
        Ok(Self { frames: spans::frames("Export", &graph)?, text, base: base.into(), graph })
    }

    /// Where a call reverted, the innermost function first, and the operands
    /// of the test that failed.
    pub(super) fn explain(&self, call: &Reverted) -> (Vec<String>, Option<String>) {
        let precompile = |address, input: &[u8]| evmrun::precompile(address, input);
        let asks = interpret::Call { data: call.data, value: call.value, precompile: &precompile };
        let why = match interpret::run(&self.graph, &asks, LIMIT) {
            Ok(Ended::Refused(refused)) if refused.data == call.output => return self.follow(call, &refused),
            Ok(Ended::Refused(refused)) => format!("The source reverts with {} here, and the runtime does not. That is a bug of the compiler.", self.text.says(&refused.data)),
            Ok(Ended::Returned(_)) => "The source returns here. That is a bug of the compiler, or the call ran out of gas.".into(),
            Err(why) => format!("The source gives no line: {}.", why.0),
        };
        let frame = call.pc.and_then(|pc| spans::frame_at(&self.base, &self.text.entry, pc));
        let lines = frame.map(|at| format!("at {at}, by the runtime's own frames")).into_iter().chain([why]).collect();
        (lines, None)
    }

    fn follow(&self, call: &Reverted, refused: &Refused) -> (Vec<String>, Option<String>) {
        let selector = call.data.first_chunk::<4>().map(|id| u32::from_be_bytes(*id));
        let route = selector.and_then(|id| self.text.routes.get(&id));
        let decoded = !self.text.routes.is_empty();
        let side = |unit: usize, l: usize| {
            let g = unit.checked_sub(1).map_or(&self.graph.graph, |body| &self.graph.bodies[body].graph);
            branch(g, g.loops[l].count, &self.text.routes)
        };
        // Methods come first, one in the other.
        let routed = refused.path.iter().take_while(|level| matches!(level.asked, Asked::Ran(l) if side(level.unit, l) == Some(Branch::Method))).count();
        // The decoder refuses at the top, or at the head of a method.
        if decoded && refused.path.len() == routed + 1 && refused.data.is_empty() {
            if let Some(why) = undecoded(call.data, call.value, route.map(|r| &r.1)) {
                return (vec![why], None);
            }
        }
        let (mut places, mut turns) = (Vec::<Place>::new(), vec![]);
        // The function that runs, and the scope of the unit in it.
        let mut within = route.map_or(&self.text.entry, |r| &r.0).clone();
        let mut scope = Some(self.text.entry.clone());
        let mut detail = None;
        // Whether this unit is one side of an `if`, with a part of the rows.
        let mut part = false;
        for (i, level) in refused.path.iter().enumerate().skip(routed) {
            // The unit that has the method, past what routes to it.
            let head = decoded && i == routed;
            if head {
                scope = Some(within.clone());
            }
            let (g, checks) = match level.unit.checked_sub(1) {
                None => (&self.graph.graph, &self.graph.requires),
                Some(body) => (&self.graph.bodies[body].graph, &self.graph.bodies[body].requires),
            };
            let rows = scope.as_ref().map_or(vec![], |scope| self.text.rows.walk(scope, &self.frames));
            // The calls written out in place, but not the wrapper's own. The
            // turns are of the first of them.
            let mut put = |found: Vec<Place>, turns: &mut Vec<String>| {
                for place in found {
                    places.push(Place { turns: std::mem::take(turns), ..place });
                }
            };
            match level.asked {
                Asked::Ran(l) if side(level.unit, l).is_some() => part = true,
                Asked::Ran(l) => {
                    part = false;
                    let spec = &g.loops[l];
                    let counted = spec.count.is_some();
                    let name = self.frames.get(spec.body as usize).cloned().unwrap_or_default();
                    let alike = |spec: &tarn::graph::LoopSpec| if counted { spec.count.is_some() } else { spec.count.is_none() && self.frames.get(spec.body as usize) == Some(&name) };
                    let peers: Vec<_> = (0..g.loops.len())
                        .filter(|&l| alike(&g.loops[l]) && side(level.unit, l).is_none())
                        .collect();
                    let mine: Vec<_> = rows.iter().filter(|r| if counted { r.op == "loop" } else { r.op == "apply" && r.child == name }).collect();
                    let place = peers.iter().position(|&p| p == l).expect("one of its kind");
                    let found = if peers.len() == mine.len() && !std::mem::take(&mut part) { Some(mine[place]) } else if let [one] = mine[..] { Some(one) } else { None };
                    if let Some(row) = found {
                        put(way(row, &self.text.entry).collect(), &mut turns);
                        within = row.within.clone();
                    }
                    let at = found.map(|row| row.at.clone());
                    if counted {
                        let turn = refused.path.get(i + 1).and_then(|next| next.turn).unwrap_or(0) + 1;
                        turns.push(format!("turn {turn} of the loop{}", at.map_or(String::new(), |at| format!(" at {at}"))));
                        scope = found.map(|row| row.child.clone());
                    } else {
                        let at = at.ok_or_else(|| self.text.declared(&within));
                        places.push(Place { within: std::mem::replace(&mut within, name.clone()), at, turns: std::mem::take(&mut turns) });
                        scope = Some(name);
                    }
                }
                Asked::Check(check) => {
                    let mine: Vec<Check> = checks.iter().enumerate().filter_map(|(i, asked)| {
                        let node = if head { chosen(g, asked.0, &self.text.routes, selector)? } else { asked.0 };
                        Some((i, kind(g, &(node, asked.1.clone(), vec![]), &self.text.thrown), node))
                    }).collect();
                    let found = row(g, &mine, check, &rows, head, part);
                    let mut all = self::places(&found, &within, |name| self.text.declared(name));
                    let own = all.pop();
                    all.retain(|place| place.within != self.text.entry);
                    all.extend(own);
                    put(all, &mut turns);
                    detail = mine.iter().find(|c| c.0 == check).and_then(|c| values(g, c, &refused.words));
                }
            }
        }
        let lines = places.iter().rev().map(Place::text).collect();
        (lines, detail)
    }

}

/// `transfer(address,uint256)`.
pub(super) fn plain(sig: &Signature) -> String {
    let types: Vec<_> = sig.inputs.iter().map(|p| p.ty.text()).collect();
    format!("{}({})", sig.name, types.join(","))
}

/// Why the entry refuses a call before its method runs.
pub(super) fn undecoded(data: &[u8], value: U256, sig: Option<&Signature>) -> Option<String> {
    let Some(sig) = sig else {
        return Some(match data.first_chunk::<4>() {
            Some(id) => format!("The entry has no method with the selector 0x{}.", evmrun::to_hex(id)),
            None => format!("The calldata has {} bytes, and a selector is 4.", data.len()),
        });
    };
    let name = plain(sig);
    if !value.is_zero() {
        return Some(format!("{name} takes no ether, and the call sends {value} wei."));
    }
    refused(sig, &data[4..]).map(|why| format!("The ABI decoder of {name} refuses the calldata: {why}."))
}

/// The operands of the test that failed, where they say more than its line.
fn values(g: &FGraph, &(_, kind, node): &Check, words: &[Option<U256>]) -> Option<String> {
    let word = |n: u32| words.get(n as usize).copied().flatten().map(number);
    if kind == Kind::Bounds {
        let (i, n) = tests(g, node).into_iter().find_map(|n| if let FNode::Lt(i, n) = g.nodes[n as usize] { Some((i, n)) } else { None })?;
        return Some(format!("index {}, length {}", word(i)?, word(n)?));
    }
    let (_, a, b) = arithmetic(g, node).filter(|_| kind.overflows())?;
    let op = match kind { Kind::Add => '+', Kind::Sub => '-', _ => '*' };
    Some(format!("{} {op} {}", word(a)?, word(b)?))
}

/// A word as a person reads it: a small one in decimal.
pub(super) fn number(x: U256) -> String {
    if x < U256::from(1u64 << 53) { x.to_string() } else { format!("{x:#x}") }
}

/// Why the decoder refuses `args`, the calldata after the selector. It knows
/// words, `bytes` and arrays of words, and not every type that has rules.
pub(super) fn refused(sig: &Signature, args: &[u8]) -> Option<String> {
    let head = 32 * sig.head_words();
    if args.len() < head {
        return Some(format!("it has {} bytes, and the arguments take at least {}", args.len() + 4, head + 4));
    }
    let word = |at: usize| args.get(at..at + 32).map(U256::from_be_slice);
    let mut at = 0;
    for (i, input) in sig.inputs.iter().enumerate() {
        let (ty, here) = (input.ty.text(), at);
        at += 32 * input.ty.head_words();
        let named = format!("argument {} ({ty})", i + 1);
        let unit = match ty.as_str() {
            "bytes" | "string" => 1,
            list if list.ends_with("[]") && !list.starts_with('(') && list.matches('[').count() == 1 && !list.starts_with("bytes[") && !list.starts_with("string[") => 32,
            single => {
                if !input.ty.dynamic() && input.ty.head_words() == 1 && !canonical(single, word(here)?) {
                    return Some(format!("{named} is {}, which the type does not hold", number(word(here)?)));
                }
                continue;
            }
        };
        let offset = word(here)?;
        let from = usize::try_from(offset).ok().filter(|n| n % 32 == 0 && *n >= head);
        let Some(from) = from else {
            return Some(format!("{named} has the offset {}, which has to be a multiple of 32 from {head} on", number(offset)));
        };
        let Some(len) = word(from) else {
            return Some(format!("{named} has the offset {from}, where the calldata has no length word"));
        };
        let end = usize::try_from(len).ok().and_then(|n| n.checked_mul(unit)?.checked_next_multiple_of(32)?.checked_add(from + 32));
        if end.is_none_or(|end| end > args.len()) {
            return Some(format!("{named} has the length {}, and the calldata ends before it", number(len)));
        }
    }
    None
}

/// Whether a word is a value of the type.
fn canonical(ty: &str, x: U256) -> bool {
    let bits = |prefix: &str| ty.strip_prefix(prefix).and_then(|n| n.parse::<usize>().ok());
    if ty == "address" {
        x.bit_len() <= 160
    } else if ty == "bool" {
        x.bit_len() <= 1
    } else if let Some(n) = bits("uint") {
        x.bit_len() <= n
    } else if let Some(n) = bits("int") {
        // The sign fills what is above it.
        x.bit_len() < n || (!x).bit_len() < n
    } else if let Some(n) = bits("bytes") {
        x.trailing_zeros() >= 256 - 8 * n
    } else {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tarn::graph::parse;

    fn rows(text: &str) -> Vec<Row> {
        Rows::read(text).walk("f", &["g".into()])
    }

    fn checks(p: &Parsed) -> Vec<Check> {
        p.requires.iter().enumerate().map(|(i, r)| (i, kind(&p.graph, r, &BTreeSet::from([0x12345678])), r.0)).collect()
    }

    fn at<'a>(found: &Found<'a>) -> Vec<&'a str> {
        match found {
            Found::Here(row) => vec![&row.at],
            Found::OneOf(rows) | Found::Likely(rows) => rows.iter().map(|r| r.at.as_str()).collect(),
            Found::Nowhere => vec![],
        }
    }

    #[test]
    fn a_function_without_a_frame_is_read_where_it_is_called() {
        // Arrange: f calls h, which has no frame, and g, which has one.
        let text = "f site.apply src/Main.lean:4:3 f\nf apply src/Main.lean:4 h\n\
                    f site.apply src/Main.lean:5:3 f\nf apply src/Main.lean:5 g\n\
                    h site.require src/Lib.lean:9:2 h\ng site.require src/Lib.lean:19:2 g\n";

        // Act
        let found = rows(text);

        // Assert
        let said: Vec<_> = found.iter().map(|r| (r.op.as_str(), r.at.as_str(), r.within.as_str())).collect();
        assert_eq!(said, [("site.require", "src/Lib.lean:9:2", "h"), ("apply", "src/Main.lean:5:3", "f")]);
        assert_eq!(found[0].through, [("f".to_string(), "src/Main.lean:4:3".to_string())]);
        assert!(found[1].through.is_empty());
    }

    #[test]
    fn a_signature_is_found_below_the_comment_of_its_method() {
        let text = "/-- a() -/\n/-- f of \"é\" -/\n  /- é -/ @[external \"f()(uint8)\"]\ndef f := 1\n";

        assert_eq!(place_of(text, 2, "f()(uint8)"), Some((3, 21)));
        assert_eq!(place_of(text, 4, "f()(uint8)"), None);
        assert_eq!(place_of(text, 1, "f()(uint16)"), None);
    }

    #[test]
    fn a_function_that_calls_itself_is_read_once() {
        let found = rows("f apply src/Main.lean:4 h\nh site.require src/Main.lean:2:2 h\nh apply src/Main.lean:3 h\n");
        assert_eq!(found.len(), 1);
    }

    #[test]
    fn requirements_and_rows_of_one_kind_correspond_in_order() {
        // Arrange: word 0 is not 0, then word 0 + word 1 does not overflow.
        let p = parse(&format!("W 0\nW 4\nZ 0\nwadd 0 1\nS 3 0\nZ 2\nZ 4\nQ 5: 6:4e487b71{:064x}\nO 0\n", 0x11));
        let source = rows("f site.require src/Main.lean:2:2 f\nf site.wadd src/Main.lean:3:9 f\n");

        // Act
        let checks = checks(&p);

        // Assert
        assert_eq!(checks.iter().map(|c| c.1).collect::<Vec<_>>(), [Kind::Empty, Kind::Add]);
        assert_eq!(at(&row(&p.graph, &checks, 0, &source, false, false)), ["src/Main.lean:2:2"]);
        assert_eq!(at(&row(&p.graph, &checks, 1, &source, false, false)), ["src/Main.lean:3:9"]);
    }

    #[test]
    fn a_requirement_that_was_folded_away_leaves_the_lines_it_can_be() {
        // Arrange: two rows and one requirement.
        let p = parse("W 0\nZ 0\nZ 1\nQ 2:\nO 0\n");
        let source = rows("f site.require src/Main.lean:2:2 f\nf site.require src/Main.lean:3:2 f\n");

        // Act
        let found = row(&p.graph, &checks(&p), 0, &source, false, false);

        // Assert
        assert!(matches!(found, Found::OneOf(_)));
        assert_eq!(at(&found), ["src/Main.lean:2:2", "src/Main.lean:3:2"]);
    }

    #[test]
    fn as_many_tests_that_compare_otherwise_name_no_line() {
        // Arrange: the first row compares with <, and no requirement does.
        let p = parse("W 0\nW 4\nZ 0\nZ 1\nZ 2\nZ 3\nQ 4: 5:\nO 0\n");
        let source = rows("f lt src/Main.lean:2 -\nf site.require src/Main.lean:2:2 f\nf site.require src/Main.lean:3:2 f\n");

        // Act
        let found = row(&p.graph, &checks(&p), 0, &source, false, false);

        // Assert
        assert!(matches!(found, Found::OneOf(_)));
    }

    #[test]
    fn the_tests_of_the_decoder_have_no_line() {
        // Arrange: two tests without data, and one row.
        let p = parse("W 0\nW 4\nZ 0\nZ 1\nZ 2\nZ 3\nQ 4: 5:\nO 0\n");
        let source = rows("f site.require src/Main.lean:2:2 f\n");
        let checks = checks(&p);

        // Act and Assert
        assert_eq!(row(&p.graph, &checks, 0, &source, true, false), Found::Nowhere);
        assert_eq!(at(&row(&p.graph, &checks, 1, &source, true, false)), ["src/Main.lean:2:2"]);
        // Without a decoder one of the two is of the library.
        assert!(matches!(row(&p.graph, &checks, 0, &source, false, false), Found::Likely(_)));
    }

    fn data(hex: &str) -> String {
        format!("f says src/Main.lean:2:2 {hex}\nf site.raise src/Main.lean:2:2 f\nf site.raise src/Main.lean:3:2 f\n")
    }

    #[test]
    fn bytes_that_the_text_gives_name_their_line() {
        // Arrange: the order is not that of the source.
        let p = parse("W 0\nW 4\nZ 0\nZ 1\nZ 2\nZ 3\nQ 4:0102 5:07\nO 0\n");
        let source = rows(&data("07"));

        // Act and Assert
        assert_eq!(at(&row(&p.graph, &checks(&p), 1, &source, false, false)), ["src/Main.lean:2:2"]);
        assert_eq!(at(&row(&p.graph, &checks(&p), 0, &source, false, false)), ["src/Main.lean:3:2"]);
    }

    #[test]
    fn an_error_by_number_is_known_by_its_selector() {
        let p = parse("W 0\nZ 0\nZ 1\nQ 2:12345678\nO 0\n");
        let source = rows("f site.raise src/Main.lean:3:2 f\nf error src/Main.lean:3 305419896\n");
        assert_eq!(at(&row(&p.graph, &checks(&p), 0, &source, false, false)), ["src/Main.lean:3"]);
    }

    #[test]
    fn a_throw_without_bytes_is_a_requirement_without_data() {
        assert_eq!(rows(&data("-"))[0].kind(), Some(Kind::Empty));
    }

    #[test]
    fn one_line_on_two_paths_is_not_told_by_the_order() {
        // Arrange: where word 0 is set word 1 has to be, and else word 2 and
        // word 1. Three lines, of which one was folded away.
        let p = parse("W 0\nW 4\nW 24\nU 1\nT 0 1 3\nT 0 3 2\nT 0 3 1\nQ 4: 5: 6:\nO 0\n");
        let text: String = (2..5).map(|i| format!("f site.require src/Main.lean:{i}:2 f\n")).collect();

        // Act
        let source = rows(&text);
        let found = row(&p.graph, &checks(&p), 2, &source, false, false);

        // Assert
        assert!(matches!(&found, Found::OneOf(rows) if rows.len() == 3), "{found:?}");
    }

    #[test]
    fn one_side_of_an_if_has_a_part_of_the_rows() {
        let p = parse("W 0\nW 4\nZ 0\nZ 1\nZ 2\nZ 3\nQ 4: 5:\nO 0\n");
        let source = rows("f site.require src/Main.lean:2:2 f\nf site.require src/Main.lean:3:2 f\n");
        assert_eq!(at(&row(&p.graph, &checks(&p), 0, &source, false, false)), ["src/Main.lean:2:2"]);
        assert!(matches!(row(&p.graph, &checks(&p), 0, &source, false, true), Found::OneOf(_)));
    }

    #[test]
    fn a_loop_that_is_a_branch_is_known_by_its_count() {
        // Arrange: a selector's test twice negated, a test of words, and
        // counts that are words.
        let p = parse("U e0\nW 0\nshrby 0 1\nU f34fc99f\nE 2 3\nZ 4\nZ 5\nW 4\nU 0\nT 4 7 8\nZ 7\nO 0\n");
        let sig = Signature::parse("total(uint256)(uint256)").unwrap();
        let routes = HashMap::from([(0xf34fc99f, ("total".to_string(), sig))]);

        // Act
        let found: Vec<_> = [4, 6, 7, 9, 10].into_iter().map(|n| branch(&p.graph, Some(n), &routes)).collect();

        // Assert
        assert_eq!(found, [Some(Branch::Method), Some(Branch::Method), None, None, Some(Branch::If)]);
        assert_eq!(branch(&p.graph, None, &routes), None);
    }

    #[test]
    fn a_line_loses_its_column_and_no_more() {
        assert_eq!(line("src/Main.lean:8:2"), "src/Main.lean:8");
        assert_eq!(line("src/Main.lean:8"), "src/Main.lean:8");
    }

    #[test]
    fn refused_calldata_is_told_by_its_first_fault() {
        // Arrange
        let sig = Signature::parse("f(uint256[],bool)(uint256)").unwrap();
        let data = |words: &[u64]| words.iter().flat_map(|&w| U256::from(w).to_be_bytes::<32>()).collect::<Vec<_>>();
        let why = |words: &[u64]| refused(&sig, &data(words)).unwrap_or_default();

        // Act and Assert
        assert_eq!(why(&[64, 1, 1, 9]), "");
        assert!(why(&[64]).contains("36 bytes, and the arguments take at least 68"), "{}", why(&[64]));
        assert!(why(&[33, 1, 1, 9]).contains("argument 1 (uint256[]) has the offset 33"), "{}", why(&[33, 1, 1, 9]));
        assert!(why(&[64, 1, 2, 9]).contains("has the length 2"), "{}", why(&[64, 1, 2, 9]));
        assert!(why(&[64, 2, 1, 9]).contains("argument 2 (bool) is 2"), "{}", why(&[64, 2, 1, 9]));
    }

    #[test]
    fn canonical_words_are_those_the_type_holds() {
        let ones = U256::MAX;
        for (ty, good, bad) in [
            ("uint8", U256::from(255), U256::from(256)),
            ("int8", ones - U256::from(127), U256::from(128)),
            ("address", ones >> 96, ones >> 95),
            ("bool", U256::from(1), U256::from(2)),
            ("bytes4", ones << 224, ones << 223),
        ] {
            assert!(canonical(ty, good) && !canonical(ty, bad), "{ty}");
        }
        assert!(canonical("uint256", ones) && canonical("int256", ones) && canonical("bytes32", ones));
    }
}

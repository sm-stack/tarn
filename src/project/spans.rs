//! Debug metadata only. Unit 0 is the entry, unit b+1 is body b.
//! Lean records syntax in evaluation order within each declaration and
//! loop. Match by operation within that scope, before sharing or rewriting.
use super::*;
use tarn::graph::{FGraph, FNode, Parsed};
use tarn::site;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::fmt::Write;

struct Site {
    unit: usize,
    node: usize,
    kind: &'static str,
    line: String,
}

fn kind(n: &FNode) -> &'static str {
    use FNode::*;
    match n {
        AGet(..) => "aget",
        ASet(..) => "aset",
        ANew(..) => "anew",
        WAdd(..) => "wadd",
        WMul(..) => "wmul",
        WSub(..) => "wsub",
        WDiv(..) => "wdiv",
        WMod(..) => "wmod",
        Lt(..) => "lt",
        Eq(..) => "eq",
        WLoop(..) | ALoop(..) | Loop(..) => "loop",
        _ => "",
    }
}

fn graph(p: &Parsed, unit: usize) -> &FGraph {
    if unit == 0 {
        &p.graph
    } else {
        &p.bodies[unit - 1].graph
    }
}

struct Source {
    sites: Vec<Site>,
    entry: String,
    result: String,
    bodies: Vec<String>,
    /// The function each unit belongs to, and whether it is a loop of it.
    frames: Vec<(String, bool)>,
    metadata: String,
    graph: Parsed,
}

pub(super) fn wrapper(text: &str) -> Option<&str> {
    text.lines().next()?.strip_suffix(" wrapper")
}

type Rows<'a> = HashMap<&'a str, Vec<(&'a str, &'a str, &'a str)>>;

fn trace_rows<'a>(
    raw: &Rows<'a>,
    frames: &[&str],
    scope: &'a str,
    kind: &str,
    nested: bool,
) -> Vec<(&'a str, &'a str)> {
    let mut found = vec![];
    let mut todo = vec![(scope, 0)];
    while let Some((name, i)) = todo.pop() {
        let Some(&(op, line, child)) = raw.get(name).and_then(|rs| rs.get(i)) else {
            continue;
        };
        todo.push((name, i + 1));
        if op == kind {
            found.push((line, child));
        }
        if (op == "apply" || (nested && op == "loop"))
            && !frames.contains(&child)
            && !todo.iter().any(|&(n, _)| n == child)
        {
            todo.push((child, 0));
        }
    }
    found
}

// A located refusal already has the user file and call path. Keep
// Lake's full output for unrelated or multiple errors.
pub(super) fn located_refusal(log: &str) -> Option<String> {
    let (before, message) = log.split_once(": While reading ")?;
    let (_, header) = before.split_once("\nerror: ")?;
    let (message, _) = message
        .split_once("\nerror: Lean exited")
        .or_else(|| message.split_once("\nSome required targets logged failures:"))?;
    if header.contains('\n') || message.contains("\nerror: ") {
        return None;
    }
    Some(format!("While reading {message}"))
}

// A reader refusal predates the graph. Resolve its occurrence against
// parsed syntax, following inlined helpers and entering loop bodies.
pub(super) fn reader_diagnostic(text: &str, entry: &str, log: &str) -> Option<String> {
    let (_, tail) = log.split_once("[tarn-site ")?;
    let (tag, _) = tail.split_once(']')?;
    let fields: Vec<_> = tag.split_whitespace().collect();
    let [scope, kind, index] = fields[..] else {
        return None;
    };
    let mut raw = Rows::new();
    for row in text.lines() {
        let fields: Vec<_> = row.split_whitespace().collect();
        if let [name, op, line, child] = fields[..] {
            raw.entry(name).or_default().push((op, line, child));
        }
    }
    let names = log
        .split_once("[tarn-frames ")
        .and_then(|(_, s)| s.split_once(']'))
        .map_or("", |p| p.0);
    let frames: Vec<_> = names
        .split_whitespace()
        .map(|s| s.trim_end_matches(".counted"))
        .collect();
    let unique = matches!(index, "unique" | "local");
    let root = if index == "unique" {
        scope
    } else if scope == "entry" {
        wrapper(text).unwrap_or(entry)
    } else {
        *frames.get(scope.strip_prefix("frame")?.parse::<usize>().ok()?)?
    };
    let marker = format!("[tarn-site {tag}]");
    let clean = log.replace(&format!(" [tarn-frames {names}]"), "");
    let sites = trace_rows(&raw, &frames, root, &format!("site.{kind}"), true);
    let site = if unique {
        let mut local = sites
            .iter()
            .copied()
            .filter(|&(_, decl)| index == "local" || decl == root);
        local.next().filter(|_| local.next().is_none())
    } else {
        sites.get(index.parse::<usize>().ok()?).copied()
    };
    let (line, label) = if let Some((pos, decl)) = site {
        (pos.rsplit_once(':')?.0, format!("{pos} in {decl}"))
    } else if unique {
        // Several matches, or a macro with no concrete token. Keep the
        // declaration range reported by the reader.
        return Some(clean.replace(&format!("{marker} "), ""));
    } else {
        let matches = trace_rows(&raw, &frames, root, kind, true);
        let Some(&(line, _)) = matches.get(index.parse::<usize>().ok()?) else {
            return Some(clean.replace(&format!("{marker} "), ""));
        };
        (line, line.to_owned())
    };
    let snippet = diag::snippet(Path::new(".."), line);
    let at = match snippet {
        Some(code) => format!("{label} (`{code}`)"),
        None => label,
    };
    Some(clean.replace(&marker, &format!("{at}:")))
}

/// The function that each body of `p` is, and `-` for a loop.
pub(super) fn frames(module: &str, p: &Parsed) -> Result<Vec<String>> {
    let names = fs::read_to_string(format!("{module}.frames"))?;
    let mut frames: Vec<_> = names.lines().map(|s| s.trim_end_matches(".counted")).collect();
    // The list of an array kernel leaves out its loops, which have bodies.
    if frames.len() != p.bodies.len() {
        frames = split::array_names(p, &frames);
    }
    Ok(frames.into_iter().map(str::to_owned).collect())
}

fn locations(module: &str, entry: &str, columns: bool) -> Result<Source> {
    let text = fs::read_to_string(format!("{module}.source"))?;
    let p = crate::read_graph(&format!("{module}.graph"));
    let names = frames(module, &p)?;
    let mut raw = HashMap::<_, Vec<_>>::new();
    let mut metadata = String::new();
    let frames: Vec<_> = names.iter().map(String::as_str).collect();
    for (body, name) in frames.iter().enumerate().filter(|(_, name)| **name != "-") {
        writeln!(metadata, "frame {body} {name}")?;
    }
    let mut site = None;
    for row in text.lines() {
        let fields: Vec<_> = row.split_whitespace().collect();
        if let [scope, op, line, nested] = fields[..] {
            // PreludeSpans emits a diagnostic site immediately before its
            // matching profile row. Preserve line-only profile formatting.
            let line = match site.take() {
                Some((name, kind, at)) if columns && (scope, op) == (name, kind) => at,
                _ => line,
            };
            site = op.strip_prefix("site.").map(|kind| (scope, kind, line));
            raw.entry(scope).or_default().push((op, line, nested));
            if op == "def" && nested == "frame" {
                writeln!(metadata, "helper {scope} {line}")?;
            }
            if op == "error" {
                let code: ruint::aliases::U256 = nested.parse()?;
                writeln!(metadata, "error {:08x} {line}", code.as_limbs()[0] as u32)?;
            }
        }
    }
    // Follow applications that the reader wrote into this scope. A kept
    // frame gets its own unit below. Limit recursion to acyclic call paths.
    let rows = |scope, kind| trace_rows(&raw, &frames, scope, kind, false);
    let public = entry;
    let entry = wrapper(&text).unwrap_or(entry);
    let start = rows(entry, "def").first().map_or("src/Main.lean", |r| r.0);
    let result = rows(entry, "return").last().map_or(start, |r| r.0);
    let mut work = vec![(0, entry, start, (public.to_owned(), false))];
    let mut sites = Vec::new();
    let mut bodies = vec![String::new(); p.bodies.len() + 1];
    let mut owners = vec![(public.to_owned(), false); p.bodies.len() + 1];
    while let Some((unit, scope, base, owner)) = work.pop() {
        if !bodies[unit].is_empty() {
            continue;
        }
        bodies[unit] = base.into();
        owners[unit] = owner;
        let g = graph(&p, unit);
        let mut loops = rows(scope, "loop").into_iter();
        let mut headers = Vec::new();
        for lp in &g.loops {
            let body = lp.body as usize;
            let (line, child) = if lp.count.is_some() {
                loops.next().unwrap_or((base, ""))
            } else {
                let name = frames.get(body).copied().unwrap_or("");
                (rows(name, "def").first().map_or(base, |r| r.0), name)
            };
            if lp.count.is_some() {
                writeln!(metadata, "turn {body} {line}")?;
            }
            headers.push((line, lp.count.is_some()));
            let owner = if lp.count.is_some() {
                (owners[unit].0.clone(), true)
            } else {
                (child.to_owned(), false)
            };
            work.push((body + 1, child, line, owner));
        }
        let mut counts = HashMap::new();
        for n in &g.nodes {
            *counts.entry(kind(n)).or_insert(0) += 1usize;
        }
        let mut index = HashMap::new();
        for (node, n) in g.nodes.iter().enumerate() {
            let mut op = kind(n);
            if op.is_empty() {
                continue;
            }
            let line = match n {
                FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
                    let (line, counted) = headers[*l as usize];
                    if !counted {
                        op = "call";
                    }
                    line
                }
                _ => {
                    let matches = rows(scope, op);
                    // Macros and inlining can change multiplicity. Do not
                    // attribute a synthesized operation to a different line.
                    if matches.len() != counts[op] {
                        continue;
                    }
                    let i = index.entry(op).or_insert(0usize);
                    *i += 1;
                    matches[*i - 1].0
                }
            };
            sites.push(Site {
                unit,
                node,
                kind: op,
                line: line.into(),
            });
        }
    }
    Ok(Source {
        sites,
        entry: start.into(),
        result: result.into(),
        metadata,
        bodies,
        frames: owners,
        graph: p,
    })
}

/// What a site of `kind` is to a reader.
fn label(kind: &str) -> &str {
    match kind {
        "aget" => "array read",
        "aset" => "array write",
        "anew" => "array allocation",
        "wadd" => "addition",
        "wmul" => "multiplication",
        "wsub" => "subtraction",
        "wdiv" => "division",
        "wmod" => "remainder",
        "lt" | "eq" => "comparison",
        "loop" => "loop",
        "call" => "call",
        other => other,
    }
}

/// Resolves every `TARN_SITE` of an error (`tarn::site`): the unit to its
/// frame, the node to its line and column.
struct Places {
    source: Source,
    /// How a generator in Lean numbers units and nodes, which read the
    /// witness beside the code. Without it they are the graph's own.
    witness: Option<Witness>,
}

struct Witness {
    /// The body of each linked number, for a kernel without arrays.
    linked: Option<Vec<usize>>,
    /// Where each node of the source went: rewritten, then shared.
    moved: HashMap<Id, usize>,
    /// The first byte of each frame, and its body.
    starts: Vec<(usize, usize)>,
}

impl Witness {
    fn load(base: &Path, source: &Source) -> Self {
        let read = |ext| fs::read_to_string(base.with_extension(ext)).unwrap_or_default();
        let facts = read("facts");
        let linked = (!base.with_extension("low").exists()).then(|| {
            facts.lines().filter_map(|s| s.strip_prefix("B ")?.trim().parse().ok()).collect::<Vec<usize>>()
        });
        let (rewrite, shared) = (site::moves(&read("rewrite"), "MAP"), site::moves(&facts, "M"));
        let units = 0..=source.graph.bodies.len();
        let moved = units.flat_map(|u| (0..graph(&source.graph, u).nodes.len()).map(move |n| (u, n)))
            .filter_map(|(u, n)| {
                let copied = rewrite.get(&(u, n)).copied().unwrap_or(n);
                Some(((u, n), *shared.get(&(u, copied))?))
            })
            .collect();
        let mut starts: Vec<_> = read("plan").lines()
            .filter_map(|s| {
                let mut row = s.strip_prefix("FN ")?.split_whitespace();
                let id: usize = row.next()?.parse().ok()?;
                let body = linked.as_ref().map_or(Some(id), |all| all.get(id).copied())?;
                Some((row.next()?.parse().ok()?, body))
            })
            .collect();
        starts.sort_unstable();
        Self { linked, moved, starts }
    }

    /// The same place, with the numbers of the exported graph.
    fn source(&self, at: site::Site) -> site::Site {
        let unit = match at.unit {
            None => at.pc.map(|pc| {
                self.starts.iter().rev().find(|(start, _)| *start <= pc).map_or(0, |(_, body)| body + 1)
            }),
            Some(0) => Some(0),
            Some(u) => match &self.linked {
                Some(all) => all.get(u - 1).map(|body| body + 1),
                None => Some(u),
            },
        };
        let node = unit.zip(at.node).and_then(|(unit, node)| site::origin(&self.moved, unit, node));
        site::Site { unit, node, pc: at.pc }
    }
}

impl Places {
    fn load(module: &str, entry: &str, base: Option<&Path>) -> Result<Self> {
        let source = locations(module, entry, true)?;
        let witness = base.map(|base| Witness::load(base, &source));
        Ok(Self { source, witness })
    }

    /// The line, the frame, and what stands there.
    fn find(&self, at: site::Site) -> Option<(&str, &str, String)> {
        let at = self.witness.as_ref().map_or(at, |w| w.source(at));
        let unit = at.unit?;
        let src = &self.source;
        let base = src.bodies.get(unit).filter(|line| !line.is_empty())?;
        let (frame, counted) = src.frames.get(unit)?;
        let site = |node| src.sites.iter().find(|s| (s.unit, s.node) == (unit, node));
        let mut found = at.node.and_then(site).map(|s| (s.line.as_str(), label(s.kind).to_owned()));
        // A value without a site of its own is named by what reads it first.
        if let (None, Some(node)) = (&found, at.node) {
            let nodes = &graph(&src.graph, unit).nodes;
            let mut from = std::collections::HashSet::from([node as u32]);
            for (id, op) in nodes.iter().enumerate().skip(node + 1) {
                if op.reads().iter().any(|x| from.contains(x)) {
                    from.insert(id as u32);
                    if let Some(s) = site(id) {
                        found = Some((&s.line, format!("operand of the {}", label(s.kind))));
                        break;
                    }
                }
            }
        }
        // The reader makes a loop of some choices, and it has no line.
        let whole = src.frames.iter().position(|f| !f.1 && f.0 == *frame);
        let body = match (counted, whole.is_some_and(|unit| src.bodies[unit] == *base)) {
            (false, _) => "",
            (true, false) => "loop",
            (true, true) => "loop that the reader made",
        };
        let (line, what) = found.unwrap_or((base, body.into()));
        let what = match (what.is_empty(), diag::snippet(Path::new(".."), line).filter(|code| !code.is_empty())) {
            (true, _) => what,
            (_, Some(code)) => format!(" ({what} in `{code}`)"),
            (_, None) => format!(" ({what})"),
        };
        Some((line, frame, what))
    }

    fn name(&self, at: site::Site) -> String {
        match self.find(at) {
            Some((line, frame, what)) => format!("{line} in {frame}{what}"),
            None => site::plain(&at.to_string()),
        }
    }

    fn resolve(&self, text: &str) -> String {
        site::replace(text, |at| self.name(at))
    }
}

/// The frame that holds a byte of the runtime whose witness is at `base`.
pub(super) fn frame_at(base: &Path, entry: &str, pc: usize) -> Option<String> {
    let module = ExportPlan::load(base).map_or("Export", |plan| plan.module());
    let places = Places::load(module, entry, Some(base)).ok()?;
    let (line, frame, _) = places.find(site::Site::pc(pc))?;
    Some(format!("{frame} ({line})"))
}

/// How many accesses of the published `.spans` a mask guards, by the frame
/// that has them: "" is the entry.
pub(super) fn masked(text: &str, module: &str, entry: &str) -> std::collections::BTreeMap<String, usize> {
    let owners = locations(module, entry, false).map(|src| src.frames).unwrap_or_default();
    let mut seen = std::collections::BTreeSet::new();
    let mut found = std::collections::BTreeMap::new();
    for line in text.lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        if let [unit, _, "aget" | "aset", _, node, "guard"] = fields[..] {
            if seen.insert((unit, node)) {
                let owner = unit.parse::<usize>().ok().and_then(|u| owners.get(u));
                let name = owner.filter(|o| o.0 != entry).map_or("", |o| &o.0);
                *found.entry(name.to_owned()).or_default() += 1;
            }
        }
    }
    found
}

/// `text` with its places resolved in the sources of `module`. `base` is the
/// path of the witness that a generator read, for what comes from one.
pub(super) fn resolve(module: &str, entry: &str, base: Option<&Path>, text: &str) -> String {
    if !site::marked(text) {
        return text.to_owned();
    }
    if env::var_os("TARN_BUILD_TRACE").is_some() {
        eprintln!("{text}");
    }
    match Places::load(module, entry, base) {
        Ok(places) => optimize::reword(text, |why| site::brief(&places.resolve(why))),
        Err(_) => optimize::reword(text, |why| site::brief(&site::plain(why))),
    }
}

pub(super) fn diagnostic(module: &str, entry: &str, error: &str) -> String {
    if diag::source_location(error).is_some() {
        return site::plain(error);
    }
    match Places::load(module, entry, None) {
        Ok(places) => described(&places, entry, error),
        Err(_) => site::plain(error),
    }
}

fn described(places: &Places, entry: &str, error: &str) -> String {
    let detail = error
        .lines()
        .find_map(|s| {
            s.split_once("not laid out: ")
                .or_else(|| s.split_once("not emitted: "))
                .map(|(_, reason)| reason)
        })
        .unwrap_or(error.trim());
    let src = &places.source;
    let found = site::first(detail).and_then(|at| places.find(at));
    let (mut line, frame, what) = found.clone().unwrap_or((&src.entry, entry, String::new()));
    let detail = &match site::first(detail) {
        // The heading says where the first of them is.
        Some(at) if found.is_some() => places.resolve(&detail.replacen(&format!("{at}: "), "", 1)),
        _ => places.resolve(detail),
    };
    let (why, hint) = if error.contains("exceeds EIP-170") {
        (
            "The runtime exceeds the EIP-170 size limit.",
            "Try `tarn build --runs 0` to favor smaller code or split the contract.",
        )
    } else if error.contains("below 2^32") {
        (
            "Cannot prove the array length is below 2^32.",
            "Add `require! n < 4294967296` before allocation, or use a smaller application limit.",
        )
    } else if error.contains("written in place") || error.contains("another of its state") {
        (
            "This array is still used after an in-place update.",
            "Read the old value before set! and carry only the updated array through the loop.",
        )
    } else if error.contains("not the number 0") {
        (
            "This allocation needs zero-initialized memory.",
            "Open Tarn.Prelude and use `Array.fill n value` for a nonzero fill.",
        )
    } else if error.contains("stack window") {
        ("Too many inputs to a precompile.", diag::STACK_HINT)
    } else if error.contains(crate::PAST_LIMIT) {
        ("No layout was found within the work limit.", diag::LIMIT_HINT)
    } else if error.contains("stack arrangement")
        || error.contains("swaps and pops")
        || error.contains("stack layout")
        || error.contains("spill budget")
        || error.contains("EVM stack")
        || error.contains("outputs on the stack")
    {
        // A stack search position is a scheduled instruction, not an IR
        // node. Point at the result being laid out, not a guessed node.
        if found.is_none() {
            line = &src.result;
        }
        (
            "Cannot arrange the live values on the EVM stack for this result.",
            diag::STACK_HINT,
        )
    } else if error.contains("no test of its index") {
        (
            "Cannot establish the array index bound on this path.",
            "Move `require! i < n` before the access or iterate over [0:n].",
        )
    } else {
        return format!("{line}: cannot lay out {entry}\n{detail}");
    };
    format!("{line} in {frame}{what}: {why}\n  {detail}\n  How to fix: {hint}")
}

// Later stages may have only the published spans, whose nodes are those of
// the exported graph.
fn saved_site<'a>(text: &'a str, error: &str) -> Option<&'a str> {
    let rows = || text.lines().map(|line| line.split_whitespace().collect::<Vec<_>>());
    let at = site::first(error);
    let unit = at.and_then(|at| at.unit);
    if let Some((unit, node)) = unit.zip(at.and_then(|at| at.node)) {
        let (unit, node) = (unit.to_string(), node.to_string());
        if let Some(row) = rows().find(|r| r.len() > 3 && r[0] == unit && r[1] == node) {
            return Some(row[3]);
        }
    }
    if let Some(body) = unit.and_then(|u| u.checked_sub(1)).map(|b| b.to_string()) {
        let row = |tag: &str, key: &str| rows().find(|r| r.len() > 2 && r[0] == tag && r[1] == key).map(|r| r[2]);
        let helper = || row("frame", &body).and_then(|name| row("helper", name));
        if let Some(line) = row("turn", &body).or_else(helper) {
            return Some(line);
        }
    }
    text.lines().find_map(|s| s.strip_prefix("entry "))
}

pub(super) fn saved(p: &Project, dir: &str, error: &str) -> Option<String> {
    let base = Path::new(dir).join(&p.name);
    let text = fs::read_to_string(base.with_extension("spans")).ok()?;
    let code = bytes(fs::read_to_string(base.with_extension("hex")).ok()?.trim()).ok()?;
    if text.lines().next()? != fingerprint(&p.entry, &code).ok()? {
        return None;
    }
    diag::source_location(saved_site(&text, error)?).map(str::to_owned)
}

// Carry source positions through the proof's MAP (rewrite), M (sharing)
// and A (memory lowering) witnesses. Never infer guards from syntax.
type Id = (usize, usize);

// The lowerer guards an MLOAD by multiplying its address by a flag.
// Follow the actual address, since sharing can reuse the comparison for
// a different array version. A guarded ROM lookup carries its own flag.
fn guarded_reads(ir: &str) -> std::collections::HashSet<Id> {
    let mut guarded = std::collections::HashSet::new();
    let mut products = Vec::new();
    let (mut unit, mut body) = (0, 0);
    for line in ir.lines() {
        let mut fields = line.split_whitespace();
        match fields.next() {
            Some("B") => {
                body += 1;
                unit = body;
                products.clear();
            }
            Some("N") => {
                unit = 0;
                products.clear();
            }
            Some("P" | "Q" | "stop" | "AN" | "O") | None => (),
            Some(op) => {
                let masked = match op {
                    "mload" => fields
                        .next()
                        .and_then(|s| s.parse::<usize>().ok())
                        .and_then(|i| products.get(i))
                        .copied()
                        .unwrap_or(false),
                    "rom" => fields.last() == Some("1"),
                    _ => false,
                };
                if masked {
                    guarded.insert((unit, products.len()));
                }
                products.push(op == "wmul");
            }
        }
    }
    guarded
}

fn lowered(facts: &str, low: &Parsed, ir: &str) -> HashMap<Id, (usize, bool)> {
    let mut result = HashMap::new();
    let guarded = guarded_reads(ir);
    for line in facts.lines() {
        let mut f = line.split_whitespace();
        let (
            Some("A"),
            Some(unit),
            Some(at),
            Some(op @ ("read" | "store" | "put" | "is")),
            Some(n),
        ) = (f.next(), f.next(), f.next(), f.next(), f.next())
        else {
            continue;
        };
        let (Ok(u), Ok(at), Ok(n)) = (unit.parse(), at.parse(), n.parse::<usize>()) else {
            continue;
        };
        let nodes = &graph(low, u).nodes;
        if let (Some(FNode::AIte(_, x, y)), "store") = (nodes.get(n), op) {
            for j in [*x, *y] {
                if matches!(nodes[j as usize], FNode::ASet(..)) {
                    result.insert((u, j as usize), (at, true));
                }
            }
        }
        result.insert((u, n), (at, op == "store" || guarded.contains(&(u, at))));
    }
    result
}

// Scalar proofs have direct "IR is source" facts, scoped by B and N.
fn scalar(facts: &str) -> HashMap<Id, (usize, bool)> {
    let mut result = HashMap::new();
    let mut unit = 0;
    for line in facts.lines() {
        let mut f = line.split_whitespace();
        match (f.next(), f.next(), f.next()) {
            (Some("B"), Some(body), _) => unit = body.parse::<usize>().map_or(0, |b| b + 1),
            (Some("N"), _, _) => unit = 0,
            (Some(at), Some("is"), Some(n)) => {
                if let (Ok(at), Ok(n)) = (at.parse(), n.parse()) {
                    result.insert((unit, n), (at, false));
                }
            }
            _ => (),
        }
    }
    result
}

pub(super) fn fingerprint(entry: &str, code: &[u8]) -> Result<String> {
    let mut hash = Sha256::new();
    hash.update(entry);
    for file in sources()? {
        hash.update(Sha256::digest(file.as_os_str().as_encoded_bytes()));
        hash.update(Sha256::digest(fs::read(file)?));
    }
    hash.update(code);
    Ok(format!("{:x}", hash.finalize()))
}

pub(super) fn save(dst: &Path, module: &str, entry: &str, code: &[u8]) -> Result<()> {
    let src = locations(module, entry, false)?;
    let facts = fs::read_to_string(dst.with_extension("facts"))?;
    let rewrite = site::moves(
        &fs::read_to_string(dst.with_extension("rewrite")).unwrap_or_default(),
        "MAP",
    );
    let shared = site::moves(&facts, "M");
    let arrays = dst.with_extension("low").exists();
    let ir_nodes = if arrays {
        let low = crate::read_graph(dst.with_extension("low").to_str().unwrap());
        lowered(&facts, &low, &fs::read_to_string(dst.with_extension("ir"))?)
    } else {
        scalar(&facts)
    };
    let mut text = format!(
        "{}\nentry {}\n{}",
        fingerprint(entry, code)?,
        src.entry,
        src.metadata
    );
    for s in src.sites {
        let u = s.unit;
        let node = rewrite.get(&(u, s.node)).copied().unwrap_or(s.node);
        let kept = if arrays {
            shared.get(&(u, node)).copied()
        } else {
            Some(node)
        };
        let (ir, guard) = kept
            .and_then(|x| ir_nodes.get(&(u, x)))
            .map(|(i, g)| (i.to_string(), *g))
            .unwrap_or(("-".into(), false));
        writeln!(
            text,
            "{u} {} {} {} {ir} {}",
            s.node,
            s.kind,
            s.line,
            if guard { "guard" } else { "-" }
        )?;
    }
    write_new(dst.with_extension("spans"), text)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn saved_sites_resolve_markers_and_skip_schedule_positions() {
        let text = "key\nentry src/Main.lean:3\nturn 0 src/Helper.lean:7\n1 5 aget src/Helper.lean:8 1 guard\n1 9 aget src/Helper.lean:9:2 4 -\n";
        for msg in [
            "TARN_SITE unit=1 node=9 pc=?: no test of its index",
            "not emitted: TARN_SITE unit=1 node=9 pc=40: stack layout",
        ] {
            assert_eq!(saved_site(text, msg), Some("src/Helper.lean:9:2"));
        }
        assert_eq!(
            saved_site(text, "TARN_SITE unit=1 node=? pc=?: operation 9"),
            Some("src/Helper.lean:7")
        );
        assert_eq!(saved_site(text, "EIP-170"), Some("src/Main.lean:3"));
    }

    #[test]
    fn a_layout_past_its_limit_is_not_said_to_overflow_the_stack() {
        // Arrange
        let source = Source {
            sites: vec![],
            entry: "src/Main.lean:3".into(),
            result: "src/Main.lean:9".into(),
            bodies: vec![],
            frames: vec![],
            metadata: String::new(),
            graph: tarn::graph::parse("B\nWV 0\nN 0\n"),
        };
        let places = Places { source, witness: None };

        // Act
        let limit = described(&places, "f", &format!("{} 7 stack layouts and 3 sums of bounds", crate::PAST_LIMIT));
        let stack = described(&places, "f", "no clean stack layout before the loop");

        // Assert
        assert!(limit.starts_with("src/Main.lean:3 in f: No layout was found within the work limit."), "{limit}");
        assert!(limit.ends_with(diag::LIMIT_HINT) && !limit.contains(diag::STACK_HINT), "{limit}");
        assert!(stack.starts_with("src/Main.lean:9 in f") && stack.ends_with(diag::STACK_HINT), "{stack}");
    }

    #[test]
    fn located_refusals_accept_both_lake_footers_and_keep_multiple_errors() {
        for footer in [
            "error: Lean exited with code 1",
            "Some required targets logged failures:\n- DryRun\nerror: build failed",
        ] {
            let msg = "While reading contract at src/Main.lean:3:4\nAp.checked refused contract";
            let log = format!("trace: LEAN_PATH=...\nerror: DryRun.lean:20:0: {msg}\n{footer}");
            assert_eq!(located_refusal(&log).as_deref(), Some(msg));
            assert!(located_refusal(&log.replace(msg, &format!("{msg}\nerror: other"))).is_none());
        }
    }

    #[test]
    fn array_length_and_loop_refusals_keep_the_source_site() {
        let source = "contract site.anew src/Main.lean:6:11 contract\ncontract site.loop src/Main.lean:7:3 contract\n";
        for (kind, pos) in [("anew", "6:11"), ("loop", "7:3")] {
            let msg = format!("[tarn-site entry {kind} 0] missing bound");
            let detail = reader_diagnostic(source, "contract", &msg).unwrap();
            assert!(detail.starts_with(&format!("src/Main.lean:{pos} in contract")));
            assert!(detail.ends_with("missing bound"));
        }
    }

    #[test]
    fn reader_sites_follow_wrappers_and_skip_kept_helpers() {
        let source = "f.entry wrapper\nf.entry apply src/Main.lean:3 handler\n\
            handler apply src/Main.lean:5 kept\nkept loop src/Lib.lean:7 body\n\
            handler loop src/Main.lean:10 outer\nouter loop src/Main.lean:11 inner\n";
        for (site, expected) in [
            ("entry loop 0", "src/Main.lean:10"),
            ("entry loop 1", "src/Main.lean:11"),
            ("frame0 loop 0", "src/Lib.lean:7"),
        ] {
            let msg = format!("[tarn-site {site}] failed [tarn-frames kept.counted]");
            assert_eq!(
                reader_diagnostic(source, "f", &msg).unwrap(),
                format!("{expected}: failed")
            );
        }
    }

    #[test]
    fn ambiguous_arithmetic_keeps_the_declaration_location() {
        let source =
            "helper site.wadd src/Lib.lean:4:3 helper\nhelper site.wadd src/Lib.lean:5:3 helper\n";
        let msg =
            "While reading f → helper at src/Lib.lean:3:4\n[tarn-site helper wadd unique] failed";
        assert_eq!(
            reader_diagnostic(source, "f", msg).unwrap(),
            "While reading f → helper at src/Lib.lean:3:4\nfailed"
        );
    }

    #[test]
    fn array_arithmetic_uses_the_single_site_in_an_inlined_helper() {
        let source = "f apply src/Main.lean:3 helper\nhelper site.wmul src/Lib.lean:5:3 helper\n";
        let msg = "[tarn-site entry wmul local] unbounded Nat arithmetic";
        assert_eq!(
            reader_diagnostic(source, "f", msg).unwrap(),
            "src/Lib.lean:5:3 in helper: unbounded Nat arithmetic"
        );
        assert_eq!(
            reader_diagnostic("", "f", "[tarn-site entry anew 0] failed").unwrap(),
            "failed"
        );
    }

    #[test]
    fn refusals_use_access_body_and_result_locations() {
        let dir = tempfile::tempdir().unwrap();
        let module = dir.path().join("Export");
        fs::write(module.with_extension("frames"), "").unwrap();
        fs::write(
            module.with_extension("source"),
            "f def src/Main.lean:4 -\nf loop src/Main.lean:8 inner\ninner aget src/Main.lean:9 -\nf return src/Main.lean:12 -\n",
        )
        .unwrap();
        fs::write(
            module.with_extension("graph"),
            "B\nAV 0\nU 0\naget 0 1\nAN 0\nN 2\nU 2\nU 0\nanew 0 1\nXL 0 0 w 0 1 | 2\nO 3\n",
        )
        .unwrap();
        let explain = |why| diagnostic(module.to_str().unwrap(), "f", why);
        let alias = explain("not laid out: TARN_SITE unit=1 node=2 pc=?: a read reads an array after an entry of it was set: an array is written in place");
        assert!(
            alias.contains("src/Main.lean:9") && alias.contains("before set!"),
            "{alias}"
        );
        let stack =
            explain("not emitted: TARN_SITE unit=1 node=? pc=?: operation 25: no stack arrangement within reach");
        assert!(
            stack.contains("src/Main.lean:8")
                && stack.contains("spills segment values automatically")
                && stack.contains("operation 25"),
            "{stack}"
        );
        let result = explain("operation 25: no stack arrangement within reach");
        assert!(result.contains("src/Main.lean:12"), "{result}");
    }
}

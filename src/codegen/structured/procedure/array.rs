//! Cut a complete sequence of ordered updates out of a live fixed buffer.
//! The predecessor edge says where the call belongs. Value edges determine
//! which scalars cross it. A loop owns its turn, never its continuation.
use super::*;
use crate::graph::{Effect, Taker};
use Effect::{Back, Carry, Data, Enter, Head, Next, Open, Param, Peek, Put, Select, ZeroWords};

use super::unit::{project, scheduled_unit, Projection, Schedule};
use super::steps::{effect, spine, Step};

#[derive(Clone)]
pub(crate) struct ArrayBody {
    pub fill: u32,
    buffer: usize,
    pub skip: usize,
    pub steps: usize,
    pub base: usize,
    pub count: usize,
    pub args: Vec<u32>,
    pub(super) before: u32,
    pub(super) last: u32,
    pub(super) bypass: HashMap<u32, u32>,
    pub(super) removed: BTreeSet<u32>,
    child: Projection,
}

impl ArrayBody {
    pub(super) fn contains(&self, site: &steps::Site) -> bool {
        self.before < site.first && (site.last <= self.last || self.removed.contains(&site.first))
    }

    pub(super) fn extract(graph: &FGraph, steps: &[Step], c: &Candidate) -> Option<Self> {
        let Candidate {
            fill,
            start,
            end,
            skip,
            ..
        } = *c;
        let at = steps[fill].id;
        let FNode::Effect(ZeroWords, xs, _) = graph.nodes[at as usize] else {
            return None;
        };
        let [size, dst] = xs.words()[..] else {
            return None;
        };
        let FNode::Num(n) = graph.nodes[size as usize] else {
            return None;
        };
        let FNode::Num(b) = graph.nodes[dst as usize] else {
            return None;
        };
        let base = u16::try_from(b).ok()?;
        let count = u32::try_from(n).ok()? as usize;
        if count == 0 {
            return None;
        }
        let before = steps[start - 1].id;
        let last = steps[end - 1].id;
        let first = steps[start].id;
        let mut body = graph.clone();
        let mut exit = body.node(effect(Back, Some(last), &[]));
        let mut bypass = HashMap::new();
        for step in steps[start..end].iter().rev() {
            let Some(close) = step.close else { continue };
            let FNode::Effect(Select, args, _) = graph.nodes[close as usize] else {
                return None;
            };
            let [test, turn, rest] = args.words()[..] else {
                return None;
            };
            bypass.insert(close, *bypass.get(&rest).unwrap_or(&rest));
            exit = body.node(effect(Select, Some(step.id), &[test, turn, exit]));
        }
        // Detach only the predecessor. The very same node can also be a
        // value operand (for example the index after zero initialization).
        let FNode::Effect(_, _, prev) = &mut body.nodes[first as usize] else {
            return None;
        };
        if *prev != Some(before) {
            return None;
        }
        *prev = None;
        let mut used = BTreeSet::new();
        let mut args = BTreeSet::new();
        let mut todo = vec![exit];
        let mut writes = false;
        while let Some(i) = todo.pop() {
            if !used.insert(i) {
                continue;
            }
            let node = body.nodes[i as usize];
            match node {
                FNode::Effect(_, _, _) if i < first => {
                    args.insert(i);
                    continue;
                }
                FNode::Effect(Put, ..) => writes = true,
                FNode::Effect(
                    Head
                    | Next(_)
                    | Carry
                    | Select
                    | Data(_)
                    | Peek
                    | Back
                    | ZeroWords
                    | Effect::Over(Taker::Hash),
                    ..,
                ) => {}
                FNode::Effect(..) | FNode::Value => return None,
                _ => {}
            }
            todo.extend(node.reads());
        }
        // The fill returns the fixed word count. A nested allocation uses
        // it to compute its base. The local certificate substitutes that
        // same constant for the fill, so it is never a scalar parameter.
        let size_used = args.remove(&at);
        if !writes || args.len() > 15 {
            return None;
        }
        let args: Vec<_> = args.into_iter().collect();
        let mut local = FGraph::over(graph.modulus);
        let mut params = HashMap::new();
        let mut prior = None;
        for (j, &arg) in args.iter().enumerate() {
            let slot = local.node(effect(Param(j as u8), prior, &[]));
            params.insert(arg, slot);
            prior = Some(slot);
        }
        let open = local.node(effect(Open(base), prior, &[]));
        if size_used {
            params.insert(at, local.node(FNode::Num(n)));
        }
        let mut child = project(&body, exit, local, params, |_| true)?;
        let FNode::Effect(_, _, pred) = child.graph.nodes[open as usize + 1..]
            .iter_mut()
            .find(|n| matches!(n, FNode::Effect(..)))?
        else {
            return None;
        };
        *pred = Some(open);
        used.retain(|&id| id >= first && id != last && (id as usize) < graph.nodes.len());
        let length = |slice: &[Step]| {
            slice
                .iter()
                .filter(|s| !matches!(graph.nodes[s.id as usize], FNode::Effect(Carry, ..)))
                .count()
        };
        Some(Self {
            fill: at,
            buffer: local::buffer_index(graph, at)?,
            skip,
            steps: length(&steps[start..end]),
            base: base as usize,
            count,
            args,
            before,
            last,
            bypass,
            removed: used,
            child,
        })
    }
}

#[cfg(test)]
fn unit(projection: &Projection, opt: &Options) -> Result<Structured, LayoutError> {
    let order = Shared::first_use(&projection.graph, &[projection.output], &[], false, false);
    unit::prepare(projection, &HashMap::new(), &[], order.as_ref())?.emit(opt, true, false)
}

type Cost = (bool, u128, usize);

// Only schedule the winning cuts. The first-use, rematerializing trial
// was already emitted during the size search. Keep it on every tie.
fn cheaper(projection: &Projection, opt: &Options, previous: Cost) -> Option<Structured> {
    let order = Shared::first_use(&projection.graph, &[projection.output], &[], false, false);
    // Intern each ordered tree before the workers snapshot their Parts.
    let prepare = |order: Option<&Shared>| {
        let s = unit::prepare(projection, &HashMap::new(), &[], order).ok()?;
        s.analysis.tree.get_or_init(|| variants::ordered_tree(s.analysis.low())).as_ref().ok()?;
        Some(s)
    };
    let first = prepare(order.as_ref())?;
    let graph = order.as_ref().and_then(|_| prepare(None));
    let mut trials = vec![(&first, false, true)];
    if let Some(g) = &graph { trials.extend([(g, true, false), (g, false, true)]); }
    // Leave use counting to the emitter. A second Builder here would
    // allocate graph-sized tables just to check eligibility.
    let wide = |s: &Schedule| !opt.bare && s.analysis.low().ops.iter().any(|op|
        matches!(op, LOp::Num(c) | LOp::Const(c) if c.byte_len() >= 8));
    for s in std::iter::once(&first).chain(graph.as_ref()) {
        if wide(s) { trials.push((s, true, true)); }
    }
    // Hoisting can increase head pressure, so compare it after the
    // existing orders and only on the winning cuts. Keep earlier ties.
    let steady = projection.graph.nodes.iter().any(|n| matches!(n, FNode::Effect(Head, ..)))
        .then(|| Shared::first_use(&projection.graph, &[projection.output], &[], false, true))
        .flatten()
        .filter(|s| s.graph.nodes != projection.graph.nodes &&
            order.as_ref().is_none_or(|o| s.graph.nodes != o.graph.nodes))
        .and_then(|s| prepare(Some(&s)));
    if let Some(s) = &steady {
        trials.extend([(s, true, false), (s, false, true)]);
        if wide(s) { trials.push((s, true, true)); }
    }
    let results = first.analysis.ordered_trials(&trials, Analysis::workers(), |&(s, remat, pin)| {
        let frame = s.emit(opt, remat, pin).ok()?;
        Some((frame.hot_cost(opt), frame))
    });
    let winner = results.into_iter().flatten().min_by_key(|r| r.0).filter(|r| r.0 < previous);
    if std::env::var_os("TARN_TIME").is_some() {
        let kept = winner.as_ref().map_or(previous, |r| r.0);
        println!("  [array] {} schedules, hot cost {} -> {}", trials.len() + 1, previous.1, kept.1);
    }
    winner.map(|r| r.1)
}

// Only the caller has a rewrite certificate. Child witnesses are made
// from source intervals, so extract them before mapping their boundaries.
// The loop hints and placement records also use original source IDs.
#[derive(Clone, Copy)]
struct Caller<'a> {
    graph: &'a FGraph,
    root: u32,
    map: Option<&'a [u32]>,
}

fn caller(view: Caller<'_>, calls: &[&ArrayBody]) -> Option<Projection> {
    let Caller { graph, root, map } = view;
    let moved = |id: u32| map.map_or(id, |m| m[id as usize]);
    let mut parent = graph.clone();
    let mut bypass = HashMap::new();
    let mut removed = BTreeSet::new();
    for c in calls.iter().rev() {
        for (&close, &rest) in &c.bypass {
            let rest = moved(rest);
            bypass.insert(moved(close), *bypass.get(&rest).unwrap_or(&rest));
        }
        removed.extend(c.removed.iter().copied().map(moved));
        let args: Vec<_> = c.args.iter().copied().map(moved).collect();
        parent.nodes[moved(c.last) as usize] = effect(Enter, Some(moved(c.before)), &args);
    }
    let replace = |x| *bypass.get(&x).unwrap_or(&x);
    for node in &mut parent.nodes {
        *node = node.reading(replace);
    }
    let mut pair = project(
        &parent,
        replace(root),
        FGraph::over(graph.modulus),
        HashMap::new(),
        |i| !removed.contains(&i),
    )?;
    if let Some(map) = map {
        // Map original word sites and loop inputs through both projections.
        pair.ids = map.iter().enumerate().filter_map(|(i,x)| Some((i as u32, *pair.ids.get(x)?))).collect();
        pair.carries = pair.ids.iter().filter_map(|(&i,&x)| {
            matches!(pair.graph.nodes[x as usize], FNode::Effect(Carry, ..)).then_some((i,x))
        }).collect();
    }
    for n in &pair.graph.nodes {
        let inputs = if let FNode::Effect(_, args, _) = n {
            args.words()
        } else {
            n.reads()
        };
        if inputs
            .iter()
            .any(|&i| matches!(pair.graph.nodes[i as usize], FNode::Effect(Enter, ..)))
        {
            return None;
        }
    }
    Some(pair)
}

// Compile a candidate once. A valid child can still be needed when
// the remaining caller is too large even to encode its jump targets.
pub(super) struct Compiled {
    cost: Cost,
    pub(super) body: ArrayBody,
    pub(super) child: RemoteProcedure,
    pub(super) gas: u64,
    work: u128,
    pub(super) wide: usize,
    // An oversized child may fit with only a fraction of the calls
    // made by the minimum-size layout. Both have the same boundary.
    cheaper: Option<(RemoteProcedure, u128)>,
}

// Cuts belong to the top-level spine. Each runs once, including its
// own weighted turns. Keep that work out of the shared u32 stub cost.
pub(super) fn charge_children(caller: &mut Structured, calls: &[&Compiled]) {
    for call in calls {
        caller.gas = caller.gas.saturating_add(call.gas);
        caller.child_gas = caller.child_gas.saturating_add(call.gas);
    }
}

impl ArrayBody {
    pub(super) fn closed(&self, graph: &FGraph, root: u32) -> bool {
        caller(Caller { graph, root, map: None }, &[self]).is_some()
    }

    /// Upper bound on the caller data removed with this interval.
    /// Count a table at most once within the cut, even inside loops.
    pub(super) fn table_bytes(&self) -> usize {
        let graph = &self.child.graph;
        let mut seen = BTreeSet::new();
        let mut bytes = 0;
        for node in &graph.nodes {
            if let FNode::Effect(Data(id), ..) = node {
                if seen.insert(*id) {
                    let words = &graph.tables[*id as usize];
                    bytes += words.len() * rom_width(words);
                }
            }
        }
        bytes
    }

    #[cfg(test)]
    fn compile(self, opt: &Options) -> Result<Compiled, LayoutError> {
        self.compile_with(opt, &[])
    }

    pub(super) fn compile_with(self, opt: &Options, rows: &[WordSite]) -> Result<Compiled, LayoutError> {
        let mut scratch = None;
        let frame = scheduled_unit(&self.child, opt, rows, &mut scratch);
        // The extracted child has one artificial Open at ordinal zero.
        let buffer = self.buffer;
        frame.and_then(|unit| self.wrap(opt, unit))
            .map_err(|e| scratch.unwrap_or(e).remap_buffer(|k| (k == 0).then_some(buffer)))
    }

    fn wrap(self, opt: &Options, unit: Unit) -> Result<Compiled, LayoutError> {
        let make = |frame: &Structured, sites: &[_]| {
            let child =
                RemoteProcedure::region(frame, sites, self.base, self.count, self.args.len())?;
            if child.code.len() > opt.witness_limit {
                return Err("array child exceeds limit".to_string());
            }
            Ok(child)
        };
        let mut built = unit.built;
        let cost = built.hot_cost(opt);
        let wide = built.code.len();
        let gas = built.deployment_gas();
        if let Ok(child) = make(&built, &unit.sites) {
            return Ok(Compiled { cost, body: self, child, gas, work: 0, wide, cheaper: None });
        }
        let mut small = built.clone();
        let (sites, work) = small.share_returning(&unit.sites, opt, None)?;
        let child = make(&small, &sites)?;
        // Relocating calldata offsets can widen instructions. Reserve
        // the measured expansion of the first fit and the table bytes.
        let room = opt
            .witness_limit
            .saturating_sub(child.code.len().saturating_sub(small.code.len()));
        let cheaper = built
            .share_returning(&unit.sites, opt, Some(room))
            .ok()
            .and_then(|(sites, paid)| {
                let other = make(&built, &sites).ok()?;
                (paid < work).then_some((other, paid))
            });
        Ok(Compiled {
            cost,
            body: self,
            child,
            gas,
            work,
            wide,
            cheaper,
        })
    }
}

struct Layout {
    original: Arc<Unit>,
    caller: Structured,
    plan: Placement,
    wide: usize,
    work: u128,
}

fn stub_bytes(calls: &[&Compiled], base: usize) -> Result<usize, String> {
    Placement::array_stub_bytes(calls.iter().map(|c| {
        (&c.child, c.body.fill, c.body.skip, c.body.steps)
    }), base)
}

// Share the same emitted caller between maximum sharing and the cheaper
// fit. Only the wrappers, not the arguments or the region, can differ.
fn layout(
    view: Caller<'_>,
    calls: &[&Compiled],
    opt: &Options,
    original: Option<&Arc<Unit>>,
    thrift_only: bool,
    rows: &[WordSite],
) -> Result<Vec<Layout>, LayoutError> {
    let first = &calls.first().ok_or("missing array procedure")?.body;
    let args = calls.iter().map(|c| c.body.args.len()).max().unwrap_or(0);
    let mut pos = 0;
    for call in calls {
        let c = &call.body;
        if c.fill != first.fill || c.skip < pos {
            return Err("incompatible array entries".into());
        }
        pos = c.skip.checked_add(c.steps).ok_or("invalid interval")?;
    }
    let extra = stub_bytes(calls, first.base)?;
    let region = Callee { args, peak: (args + 1).max(7), gas: 0 };
    let bodies: Vec<_> = calls.iter().map(|c| &c.body).collect();
    let parent = caller(view, &bodies).ok_or("array result escapes its interval")?;
    let options = Options {
        region: Some(region),
        witness_limit: opt.witness_limit.saturating_sub(extra),
        ..*opt
    };
    #[cfg(test)]
    if original.is_none() { EMISSIONS.set(EMISSIONS.get() + 1); }
    let mut scratch = None;
    let inline = match original {
        None => scheduled_unit(&parent, &options, rows, &mut scratch).map(Arc::new),
        Some(old) => Ok(cheaper(&parent, &options, old.built.hot_cost(opt))
            .map(|b| Arc::new(Unit::plain(b))).unwrap_or_else(|| old.clone())),
    };
    let size = |code, data| code + data + extra + if data == 0 { 0 } else { 4 };
    let source = inline.map_err(|why| scratch.clone().unwrap_or_else(|| match why {
        LayoutError::Unlinked { code, data } => LayoutError::Unlinked { code: size(code, data) - data, data },
        other => other,
    }))?;
    let wide = size(source.built.code.len(), source.built.data.len());
    let mut at = source.built.calls.clone();
    at.sort_unstable();
    if at.iter().map(|&(_, i)| region::arity(i)).ne(calls.iter().map(|c| Some(c.body.args.len()))) {
        return Err("array argument mismatch".into());
    }
    let fit = |thrift| -> Result<Layout, LayoutError> {
        let mut work = 0u128;
        let mut children = Vec::new();
        for call in calls {
            let c = &call.body;
            let (child, paid) = call.cheaper.as_ref().filter(|_| thrift)
                .map_or((&call.child, call.work), |(child, work)| (child, *work));
            work = work.saturating_add(paid);
            children.push((child.clone(), (c.fill, c.skip, c.steps, c.args.clone())));
        }
        let mut built = source.built.clone();
        let sites = if wide > opt.witness_limit {
            let target = thrift.then(|| opt.witness_limit.saturating_sub(wide - built.code.len()));
            let (sites, paid) = built.share_returning(&source.sites, opt, target)?;
            work = work.saturating_add(paid);
            sites
        } else {
            source.sites.clone()
        };
        let plan = Placement::arrays(&mut built, sites, children, first.base, opt.witness_limit)?;
        charge_children(&mut built, calls);
        Ok(Layout { original: source.clone(), caller: built, plan, wide, work })
    };
    let mut choices = vec![fit(thrift_only).map_err(|e| scratch.unwrap_or(e))?];
    if !thrift_only {
        if let Ok(other) = fit(true) { choices.push(other); }
    }
    Ok(choices)
}

#[cfg(test)]
thread_local! {
    static EMISSIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn deploy(
    graph: &FGraph,
    root: u32,
    calls: &[&Compiled],
    opt: &Options,
) -> Result<(Structured, Placement), String> {
    let l = layout(Caller { graph, root, map: None }, calls, opt, None, false, &[])?.remove(0);
    Ok((l.caller, l.plan))
}

pub(super) fn candidates(graph: &FGraph, steps: &[Step], text: &str) -> Vec<Candidate> {
    outside_sites(graph, steps, text, &[])
}

/// Reserved source intervals are sorted and disjoint. At each endpoint
/// the last reservation that starts before it bounds every eligible cut.
pub(super) fn outside_sites(graph: &FGraph, steps: &[Step], text: &str, reserved: &[(u32, u32)]) -> Vec<Candidate> {
    let mut ranges = Vec::new();
    for row in text.lines().filter_map(|s| s.strip_prefix("PROC ARRAY ")) {
        let Ok(fields) = row
            .split_whitespace()
            .map(str::parse::<usize>)
            .collect::<Result<Vec<_>, _>>()
        else {
            continue;
        };
        let [id, length, rest @ ..] = fields.as_slice() else {
            continue;
        };
        let Some(fill) = steps.iter().position(|s| s.id as usize == *id) else {
            continue;
        };
        let (first, offset) = match rest {
            [] => (fill + 1, 0),
            [skip, anchor] => {
                let Some(first) = steps.iter().position(|s| s.id as usize == *anchor) else {
                    continue;
                };
                if first <= fill {
                    continue;
                }
                (first, *skip)
            }
            _ => continue,
        };
        let mut cuts = vec![first];
        for (k, step) in steps.iter().enumerate().skip(first) {
            if cuts.len() > *length {
                break;
            }
            match graph.nodes[step.id as usize] {
                FNode::Effect(Carry, ..) => continue,
                FNode::Effect(Head | Peek | Data(_) | Put, ..) => cuts.push(k + 1),
                _ => break,
            }
        }
        for &end in cuts.iter().skip(1).rev() {
            let last = &steps[end - 1];
            if !matches!(graph.nodes[last.id as usize], FNode::Effect(Put | Head, ..)) {
                continue;
            }
            let stop = last.end(graph);
            let at = reserved.partition_point(|&(start, _)| start <= stop);
            let skip_to = if at == 0 { 0 } else {
                let floor = reserved[at - 1].1;
                cuts.partition_point(|&k| k < end && steps[k].id <= floor)
            };
            for (i, &start) in cuts.iter().enumerate().skip(skip_to).take_while(|&(_, &k)| k < end).take(16) {
                let Some(skip) = offset.checked_add(i) else {
                    continue;
                };
                let weight = stop.saturating_sub(steps[start - 1].end(graph));
                ranges.push(Candidate {
                    weight,
                    fill,
                    start,
                    end,
                    skip,
                });
            }
        }
    }
    ranges.sort_by_key(|c| std::cmp::Reverse(c.weight));
    ranges
}

pub(super) struct Candidate {
    pub(super) weight: u32,
    pub(super) fill: usize,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) skip: usize,
}

/// A size refusal is terminal only after measuring the complete caller.
/// Other failures (including lack of scratch) can benefit from a redraw.
pub struct ArrayFailure {
    pub measured: bool,
    pub reason: String,
    pub room: BTreeMap<usize, usize>,
}

impl ArrayFailure {
    fn record(&mut self, error: &LayoutError) {
        for (buffer, needed) in error.requests() {
            let base = self.room.entry(buffer).or_default();
            *base = (*base).max(needed);
        }
    }
}

impl Structured {
    /// Rank spans by graph size before trying layouts. Effects in a
    /// nested allocation do not count as separate source steps.
    pub fn array_procedure(
        graph: &FGraph,
        outputs: &[u32],
        text: &str,
        opt: &Options,
    ) -> Option<(Self, Placement)> {
        Self::priced_arrays(graph, outputs, text, opt, None)
    }

    pub fn effect_procedures(
        graph: &FGraph, outputs: &[u32], words: &[WordSite], opt: &Options,
        profile: Option<&HeatProfile>, redraw: bool,
    ) -> Option<(Self, Outlined)> {
        Self::try_effects(graph, outputs, words, opt, profile, redraw.then_some(&Default::default()))
    }

    fn try_effects(
        graph: &FGraph, outputs: &[u32], words: &[WordSite], opt: &Options,
        profile: Option<&HeatProfile>, redraw: Option<&std::cell::Cell<bool>>,
    ) -> Option<(Self, Outlined)> {
        let &[root] = outputs else { return None };
        let local = unit::root_unit(graph, root, opt, words, profile, redraw)?;
        if local.bodies == 0 { return None; }
        if !local.built.calls.is_empty() || local.built.linked().len() > opt.witness_limit {
            return None;
        }
        depth::shared(&local.built.code, &local.sites).ok()?;
        let sites = local.sites.iter().map(|(pc, depth)| format!("{pc} {depth}\n")).collect();
        Some((local.built, Outlined {
            bodies: local.bodies, unified: local.bodies, calls: local.calls, sites,
            ..Default::default()
        }))
    }

    pub fn priced_arrays(
        graph: &FGraph,
        outputs: &[u32],
        text: &str,
        opt: &Options,
        profile: Option<&HeatProfile>,
    ) -> Option<(Self, Placement)> {
        Self::try_priced_arrays(graph, outputs, text, opt, profile).and_then(Result::ok)
    }

    pub fn try_priced_arrays(
        graph: &FGraph,
        outputs: &[u32],
        text: &str,
        opt: &Options,
        profile: Option<&HeatProfile>,
    ) -> Option<Result<(Self, Placement), String>> {
        Self::array_caller(graph, outputs, text, opt, profile, None).map(|r| r.map_err(|e| e.reason))
    }

    pub fn array_caller(
        graph: &FGraph, outputs: &[u32], text: &str, opt: &Options, profile: Option<&HeatProfile>,
        rewritten: Option<(&FGraph, &[u32])>,
    ) -> Option<Result<(Self, Placement), ArrayFailure>> {
        CutCache::new(graph, text, opt).array_caller(outputs, profile, rewritten)
    }
}

/// Source intervals keep the same child ABI across mixed, mapped and
/// original callers. Scope the memo to one drawing and one option set.
pub struct CutCache<'a> {
    pub(super) graph: &'a FGraph,
    pub(super) text: &'a str,
    pub(super) opt: &'a Options,
    entries: std::cell::RefCell<BTreeMap<(u32, usize, usize), Result<Arc<Compiled>, LayoutError>>>,
    remaining: std::cell::Cell<usize>,
    pub(super) sensitive: std::cell::Cell<bool>,
}

impl<'a> CutCache<'a> {
    pub fn new(graph: &'a FGraph, text: &'a str, opt: &'a Options) -> Self {
        Self { graph, text, opt, entries: Default::default(), remaining: graph.nodes.len().into(), sensitive: false.into() }
    }

    /// A final drawing has no further scratch retries. Only reuse a
    /// successful search if fixing the drawing leaves every choice intact.
    pub fn redraw_sensitive(&self) -> bool { self.sensitive.get() }

    pub fn effects(&self, graph: &FGraph, outputs: &[u32], words: &[WordSite],
        profile: Option<&HeatProfile>, redraw: bool) -> Option<(Structured, Outlined)> {
        Structured::try_effects(graph, outputs, words, self.opt, profile, redraw.then_some(&self.sensitive))
    }

    pub(super) fn compile(&self, body: ArrayBody, rows: &[WordSite]) -> Result<Arc<Compiled>, LayoutError> {
        let key = (body.fill, body.skip, body.steps);
        if let Some(hit) = self.entries.borrow().get(&key) { return hit.clone(); }
        let nodes = body.child.graph.nodes.len();
        let result = body.compile_with(self.opt, rows).map(Arc::new);
        // Retaining overlapping projections must not multiply graph storage.
        let cost = if result.is_ok() { nodes } else { 1 };
        if let Some(left) = self.remaining.get().checked_sub(cost) {
            self.remaining.set(left);
            self.entries.borrow_mut().insert(key, result.clone());
        }
        result
    }

    pub fn array_caller(&self, outputs: &[u32], profile: Option<&HeatProfile>,
        rewritten: Option<(&FGraph, &[u32])>,
    ) -> Option<Result<(Structured, Placement), ArrayFailure>> {
        let (graph, text, opt) = (self.graph, self.text, self.opt);
        let &[root] = outputs else { return None };
        let view = match rewritten {
            Some((mid, map)) => {
                if map.len() != graph.nodes.len() || map.iter().any(|&id| id as usize >= mid.nodes.len()) {
                    return None;
                }
                Caller { graph: mid, root: *map.get(root as usize)?, map: Some(map) }
            }
            None => Caller { graph, root, map: None },
        };
        if !graph.loops.is_empty() || !text.lines().any(|s| s.starts_with("PROC ARRAY ")) {
            return None;
        }
        let steps = spine(graph, root)?;
        let rows = WordSite::read(text);
        // A placement uses one buffer. Try buffers in order of their
        // highest-ranked span, with independent cuts and failure state.
        let mut pending = candidates(graph, &steps, text);
        let mut failure = None;
        let mut exhausted = true;
        let mut room = BTreeMap::<usize, usize>::new();
        while let Some(first) = pending.first() {
            let fill = first.fill;
            let group = pending.iter().filter(|c| c.fill == fill);
            match self.try_fill(graph, &steps, view, group, opt, profile, &rows) {
                Some(Ok(fit)) => return Some(Ok(fit)),
                Some(Err(mut why)) => {
                    for (buffer, needed) in std::mem::take(&mut why.room) {
                        let base = room.entry(buffer).or_default();
                        *base = (*base).max(needed);
                    }
                    if failure.is_none() || !why.measured { failure = Some(why); }
                }
                None => exhausted = false,
            }
            pending.retain(|c| c.fill != fill);
        }
        let mut failure = failure?;
        failure.room = room;
        failure.measured &= exhausted && failure.room.is_empty();
        Some(Err(failure))
    }

    fn try_fill<'c>(&self,
        graph: &FGraph, steps: &[Step], view: Caller<'_>, group: impl Iterator<Item = &'c Candidate>,
        opt: &Options, profile: Option<&HeatProfile>, rows: &[WordSite],
    ) -> Option<Result<(Structured, Placement), ArrayFailure>> {
        let mut kept = Vec::<Arc<Compiled>>::new();
        let mut tried = BTreeSet::new();
        let mut scratch = ArrayFailure { measured: false, reason: String::new(), room: BTreeMap::new() };
        let mut first: Option<(usize, Vec<Layout>)> = None;
        let mut left = 0usize;
        let mut data_left = 0usize;
        let mut stubs = 0usize;
        for c in group {
            // Bound the search per source run, so one unschedulable
            // loop cannot consume the budget of every other interval.
            // A failed combined child must not exclude its suffix once
            // the preceding update has a body of its own. Only one such
            // adjacent retry is possible for each endpoint.
            let adjacent = kept.iter().any(|k| k.body.skip + k.body.steps == c.skip);
            if tried.contains(&(c.end, adjacent))
                || kept.iter().any(|k| {
                    k.body.before < steps[c.end - 1].id
                        && steps[c.start - 1].id < k.body.last
                })
            {
                continue;
            }
            let Some(body) = ArrayBody::extract(graph, steps, c) else {
                continue;
            };
            if caller(view, &[&body]).is_none() {
                continue;
            }
            tried.insert((c.end, adjacent));
            let fill = body.fill;
            let skip = body.skip;
            let size = body.steps;
            let log = |why: &str| {
                if std::env::var_os("TARN_TIME").is_some() {
                    println!("  [array] fill {fill}, {skip}+{size}: {why}");
                }
            };
            let ready = match self.compile(body, rows) {
                Ok(r) => r,
                Err(why) => {
                    log(&why.to_string());
                    // A redraw may make this child available even when
                    // every caller we could measure was too large.
                    if matches!(why, LayoutError::ScratchOverlap { .. } | LayoutError::UnderBuffer { .. }) {
                        scratch.record(&why);
                        scratch.reason = format!("child at fill {fill}, {skip}+{size}: {why}");
                    }
                    continue;
                }
            };
            let mut calls: Vec<_> = kept.iter().map(Arc::as_ref).collect();
            if calls.iter().any(|k| k.child.code == ready.child.code) {
                continue;
            }
            calls.push(&ready);
            calls.sort_by_key(|c| c.body.skip);
            let bytes = stub_bytes(&calls, ready.body.base).ok()?;
            let mut probe = first.is_none();
            if let Some((_, fits)) = &first {
                // Inserting a call can change reuse at its successor too.
                let stub = bytes.saturating_sub(stubs);
                // Credit every table this cut could remove. A shared table
                // can only trigger an extra probe, never a false refusal.
                // As soon as the remaining data could fit, measure before
                // another small update can add an unaffordable stub.
                let tables = ready.body.table_bytes();
                left = left.saturating_sub((ready.wide + tables).saturating_sub(stub));
                data_left = data_left.saturating_sub(tables);
                probe = fits.is_empty() && (left == 0 || (tables > 0 && data_left <= opt.witness_limit));
            }
            stubs = bytes;
            if probe {
                match layout(view, &calls, opt, None, false, rows) {
                    Ok(fits) => {
                        left = fits[0].wide.saturating_sub(opt.witness_limit);
                        first = Some((kept.len() + 1, fits));
                    }
                    Err(e @ LayoutError::Unlinked { code, data }) => {
                        log(&e.to_string());
                        left = (code + data).saturating_sub(opt.witness_limit);
                        data_left = data;
                        first = Some((kept.len() + 1, Vec::new()));
                    }
                    Err(why) => {
                        // A later size measurement only describes that cut.
                        // A redraw may still make this earlier caller fit.
                        if matches!(why, LayoutError::ScratchOverlap { .. } | LayoutError::UnderBuffer { .. }) {
                            scratch.record(&why);
                            scratch.reason = format!("caller at fill {fill}, {skip}+{size}: {why}");
                        }
                        // Without a fresh size, try the next cut directly.
                        log(&why.to_string());
                        left = 0;
                    }
                }
            }
            kept.push(ready);
            if left == 0 && first.as_ref().is_some_and(|(_, fits)| !fits.is_empty()) {
                break;
            }
        }
        let Some((n, mut choices)) = first else {
            return (!scratch.reason.is_empty()).then_some(Err(scratch));
        };
        let mut calls: Vec<_> = kept.iter().map(Arc::as_ref).collect();
        calls.sort_by_key(|k| k.body.skip);
        let over = |mut failure: ArrayFailure, bytes: usize| {
            if failure.reason.is_empty() {
                failure.measured = true;
                failure.reason = format!("caller {bytes} B over the limit after all cuts ({} candidates)", calls.len());
            }
            failure
        };
        // Only the last measured caller can confirm exhaustion. Stack
        // traffic and table ownership may have changed after the last probe.
        if kept.len() != n && (choices.is_empty() || left == 0) {
            match layout(view, &calls, opt, None, !choices.is_empty(), rows) {
                Ok(fits) => choices.extend(fits),
                Err(LayoutError::Unlinked { code, data }) if choices.is_empty() => {
                    return Some(Err(over(scratch, (code + data).saturating_sub(opt.witness_limit))));
                }
                Err(why) if choices.is_empty() => {
                    scratch.record(&why);
                    scratch.reason = why.to_string();
                    return Some(Err(scratch));
                }
                Err(_) => {}
            }
        }
        if choices.is_empty() {
            // No cut was added after the last measured unlinked frame.
            return Some(Err(over(scratch, left)));
        }
        let cases = profile.map(HeatProfile::cases).unwrap_or_default();
        let mut best = choices.into_iter().min_by_key(|l| {
            let price = l.plan.price(opt, l.work, &cases);
            if std::env::var_os("TARN_TIME").is_some() {
                println!(
                    "  [array] {} accounts, {} B caller, price {price}",
                    l.plan.procedures.len() + 1,
                    l.plan.root.len()
                );
            }
            price
        })?;
        // Changing schedules can change sharing, wrapper costs and stack
        // depth. Keep the entire original deployment until a replacement
        // both fits and actually costs less on the declared workload.
        if !cases.is_empty() && !opt.small {
            let selected = if best.plan.procedures.len() == calls.len() { kept.len() } else { n };
            let mut selected: Vec<_> = kept[..selected].iter().map(Arc::as_ref).collect();
            selected.sort_by_key(|c| c.body.skip);
            let others: Vec<_> = selected.iter().map(|c| {
                let frame = cheaper(&c.body.child, opt, c.cost)?;
                c.body.clone().wrap(opt, Unit::plain(frame)).ok()
            }).collect();
            for (call, other) in selected.iter_mut().zip(&others) {
                if let Some(new) = other { *call = new; }
            }
            if let Ok(fits) = layout(view, &selected, opt, Some(&best.original), false, rows) {
                for fit in fits {
                    if less_gas(opt, &fit.plan, &best.plan, &cases) { best = fit; }
                }
            }
        }
        Some(Ok((best.caller, best.plan)))
    }
}

fn less_gas(opt: &Options, new: &Placement, old: &Placement, cases: &[(u64, String, String)]) -> bool {
    let mut calls = 0u64;
    let (mut before, mut after) = (0u128, 0u128);
    for (weight, value, data) in cases {
        if *weight == 0 { continue; }
        let Ok(value) = value.parse::<U256>() else { return false };
        if value > U256::MAX >> 1 || data.len() % 2 != 0 || !data.bytes().all(|b| b.is_ascii_hexdigit()) { return false; }
        let data = evmrun::from_hex(data);
        let run = |plan: &Placement| {
            let mut world = evmrun::World::new(&plan.root).sending(value);
            if !world.affords(&data) { return None; }
            for child in plan.procedures.values() {
                world.deploy(child.address().ok()?, &child.code);
            }
            let out = world.call(&data);
            (!world.near_limit(&data, &out)).then_some(out)
        };
        let (Some(a), Some(b)) = (run(new), run(old)) else { return false };
        if a.error.is_some() || b.error.is_some() || a.reverted != b.reverted || a.output != b.output || a.gas > b.gas {
            return false;
        }
        let Some(total) = calls.checked_add(*weight) else { return false };
        calls = total;
        before += u128::from(b.gas) * u128::from(*weight);
        after += u128::from(a.gas) * u128::from(*weight);
    }
    // A smaller caller may have moved bytes into a larger satellite.
    // Charge every deployed account once over the configured workload.
    let bytes = |p: &Placement| p.root.len() + p.procedures.values().map(|c| c.code.len()).sum::<usize>();
    let objective = Objective::gas(opt);
    after < before && objective.total(bytes(new), calls, after) < objective.total(bytes(old), calls, before)
}

#[cfg(test)]
mod tests {
    use super::*;
    const GRAPH: &str = "U 1\nU 60\neffect Open(96) -\neffect ZeroWords 2 0 1\n\
        effect Peek 3 1\nW 0\nwadd 4 5\neffect Put 4 1 6\neffect Peek 7 1\neffect Return 8 8\nO 9\n";

    fn options() -> Options {
        Options {
            zero_offset: Some(65535),
            witness_limit: 24576,
            ..Options::default()
        }
    }

    fn automatic(graph: &str) -> Option<(Structured, Placement)> {
        let src = crate::graph::parse(graph);
        Structured::array_procedure(&src.graph, &src.outputs, graph, &options())
    }

    mod wide {
        include!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/stress/wide/mod.rs"));
    }

    #[test]
    fn an_unlinkable_caller_counts_all_cuts_without_repeated_emission() {
        for (words, table, expected) in [(1900, 2, 44_323), (0, 65_536, 41_485)] {
            let text = wide::graph(words, table);
            let src = crate::graph::parse(&text);
            EMISSIONS.set(0);
            let answer = Structured::try_priced_arrays(&src.graph, &src.outputs, &text, &options(), None);
            let why = answer.unwrap().err().expect("the tail cannot fit");
            assert_eq!(EMISSIONS.get(), 2);
            assert_eq!(why, format!("caller {expected} B over the limit after all cuts (9 candidates)"));
        }
    }

    // Four independent tables. After the first cut their remaining
    // 67,200 bytes alone exceed PUSH2. Each stub costs more than its Put.
    fn private_tables(two_buffers: bool, updates: usize) -> String {
        use std::fmt::Write;
        let mut text = String::from("U 1\nU 60\neffect Open(96) -\neffect ZeroWords 2 0 1\nW 0\n");
        let mut sites = String::new();
        let (fill, base) = if two_buffers {
            // This interval has the highest weight and is tried first.
            text += "effect Peek 3 1\nwadd 5 4\neffect Put 5 1 6\nU 80\neffect ZeroWords 7 0 8\n";
            sites += "PROC ARRAY 3 2\n";
            (9, 8)
        } else {
            (3, 1)
        };
        let mut prev = fill;
        let mut next = fill.max(4) + 1;
        for i in 0..4 {
            let table = vec![(U256::MAX - U256::from(i)).to_string(); 700].join(",");
            writeln!(text, "effect Data({table}) {prev} 4\neffect Put {next} {base} {next}").unwrap();
            writeln!(sites, "PROC ARRAY {fill} 2 {} {next}", 2*i).unwrap();
            prev = next + 1;
            next += 2;
        }
        if updates > 0 {
            for i in 0..updates {
                writeln!(text, "U {:x}\neffect Put {prev} {base} {next}", i+2).unwrap();
                writeln!(sites, "PROC ARRAY {fill} 1 {} {}", 8+i, next+1).unwrap();
                prev = next + 1;
                next += 2;
            }
            let tail = vec!["7"; 24_000].join(",");
            writeln!(text, "effect Data({tail}) {prev} 4").unwrap();
        } else {
            writeln!(text, "effect Peek {prev} {base}").unwrap();
        }
        writeln!(text, "effect Return {next} {next}\nO {}", next+1).unwrap();
        text + &sites
    }

    #[test]
    fn private_tables_can_make_an_unlinkable_caller_fit() {
        let text = private_tables(false, 0);
        EMISSIONS.set(0);
        let (_, plan) = automatic(&text).expect("private tables leave with the cuts");
        assert_eq!(EMISSIONS.get(), 2);
        assert_eq!(plan.procedures.len(), 3);
        assert!(plan.root.len() <= options().witness_limit);
    }

    #[test]
    fn an_unlinked_first_buffer_does_not_hide_a_fitting_second_buffer() {
        let text = private_tables(true, 0);
        let first = text.split("PROC ARRAY 9").next().unwrap();
        let src = crate::graph::parse(first);
        let err = Structured::array_caller(&src.graph, &src.outputs, first, &options(), None, None)
            .unwrap().err().unwrap();
        assert!(err.measured);
        let (caller, plan) = automatic(&text).expect("try the other buffer");
        let (rows, _) = plan.witness(&caller, "").unwrap();
        assert!(rows.lines().nth(1).unwrap().starts_with("array 9 "));
    }

    #[test]
    fn a_child_needing_scratch_keeps_an_unlinked_buffer_recoverable() {
        use std::fmt::Write;
        // Rank the straight-line update first. An uncut table keeps the
        // caller beyond PUSH2 even after this child has been placed.
        let mut text = String::from("U 1\nU 60\neffect Open(96) -\neffect ZeroWords 2 0 1\nW 0\n");
        for i in 4..68 {
            writeln!(text, "wadd {i} 0").unwrap();
        }
        text += "effect Put 3 1 68\n";
        // All 24 reads stay live until the last one, forcing spills
        // below the buffer when the second update is compiled alone.
        for i in 69..93 {
            writeln!(text, "effect Peek {i} 1").unwrap();
        }
        for i in 0..23 {
            writeln!(text, "wadd {} {}", 93+i, 70+i).unwrap();
        }
        let table = vec!["7"; 65_536].join(",");
        writeln!(text, "effect Put 93 1 116\neffect Data({table}) 117 4\neffect Return 118 118\nO 119").unwrap();
        text += "PROC ARRAY 3 1\n";
        let failure = |text: &str| {
            let src = crate::graph::parse(text);
            Structured::array_caller(&src.graph, &src.outputs, text, &options(), None, None)
                .unwrap().err().unwrap()
        };
        assert!(failure(&text).measured);
        text += "PROC ARRAY 3 25 1 70\n";
        let err = failure(&text);
        assert!(!err.measured, "{}", err.reason);
        assert!(err.reason.contains("scratch"), "{}", err.reason);
    }

    fn repeated_reads(text: &mut String, mut prev: usize) -> (usize, String) {
        use std::fmt::Write;
        let mut rows = String::new();
        for _ in 0..2 {
            let first = prev + 1;
            for _ in 0..24 {
                writeln!(text, "effect Peek {prev} 1").unwrap();
                prev += 1;
            }
            for i in 0..23 {
                writeln!(text, "wadd {} {}", prev + i, first + i).unwrap();
            }
            writeln!(text, "effect Put {prev} 1 {}", prev + 23).unwrap();
            prev += 24;
            writeln!(rows, "PROC EFFECT {first} {prev}{}", " 1".repeat(25)).unwrap();
        }
        (prev, rows)
    }

    #[test]
    fn a_later_unlinked_caller_keeps_an_earlier_scratch_request() {
        use std::fmt::Write;
        let mut text = String::from("U 1\nU 400\neffect Open(1024) -\neffect ZeroWords 2 0 1\nW 0\n");
        // Rank a long, cheap update first. The two local groups left in
        // the caller need scratch. Cutting both out leaves only the ROM.
        for i in 4..112 {
            writeln!(text, "wadd {i} 0").unwrap();
        }
        text += "effect Put 3 1 112\n";
        let (prev, rows) = repeated_reads(&mut text, 113);
        let table = vec!["7"; 65536].join(",");
        writeln!(text, "effect Data({table}) {prev} 4\neffect Return {0} {0}\nO {1}", prev+1, prev+2).unwrap();
        text += "PROC ARRAY 3 1\nPROC ARRAY 3 50 1 114\n";
        let src = crate::graph::parse(&text);
        let failure = |sites: &str| {
            EMISSIONS.set(0);
            let err = Structured::array_caller(&src.graph, &src.outputs, &format!("{text}{sites}"), &options(), None, None)
                .unwrap().err().unwrap();
            assert_eq!(EMISSIONS.get(), 2);
            err
        };
        // Discovery no longer relies on PROC EFFECT hints.
        let err = failure("");
        assert_eq!(failure(&rows).reason, err.reason);
        assert!(!err.measured, "{}", err.reason);
        assert!(err.reason.contains("caller") && err.reason.contains("scratch"), "{}", err.reason);
    }

    #[test]
    fn an_oversized_child_keeps_the_local_effect_scratch_request() {
        use std::fmt::Write;
        // The inline child has room below its buffer. Each extracted
        // update must instead fit its live reads below Open(0).
        let mut text = String::from("U 1\nU 400\neffect Open(1024) -\neffect ZeroWords 2 0 1\n");
        let (prev, rows) = repeated_reads(&mut text, 3);
        writeln!(text, "effect Return {prev} 0\nO {}\nPROC ARRAY 3 50", prev + 1).unwrap();
        let src = crate::graph::parse(&text);
        let steps = spine(&src.graph, src.outputs[0]).unwrap();
        let cut = &candidates(&src.graph, &steps, &text)[0];
        let child = || ArrayBody::extract(&src.graph, &steps, cut).unwrap();
        let opt = Options { witness_limit: 32, ..options() };
        assert!(unit(&child().child, &opt).unwrap().code.len() > opt.witness_limit);
        let error = child().compile(&opt).err().unwrap();
        assert!(matches!(child().compile_with(&opt, &WordSite::read(&rows)), Err(LayoutError::ScratchOverlap { .. })));
        assert!(matches!(error, LayoutError::ScratchOverlap { .. }), "{error}");
    }

    #[test]
    fn every_buffer_needs_a_measurement_to_stop_recovery() {
        let text = private_tables(true, 0);
        // A single cut from either buffer leaves too much data to link.
        let text = text.split("PROC ARRAY 9 2 2 ").next().unwrap();
        let src = crate::graph::parse(text);
        let measured = |limit| {
            let opt = Options { witness_limit: limit, ..options() };
            Structured::array_caller(&src.graph, &src.outputs, text, &opt, None, None)
                .unwrap().err().unwrap().measured
        };
        assert!(measured(24_576));
        // The second child itself no longer fits. Only the first buffer
        // has a measured caller, so a redraw must still be allowed.
        assert!(!measured(1_024));
    }

    #[test]
    fn keep_a_fitting_private_table_cut_before_later_stubs_overflow() {
        let text = private_tables(false, 12);
        let src = crate::graph::parse(&text);
        let g = &src.graph;
        let root = src.outputs[0];
        let steps = spine(g, root).unwrap();
        let calls: Vec<_> = candidates(g, &steps, &text).iter()
            .filter(|c| c.end - c.start == 2 || c.skip >= 8)
            .map(|c| ArrayBody::extract(g, &steps, c).unwrap().compile(&options()).unwrap())
            .collect();
        let refs: Vec<_> = calls.iter().collect();
        assert_eq!(refs.len(), 16);
        let (_, expected) = deploy(g, root, &refs[..4], &options()).unwrap();
        let why = deploy(g, root, &refs, &options()).err().unwrap();
        assert!(why.contains("exceeds limit"), "{why}");
        let (_, plan) = automatic(&text).expect("stop when the last private table moves");
        assert_eq!(plan.root, expected.root);
    }

    #[test]
    fn a_rematerializing_array_schedule_can_pin_wide_literals() {
        // A repeated literal is independent of the short ranges in the
        // arithmetic following the buffer read.
        let literal = "123456789abcdef0123456789abcdef1";
        let mut text = format!("W 0\nU 1\nU 60\neffect Open(96) -\neffect ZeroWords 3 1 2\n\
            effect Put 4 2 0\neffect Peek 5 2\nU {literal}\n");
        let mut v = 6;
        for i in 0..9 {
            text += &format!("wmul {v} 7\nwadd {} 0\n", 8 + i * 2);
            v = 9 + i * 2;
        }
        text += &format!("effect Return 6 {v}\nO {}\n", v + 1);
        let src = crate::graph::parse(&text);
        let g = &src.graph;
        let p = project(g, src.outputs[0], FGraph::over(g.modulus), HashMap::new(), |_| true).unwrap();
        let s = unit::prepare(&p, &HashMap::new(), &[], None).unwrap();

        let inline = s.emit(&options(), true, false).unwrap().linked();
        let pinned = s.emit(&options(), true, true).unwrap().linked();
        let copies = |code: &[u8]| evmrun::to_hex(code).matches(literal).count();
        assert_eq!((copies(&inline), copies(&pinned)), (9, 1));
        assert!(pinned.len() < inline.len());
        for n in [0u64, 7, u64::MAX] {
            let data = U256::from(n).to_be_bytes::<32>();
            let run = |code: &[u8]| evmrun::World::new(code).call(&data);
            let (before, after) = (run(&inline), run(&pinned));
            assert_eq!((before.error, after.error), (None, None));
            assert_eq!(before.output, after.output);
        }
    }

    #[test]
    fn array_schedules_hoist_a_product_used_in_the_turn_and_exit() {
        let src = crate::graph::parse("W 0\nW 32\nU 0\nU c\neffect Open(96) -\n\
            effect Carry 4 2\nU 1\nwadd 5 6\neffect Carry 5 2\neffect Head 8 5 8\nS 5 3\n\
            wmul 0 1\nwadd 8 11\neffect Carry 9 7\neffect Carry 13 12\neffect Next 14 13 14\n\
            wmul 0 1\nwadd 8 16\neffect Return 9 17\neffect Select 9 10 15 18\nO 19\n");
        let g = &src.graph;
        let p = project(g, src.outputs[0], FGraph::over(g.modulus), HashMap::new(), |_| true).unwrap();
        let opt = Options { turns: 12, ..options() };
        let first = unit(&p, &opt).unwrap();
        let best = cheaper(&p, &opt, first.hot_cost(&opt)).unwrap();

        let run = |frame: &Structured| {
            let (out, trace) = evmrun::World::new(&frame.linked()).profile(&[1; 64]);
            assert_eq!(out.error, None);
            (out.output, trace.steps.iter().filter(|s| s.1 == 0x02).count())
        };
        let (before, repeated) = run(&first);
        let (after, once) = run(&best);
        assert_eq!(before, after);
        assert_eq!((repeated, once), (13, 1));
    }

    #[test]
    fn array_schedules_keep_the_first_minimum_and_require_a_strict_win() {
        // The add precedes the test but only one arm needs its value.
        let src = crate::graph::parse("W 0\nU 1\nwadd 0 1\nU 60\neffect Open(96) -\n\
            effect ZeroWords 4 1 3\nZ 0\neffect Return 5 2\neffect Return 5 1\neffect Select 5 6 7 8\nO 9\n");
        let g = &src.graph;
        let p = project(g, src.outputs[0], FGraph::over(g.modulus), HashMap::new(), |_| true).unwrap();
        let opt = options();
        let first = Shared::first_use(&p.graph, &[p.output], &[], false, false).unwrap();
        let mut trials = Vec::new();
        for order in [Some(&first), None] {
            let schedule = unit::prepare(&p, &HashMap::new(), &[], order).unwrap();
            for remat in [true, false] {
                trials.push(schedule.emit(&opt, remat, !remat).unwrap());
            }
        }
        let old = unit(&p, &opt).unwrap();
        assert_eq!(old.linked(), trials[0].linked());
        let best = trials.iter().min_by_key(|frame| frame.hot_cost(&opt)).unwrap();
        let kept = cheaper(&p, &opt, old.hot_cost(&opt)).unwrap_or(old);
        assert_eq!(kept.linked(), best.linked());
        assert!(cheaper(&p, &opt, kept.hot_cost(&opt)).is_none());
        let alternate = cheaper(&p, &opt, (true, u128::MAX, usize::MAX)).unwrap();
        let expected = trials[1..].iter().min_by_key(|frame| frame.hot_cost(&opt)).unwrap();
        assert_eq!(alternate.linked(), expected.linked());
    }

    #[test]
    fn array_schedule_prices_the_whole_deployment() {
        let plan = || automatic(&format!("{GRAPH}PROC ARRAY 3 2\n")).unwrap().1;
        let (mut old, mut new) = (plan(), plan());
        old.root = vec![0x5f, 0x50, 0x00];
        new.root = vec![0x00];
        new.procedures.values_mut().next().unwrap().code.extend([0; 3]);
        let cases = [(4, "0".into(), String::new())];
        let mut opt = Options { byte_gas: 200, runs: 1, ..options() };
        assert!(!less_gas(&opt, &new, &old, &cases));
        opt.runs = 100;
        assert!(less_gas(&opt, &new, &old, &cases));
    }

    #[test]
    fn array_schedule_must_save_real_gas_without_changing_any_result() {
        let plan = || automatic(&format!("{GRAPH}PROC ARRAY 3 2\n")).unwrap().1;
        let (mut old, mut new) = (plan(), plan());
        let cases = [(1, "0".into(), String::new())];
        assert!(!less_gas(&options(), &new, &old, &cases));
        old.root = vec![0x5f, 0x50, 0x5f, 0x50, 0x00];
        new.root = vec![0x00];
        assert!(less_gas(&options(), &new, &old, &cases));
        assert!(!less_gas(&options(), &old, &new, &cases));
        assert!(!less_gas(&options(), &new, &old, &[]));
        new.root = vec![0x5f, 0x5f, 0xfd];
        assert!(!less_gas(&options(), &new, &old, &cases));
        new.root = vec![0xfe];
        assert!(!less_gas(&options(), &new, &old, &cases));
        old.root = vec![0x5f, 0x50, 0x60, 1, 0x5f, 0xf3];
        new.root = vec![0x00];
        assert!(!less_gas(&options(), &new, &old, &cases));
    }

    #[test]
    fn word_sites_follow_both_sides_of_an_array_cut() {
        let mut text = String::from("U 1\nU 60\neffect Open(96) -\neffect ZeroWords 2 0 1\nW 0\n");
        let mut rows = String::from("PROC ARRAY 3 6\n");
        let mut prev = 3;
        for _ in 0..6 {
            let peek = text.lines().count();
            text += &format!("effect Peek {prev} 1\n");
            for i in peek..peek + 24 {
                text += &format!("wadd {i} 4\n");
            }
            prev = peek + 25;
            text += &format!("effect Put {peek} 1 {}\n", prev - 1);
            rows += &format!("PROC 7 2 {peek} 4 {}\n", prev - 1);
        }
        text += &format!("effect Peek {prev} 1\neffect Return {} {}\nO {}\n", prev+1, prev+1, prev+2);
        let src = crate::graph::parse(&text);
        let (g, root) = (&src.graph, src.outputs[0]);
        let steps = spine(g, root).unwrap();
        let opt = Options { small: true, ..options() };
        let words = WordSite::read(&rows);
        let body = ArrayBody::extract(g, &steps, &candidates(g, &steps, &rows)[0]).unwrap();
        let child = scheduled_unit(&body.child, &opt, &words, &mut None).unwrap();
        assert_eq!((child.bodies, child.calls), (1, 3));
        let compiled = body.compile_with(&opt, &words).unwrap();
        let fit = layout(Caller { graph: g, root, map: None }, &[&compiled], &opt, None, false, &words).unwrap().remove(0);
        assert_eq!(fit.caller.calls.len(), 1);
        let (rows, local) = fit.plan.witness(&fit.caller, "").unwrap();
        assert!(rows.contains(':') && !local.is_empty());
        let mut world = evmrun::World::new(&fit.plan.root);
        world.deploy(compiled.child.address().unwrap(), &compiled.child.code);
        let out = world.call(&U256::from(7).to_be_bytes::<32>());
        assert_eq!(out.error, None);
        assert_eq!(out.output, U256::from(6 * 24 * 7).to_be_bytes::<32>());
    }

    #[test]
    fn array_caller_hints_keep_source_ids_after_a_cut() {
        // The calldata load and the write move to the child. The loop
        // index stays in the caller, where it has a smaller local ID.
        let graph = "U 1\nU 60\neffect Open(96) -\neffect ZeroWords 2 0 1\n\
            W 0\neffect Put 3 1 4\nU 0\nU 4\neffect Carry 5 6\nwadd 8 0\n\
            effect Head 8 8\nS 8 7\neffect Put 10 1 8\neffect Carry 12 9\neffect Next 13 13\n\
            effect Peek 10 1\neffect Return 15 15\neffect Select 10 11 14 16\nO 17\nPROC ARRAY 3 1\n";
        let (caller, plan) = automatic(graph).unwrap();
        let [hint] = caller.head_stacks.as_slice() else {
            panic!("expected one caller loop")
        };
        assert_eq!(hint[0], 8);
        assert!(hint[1..].contains(&8));
        let child = plan.procedures.values().next().unwrap();
        let mut world = evmrun::World::new(&plan.root);
        world.deploy(child.address().unwrap(), &child.code);
        let out = world.call(&[]);
        assert_eq!(out.error, None);
        assert_eq!(out.output, U256::from(3).to_be_bytes::<32>());
    }

    #[test]
    fn two_updates_return_in_order_across_a_guard() {
        let text = "U 1
U 60
effect Open(96) -
effect ZeroWords 2 0 1
            W 0
effect Put 3 1 4
effect Check 5 0
effect Peek 6 1
            wadd 7 0
effect Put 7 1 8
effect Peek 9 1
effect Return 10 10
            O 11
PROC ARRAY 3 1
PROC ARRAY 3 2 2 7
";
        let source = crate::graph::parse(text);
        let g = &source.graph;
        let root = source.outputs[0];
        let steps = spine(g, root).unwrap();
        let mut calls: Vec<_> = candidates(g, &steps, text)
            .iter()
            .filter_map(|c| ArrayBody::extract(g, &steps, c))
            .filter(|b| b.args.is_empty())
            .map(|b| b.compile(&options()).unwrap())
            .collect();
        calls.sort_by_key(|c| c.body.skip);
        let price = |cuts: &[Compiled]| {
            deploy(g, root, &[&cuts[0], &cuts[1]], &options()).unwrap().0.deployment_gas()
        };
        let original = price(&calls);
        calls[0].gas += 71;
        calls[1].gas += 13;
        assert_eq!(price(&calls), original + 84);
        calls[0].gas = u64::MAX;
        assert_eq!(price(&calls), u64::MAX);
        let [a, b] = &calls[..] else {
            panic!("expected two array intervals")
        };
        let (built, plan) = deploy(g, root, &[a, b], &options()).unwrap();
        let (rows, _) = plan.witness(&built, "").unwrap();
        let mut lines = rows.lines();
        assert_eq!(lines.next().unwrap().split_whitespace().count(), 2);
        assert!(lines.next().unwrap().starts_with("array 3 0 1 "));
        assert!(lines.next().unwrap().starts_with("array 3 2 2 "));
        assert!(deploy(g, root, &[b, a], &options()).is_err());
        assert!(deploy(g, root, &[a, a], &options()).is_err());
        let mut world = evmrun::World::new(&plan.root);
        for child in plan.procedures.values() {
            world.deploy(child.address().unwrap(), &child.code);
        }
        let result = world.call(&U256::from(41).to_be_bytes::<32>());
        assert_eq!(result.error, None);
        assert_eq!(result.output, U256::from(42).to_be_bytes::<32>());
    }

    #[test]
    fn hot_caller_with_a_remaining_loop_charges_the_remote_child_once() {
        let graph = "U 1\nU 60\neffect Open(96) -\neffect ZeroWords 2 0 1\n\
            U 0\nU 4\neffect Put 3 1 5\neffect Carry 6 4\nwadd 7 0\neffect Head 7 7\nS 7 5\n\
            effect Put 9 1 7\neffect Carry 11 8\neffect Next 12 12\neffect Peek 9 1\n\
            effect Return 14 14\neffect Select 9 10 13 15\nO 16\nPROC ARRAY 3 1\n";
        let source = crate::graph::parse(graph);
        let g = &source.graph;
        let root = source.outputs[0];
        let steps = spine(g, root).unwrap();
        let cut = candidates(g, &steps, graph).remove(0);
        let opt = Options { runs: 3, ..options() };
        let mut child = ArrayBody::extract(g, &steps, &cut).unwrap().compile(&opt).unwrap();
        let caller = |c: &Compiled| deploy(g, root, &[c], &opt).unwrap().0;
        let old = caller(&child);
        assert!(!old.whole.turns.is_empty());
        let extra = u64::from(u32::MAX) + 42;
        child.gas += extra;
        let new = caller(&child);
        assert_eq!(new.deployment_gas(), old.deployment_gas() + extra);
        assert_eq!(new.hot_cost(&opt).1, old.hot_cost(&opt).1 + 3 * u128::from(extra));
    }

    #[test]
    fn ordered_array_selects_a_closed_loop_with_local_data() {
        let graph = "U 1\nU 60\neffect Open(96) -\neffect ZeroWords 2 0 1\n\
            U 0\nU 4\neffect Carry 3 4\nwadd 6 0\neffect Head 6 6\nS 6 5\n\
            effect Data(5,6,7,8) 8 6\neffect Put 10 1 10\neffect Carry 11 7\neffect Next 12 12\n\
            effect Peek 8 1\neffect Return 14 14\neffect Select 8 9 13 15\nO 16\nPROC ARRAY 3 2\n";
        let source = crate::graph::parse(graph);
        let order = spine(&source.graph, source.outputs[0]).unwrap();
        let head = order.iter().find(|s| s.close.is_some()).unwrap();
        assert_eq!(head.end(&source.graph), 13);
        // Vary only the bound. The repeated child work must be charged
        // even though the amount of code in a single turn is unchanged.
        let charge = |text: &str| {
            let src = crate::graph::parse(text);
            let cut = candidates(&src.graph, &order, text).remove(0);
            ArrayBody::extract(&src.graph, &order, &cut).unwrap()
                .compile_with(&options(), &[]).unwrap().gas
        };
        assert!(charge(graph) > charge(&graph.replace("U 4\n", "U 2\n")));
        let maximum = graph.replace("U 4\n", "U ffffffff\n");
        assert!(charge(&maximum) > u64::from(u32::MAX));
        assert!(automatic(&maximum).is_some());
        let (caller, plan) = automatic(graph).unwrap();
        let [hint] = caller.head_stacks.as_slice() else { panic!("missing child loop") };
        assert_eq!(hint[0], 6);
        assert!(hint[1..].contains(&6));
        let (text, _) = plan.witness(&caller, "").unwrap();
        assert!(text
            .lines()
            .nth(1)
            .unwrap()
            .starts_with("array 3 0 1 96 1 frame "));
        let child = plan.procedures.values().next().unwrap();
        assert!(child
            .code
            .ends_with(&[0x60, 5, 0x60, 6, 0x60, 7, 0x60, 8, 0]));
        let mut world = evmrun::World::new(&plan.root);
        world.deploy(child.address().unwrap(), &child.code);
        let out = world.call(&[]);
        assert_eq!(out.error, None);
        assert_eq!(out.output, U256::from(8).to_be_bytes::<32>());
        for mutant in [
            graph.replace("Return 14 14", "Return 14 6"),
            graph.replace("ARRAY 3", "ARRAY 4"),
            graph.replace("O 16", "O 15"),
            graph.replace("Put 10 1 10", "SStore 10 1 10"),
        ] {
            assert!(automatic(&mutant).is_none());
        }
    }

    #[test]
    fn ordered_array_hashes_private_scratch_in_a_turn() {
        let graph = "U 1\nU 60\neffect Open(96) -\neffect ZeroWords 2 0 1\n\
            U 0\nU 80\neffect Carry 3 4\nwadd 6 0\neffect Head 6 6\nS 6 0\n\
            effect ZeroWords 8 0 5\nU 20\neffect HashOver 10 5 11\neffect Put 12 1 12\n\
            effect Carry 13 7\neffect Next 14 14\neffect Peek 8 1\neffect Return 16 16\n\
            effect Select 8 9 15 17\nO 18\nPROC ARRAY 3 2\n";
        let (caller, plan) = automatic(graph).unwrap();
        let child = plan.procedures.values().next().unwrap();
        let mut world = evmrun::World::new(&plan.root);
        world.deploy(child.address().unwrap(), &child.code);
        let out = world.call(&[]);
        assert_eq!(out.error, None);
        assert_eq!(
            evmrun::to_hex(&out.output),
            "290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e563"
        );
        assert!(plan
            .witness(&caller, "")
            .unwrap()
            .0
            .contains("array 3 0 1 "));
        assert!(automatic(&graph.replace("HashOver", "ReturnOver")).is_none());
    }

    #[test]
    fn ordered_array_resumes_selection_after_a_caller_guard() {
        let graph = "U 1\nU 60\neffect Open(96) -\neffect ZeroWords 2 0 1\n\
            effect Check 3 0\neffect Peek 4 1\nW 0\nwadd 5 6\neffect Put 5 1 7\n\
            effect Peek 8 1\neffect Return 9 9\nO 10\nPROC ARRAY 3 3 1 5\n";
        let (caller, plan) = automatic(graph).unwrap();
        let (rows, _) = plan.witness(&caller, "").unwrap();
        assert!(rows
            .lines()
            .nth(1)
            .unwrap()
            .starts_with("array 3 1 2 96 1 frame "));
        let child = plan.procedures.values().next().unwrap();
        let mut world = evmrun::World::new(&plan.root);
        world.deploy(child.address().unwrap(), &child.code);
        let input = U256::from(42).to_be_bytes::<32>();
        let result = world.call(&input);
        assert_eq!(result.error, None);
        assert_eq!(result.output, input);
        assert!(automatic(&graph.replace("3 3 1 5", "3 3 1 4")).is_none());
    }

    #[test]
    fn returning_buffer_keeps_the_pc_below_two_scalar_inputs() {
        // The caller sets two distinct words. Pass both across a boundary
        // and subtract them in order, after the PC has moved below them.
        let graph = "U 2\nU 60\nU 80\neffect Open(96) -\neffect ZeroWords 3 0 1\n\
            W 0\nW 32\neffect Put 4 1 5\neffect Put 7 2 6\n\
            effect Peek 8 1\neffect Peek 9 2\nwsub 9 10\neffect Put 10 1 11\n\
            effect Peek 12 1\neffect Return 13 13\nO 14\n";
        let parsed = crate::graph::parse(graph);
        let g = &parsed.graph;
        let root = parsed.outputs[0];
        let steps = spine(g, root).unwrap();
        let c = Candidate {
            fill: 1,
            start: 6,
            end: 7,
            skip: 4,
            weight: 0,
        };
        let body = ArrayBody::extract(g, &steps, &c).unwrap();
        assert_eq!(body.args, [9, 10]);
        let init = ArrayBody::extract(
            g,
            &steps,
            &Candidate {
                fill: 1,
                start: 2,
                end: 4,
                skip: 0,
                weight: 0,
            },
        )
        .unwrap();
        assert!(init.args.is_empty());
        let init = init.compile(&options()).unwrap();
        let update = body.compile(&options()).unwrap();
        // Exercise the same two-argument site alone and after a closed
        // initialization. Each jump must use its own argument count.
        for calls in [vec![&update], vec![&init, &update]] {
            let (caller, plan) = deploy(g, root, &calls, &options()).unwrap();
            let (rows, _) = plan.witness(&caller, "").unwrap();
            assert_eq!(rows.lines().count(), calls.len() + 1);
            let mut world = evmrun::World::new(&plan.root);
            for child in plan.procedures.values() {
                world.deploy(child.address().unwrap(), &child.code);
            }
            let input = [9, 4].map(|x| U256::from(x).to_be_bytes::<32>()).concat();
            let result = world.call(&input);
            assert_eq!(result.error, None);
            assert_eq!(result.output, U256::from(5).to_be_bytes::<32>());
        }
    }

    #[test]
    fn ordered_array_captures_only_the_live_word() {
        let parsed = crate::graph::parse(GRAPH);
        let g = &parsed.graph;
        let root = parsed.outputs[0];
        let steps = spine(g, root).unwrap();
        let body = ArrayBody::extract(
            g,
            &steps,
            &Candidate {
                fill: 1,
                start: 3,
                end: 4,
                skip: 1,
                weight: 0,
            },
        )
        .unwrap();
        assert_eq!(body.args, [4]);
        let (caller, plan) =
            deploy(g, root, &[&body.compile(&options()).unwrap()], &options()).unwrap();
        let (text, _) = plan.witness(&caller, "").unwrap();
        assert!(text
            .lines()
            .nth(1)
            .unwrap()
            .starts_with("array 3 1 1 96 1 "));
        let child = plan.procedures.values().next().unwrap();
        assert_eq!(child.prefix(), 64);
        let mut world = evmrun::World::new(&plan.root);
        world.deploy(child.address().unwrap(), &child.code);
        let input = U256::from(42).to_be_bytes::<32>();
        let out = world.call(&input);
        assert_eq!(out.error, None);
        assert_eq!(out.output, input);
    }
}

//! A projection owns its local graph and maps original node IDs to it.
//! The checker continues to read the unmodified, inline graph.
use super::steps::{self, effect, StepBody};
use super::*;
use crate::graph::Effect::{Back, Carry, Enter, Head, Open, Param};

pub(in crate::codegen::structured) struct Unit {
    pub built: Structured,
    pub sites: Vec<(usize, usize)>,
    pub bodies: usize,
    pub calls: usize,
}

impl Unit {
    pub(super) fn plain(built: Structured) -> Self {
        Self {
            built,
            sites: vec![],
            bodies: 0,
            calls: 0,
        }
    }
}

fn better(a: &Structured, b: &Structured, opt: &Options) -> bool {
    let size = |b: &Structured| b.code.len() + b.data.len();
    if opt.small || size(b) > opt.witness_limit {
        size(a) < size(b)
    } else {
        size(a) <= opt.witness_limit
            && a.hot_cost(opt) < b.hot_cost(opt)
            && a.whole.nowhere_dearer(&b.whole)
            && !a.turns_dearer(b)
    }
}

#[derive(Clone)]
pub(super) struct Projection {
    pub graph: FGraph,
    pub output: u32,
    // Original and projected loop binders. The local lowering and the
    // full word certificate number their graphs independently.
    pub carries: Vec<(u32, u32)>,
    pub ids: HashMap<u32, u32>,
}

// Copy just the reachable nodes, checking every effect retained by this
// account. A removed load or loop result used by the caller invalidates
// the cut even when buried in a rematerialized expression.
pub(super) fn project(
    graph: &FGraph,
    root: u32,
    local: FGraph,
    map: HashMap<u32, u32>,
    allowed: impl Fn(u32) -> bool,
) -> Option<Projection> {
    project_calls(graph, root, local, map, allowed, &Calls::default())
}

// A step exporting words uses the ordinary function ABI. The carries
// sequence its arguments and results with the caller's ordered effects.
#[derive(Default)]
pub(super) struct Calls {
    pub targets: HashMap<u32, usize>,
    bodies: Vec<Body>,
    // Local frames have a relocation in targets. A word body instead
    // names its function number and returns through WLoop.
    pub sites: HashMap<u32, (Option<u32>, Vec<u32>)>,
    pub exported: HashSet<u32>,
}

impl Calls {
    fn call(
        &self,
        graph: &mut FGraph,
        id: u32,
        node: FNode,
        map: &mut HashMap<u32, u32>,
    ) -> Option<u32> {
        let Some((body, results)) = self.sites.get(&id) else {
            return Some(graph.node(node));
        };
        let FNode::Effect(Enter, xs, Some(prev)) = node else {
            return None;
        };
        let Some(body) = body else {
            let mut tail = graph.node(node);
            for (k, &result) in results.iter().enumerate() {
                tail = graph.node(effect(crate::graph::Effect::LocalResult(k as u8), Some(tail), &[]));
                map.insert(result, tail);
            }
            return Some(tail);
        };
        let mut init = xs.words();
        let mut tail = graph.node(effect(Carry, Some(prev), &[*init.first()?]));
        init[0] = tail;
        let l = graph.loops.len() as u32;
        graph.loops.push(LoopSpec {
            body: *body,
            count: None,
            init,
            ainit: vec![],
        });
        // The call produces its whole result tuple at once. Give every
        // result a position before consuming any of them on the spine.
        let returned: Vec<_> = (0..results.len())
            .map(|i| graph.node(FNode::WLoop(l, i as u32)))
            .collect();
        for (&source, result) in results.iter().zip(returned) {
            tail = graph.node(effect(Carry, Some(tail), &[result]));
            map.insert(source, tail);
        }
        Some(tail)
    }
}

pub(super) fn project_calls(
    graph: &FGraph,
    root: u32,
    mut local: FGraph,
    mut map: HashMap<u32, u32>,
    allowed: impl Fn(u32) -> bool,
    calls: &Calls,
) -> Option<Projection> {
    let mut needed = vec![false; graph.nodes.len()];
    needed[root as usize] = true;
    for (i, node) in graph.nodes.iter().enumerate().rev() {
        if !needed[i] || calls.exported.contains(&(i as u32)) || map.contains_key(&(i as u32)) {
            continue;
        }
        if matches!(node, FNode::Effect(..)) && !allowed(i as u32) {
            return None;
        }
        for arg in node.reads() {
            if arg as usize >= i {
                return None;
            }
            needed[arg as usize] = true;
        }
    }
    local.tables.clone_from(&graph.tables);
    // Pure continuations can be numbered before the last write of
    // a step. They first become available at the return, in DAG order.
    let mut delayed = Vec::new();
    for (i, n) in graph.nodes.iter().enumerate() {
        let id = i as u32;
        if !needed[i] || calls.exported.contains(&id) || map.contains_key(&id) {
            continue;
        }
        if !calls.sites.is_empty() && n.reads().iter().any(|v| !map.contains_key(v)) {
            if !Shape::pure(n) && !matches!(n, FNode::Ite(..)) {
                return None;
            }
            delayed.push((id, *n));
            continue;
        }
        let new = n.reading(|v| map[&v]);
        let target = calls.call(&mut local, id, new, &mut map)?;
        map.insert(id, target);
        if calls.sites.contains_key(&id) {
            for (source, value) in delayed.drain(..) {
                if value.reads().iter().any(|v| !map.contains_key(v)) {
                    return None;
                }
                map.insert(source, local.node(value.reading(|v| map[&v])));
            }
        }
    }
    if !delayed.is_empty() {
        return None;
    }
    let carries = map
        .iter()
        .filter_map(|(&source, &id)| {
            matches!(local.nodes[id as usize], FNode::Effect(Carry, ..)).then_some((source, id))
        })
        .collect();
    Some(Projection {
        graph: local,
        output: *map.get(&root)?,
        carries,
        ids: map,
    })
}

// Straight updates returning words share the word ABI, but a buffer
// access can end a span before the next jump. Supply its return depth
// at every instruction, just as for an entered local frame.
fn stack_sites(
    built: &Structured,
    low: &Lowered,
    places: &Places,
    local: Option<usize>,
) -> Option<Vec<(usize, usize)>> {
    let mut sites = built.frame_sites(low, places, local)?;
    if local.is_some() {
        return Some(sites);
    }
    let mut functions = BTreeMap::new();
    gather(low, places, &mut functions);
    let mut visited = HashSet::new();
    for &(at, id) in &built.calls {
        let Some(&(body, _, args, _)) = functions.get(&id) else {
            continue;
        };
        if !visited.insert(id)
            || !body
                .ops
                .iter()
                .any(|op| matches!(op, LOp::Effect(Open(_), ..)))
        {
            continue;
        }
        let (mut pc, _) = wide::target(&built.code, at)?;
        let mut stack = depth::Frame {
            height: args + 1,
            above: 0,
        };
        loop {
            let op = *built.code.get(pc)?;
            if op == 0x56 {
                break;
            }
            if op == 0x57 {
                return None;
            }
            sites.push((pc, stack.above));
            stack.step(op).ok()?;
            pc += 1 + outline::push_len(op);
        }
    }
    sites.sort_unstable();
    sites.dedup();
    Some(sites)
}

fn link_words(built: &mut Structured) -> (usize, usize) {
    // Word targets are linked offsets now. Only step and remote
    // calls still need relocation by the enclosing frame.
    let mut bodies = HashSet::new();
    let mut calls = 0;
    built.calls.retain(|&(at, id)| {
        if region::arity(id).is_some() {
            return true;
        }
        built.jumps.push(at);
        bodies.insert(id);
        calls += 1;
        false
    });
    built.jumps.sort_unstable();
    (bodies.len(), calls)
}

// Scratch is fixed for both halves of a split and for local calls.
// Only the source entry can ask the exporter for a different drawing.
#[derive(Clone, Copy)]
enum Frame<'a> {
    // Record whether a fixed frame would have rejected any trial, even
    // when the selected unit did not need more scratch.
    Root(&'a std::cell::Cell<bool>),
    Fixed,
    Local(usize),
}

// The cut search and its gas trials use the same lowering and source IDs.
pub(super) struct Schedule {
    pub analysis: Analysis,
    places: Places,
    binder: Vec<u32>,
}

pub(super) fn prepare(
    projection: &Projection,
    targets: &HashMap<u32, usize>,
    bodies: &[Body],
    order: Option<&Shared>,
) -> Result<Schedule, LayoutError> {
    let Projection {
        graph,
        output: root,
        carries,
        ..
    } = projection;
    let (graph, root) = order.map_or((graph, *root), |g| (&g.graph, g.outputs[0]));
    let low = crate::lower::lower_structured(graph, &[root], bodies, &[]);
    let mut updates = HashMap::new();
    for (&source, &target) in targets {
        let mut projected = *projection.ids.get(&source).ok_or("missing update")?;
        while let FNode::Effect(crate::graph::Effect::LocalResult(_), _, Some(prev)) =
            projection.graph.nodes[projected as usize]
        {
            projected = prev;
        }
        let node = order.map_or(projected, |g| g.to[projected as usize]);
        let at = low.at(node).ok_or("missing lowered update")?;
        if updates.insert(at, target).is_some() {
            return Err("merged ordered updates".into());
        }
    }
    let places = Places {
        number: crate::lower::Numbering::default().of(&low).of,
        inner: low
            .loops
            .iter()
            .map(|lp| Places {
                node: (0..lp.body.ops.len() as u32).collect(),
                ..Default::default()
            })
            .collect(),
        updates,
        node: (0..low.ops.len() as u32).collect(),
        ..Default::default()
    };
    let mut binder = vec![u32::MAX; low.ops.len()];
    for &(source, id) in carries {
        let node = order.map_or(id, |g| g.to[id as usize]);
        if let Some(at) = low.at(node) {
            binder[at as usize] = source;
        }
    }
    Ok(Schedule {
        analysis: Analysis::new(low),
        places,
        binder,
    })
}

fn options(opt: &Options, remat: bool, pin_wide: bool) -> Options {
    Options {
        places: opt.places.max(16),
        deep_operands: true,
        bounded_joins: true,
        pressure: true,
        remat,
        pin_wide,
        shapes: false,
        under: true,
        objects: false,
        project: false,
        ..*opt
    }
}

fn bind(built: &mut Structured, binder: &[u32]) {
    for slot in built.head_stacks.iter_mut().flatten() {
        *slot = binder.get(*slot as usize).copied().unwrap_or(u32::MAX);
    }
}

impl Schedule {
    pub(super) fn trial(
        &self,
        opt: &Options,
        remat: bool,
        pin_wide: bool,
    ) -> Result<Structured, LayoutError> {
        let mut built = self.analysis.emit_cached(&self.places, &options(opt, remat, pin_wide), 0, None)?;
        bind(&mut built, &self.binder);
        Ok(built)
    }

    pub(super) fn emit(
        &self,
        opt: &Options,
        remat: bool,
        pin_wide: bool,
    ) -> Result<Structured, LayoutError> {
        let built = self.trial(opt, remat, pin_wide)?;
        if !built.under.is_empty() {
            return Err(LayoutError::scratch(&built.under, true));
        }
        Ok(built)
    }
}

fn remember(scratch: &mut Option<LayoutError>, e: &LayoutError) {
    if matches!(
        e,
        LayoutError::ScratchOverlap { .. } | LayoutError::UnderBuffer { .. }
    ) {
        if !e.requests().is_empty() || scratch.is_none() {
            *scratch = Some(e.clone());
        }
    }
}

fn schedule(
    projection: &Projection,
    opt: &Options,
    calls: &Calls,
    frame: Frame<'_>,
    words: &[WordSite],
    profile: Option<&HeatProfile>,
    scratch: &mut Option<LayoutError>,
) -> Result<Unit, LayoutError> {
    let local = match frame {
        Frame::Local(args) => Some(args),
        _ => None,
    };
    let bodies = &calls.bodies;
    let Projection {
        graph,
        output: root,
        ..
    } = projection;
    // Compute each expression at its first use in this account.
    // A turn that leaves cannot lend a carried word to its continuation.
    // A graph already in first-use order still needs the identity map
    // for factoring the word calls of this projection.
    let order = Shared::first_use(graph, &[*root], &[], false, false).or_else(|| {
        if words.is_empty() {
            return None;
        }
        Shared::of(
            graph,
            &[*root],
            bodies,
            &[],
            false,
            crate::words::AtOnce::Nowhere,
        )
        .ok()
    });
    let Schedule {
        mut analysis,
        places,
        binder,
    } = prepare(projection, &calls.targets, bodies, order.as_ref())?;
    let options = options(opt, true, false);
    if let (Some(profile), Some(copy)) = (profile, order.as_ref()) {
        analysis = analysis.with_profile(profile, &projection.graph, copy);
    }
    // Keep a redraw request for the split planner if every feasible
    // alternative fails to fit. Never select it inside a fixed frame.
    let emit_trial = |analysis: &Analysis, places: &Places| {
        let built = analysis.emit_cached(places, &options, 0, None)?;
        if !built.under.is_empty() {
            if !matches!(frame, Frame::Root(_))
                || order
                    .as_ref()
                    .is_some_and(|g| g.graph.opens() != graph.opens())
            {
                let mapped = local.is_none() && order.as_ref().is_none_or(|g|
                    g.graph.opens() == graph.opens());
                return Err(LayoutError::scratch(&built.under, mapped));
            }
            if let Frame::Root(changed) = frame { changed.set(true); }
        }
        Ok(built)
    };
    let inline = emit_trial(&analysis, &places).inspect_err(|e| remember(scratch, e));
    let inline = inline.and_then(|mut built| {
        let sites = if local.is_some() || !bodies.is_empty() {
            stack_sites(&built, analysis.low(), &places, local).ok_or("invalid local frame")?
        } else {
            vec![]
        };
        let (bodies, calls) = link_words(&mut built);
        Ok(Unit {
            built,
            sites,
            bodies,
            calls,
        })
    });
    let why = inline.as_ref().err().cloned();
    let mut best = inline.ok();
    if let Some(shared) = order.as_ref().filter(|_| !words.is_empty()) {
        let words = words
            .iter()
            .filter_map(|w| w.moved(&projection.ids))
            .collect::<Vec<_>>();
        for mode in [ProcedureTrial::All, ProcedureTrial::Declared] {
            let Some(trial) = analysis.procedures(shared, &words, &places, &options, mode) else {
                continue;
            };
            let Some(locations) = positions(analysis.low(), trial.low(), &places) else {
                continue;
            };
            let Ok(mut built) =
                emit_trial(&trial, &locations).inspect_err(|e| remember(scratch, e))
            else {
                continue;
            };
            if built.objects || built.wide_offsets {
                continue;
            }
            if best
                .as_ref()
                .is_some_and(|b| !better(&built, &b.built, opt))
            {
                continue;
            }
            let Some(sites) = stack_sites(&built, trial.low(), &locations, local) else {
                continue;
            };
            let (bodies, calls) = link_words(&mut built);
            best = Some(Unit {
                built,
                sites,
                bodies,
                calls,
            });
        }
    }
    let mut unit = best.ok_or_else(|| why.unwrap_or_else(|| "missing unit".into()))?;
    bind(&mut unit.built, &binder);
    Ok(unit)
}

impl Projection {
    pub(super) fn root(g: &FGraph, output: u32) -> Self {
        let ids = (0..g.nodes.len() as u32).map(|id| (id, id)).collect();
        let carries = g
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(id, n)| {
                matches!(n, FNode::Effect(Carry, ..)).then_some((id as u32, id as u32))
            })
            .collect();
        Self {
            graph: g.clone(),
            output,
            carries,
            ids,
        }
    }
}

struct Bodies<'a> {
    words: &'a [WordSite],
    steps: Vec<StepBody>,
}

impl StepBody {
    fn frame(&self, original: &FGraph) -> Projection {
        self.frame_at(original, None)
    }

    pub(super) fn frame_at(&self, original: &FGraph, base: Option<u16>) -> Projection {
        let mut graph = FGraph::over(original.modulus);
        graph.tables.clone_from(&original.tables);
        let mut prev = None;
        let mut moved = vec![0; self.shape.len()];
        for (i, &slot) in self.params.iter().enumerate() {
            if base.is_some() || self.results.is_empty() {
                let param = graph.node(effect(Param(i as u8), prev, &[]));
                moved[slot] = param;
                prev = Some(param);
            } else {
                moved[slot] = graph.node(FNode::WVar(i as u32));
            }
        }
        // The caller owns the scratch prefix, including parked words.
        let open = graph.node(effect(Open(base.unwrap_or(0)), prev, &[]));
        for (i, node) in self.shape.iter().enumerate() {
            if self.params.contains(&i) {
                continue;
            }
            let mut n = node.reading(|v| moved[v as usize]);
            if let FNode::Effect(_, _, pred @ None) = &mut n {
                *pred = Some(open);
            }
            // An ordered choice stays an arithmetic mask across the
            // function boundary. Both operands are already sequenced.
            if base.is_some() || !self.results.is_empty() {
                if let FNode::Ite(c, x, y) = n {
                    let zero = graph.node(FNode::IsZero(c));
                    let diff = graph.node(FNode::WSub(y, x));
                    let scaled = graph.node(FNode::WMul(diff, zero));
                    n = FNode::WAdd(x, scaled);
                }
            }
            moved[i] = graph.node(n);
        }
        let ids = self.sites[0]
            .ids
            .iter()
            .copied()
            .zip(moved.iter().copied())
            .collect();
        Projection {
            graph,
            output: *moved.last().unwrap(),
            carries: vec![],
            ids,
        }
    }

    fn returning(&self, g: &FGraph) -> Option<Body> {
        // A loop returns through its closing fork. Only a straight
        // continuation has one stack of result words at the end.
        if self.params.is_empty()
            || self
                .shape
                .iter()
                .any(|n| matches!(n, FNode::Effect(Head, ..)))
        {
            return None;
        }
        let mut graph = self.frame(g).graph;
        let FNode::Effect(Back, words, Some(mut prev)) = graph.nodes.pop()? else {
            return None;
        };
        let mut results = Vec::new();
        for value in words.words() {
            prev = graph.node(effect(Carry, Some(prev), &[value]));
            results.push(prev);
        }
        Some(Body::plain(graph, results))
    }

    fn compile(
        &self,
        g: &FGraph,
        opt: &Options,
        words: &[WordSite],
        scratch: &mut Option<LayoutError>,
    ) -> Option<(Unit, Callee)> {
        let frame = self.frame(g);
        let args = self.params.len();
        let options = Options {
            region: None,
            ..*opt
        };
        let unit = emit(&frame, &options, words, Frame::Local(args), None, scratch).ok()?;
        let b = &unit.built;
        if !b.calls.is_empty()
            || !b.relocs.is_empty()
            || !b.rom.is_empty()
            || !b.external_rom.is_empty()
            || b.wide_offsets
        {
            return None;
        }
        let peak = depth::shared_from(&b.code, &unit.sites, Some(args)).ok()?;
        let gas = b.gas.try_into().ok()?;
        Some((unit, Callee { args, peak, gas }))
    }
}

impl Bodies<'_> {
    fn extract(
        self,
        p: &Projection,
        opt: &Options,
        frame: Frame<'_>,
        scratch: &mut Option<LayoutError>,
    ) -> Option<Unit> {
        let g = &p.graph;
        let mut graph = g.clone();
        let mut calls = Calls::default();
        let mut frames = Vec::new();
        let mut bypass = HashMap::new();
        let mut taken = BTreeSet::new();
        let mut region = opt.region.unwrap_or(Callee {
            args: 0,
            peak: 0,
            gas: 0,
        });
        let words: Vec<_> = self.words.iter().filter_map(|w| w.moved(&p.ids)).collect();
        for mut body in self.steps {
            if frames.len() >= 1023 {
                continue;
            }
            body.sites
                .retain(|s| taken.range(s.first..=s.end).next().is_none());
            if body.sites.len() < 2 {
                continue;
            }
            let local_frame = if body.results.is_empty() {
                let Some(frame) = body.compile(g, opt, &words, scratch) else {
                    continue;
                };
                Some(frame)
            } else {
                let Some(function) = body.returning(g) else {
                    continue;
                };
                calls.bodies.push(function);
                None
            };
            for site in &body.sites {
                let args: Vec<_> = body.params.iter().map(|&i| site.ids[i]).collect();
                graph.nodes[site.end as usize] = effect(Enter, Some(site.before), &args);
                if local_frame.is_some() {
                    calls.targets.insert(site.end, frames.len());
                } else {
                    let results = body
                        .results
                        .iter()
                        .map(|&i| site.ids[i as usize])
                        .collect::<Vec<_>>();
                    calls
                        .exported
                        .extend(results.iter().copied().filter(|&r| r != site.end));
                    calls
                        .sites
                        .insert(site.end, (Some((calls.bodies.len() - 1) as u32), results));
                }
                taken.extend(site.first..=site.end);
                bypass.extend(site.bypass.iter().copied());
                if site.end != site.last {
                    bypass.insert(site.last, site.end);
                }
            }
            let Some((unit, callee)) = local_frame else {
                continue;
            };
            region.args = region.args.max(callee.args);
            region.peak = region.peak.max(callee.peak);
            region.gas = region.gas.max(callee.gas);
            frames.push((unit, callee));
        }
        if frames.is_empty() && calls.bodies.is_empty() {
            return None;
        }
        // Several successive loop exits can lead to the same continuation.
        let replace = |mut x| {
            while let Some(&v) = bypass.get(&x) {
                x = v;
            }
            x
        };
        for node in &mut graph.nodes {
            *node = node.reading(replace);
        }
        let mut caller = project_calls(
            &graph,
            replace(p.output),
            FGraph::over(g.modulus),
            HashMap::new(),
            |id| {
                !taken.contains(&id)
                    || calls.targets.contains_key(&id)
                    || calls.sites.contains_key(&id)
            },
            &calls,
        )?;
        caller.carries = p
            .carries
            .iter()
            .filter_map(|&(orig, id)| Some((orig, *caller.ids.get(&id)?)))
            .collect();
        let options = Options {
            region: if frames.is_empty() {
                opt.region
            } else {
                Some(region)
            },
            ..*opt
        };
        let mut pending = None;
        let result = schedule(&caller, &options, &calls, frame, &words, None, &mut pending);
        // Extraction can remove nested buffers. Translate each request
        // back through the projection instead of renumbering the entry.
        let mut u = if pending.is_some() || result.as_ref().is_ok_and(|u| !u.built.under.is_empty()) {
            let opens = |g: &FGraph| {
                g.nodes
                    .iter()
                    .enumerate()
                    .filter_map(|(id, n)| {
                        matches!(n, FNode::Effect(Open(_), ..)).then_some(id as u32)
                    })
                    .collect::<Vec<_>>()
            };
            let sources: HashMap<_, _> = opens(g)
                .into_iter()
                .enumerate()
                .filter_map(|(k, id)| Some((*caller.ids.get(&id)?, k)))
                .collect();
            let ids = opens(&caller.graph);
            let original = |k| sources.get(ids.get(k)?).copied();
            if let Some(e) = pending {
                remember(scratch, &e.remap_buffer(original));
            }
            let mut u = result.ok()?;
            for raise in &mut u.built.under {
                raise.buffer = original(raise.buffer)?;
            }
            u
        } else {
            result.ok()?
        };
        if frames.is_empty() {
            return Some(u);
        }
        u.sites = u
            .built
            .link_effects(&u.sites, &frames, calls.targets.len())
            .ok()?;
        u.bodies += frames.len();
        u.calls += calls.targets.len();
        for (inner, _) in frames {
            u.bodies += inner.bodies;
            u.calls += inner.calls;
        }
        Some(u)
    }
}

fn emit(
    p: &Projection,
    opt: &Options,
    words: &[WordSite],
    frame: Frame<'_>,
    profile: Option<&HeatProfile>,
    scratch: &mut Option<LayoutError>,
) -> Result<Unit, LayoutError> {
    let inline = schedule(p, opt, &Calls::default(), frame, words, profile, scratch);
    let bodies = Bodies {
        words,
        steps: steps::discover(&p.graph, p.output),
    };
    if !bodies.steps.is_empty() {
        // A nested body shares its enclosing account's byte budget.
        let oversized = inline.as_ref().map_or(true, |u| {
            u.built.code.len() + u.built.data.len() > opt.witness_limit
        });
        let selection = Options {
            small: opt.small || oversized,
            ..*opt
        };
        if let Some(candidate) = bodies.extract(p, &selection, frame, scratch) {
            if inline
                .as_ref()
                .ok()
                .is_none_or(|u| better(&candidate.built, &u.built, opt))
            {
                return Ok(candidate);
            }
        }
    }
    inline
}

pub(super) fn root_unit(
    graph: &FGraph,
    output: u32,
    opt: &Options,
    words: &[WordSite],
    profile: Option<&HeatProfile>,
    redraw: Option<&std::cell::Cell<bool>>,
) -> Option<Unit> {
    if !graph.loops.is_empty()
        || !graph
            .nodes
            .iter()
            .any(|n| matches!(n, FNode::Effect(Open(_), ..)))
    {
        return None;
    }
    let p = Projection::root(graph, output);
    let frame = redraw.filter(|_| opt.region.is_none()).map_or(Frame::Fixed, Frame::Root);
    let u = emit(&p, opt, words, frame, profile, &mut None).ok()?;
    if std::env::var_os("TARN_TIME").is_some() {
        println!(
            "  [unit] {} B, {} bodies, {} calls",
            u.built.code.len() + u.built.data.len(),
            u.bodies,
            u.calls
        );
    }
    Some(u)
}

pub(super) fn scheduled_unit(
    p: &Projection,
    opt: &Options,
    words: &[WordSite],
    scratch: &mut Option<LayoutError>,
) -> Result<Unit, LayoutError> {
    emit(p, opt, words, Frame::Fixed, None, scratch)
}
#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> String {
        let mut graph = String::from("U 1\nU 60\nW 0\neffect Open(96) -\neffect ZeroWords 3 0 1\n");
        let mut rows = String::new();
        for n in 1..=3 {
            let first = graph.lines().count();
            graph += &format!("effect Peek {} 1\nU {n}\n", first - 1);
            graph += &format!("wadd {first} {}\n", first + 1);
            for i in 2..22 {
                graph += &format!("wadd {} 2\n", first + i);
            }
            graph += &format!("effect Put {first} 1 {}\n", first + 22);
            rows += &format!("PROC EFFECT {first} {} 1 1\n", first + 23);
        }
        let at = graph.lines().count();
        graph += &format!(
            "effect Peek {} 1\neffect Return {at} {at}\nO {}\n",
            at - 1,
            at + 1
        );
        graph + &rows
    }

    fn trial(text: &str) -> Option<(Structured, Outlined)> {
        let src = crate::graph::parse(text);
        Structured::effect_procedures(
            &src.graph,
            &src.outputs,
            &WordSite::read(text),
            &Options {
                zero_offset: Some(65535),
                small: true,
                witness_limit: 24576,
                ..Default::default()
            },
            None,
            true,
        )
    }

    #[test]
    fn redraws_a_root_with_words_live_across_a_buffer() {
        let lay = |base: usize| {
            let mut text = (0..24)
                .map(|i| format!("W {}\n", 32 * i))
                .collect::<String>();
            for i in 0..24 {
                let prev = if i == 0 {
                    "-".to_string()
                } else {
                    (23 + i).to_string()
                };
                text += &format!("effect SLoad {prev} {i}\n");
            }
            text += &format!("effect SStore 47 0 1\neffect Open({base}) 48\nU {base:x}\neffect Put 49 50 24\nU 20\neffect HashBytes({base},1,0) 51 52 25\n");
            let mut sum = 53;
            for i in 0..48 {
                text += &format!("wadd {sum} {}\n", 24 + i % 24);
                sum += 1;
            }
            text += &format!("effect Return 53 {sum}\nO {}\n", sum + 1);
            let p = crate::graph::parse(&text);
            let changed = std::cell::Cell::new(false);
            let built = root_unit(&p.graph, p.outputs[0], &Options::default(), &[], None, Some(&changed))
                .unwrap().built;
            assert_eq!(changed.get(), !built.under.is_empty());
            built
        };
        let first = lay(64);
        let &[Raise {
            buffer: 0, base, ..
        }] = first.under.as_slice()
        else {
            panic!("{:?}", first.under)
        };
        assert!(base > 64);
        assert!(lay(base).under.is_empty());
    }

    // Keep storage reads live across three repeated writes. The call and
    // the inline schedules park different numbers of words below Open.
    fn under_pressure(live: usize) -> Projection {
        let mut s = String::from("U 1\nU 0\nW 0\neffect SLoad - 2\n");
        for i in 1..live {
            s += &format!("effect SLoad {} 2\n", i + 2);
        }
        s += &format!(
            "effect Open(0) {}\neffect ZeroWords {} 0 1\n",
            live + 2,
            live + 3
        );
        for k in 1..=3 {
            let at = s.lines().count();
            s += &format!("effect Peek {} 1\nU {k}\nwadd {at} {}\n", at - 1, at + 1);
            for i in at + 2..at + 7 {
                s += &format!("wadd {i} 2\n");
            }
            s += &format!("effect Put {at} 1 {}\n", at + 7);
        }
        let at = s.lines().count();
        s += &format!("effect Peek {} 1\n", at - 1);
        for i in 0..live {
            s += &format!("wadd {} {}\n", at + i, 3 + i);
        }
        s += &format!("effect Return {at} {}\nO {}\n", at + live, at + live + 1);
        let p = crate::graph::parse(&s);
        Projection::root(&p.graph, p.outputs[0])
    }

    #[test]
    fn child_keeps_feasible_schedule() {
        let p = under_pressure(15);
        let opt = Options {
            runs: 100_000,
            witness_limit: 24576,
            zero_offset: Some(65535),
            ..Default::default()
        };
        // The cheaper inline schedule only works after a redraw.
        let entry = emit(&p, &opt, &[], Frame::Root(&std::cell::Cell::new(false)), None, &mut None).unwrap();
        assert!(!entry.built.under.is_empty());
        let child = scheduled_unit(&p, &opt, &[], &mut None).unwrap();
        assert!(child.built.under.is_empty());
        assert_eq!((child.bodies, child.calls), (1, 3));
        assert!(!better(&child.built, &entry.built, &opt));
    }

    #[test]
    fn only_a_fitting_root_without_a_deployment_can_request_scratch() {
        let p = under_pressure(17);
        let trial = |redraw, small, witness_limit| {
            let opt = Options {
                small,
                witness_limit,
                runs: 100_000,
                zero_offset: Some(65535),
                ..Default::default()
            };
            Structured::effect_procedures(&p.graph, &[p.output], &[], &opt, None, redraw)
        };
        let (built, outline) = trial(true, true, 24576).unwrap();
        assert!(!built.under.is_empty() && outline.bodies == 1);
        assert!(trial(false, true, 24576).is_none());
        assert!(trial(true, true, built.linked().len() - 1).is_none());
        // The inline winner has no shared body to justify a retry.
        assert!(trial(true, false, 24576).is_none());
    }

    #[test]
    fn returning_bodies_share_the_literal_pool() {
        use std::sync::Arc;
        let text = fixture().replace("effect Return 77 77", "effect Return 77 5 29 53");
        let mut p = crate::graph::parse(&text);
        Arc::make_mut(&mut p.graph.tables).push(vec![U256::MAX; 1024]);
        let step = steps::discover(&p.graph, p.outputs[0])
            .into_iter()
            .find(|b| b.sites.len() == 3 && !b.results.is_empty())
            .unwrap();
        let bodies: Vec<_> = (0..8).map(|_| step.returning(&p.graph).unwrap()).collect();
        for body in &bodies {
            assert!(Arc::ptr_eq(&body.graph.tables, &p.graph.tables));
        }
        let low = crate::lower::lower_structured(&p.graph, &p.outputs, &[], &[]);
        assert!(Arc::ptr_eq(&low.tables, &p.graph.tables));
        Arc::make_mut(&mut p.graph.tables)[0][0] = U256::ZERO;
        assert_eq!(bodies[0].graph.tables[0][0], U256::MAX);
    }

    #[test]
    fn update_frames_pass_distinct_literals_and_keep_the_buffer_open() {
        let (built, outline) = trial(&fixture()).unwrap();
        assert_eq!((outline.bodies, outline.calls), (1, 3));
        assert!(built.calls.is_empty());
        let world = evmrun::World::new(&built.linked());
        for b in [0, 2, 19] {
            let out = world.call(&U256::from(b).to_be_bytes::<32>());
            assert!(out.error.is_none());
            assert_eq!(out.output, U256::from(6 + 60 * b).to_be_bytes::<32>());
        }
    }

    #[test]
    fn escaping_reads_return_on_the_stack_and_legacy_rows_are_ignored() {
        let text = fixture();
        let (built, outline) =
            trial(&text.replace("effect Return 77 77", "effect Return 77 5 29 53")).unwrap();
        assert_eq!(outline.calls, 3);
        let result = evmrun::World::new(&built.linked()).call(&[0; 32]);
        assert_eq!(
            result.output,
            [0, 1, 3]
                .into_iter()
                .flat_map(|v| U256::from(v).to_be_bytes::<32>())
                .collect::<Vec<_>>()
        );
        let text = text.split("PROC EFFECT").next().unwrap();
        assert_eq!(trial(text).unwrap().1.calls, 3);
    }

    #[test]
    fn returned_words_keep_their_stack_order() {
        let text = fixture().replace("effect Return 77 77", "effect Return 77 5 7 29 31 53 55");
        let (built, outline) = trial(&text).unwrap();
        assert_eq!((outline.bodies, outline.calls), (1, 3));
        let result = evmrun::World::new(&built.linked()).call(&[0; 32]);
        let expected = [0, 1, 1, 3, 3, 6]
            .map(|v| U256::from(v).to_be_bytes::<32>())
            .concat();
        assert_eq!(result.output, expected);
    }

    #[test]
    fn a_shared_step_calls_a_shorter_step_and_word_body() {
        let mut text = String::from("U 1\nU 60\nW 0\neffect Open(96) -\neffect ZeroWords 3 0 1\n");
        let mut rows = String::new();
        for n in 1..=3 {
            for k in 0..2 {
                let at = text.lines().count();
                text += &format!(
                    "effect Peek {} 1\nU {}\nwadd {at} {}\n",
                    at - 1,
                    n + k,
                    at + 1
                );
                for i in at + 2..at + 22 {
                    text += &format!("wadd {i} 2\n");
                }
                text += &format!("effect Put {at} 1 {}\n", at + 22);
            }
            let at = text.lines().count();
            text += &format!("effect Peek {} 1\n", at - 1);
            for start in [at, at + 24, at + 48] {
                for i in start..start + 24 {
                    text += &format!("wmul {i} 2\n");
                }
                rows += &format!("PROC 3 2 {start} 2 {}\n", start + 24);
            }
            text += &format!("effect Put {at} 1 {}\n", at + 72);
        }
        let at = text.lines().count();
        text += &format!(
            "effect Peek {} 1\neffect Return {at} {at}\nO {}\n",
            at - 1,
            at + 1
        );
        let (built, outline) = trial(&(text + &rows)).unwrap();
        assert_eq!((outline.bodies, outline.calls), (3, 8));
        let world = evmrun::World::new(&built.linked());
        let out = world.call(&U256::from(1).to_be_bytes::<32>());
        assert_eq!(out.error, None);
        assert_eq!(out.output, U256::from(135).to_be_bytes::<32>());
    }
}

#[test]
fn fixed_frame_requests_every_buffer_in_one_redraw() {
    let raise = |buffer, base| Raise { buffer, base, words: 1 };
    let error = LayoutError::scratch(&[raise(0, 96), raise(1, 64), raise(0, 32)], true)
        .remap_buffer(|i| Some(3 - i));
    assert_eq!(error.requests(), BTreeMap::from([(2, 64), (3, 96)]));
}

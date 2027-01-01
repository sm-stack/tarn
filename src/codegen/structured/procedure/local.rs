//! A held call borrows one fixed array, with no caller memory facts.
//! Hardware stack words below the arguments are outside the child's frame.
mod discover;
mod placement;
#[cfg(test)]
mod tests;
mod witness;

use super::*;
use crate::graph::Effect::{Carry, Enter, Open};
use discover::{Group, Interval};
use steps::{effect, Site};
use unit::Projection;

fn diagnostic(helper: u32, sites: usize, reason: impl std::fmt::Display) {
    if std::env::var_os("TARN_TIME").is_some() {
        println!("  [local] helper {helper}, {sites} sites: {reason}");
    }
}

struct Child {
    group: Group,
    code: Structured,
    summary: depth::Summary,
}

fn schedule(
    p: &Projection,
    targets: &HashMap<u32, usize>,
    costs: &[u32],
    opt: &Options,
) -> Result<Structured, LayoutError> {
    let mut failure = LayoutError::Other("no local schedule".into());
    let mut best: Option<Structured> = None;
    for steady in [false, true] {
        let order = Shared::first_use(&p.graph, &[p.output], &[], false, steady);
        if steady && order.is_none() {
            continue;
        }
        let Ok(mut schedule) = unit::prepare(p, targets, &[], order.as_ref()) else {
            continue;
        };
        schedule.analysis.local_costs.extend_from_slice(costs);
        for pin in [false, true] {
            if pin
                && !schedule
                    .analysis
                    .low()
                    .ops
                    .iter()
                    .any(|op| matches!(op, LOp::Num(c) | LOp::Const(c) if c.byte_len() >= 8))
            {
                continue;
            }
            let b = match schedule.trial(opt, true, pin) {
                Ok(b) => b,
                Err(e @ LayoutError::Unlinked { .. }) => {
                    failure = e;
                    continue;
                }
                Err(_) => continue,
            };
            if b.objects
                || b.refs.iter().any(|&(_, offset)| offset >= b.data.len())
                || b.methods.iter().any(|m| m.selector.is_some())
                || b.wide_offsets
                || !b.rom.is_empty()
                || !b.external_rom.is_empty()
                || b.relocs
                    .iter()
                    .any(|r| !matches!(r.kind, RelocKind::CodeEnd(_)))
            {
                continue;
            }
            let score = |f: &Structured| {
                let (bytes, fits) = f.inline_size(opt).unwrap_or((usize::MAX, false));
                (
                    !f.under.is_empty(),
                    !fits,
                    if opt.small || !fits { bytes } else { 0 },
                    f.hot_cost(opt),
                )
            };
            if best.as_ref().is_none_or(|old| score(&b) < score(old)) {
                best = Some(b);
            }
        }
    }
    best.ok_or(failure)
}

impl Child {
    // Held trip counts are opaque during compilation. Price their actual
    // values at the call edge without specializing the shared bytecode.
    fn charge(&self, g: &FGraph, site: &Site) -> Option<u32> {
        let mut counts = BTreeMap::new();
        let mut visit = |id: u32| {
            if let FNode::Effect(crate::graph::Effect::Select, xs, Some(head)) =
                g.nodes[id as usize]
            {
                if let FNode::Lt(_, n) = g.nodes[xs.words()[0] as usize] {
                    if let FNode::Num(count) = g.nodes[n as usize] {
                        counts.insert(head, count.saturating_to::<u64>());
                    }
                }
            }
        };
        for &id in &site.ids {
            visit(id);
        }
        for &(id, _) in &site.bypass {
            visit(id);
        }
        let heat = &self.code.heat;
        let heads = |&&id: &&u32| {
            matches!(
                g.nodes[id as usize],
                FNode::Effect(crate::graph::Effect::Head, ..)
            )
        };
        let mut source: Vec<_> = site.ids.iter().filter(heads).copied().collect();
        source.sort_unstable();
        let mut trips = BTreeMap::new();
        if source.len() == heat.heads.len() {
            for (id, &head) in source.into_iter().zip(heat.heads.keys()) {
                if let Some(&n) = counts.get(&id) {
                    trips.insert(head, n);
                }
            }
        }
        let count = |id| trips.get(&id).copied().unwrap_or_else(|| heat.trips(id));
        let mut gas = self.code.gas;
        for (&id, &turn) in heat.latches.iter().zip(&self.code.whole.turns) {
            let visits = heat
                .heads
                .get(&id)?
                .parents
                .iter()
                .fold(count(id), |n, &outer| n.saturating_mul(count(outer)));
            gas = gas.saturating_add(visits.saturating_mul(u64::from(turn)));
        }
        u32::try_from(gas).ok()
    }

    // A site buys the bytes it saves at its own execution frequency.
    // The complete frame comparison below also charges the shared copy.
    fn pays(&self, i: &Interval, price: &Objective) -> bool {
        let bytes = self.code.code.len() as isize - (8 + self.group.body.params.len()) as isize;
        price.gain(bytes, 1, i.weight, outline::THERE_AND_BACK) > 0
    }

    fn compile(g: &FGraph, group: Group, opt: &Options) -> Option<Self> {
        let p = group.body.frame_at(g, Some(group.window.base));
        let code = schedule(
            &p,
            &HashMap::new(),
            &[],
            &Options {
                region: None,
                frame_order: 0,
                ..*opt
            },
        )
        .ok()?;
        let body = &group.body;
        let summary = depth::frame(
            &code,
            0,
            body.params.len() + 1,
            body.results.len(),
            &HashMap::new(),
        )
        .ok()?;
        Some(Self {
            group,
            code,
            summary,
        })
    }
}

#[derive(Clone, Copy)]
struct Call<'a> {
    child: usize,
    site: &'a Site,
    interval: &'a Interval,
}

struct Linked<'a> {
    code: Structured,
    calls: Vec<Call<'a>>,
    pcs: Vec<usize>,
    quiet: Vec<usize>,
    sites: Vec<(usize, usize)>,
}

// Site intervals, loop hints and child graphs always use source IDs.
// Only the caller, including unselected sites, uses the checked MAP.
#[derive(Clone, Copy)]
struct Caller<'a> {
    source: &'a FGraph,
    root: u32,
    rewrite: Option<(&'a FGraph, &'a [u32])>,
}

fn assemble<'a>(
    caller: Caller<'_>,
    children: &[&'a Child],
    remote: &[&array::Compiled],
    include: impl Fn(&Child, &Interval) -> bool,
    opt: &Options,
    unlinked: &mut Option<usize>,
) -> Option<Linked<'a>> {
    let Caller {
        source: g,
        root,
        rewrite,
    } = caller;
    let moved = |id: u32| rewrite.map_or(id, |(_, m)| m[id as usize]);
    let mut graph = rewrite.map_or(g, |(mid, _)| mid).clone();
    let mut calls = Vec::new();
    let mut plan = unit::Calls::default();
    let mut bypass = HashMap::new();
    let mut removed = BTreeSet::new();
    let mut callee = Callee {
        args: 0,
        peak: 0,
        gas: 0,
    };
    for cut in remote {
        let b = &cut.body;
        callee.args = callee.args.max(b.args.len());
        callee.peak = callee.peak.max(b.args.len() + 10);
        let args: Vec<_> = b.args.iter().copied().map(moved).collect();
        graph.nodes[moved(b.last) as usize] = effect(Enter, Some(moved(b.before)), &args);
        bypass.extend(b.bypass.iter().map(|(&a, &b)| (a, b)));
        removed.extend(b.removed.iter().copied());
    }
    for (child, c) in children.iter().enumerate() {
        let body = &c.group.body;
        callee.args = callee.args.max(body.params.len());
        callee.peak = callee.peak.max(c.summary.peak);

        for (site, interval) in body.sites.iter().zip(&c.group.intervals) {
            if !include(c, interval) || remote.iter().any(|c| c.body.contains(site)) {
                continue;
            }
            if removed.range(site.first..=site.end).next().is_some() || calls.len() >= 1023 {
                return None;
            }
            let args: Vec<_> = body.params.iter().map(|&i| moved(site.ids[i])).collect();
            let results: Vec<_> = body
                .results
                .iter()
                .map(|&i| moved(site.ids[i as usize]))
                .collect();
            let end = moved(site.end);
            graph.nodes[end as usize] = effect(Enter, Some(moved(site.before)), &args);
            plan.targets.insert(end, calls.len());
            if !results.is_empty() {
                plan.exported
                    .extend(results.iter().copied().filter(|&r| r != end));
                plan.sites.insert(end, (None, results));
            }
            removed.extend(site.first..site.end);
            bypass.extend(site.bypass.iter().copied());
            if site.end != site.last {
                bypass.insert(site.last, site.end);
            }
            calls.push(Call {
                child,
                site,
                interval,
            });
        }
    }
    if rewrite.is_some() {
        removed = removed.into_iter().map(moved).collect();
        bypass = bypass
            .into_iter()
            .map(|(a, b)| (moved(a), moved(b)))
            .collect();
    }
    let replace = |mut x| {
        while let Some(&v) = bypass.get(&x) {
            x = v;
        }
        x
    };
    for n in &mut graph.nodes {
        *n = n.reading(replace);
    }
    let mut p = unit::project_calls(
        &graph,
        replace(moved(root)),
        FGraph::over(g.modulus),
        HashMap::new(),
        |id| !removed.contains(&id),
        &plan,
    )?;
    if rewrite.is_some() {
        p.carries = g
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(i, node)| {
                if !matches!(node, FNode::Effect(Carry, ..)) {
                    return None;
                }
                let id = i as u32;
                Some((id, *p.ids.get(&moved(id))?))
            })
            .collect();
    }
    if p.graph.opens() != g.opens() {
        return None;
    }
    let options = Options {
        region: Some(callee),
        frame_order: 0,
        ..*opt
    };
    let costs = calls
        .iter()
        .map(|call| children[call.child].charge(g, call.site))
        .collect::<Option<Vec<_>>>()?;
    let mut code = schedule(&p, &plan.targets, &costs, &options)
        .map_err(|e| {
            if let LayoutError::Unlinked { code, data } = e {
                *unlinked = Some(code + data);
            }
        })
        .ok()?;
    // Each child reopens the same buffer at local ordinal zero.
    // A redraw is requested only after measuring the complete caller.
    let buffer = buffer_index(g, children.first()?.group.window.fill)?;
    for child in children {
        code.top = code.top.max(child.code.top);
        code.memory_end = code.memory_end.max(child.code.memory_end);
        code.memory = code.memory.max(child.code.memory);
        for request in &child.code.under {
            if request.buffer != 0 {
                return None;
            }
            let raise = Raise { buffer, ..*request };
            if let Some(old) = code.under.iter_mut().find(|r| r.buffer == buffer) {
                if old.base < raise.base {
                    *old = raise;
                }
            } else {
                code.under.push(raise);
            }
        }
    }
    let mut summaries = HashMap::new();
    for &(_, number) in &code.calls {
        let summary = if let Some(i) = region::update(number) {
            children[calls.get(i)?.child].summary
        } else {
            let inputs = region::arity(number)? + 1;
            let mut stub = depth::Summary {
                inputs,
                results: 0,
                peak: inputs,
            };
            stub.include_stub(true);
            stub
        };
        summaries.insert(number, summary);
    }
    let mut depths = HashMap::new();
    depth::measure(&code, 0, 0, 0, &summaries, Some(&mut depths)).ok()?;
    let mut quiet = vec![0; calls.len()];
    for &(at, number) in &code.calls {
        if let Some(i) = region::update(number) {
            quiet[i] = *depths.get(&wide::operand(&code.code, at)?.end)?;
        }
    }
    let frames: Vec<_> = children
        .iter()
        .map(|c| {
            (
                &c.code,
                c.group.body.params.len(),
                c.group.body.results.len(),
            )
        })
        .collect();
    let targets: Vec<_> = calls.iter().map(|c| c.child).collect();
    let (pcs, sites) = code
        .link_local(&frames, &targets, &mut quiet)
        .inspect_err(|why| {
            if why.address_overflow() {
                *unlinked = Some(code.code.len() + code.data.len());
            }
        })
        .ok()?;
    array::charge_children(&mut code, remote);
    Some(Linked {
        code,
        calls,
        pcs,
        quiet,
        sites,
    })
}

// A request is never a deployable layout. Retain the largest request
// per original buffer until the driver has tried every deployment.
fn remember(room: &mut [usize], raises: &[Raise]) {
    for r in raises {
        if let Some(base) = room.get_mut(r.buffer) {
            *base = (*base).max(r.base);
        }
    }
}

pub(super) fn buffer_index(g: &FGraph, fill: u32) -> Option<usize> {
    g.nodes[..fill as usize]
        .iter()
        .filter(|n| matches!(n, FNode::Effect(Open(_), ..)))
        .count()
        .checked_sub(1)
}

/// Compare complete callers within each scratch trial, retaining
/// only the best linked frame and never charging a hot site for the
/// most expensive child in the account.
impl Structured {
    /// Return only ready layouts. If none fits, `room` holds the minimum
    /// bases requested by trials, indexed by Open. Pass an empty slice
    /// when an existing deployment rules out a redraw.
    pub fn local_procedures(
        g: &FGraph,
        outputs: &[u32],
        text: &str,
        opt: &Options,
        incumbent: Option<&Self>,
        room: &mut [usize],
        rewrite: Option<(&FGraph, &[u32])>,
    ) -> Option<(Self, Outlined, Option<Placement>)> {
        CutCache::new(g, text, opt).local_procedures(outputs, incumbent, room, rewrite)
    }
}

impl CutCache<'_> {
    pub fn local_procedures(
        &self,
        outputs: &[u32],
        incumbent: Option<&Structured>,
        room: &mut [usize],
        rewrite: Option<(&FGraph, &[u32])>,
    ) -> Option<(Structured, Outlined, Option<Placement>)> {
        let (g, text, opt) = (self.graph, self.text, self.opt);
        let &[root] = outputs else { return None };
        if let Some((mid, map)) = rewrite {
            if map.len() != g.nodes.len() || map.iter().any(|&id| id as usize >= mid.nodes.len()) {
                return None;
            }
        }
        let caller = Caller {
            source: g,
            root,
            rewrite,
        };
        // TxExport supplies frame bounds only for a closed raw caller.
        // Immutable reads would also point past the frame's own data.
        if g.held_args.is_empty()
            || opt.remote_frame.is_none()
            || opt.image != 0
            || opt.router
            || opt.marked
            || opt.region.is_some()
            || !g.loops.is_empty()
            || g.nodes.iter().any(|n| {
                matches!(
                    n,
                    FNode::Effect(
                        crate::graph::Effect::CodeArg(_) | crate::graph::Effect::Deploy,
                        ..
                    )
                )
            })
        {
            return None;
        }
        let old = incumbent.filter(|b| b.inline_size(opt).is_some_and(|(_, fits)| fits));
        // Reserve ready and redraw intervals independently, but discover
        // and compile their shared bodies only once.
        let retry = !room.is_empty() && old.is_none();
        let mut sets = [BTreeMap::new(), BTreeMap::new()];
        let mut deferred = false;
        let skipped = discover::visit(g, root, text, opt, |group, mut free| {
            free[1] &= retry;
            if !free.contains(&true) {
                return free;
            }
            let fill = group.window.fill;
            let helper = group.helper;
            let count = group.body.sites.len();
            let Some(child) = Child::compile(g, group, opt) else {
                diagnostic(helper, count, "isolated schedule or stack check failed");
                return [false; 2];
            };
            diagnostic(
                helper,
                count,
                format_args!(
                    "compiled {} B, {} raises",
                    child.code.code.len(),
                    child.code.under.len()
                ),
            );
            let child = Arc::new(child);
            if !child.code.under.is_empty() {
                free[0] = false;
                deferred |= free[1];
            }
            for (set, take) in sets.iter_mut().zip(free) {
                if take {
                    set.entry(fill).or_insert_with(Vec::new).push(child.clone());
                }
            }
            free
        });
        if skipped { self.sensitive.set(true); }
        for (i, set) in sets.iter().take(1 + usize::from(deferred)).enumerate() {
            if i != 0 { self.sensitive.set(true); }
            if let Some(fit) = self.local_layout(caller, opt, old, room, set) {
                return Some(fit);
            }
        }
        None
    }

    fn local_layout(
        &self,
        caller: Caller<'_>,
        opt: &Options,
        old: Option<&Structured>,
        room: &mut [usize],
        buffers: &BTreeMap<u32, Vec<Arc<Child>>>,
    ) -> Option<(Structured, Outlined, Option<Placement>)> {
        let mut choices = buffers.values().map(Vec::as_slice);
        let mut best: Option<(Structured, Outlined)> = None;
        let price = if opt.small {
            Objective::size(opt)
        } else {
            Objective::gas(opt)
        };
        let cost = |b: &Structured| {
            let [(calls, gas), (_, repeated)] = b.weighted(price.weights);
            price.total(b.linked().len(), calls.max(1), gas.saturating_add(repeated))
        };
        for children in choices.clone() {
            // The coldest sites, sites which pay for their own calls,
            // and all sites. Equal choices reuse the measured caller.
            let cold = children
                .iter()
                .flat_map(|c| &c.group.intervals)
                .map(|i| i.weight)
                .min()?;
            let mut tried = Vec::new();
            for include in [
                &(|_: &Child, i: &Interval| i.weight == cold) as &dyn Fn(&Child, &Interval) -> bool,
                &|c, i| c.pays(i, &price),
                &|_, _| true,
            ] {
                let picked: Vec<_> = children
                    .iter()
                    .map(Arc::as_ref)
                    .filter(|c| {
                        c.group
                            .intervals
                            .iter()
                            .filter(|i| include(c, i))
                            .nth(1)
                            .is_some()
                    })
                    .collect();
                let mut sites = Vec::new();
                for c in &picked {
                    for (site, i) in c.group.body.sites.iter().zip(&c.group.intervals) {
                        if include(c, i) {
                            sites.push(site.first);
                        }
                    }
                }
                if picked.is_empty() || tried.contains(&sites) {
                    continue;
                }
                tried.push(sites);
                let Some(linked) = assemble(caller, &picked, &[], include, opt, &mut None) else {
                    continue;
                };
                let new = &linked.code;
                if !new.inline_size(opt).is_some_and(|(_, fits)| fits) {
                    continue;
                }
                if !new.under.is_empty() && (room.is_empty() || old.is_some()) {
                    continue;
                }
                if let Some(old) = old {
                    if cost(new) >= cost(old) || !allowed(new, old, &price) {
                        continue;
                    }
                }
                let rank = |b: &Structured| (cost(b), b.linked().len());
                if best.as_ref().is_some_and(|(b, _)| rank(new) >= rank(b)) {
                    continue;
                }
                let Some(local) = linked.witness(&picked) else {
                    continue;
                };
                if !new.under.is_empty() {
                    remember(room, &new.under);
                    continue;
                }
                best = Some((
                    linked.code,
                    Outlined {
                        local,
                        bodies: picked.len(),
                        calls: linked.calls.len(),
                        ..Default::default()
                    },
                ));
            }
        }
        if let Some((built, outline)) = best {
            return Some((built, outline, None));
        }
        if old.is_some() {
            return None;
        }
        choices
            .find_map(|children| placement::split(self, caller, children, room))
            .map(|(built, outline, plan)| (built, outline, Some(plan)))
    }
}

// Loops moved into a child no longer appear as separate caller turns.
// Compare the remaining execution budgets with their visit counts folded
// in, retaining the independent allowance on each reverting path.
fn allowed(new: &Structured, old: &Structured, objective: &Objective) -> bool {
    let (a, b) = (&new.whole, &old.whole);
    if a.returns.len() != b.returns.len() || a.reverts != b.reverts {
        return false;
    }
    let repeated = |m: &Method| u32::try_from(m.turn_cost()).unwrap_or(u32::MAX);
    let (extra, before) = (repeated(a), repeated(b));
    a.returns
        .iter()
        .zip(&b.returns)
        .enumerate()
        .all(|(i, (&x, &y))| {
            let revert = a.reverts.contains(&i);
            let old = if revert { y } else { y.saturating_add(before) };
            objective.allows(
                if revert { x } else { x.saturating_add(extra) },
                old,
                old,
                revert,
            )
        })
}

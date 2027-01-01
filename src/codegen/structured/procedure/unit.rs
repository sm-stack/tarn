//! A projection owns its local graph and maps original node IDs to it.
//! The checker continues to read the unmodified, inline graph.
use super::*;
use crate::graph::Effect::Carry;

pub(super) struct Unit {
    pub built: Structured,
    pub sites: Vec<(usize, usize)>,
    pub bodies: usize,
    pub calls: usize,
}

fn better(a: &Structured, b: &Structured, opt: &Options) -> bool {
    let size = |b: &Structured| b.code.len() + b.data.len();
    if opt.small || size(b) > opt.witness_limit {
        size(a) < size(b)
    } else {
        size(a) <= opt.witness_limit && a.hot_cost(opt) < b.hot_cost(opt)
    }
}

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
    mut local: FGraph,
    mut map: HashMap<u32, u32>,
    allowed: impl Fn(u32) -> bool,
) -> Option<Projection> {
    let mut needed = vec![false; graph.nodes.len()];
    needed[root as usize] = true;
    for (i, node) in graph.nodes.iter().enumerate().rev() {
        if !needed[i] || map.contains_key(&(i as u32)) {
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
    for (i, n) in graph.nodes.iter().enumerate() {
        let id = i as u32;
        if !needed[i] || map.contains_key(&id) {
            continue;
        }
        let new = n.reading(|v| map[&v]);
        map.insert(id, local.node(new));
    }
    let carries = map
        .iter()
        .filter_map(|(&source, &id)| {
            matches!(local.nodes[id as usize], FNode::Effect(Carry, ..)).then_some((source, id))
        })
        .collect();
    Some(Projection {
        graph: local,
        output: map[&root],
        carries,
        ids: map,
    })
}

pub(super) fn scheduled_unit(
    projection: &Projection,
    opt: &Options,
    targets: &HashMap<u32, usize>,
    words: &[WordSite],
) -> Result<Unit, String> {
    let Projection {
        graph,
        output: root,
        carries,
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
            &[],
            &[],
            false,
            crate::words::AtOnce::Nowhere,
        )
        .ok()
    });
    let (graph, root) = order
        .as_ref()
        .map_or((graph, *root), |g| (&g.graph, g.outputs[0]));
    let low = crate::lower::lower_structured(graph, &[root], &[], &[]);
    let mut updates = HashMap::new();
    for (&source, &target) in targets {
        let projected = *projection.ids.get(&source).ok_or("missing update")?;
        let node = order
            .as_ref()
            .map_or(projected, |g| g.to[projected as usize]);
        let at = low.at(node).ok_or("missing lowered update")?;
        if updates.insert(at, target).is_some() {
            return Err("merged ordered updates".into());
        }
    }
    let places = Places {
        updates,
        node: (0..low.ops.len() as u32).collect(),
        ..Default::default()
    };
    let options = Options {
        places: opt.places.max(16),
        deep_operands: true,
        bounded_joins: true,
        pressure: true,
        remat: true,
        shapes: false,
        under: true,
        objects: false,
        project: false,
        ..*opt
    };
    let mut binder = vec![u32::MAX; low.ops.len()];
    for &(source, id) in carries {
        let node = order.as_ref().map_or(id, |g| g.to[id as usize]);
        if let Some(at) = low.at(node) {
            binder[at as usize] = source;
        }
    }
    let analysis = Analysis::new(low);
    let inline = analysis.emit(&places, &options, 0).and_then(|b| {
        if b.under.is_empty() {
            Ok(b)
        } else {
            Err("array region needs more scratch".into())
        }
    });
    let why = inline.as_ref().err().cloned();
    let mut best = inline.ok().map(|b| Unit {
        built: b,
        sites: vec![],
        bodies: 0,
        calls: 0,
    });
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
            let Ok(mut built) = trial.emit(&locations, &options, 0) else {
                continue;
            };
            if !built.under.is_empty() || built.objects || built.wide_offsets {
                continue;
            }
            if best
                .as_ref()
                .is_some_and(|b| !better(&built, &b.built, opt))
            {
                continue;
            }
            let Some(sites) = built.word_sites(trial.low(), &locations) else {
                continue;
            };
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
            best = Some(Unit {
                built,
                sites,
                bodies: bodies.len(),
                calls,
            });
        }
    }
    let mut unit = best.ok_or_else(|| why.unwrap_or_else(|| "missing unit".into()))?;
    for slot in unit.built.head_stacks.iter_mut().flatten() {
        *slot = binder.get(*slot as usize).copied().unwrap_or(u32::MAX);
    }
    Ok(unit)
}

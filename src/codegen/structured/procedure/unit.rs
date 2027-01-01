//! A projection owns its local graph and maps original node IDs to it.
//! The checker continues to read the unmodified, inline graph.
use super::*;
use crate::graph::Effect::Carry;

pub(in crate::codegen::structured) struct Unit {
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
        size(a) <= opt.witness_limit
            && a.hot_cost(opt) < b.hot_cost(opt)
            && a.whole.nowhere_dearer(&b.whole)
            && !a.turns_dearer(b)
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

fn schedule(
    projection: &Projection,
    opt: &Options,
    targets: &HashMap<u32, usize>,
    redraw: bool,
    words: &[WordSite],
    local: Option<usize>,
    profile: Option<&HeatProfile>,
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
    let mut analysis = Analysis::new(low);
    if let (Some(profile), Some(copy)) = (profile, order.as_ref()) {
        analysis = analysis.with_profile(profile, &projection.graph, copy);
    }
    // Only the entry can be drawn again. A local frame borrows the
    // caller's scratch and may never move the caller's buffer.
    let room = |b: &Structured| {
        b.under.is_empty() || (redraw && graph.opens() == projection.graph.opens())
    };
    let inline = analysis.emit(&places, &options, 0);
    let inline = inline.and_then(|built| {
        if !room(&built) {
            return Err("array region needs more scratch".into());
        }
        let sites = if local.is_some() {
            built
                .frame_sites(analysis.low(), &places, local)
                .ok_or("invalid local frame")?
        } else {
            vec![]
        };
        Ok(Unit {
            built,
            sites,
            bodies: 0,
            calls: 0,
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
            let Ok(mut built) = trial.emit(&locations, &options, 0) else {
                continue;
            };
            if !room(&built) || built.objects || built.wide_offsets {
                continue;
            }
            if best
                .as_ref()
                .is_some_and(|b| !better(&built, &b.built, opt))
            {
                continue;
            }
            let Some(sites) = built.frame_sites(trial.low(), &locations, local) else {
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

use super::steps::{self, effect, StepBody};
use crate::graph::Effect::{Enter, Open, Param};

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
        let mut graph = FGraph::over(original.modulus);
        graph.tables.clone_from(&original.tables);
        let mut prev = None;
        let mut moved = vec![0; self.shape.len()];
        for (i, &slot) in self.params.iter().enumerate() {
            let param = graph.node(effect(Param(i as u8), prev, &[]));
            moved[slot] = param;
            prev = Some(param);
        }
        // The caller owns the scratch prefix, including parked words.
        let open = graph.node(effect(Open(0), prev, &[]));
        for (i, node) in self.shape.iter().enumerate() {
            if self.params.contains(&i) {
                continue;
            }
            let mut n = node.reading(|v| moved[v as usize]);
            if let FNode::Effect(_, _, pred @ None) = &mut n {
                *pred = Some(open);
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

    fn compile(&self, g: &FGraph, opt: &Options, words: &[WordSite]) -> Option<(Unit, Callee)> {
        let frame = self.frame(g);
        let args = self.params.len();
        let options = Options {
            region: None,
            ..*opt
        };
        let unit = emit(&frame, &options, words, Some(args), None).ok()?;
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
    fn extract(self, p: &Projection, opt: &Options, local: Option<usize>) -> Option<Unit> {
        let g = &p.graph;
        let mut graph = g.clone();
        let mut frames = Vec::new();
        let mut targets = HashMap::new();
        let mut bypass = HashMap::new();
        let mut taken = BTreeSet::new();
        let mut region = opt.region.unwrap_or(Callee {
            args: 0,
            peak: 0,
            gas: 0,
        });
        let words: Vec<_> = self.words.iter().filter_map(|w| w.moved(&p.ids)).collect();
        for mut body in self.steps {
            // A step with a live scalar result must stay in its frame
            // unless the enclosing run includes that result's consumers.
            if !body.results.is_empty() || frames.len() >= 1023 {
                continue;
            }
            body.sites
                .retain(|s| taken.range(s.first..=s.end).next().is_none());
            if body.sites.len() < 2 {
                continue;
            }
            let Some((unit, callee)) = body.compile(g, opt, &words) else {
                continue;
            };
            for site in &body.sites {
                let args: Vec<_> = body.params.iter().map(|&i| site.ids[i]).collect();
                graph.nodes[site.end as usize] = effect(Enter, Some(site.before), &args);
                targets.insert(site.end, frames.len());
                taken.extend(site.first..=site.end);
                bypass.extend(site.bypass.iter().copied());
                if site.end != site.last {
                    bypass.insert(site.last, site.end);
                }
            }
            region.args = region.args.max(callee.args);
            region.peak = region.peak.max(callee.peak);
            region.gas = region.gas.max(callee.gas);
            frames.push((unit, callee));
        }
        if frames.is_empty() {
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
        let mut caller = project(
            &graph,
            replace(p.output),
            FGraph::over(g.modulus),
            HashMap::new(),
            |id| !taken.contains(&id) || targets.contains_key(&id),
        )?;
        caller.carries = p
            .carries
            .iter()
            .filter_map(|&(orig, id)| Some((orig, *caller.ids.get(&id)?)))
            .collect();
        let options = Options {
            region: Some(region),
            ..*opt
        };
        let mut u = schedule(
            &caller,
            &options,
            &targets,
            local.is_none() && opt.region.is_none(),
            &words,
            local,
            None,
        )
        .ok()?;
        // Extraction can remove nested buffers. Translate each request
        // back through the projection instead of renumbering the entry.
        if !u.built.under.is_empty() {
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
            for raise in &mut u.built.under {
                raise.buffer = *sources.get(ids.get(raise.buffer)?)?;
            }
        }
        u.sites = u
            .built
            .link_effects(&u.sites, &frames, targets.len())
            .ok()?;
        u.bodies += frames.len();
        u.calls += targets.len();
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
    local: Option<usize>,
    profile: Option<&HeatProfile>,
) -> Result<Unit, String> {
    let inline = schedule(
        p,
        opt,
        &HashMap::new(),
        local.is_none() && opt.region.is_none(),
        words,
        local,
        profile,
    );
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
        if let Some(candidate) = bodies.extract(p, &selection, local) {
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
    let u = emit(&p, opt, words, None, profile).ok()?;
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
) -> Result<Unit, String> {
    let u = emit(p, opt, words, None, None)?;
    if !u.built.under.is_empty() {
        return Err("array region needs more scratch".into());
    }
    Ok(u)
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
            root_unit(&p.graph, p.outputs[0], &Options::default(), &[], None)
                .unwrap()
                .built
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
    fn escaping_reads_are_not_updates_and_legacy_rows_are_ignored() {
        let text = fixture();
        assert!(trial(&text.replace("effect Return 77 77", "effect Return 77 5 29 53")).is_none());
        let text = text.split("PROC EFFECT").next().unwrap();
        assert_eq!(trial(text).unwrap().1.calls, 3);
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

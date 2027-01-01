//! A straight update can take its inputs on the stack and return its
//! result in place. Discover copies before scheduling, so unrelated
//! words in the surrounding frame cannot change the body.
use super::*;

#[derive(Clone, Debug)]
pub(super) struct Site {
    first: u32,
    last: u32,
    inputs: Vec<u32>,
}

impl Site {
    pub(super) fn read(text: &str) -> Vec<Self> {
        text.lines()
            .filter_map(|line| {
                let mut fields = line.strip_prefix("PROC EFFECT ")?.split_whitespace();
                let first = fields.next()?.parse().ok()?;
                let last = fields.next()?.parse().ok()?;
                let inputs = fields.map(str::parse).collect::<Result<Vec<_>, _>>().ok()?;
                Some(Self {
                    first,
                    last,
                    inputs,
                })
            })
            .collect()
    }

    pub(super) fn moved(&self, ids: &HashMap<u32, u32>) -> Option<Self> {
        Some(Self {
            first: *ids.get(&self.first)?,
            last: *ids.get(&self.last)?,
            inputs: self
                .inputs
                .iter()
                .map(|v| ids.get(v).copied())
                .collect::<Option<_>>()?,
        })
    }
}

struct Copy {
    first: u32,
    last: u32,
    before: u32,
    // Sources in the same order as the normalized nodes of this body.
    ids: Vec<u32>,
}

/// Number external operands by first use. Equal literals stay in the
/// body, while literals which differ between copies become arguments.
fn shape(g: &FGraph, row: &Site, uses: &[usize]) -> Option<(Vec<FNode>, Copy)> {
    let Site {
        first,
        last,
        ref inputs,
    } = *row;
    if first >= last || last as usize >= g.nodes.len() || inputs.iter().any(|&i| i >= first) {
        return None;
    }
    let FNode::Effect(Peek, _, Some(before)) = g.nodes[first as usize] else {
        return None;
    };
    if before >= first {
        return None;
    }
    let mut prev = before;
    let mut ids = Vec::new();
    let mut map = HashMap::new();
    let mut nodes = Vec::new();
    let mut direct = Vec::new();
    for id in first..=last {
        let node = g.nodes[id as usize];
        let node = match node {
            FNode::Effect(op @ (Peek | Put), xs, Some(p))
                if p == prev && (op == Put) == (id == last) =>
            {
                direct.extend(xs.words().into_iter().filter(|&v| v < first));
                prev = id;
                FNode::Effect(op, xs, (id != first).then_some(p))
            }
            n if Shape::pure(&n) || matches!(n, FNode::Ite(..)) => n,
            _ => return None,
        };
        // No live scalar result may disappear behind the call. Put is
        // the sole output and can only be used as a predecessor.
        if matches!(node, FNode::Effect(Peek, ..)) && uses[id as usize] > last as usize {
            return None;
        }
        for x in node.reads() {
            if x >= id {
                return None;
            }
            map.entry(x).or_insert_with(|| {
                let arg = ids.len() as u32;
                ids.push(x);
                nodes.push(match g.nodes[x as usize] {
                    FNode::Num(_) => FNode::Num(U256::ZERO),
                    _ => FNode::WVar(arg),
                });
                arg
            });
        }
        map.insert(id, ids.len() as u32);
        ids.push(id);
        nodes.push(match node {
            FNode::Num(_) => FNode::Num(U256::ZERO),
            n => n.reading(|v| map[&v]),
        });
    }
    if prev != last || nodes.len() < 12 || &direct != inputs {
        return None;
    }
    Some((
        nodes,
        Copy {
            first,
            last,
            before,
            ids,
        },
    ))
}

struct Body {
    built: Structured,
    callee: Callee,
    params: Vec<usize>,
}

fn scheduled<T, E: std::fmt::Debug>(result: Result<T, E>) -> Option<T> {
    result
        .inspect_err(|e| {
            if std::env::var_os("TARN_TIME").is_some() {
                println!("  [effects] {e:?}");
            }
        })
        .ok()
}

// A failed group does not preclude sharing the others. Preserve the
// redraw request in case no alternative ultimately fits.
fn frame(result: Result<Structured, LayoutError>, scratch: &mut Option<LayoutError>) -> Option<Structured> {
    scheduled(result.inspect_err(|e| {
        if matches!(e, LayoutError::ScratchOverlap { .. } | LayoutError::UnderBuffer { .. }) {
            *scratch = Some(e.clone());
        }
    }))
}

fn body(g: &FGraph, shape: &[FNode], copies: &[Copy], opt: &Options, scratch: &mut Option<LayoutError>) -> Option<Body> {
    let first = copies.first()?;
    let mut graph = FGraph::over(g.modulus);
    let mut params = Vec::new();
    let mut prev = None;
    let mut moved = vec![0; shape.len()];
    for (k, n) in shape.iter().enumerate() {
        let original = g.nodes[first.ids[k] as usize];
        if matches!(n, FNode::WVar(_))
            || matches!(n, FNode::Num(_))
                && copies
                    .iter()
                    .any(|c| g.nodes[c.ids[k] as usize] != original)
        {
            if params.len() >= 15 {
                return None;
            }
            let id = graph.node(effect(Param(params.len() as u8), prev, &[]));
            moved[k] = id;
            prev = Some(id);
            params.push(k);
        }
    }
    // All addresses are explicit arguments or expressions. An empty
    // scratch prefix prevents any spill from reaching caller memory.
    let open = graph.node(effect(Open(0), prev, &[]));
    for (k, n) in shape.iter().enumerate() {
        if params.contains(&k) {
            continue;
        }
        let mut n = n.reading(|v| moved[v as usize]);
        match &mut n {
            FNode::Effect(Peek, _, pred @ None) => *pred = Some(open),
            FNode::Num(_) => n = g.nodes[first.ids[k] as usize],
            _ => {}
        }
        moved[k] = graph.node(n);
    }
    let output = graph.node(effect(Back, moved.last().copied(), &[]));
    let built = frame(unit(
        &Projection {
            graph,
            output,
            carries: vec![],
            ids: HashMap::new(),
        },
        &Options {
            region: None,
            ..*opt
        },
    ), scratch)?;
    if !built.data.is_empty() || !built.relocs.is_empty() || built.code.len() < 32 {
        return None;
    }
    let callee = scheduled(built.callee(params.len()))?;
    Some(Body {
        built,
        callee,
        params,
    })
}

pub(super) struct Local {
    pub built: Structured,
    pub sites: Vec<(usize, usize)>,
    pub bodies: usize,
    pub calls: usize,
}

/// A projected child uses its own indices. Look up every endpoint again
/// and reject a site if its predecessor chain or any input has changed.
pub(super) fn layout(
    g: &FGraph,
    root: u32,
    rows: &[Site],
    parent: Option<&Projection>,
    opt: &Options,
    scratch: &mut Option<LayoutError>,
) -> Option<Local> {
    if rows.len() < 2 || !g.loops.is_empty() {
        return None;
    }

    let mut uses = vec![0; g.nodes.len()];
    for (i, n) in g.nodes.iter().enumerate() {
        for v in n.reads() {
            *uses.get_mut(v as usize)? = i;
        }
    }
    let mut groups = Vec::<(Vec<FNode>, Vec<Copy>)>::new();
    let mut index = HashMap::new();
    let mut end = None;
    for row in rows {
        let row = match parent {
            Some(p) => match row.moved(&p.ids) {
                Some(x) => x,
                None => continue,
            },
            None => row.clone(),
        };
        if end.is_some_and(|id| id >= row.first) {
            continue;
        }
        let Some((key, copy)) = shape(g, &row, &uses) else {
            continue;
        };
        end = Some(row.last);
        let i = *index.entry(key.clone()).or_insert_with(|| {
            groups.push((key, vec![]));
            groups.len() - 1
        });
        groups[i].1.push(copy);
    }
    let mut frames = Vec::new();
    let mut graph = g.clone();
    let mut targets = HashMap::new();
    let mut removed = HashSet::new();
    let mut region = opt.region.unwrap_or(Callee {
        args: 0,
        peak: 0,
        gas: 0,
    });
    for (key, copies) in groups {
        if copies.len() < 2 || frames.len() >= 1023 {
            continue;
        }
        let Some(frame) = body(g, &key, &copies, opt, scratch) else {
            continue;
        };
        for c in copies {
            let args = frame.params.iter().map(|&j| c.ids[j]).collect::<Vec<_>>();
            if args
                .iter()
                .any(|&v| v >= c.first && !matches!(g.nodes[v as usize], FNode::Num(_)))
            {
                return None;
            }
            graph.nodes[c.last as usize] = effect(Enter, Some(c.before), &args);
            targets.insert(c.last, frames.len());
            removed.extend(c.first..c.last);
        }
        region.peak = region.peak.max(frame.callee.peak);
        region.gas = region.gas.max(frame.callee.gas);
        region.args = region.args.max(frame.callee.args);
        frames.push((frame.built, frame.callee));
    }
    if frames.is_empty() {
        return None;
    }
    // Never let an extracted read escape to the caller. The projection
    // must retain the original numbering of the loop hints.
    let mut caller = project(&graph, root, FGraph::over(g.modulus), HashMap::new(), |i| {
        !removed.contains(&i)
    })?;
    if let Some(p) = parent {
        caller.carries = p
            .carries
            .iter()
            .filter_map(|&(orig, id)| Some((orig, *caller.ids.get(&id)?)))
            .collect();
    }
    let mut built = frame(scheduled_unit(
        &caller,
        &Options {
            region: Some(region),
            ..*opt
        },
        &targets,
    ), scratch)?;
    let sites = scheduled(built.link_effects(&frames, targets.len()))?;
    Some(Local {
        built,
        sites,
        bodies: frames.len(),
        calls: targets.len(),
    })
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
            text,
            &Options {
                zero_offset: Some(65535),
                witness_limit: 24576,
                ..Default::default()
            },
        )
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
    fn escaped_reads_and_bad_boundaries_are_not_update_frames() {
        let text = fixture();
        assert!(trial(&text.replace(" 1 1\n", " 1 2\n")).is_none());
        assert!(trial(&text.replace("effect Return 77 77", "effect Return 77 5 29 53")).is_none());
        assert!(trial(
            &text
                .replace("PROC EFFECT 29 52", "PROC EFFECT 28 52")
                .replace("PROC EFFECT 53 76", "PROC EFFECT 53 75")
        )
        .is_none());
    }
}

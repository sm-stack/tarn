use super::*;

pub(super) type Relocations = (usize, Vec<usize>, Vec<(usize, usize)>, Vec<(usize, usize)>);
// Array frame names enumerate definitions. The graph also numbers
// counted loop bodies, which have no entry in that list.
pub(in crate::project) fn array_names<'a>(graph: &adder::graph::Parsed, names: &[&'a str]) -> Vec<&'a str> {
    let calls: BTreeSet<_> = std::iter::once(&graph.graph)
        .chain(graph.bodies.iter().map(|b| &b.graph))
        .flat_map(|g| &g.loops)
        .filter(|lp| lp.count.is_none())
        .map(|lp| lp.body as usize)
        .collect();
    let mut aligned = vec!["-"; graph.bodies.len()];
    if calls.len() == names.len() {
        for (i, name) in calls.into_iter().zip(names) {
            aligned[i] = name;
        }
    }
    aligned
}

// Mirror Dense.safeBelow. A frame may receive its own checked window,
// but all projections reached from it must be independent of calldata.
pub(super) fn indirect_reads(graph: &adder::graph::Parsed, source: &[usize]) -> Option<Vec<bool>> {
    use adder::graph::FNode::*;
    let mut closed = BTreeSet::new();
    let mut local = Vec::new();
    for &b in source {
        let body = &graph.bodies.get(b)?.graph;
        let indirect = body.loops.iter().any(|lp| !closed.contains(&(lp.body as usize)));
        local.push(indirect);
        if !indirect && !body.nodes.iter().any(|n| matches!(n,
            Word(..) | Input(..) | Read(..) | Size | Value | Pre(_, _, adder::graph::CallInput::Calldata, ..)
                | HashData(..) | ACopy(..)
        )) {
            closed.insert(b);
        }
    }
    Some(local)
}

pub(super) fn frames(
    path: &Path,
    code: &[u8],
    names: &str,
    settings: &Settings,
    graph: &adder::graph::Parsed,
    runs: u64,
) -> Result<Graph> {
    let no_cut = || {
        format!("atomic entry or array-state component ({} B) has no eligible FN cut; EIP-170 limit {CODE_LIMIT} B",code.len())
    };
    let arrays = path.with_extension("low").exists();
    let relative = path.with_extension("obj").exists();
    if !path.with_extension("reloc").exists() {
        return Err(no_cut().into());
    }
    let (end, jumps, calls, mut refs): Relocations =
        serde_json::from_slice(&fs::read(path.with_extension("reloc"))?)?;
    let plan = fs::read_to_string(path.with_extension("plan"))?;
    let facts = fs::read_to_string(path.with_extension("facts"))?;
    let source: Vec<usize> = if arrays {
        (0..graph.bodies.len()).collect()
    } else {
        facts
            .lines()
            .filter_map(|l| l.strip_prefix("B ")?.parse().ok())
            .collect()
    };
    let names: Vec<_> = names.split_whitespace().collect();
    let names = if arrays {
        array_names(graph, &names)
    } else {
        names
    };
    let caller_end = if arrays { 0 } else {
        fs::read_to_string(path.with_extension("gas"))?.lines()
            .find_map(|line| line.strip_prefix("caller_end "))
            .ok_or("missing scalar caller memory bound")?.parse()?
    };
    let mut nodes = vec![Frame {
        name: "Main".into(),
        ..Frame::default()
    }];
    for line in plan.lines() {
        if let Some(header) = line.strip_prefix("FN ") {
            let fields = header
                .split_whitespace()
                .map(str::parse::<usize>)
                .collect::<std::result::Result<Vec<_>, _>>()?;
            let (id, start, inputs, outputs, landing) = match fields[..] {
                [id, start, inputs, outputs] => (id, start, inputs, outputs, None),
                [id, start, inputs, 0, lo, hi, bytes] => (id, start, inputs, 0, Some([lo, hi, bytes])),
                _ => return Err(format!("invalid FN header: {header}").into()),
            };
            let name = source
                .get(id)
                .and_then(|&b| names.get(b))
                .filter(|s| **s != "-")
                .map_or_else(|| format!("FN{id}"), |s| s.to_string());
            nodes.push(Frame {
                name,
                id,
                start,
                inputs,
                outputs,
                landing,
                caller_end,
                ..Frame::default()
            });
        } else {
            let f = nodes.last_mut().unwrap();
            f.plan.push_str(line);
            f.plan.push('\n');
        }
    }
    let lo = if arrays {
        Some(
            plan.lines()
                .next()
                .and_then(|l| l.strip_prefix("REGIONS "))
                .ok_or_else(no_cut)?
                .parse()?,
        )
    } else {
        None
    };
    for i in 0..nodes.len() {
        let stop = nodes.get(i + 1).map_or(end, |f| f.start);
        let f = &mut nodes[i];
        f.end = stop;
        f.relative = relative;
        f.lo = lo;
        f.work = weight(&code[f.start..stop]);
    }
    let owner = |pc| nodes.partition_point(|f| f.start <= pc) - 1;
    // Body numbers decrease along calls. Propagate the deepest enclosing
    // count through wrappers as well as through nested counted bodies.
    let mut nesting = vec![0u32; graph.bodies.len() + 1];
    for i in (0..nesting.len()).rev() {
        let unit = graph.bodies.get(i).map_or(&graph.graph, |b| &b.graph);
        for lp in &unit.loops {
            let depth = nesting[i] + u32::from(lp.count.is_some());
            let child = &mut nesting[lp.body as usize];
            *child = (*child).max(depth);
        }
    }
    let mut edges = vec![];
    for (site, id) in calls {
        let from = owner(site);
        let to = nodes
            .iter()
            .enumerate()
            .skip(1)
            .find(|(_, f)| f.id == id)
            .ok_or_else(no_cut)?
            .0;
        let d = nesting[source[id]];
        edges.push(Edge {
            from,
            to,
            pc: site + 2,
            calls: 0,
            floor: loop_floor(d),
            cases: vec![],
        });
    }
    refs.sort_by_key(|x| x.1);
    let data: Vec<_> = refs
        .iter()
        .enumerate()
        .map(|(i, &(pc, off))| {
            let stop = refs
                .get(i + 1)
                .map_or(code.len(), |r| end + r.1)
                .min(code.len());
            (owner(pc), pc, code[(end + off).min(stop)..stop].to_vec())
        })
        .collect();
    for (i, pc, buf) in data {
        nodes[i].data.push((pc, buf))
    }
    let local = indirect_reads(graph, &source).ok_or_else(no_cut)?;
    // Use the same inclusive allocation bounds as array lowering.
    // A dynamic length with no tighter static estimate gets a prior.
    let mut lengths = BTreeMap::<usize, usize>::new();
    if arrays {
        let units = std::iter::once((&graph.graph, &graph.requires))
            .chain(graph.bodies.iter().map(|b| (&b.graph, &b.requires)));
        for (unit, requires) in units {
            if !unit
                .loops
                .iter()
                .any(|lp| lp.count.is_none() && !lp.ainit.is_empty())
            {
                continue;
            }
            let bounds = adder::arrays::allocation_bounds(unit, &graph.bodies, requires);
            for lp in unit.loops.iter().filter(|lp| lp.count.is_none()) {
                if let [x] = lp.ainit[..] {
                    let words = bounds[x as usize].unwrap_or(256) as usize;
                    let n = lengths.entry(lp.body as usize).or_default();
                    *n = (*n).max(words);
                }
            }
        }
    }
    for (i, f) in nodes.iter_mut().enumerate().skip(1) {
        // A landed call receives a caller address. It cannot cross
        // a contract boundary using the ordinary word stub ABI.
        f.local = f.landing.is_some() || *local.get(f.id).ok_or_else(no_cut)?;
        let body = &graph.bodies[source[f.id]];
        // A direct REVERT must unwind this contract with its original bytes.
        f.local |= !body.requires.is_empty() || !body.ran.is_empty();
        use adder::graph::FNode::*;
        let literal = |x: u32| match body.graph.nodes[x as usize] {
            Num(k) => usize::try_from(k).ok(),
            _ => None,
        };
        let mut end = 32 * f.inputs;
        for n in &body.graph.nodes {
            let parts = match *n {
                Word(..) | Input(..) | Read(..) | Size | Value | ACopy(..) => {
                    f.local = true;
                    break;
                }
                Pre(_, _, adder::graph::CallInput::Calldata, xs, _) => xs.words(),
                HashData(o, n, _) => vec![o, n],
                _ => continue,
            };
            let [o, n] = parts[..] else {
                f.local = true;
                break;
            };
            // Dense.sliceLimit proves the same upper bound for a masked
            // length. Copy the entire bounded window even on a short call.
            let bound = match body.graph.nodes[n as usize] {
                And(a, _) if matches!(body.graph.nodes[a as usize], Num(_)) => literal(a),
                And(_, b) => literal(b),
                _ => literal(n),
            };
            let (Some(off), Some(len)) = (literal(o), bound) else {
                f.local = true;
                break;
            };
            // Leave the ID and argument prefix intact. Keep absolute
            // offsets so the child reads exactly the checked source slice.
            end = end.max(off.saturating_add(len));
            if !arrays || off < 32 * f.inputs || end > 65504 || !body.anext.is_empty() {
                f.local = true;
                break;
            }
            f.slice_words = end.div_ceil(32) - f.inputs;
        }
        if f.slice_words != 0 {
            f.array_words = f.slice_words;
            f.local |= edges.iter().any(|e| e.to == i && e.floor > 1);
        }
        if arrays {
            if let [mut out] = body.anext[..] {
                while let ASet(prev, _, _) = body.graph.nodes[out as usize] {
                    out = prev;
                }
                f.transform = matches!(body.graph.nodes[out as usize], AVar(0))
                    && f.inputs == 3
                    && f.outputs == 2
                    && body.next.is_empty()
                    && body.requires.is_empty();
            }
            if f.transform {
                f.local |= edges.iter().any(|e| e.to == i && e.floor > 1);
                if let Some(&words) = lengths.get(&f.id) {
                    f.array_words = words;
                } else {
                    f.local = true;
                }
                continue;
            }
            // Cursor-free leaves have no valid remote stub ABI.
            let cursor_free = std::iter::once(&graph.graph)
                .chain(graph.bodies.iter().map(|b| &b.graph))
                .flat_map(|g| &g.loops)
                .any(|lp| lp.body as usize == f.id && lp.init.len() == f.inputs);
            // A shared local leaf need not force all its callers into
            // the same bin. There is no stub ABI in this layout.
            f.replicate = cursor_free
                && !f.local
                && f.bytes() < 2048
                && body.graph.loops.is_empty()
                && edges
                    .iter()
                    .filter(|e| e.to == i)
                    .map(|e| e.from)
                    .collect::<BTreeSet<_>>()
                    .len()
                    > 1;
            f.local |= cursor_free;
            f.local |= !(1..=16).contains(&f.inputs)
                || f.outputs > 16
                || !body.anext.is_empty()
                || body
                    .graph
                    .nodes
                    .iter()
                    .any(|n| matches!(n, adder::graph::FNode::AVar(_)));
        }
    }
    Ok(Graph {
        nodes,
        edges,
        jumps,
        limit: settings.max_module_bytes.unwrap_or(CODE_LIMIT),
        contracts: settings.contracts(runs),
        cap: settings.max_proof_weight.unwrap_or(usize::MAX),
    })
}

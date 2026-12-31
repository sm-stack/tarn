//! Cut a complete sequence of ordered updates out of a live fixed buffer.
//! The predecessor edge says where the call belongs. Value edges determine
//! which scalars cross it. A loop owns its turn, never its continuation.
use super::*;
use crate::graph::{Effect, Parts};
use Effect::{Back, Carry, Data, Enter, Head, Next, Open, Param, Peek, Put, Select, ZeroWords};

fn effect(op: Effect, prev: Option<u32>, args: &[u32]) -> FNode {
    FNode::Effect(op, Parts::new(args, &vec![(0, 32); args.len()]), prev)
}

struct Step {
    id: u32,
    // Select is emitted after its continuation, possibly far from Head.
    close: Option<u32>,
}

fn spine(graph: &FGraph, root: u32) -> Option<Vec<Step>> {
    let mut steps = Vec::new();
    let mut exits = HashMap::new();
    let mut cursor = Some(root);
    while let Some(id) = cursor {
        let FNode::Effect(op, xs, prev) = graph.nodes[id as usize] else {
            return None;
        };
        if op == Select {
            let head = prev?;
            let [_, _, rest] = xs.words()[..] else {
                return None;
            };
            if !matches!(graph.nodes[head as usize], FNode::Effect(Head, ..))
                || exits.insert(head, id).is_some()
                || rest >= id
            {
                return None;
            }
            cursor = Some(rest);
        } else {
            let close = exits.remove(&id);
            if close.is_some() != (op == Head) {
                return None;
            }
            steps.push(Step { id, close });
            cursor = prev;
        }
    }
    steps.reverse();
    exits.is_empty().then_some(steps)
}

pub(crate) struct ArrayBody {
    pub fill: u32,
    pub skip: usize,
    pub steps: usize,
    pub base: usize,
    pub count: usize,
    pub args: Vec<u32>,
    caller: (FGraph, u32),
    child: (FGraph, u32),
}

// Copy just the reachable nodes, checking every effect retained by this
// account. A removed load or loop result used by the caller invalidates
// the cut even when buried in a rematerialized expression.
fn project(
    graph: &FGraph,
    root: u32,
    mut local: FGraph,
    mut map: HashMap<u32, u32>,
    allowed: impl Fn(u32) -> bool,
) -> Option<(FGraph, u32)> {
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
    Some((local, map[&root]))
}

impl ArrayBody {
    fn extract(
        graph: &FGraph,
        root: u32,
        steps: &[Step],
        fill: usize,
        start: usize,
        end: usize,
    ) -> Option<Self> {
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
        let mut caller = graph.clone();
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
                FNode::Effect(Head | Next(_) | Carry | Select | Data(_) | Peek | Back, ..) => {}
                FNode::Effect(..) | FNode::Value => return None,
                _ => {}
            }
            todo.extend(node.reads());
        }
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
        let (mut local, output) = project(&body, exit, local, params, |_| true)?;
        let FNode::Effect(_, _, pred) = local.nodes[open as usize + 1..]
            .iter_mut()
            .find(|n| matches!(n, FNode::Effect(..)))?
        else {
            return None;
        };
        *pred = Some(open);
        // Replace the final edge, never a scalar use of that edge.
        for node in &mut caller.nodes {
            *node = node.reading(|x| *bypass.get(&x).unwrap_or(&x));
        }
        caller.nodes[last as usize] = effect(Enter, Some(before), &args);
        let root = *bypass.get(&root).unwrap_or(&root);
        let caller = project(
            &caller,
            root,
            FGraph::over(graph.modulus),
            HashMap::new(),
            |i| i == last || i < first || !used.contains(&i),
        )?;
        for n in &caller.0.nodes {
            let inputs = if let FNode::Effect(_, args, _) = n {
                args.words()
            } else {
                n.reads()
            };
            if inputs
                .iter()
                .any(|&i| matches!(caller.0.nodes[i as usize], FNode::Effect(Enter, ..)))
            {
                return None;
            }
        }
        let length = |slice: &[Step]| {
            slice
                .iter()
                .filter(|s| !matches!(graph.nodes[s.id as usize], FNode::Effect(Carry, ..)))
                .count()
        };
        Some(Self {
            fill: at,
            skip: length(&steps[fill + 1..start]),
            steps: length(&steps[start..end]),
            base: base as usize,
            count,
            args,
            caller,
            child: (local, output),
        })
    }
}

fn unit((graph, root): &(FGraph, u32), opt: &Options) -> Result<Structured, String> {
    let low = crate::lower::lower_structured(graph, &[*root], &[], &[]);
    let places = Places {
        node: (0..low.ops.len() as u32).collect(),
        ..Default::default()
    };
    let built = emit_structured(&low, &places, opt, 0)?;
    if !built.under.is_empty() {
        return Err("array region needs more scratch".into());
    }
    Ok(built)
}

impl ArrayBody {
    fn deploy(&self, opt: &Options) -> Result<(Structured, Placement), String> {
        let body = unit(&self.child, opt)?;
        let args = self.args.len();
        let procedure = RemoteProcedure::region(&body, self.base, self.count, args)?;
        let region = Callee {
            args,
            peak: (args + 1).max(7),
            gas: body.gas.try_into().map_err(|_| "procedure gas overflow")?,
        };
        let mut caller = unit(
            &self.caller,
            &Options {
                region: Some(region),
                ..*opt
            },
        )?;
        let plan = Placement::array(
            &mut caller,
            procedure,
            self.base,
            (self.fill, self.skip, self.steps, self.args.clone()),
            opt.witness_limit,
        )?;
        Ok((caller, plan))
    }
}

impl Structured {
    /// Try the widest complete update first. Carry belongs to the
    /// following Head and does not count as a separate Grow step.
    pub fn array_procedure(
        graph: &FGraph,
        outputs: &[u32],
        text: &str,
        opt: &Options,
    ) -> Option<(Self, Placement)> {
        let &[root] = outputs else { return None };
        if !graph.loops.is_empty() || !text.lines().any(|s| s.starts_with("PROC ARRAY ")) {
            return None;
        }
        let steps = spine(graph, root)?;
        for row in text.lines().filter_map(|s| s.strip_prefix("PROC ARRAY ")) {
            let (id, length) = row.split_once(' ')?;
            let id = id.parse::<u32>().ok()?;
            let length = length.parse::<usize>().ok()?;
            let Some(fill) = steps.iter().position(|s| s.id == id) else {
                continue;
            };
            let mut cuts = vec![fill + 1];
            for (k, step) in steps.iter().enumerate().skip(fill + 1) {
                match graph.nodes[step.id as usize] {
                    FNode::Effect(Carry, ..) => continue,
                    FNode::Effect(Head | Peek | Data(_) | Put, ..) => cuts.push(k + 1),
                    _ => break,
                }
                if cuts.len() > length {
                    break;
                }
            }
            // A successful update ends at a store or a complete loop.
            // An escaped scalar may shorten the end or move the beginning.
            // Each trial schedules both accounts. On large graphs avoid
            // rescheduling the entire caller for every smaller suffix.
            let mut trials = 0;
            for &end in cuts.iter().skip(1).rev() {
                if trials == 3 {
                    break;
                }
                if !matches!(
                    graph.nodes[steps[end - 1].id as usize],
                    FNode::Effect(Put | Head, ..)
                ) {
                    continue;
                }
                for &start in cuts.iter().take_while(|&&i| i < end).take(16) {
                    let Some(body) = ArrayBody::extract(graph, root, &steps, fill, start, end)
                    else {
                        continue;
                    };
                    trials += 1;
                    match body.deploy(opt) {
                        Ok(pair) => return Some(pair),
                        Err(why) if std::env::var_os("TARN_TIME").is_some() => {
                            println!("  [array] fill {id}, {}+{}: {why}", body.skip, body.steps)
                        }
                        Err(_) => {}
                    }
                    break;
                }
            }
        }
        None
    }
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

    #[test]
    fn ordered_array_selects_a_closed_loop_with_local_data() {
        let graph = "U 1\nU 60\neffect Open(96) -\neffect ZeroWords 2 0 1\n\
            U 0\nU 4\neffect Carry 3 4\nwadd 6 0\neffect Head 6 6\nS 6 5\n\
            effect Data(5,6,7,8) 8 6\neffect Put 10 1 10\neffect Carry 11 7\neffect Next 12 12\n\
            effect Peek 8 1\neffect Return 14 14\neffect Select 8 9 13 15\nO 16\nPROC ARRAY 3 2\n";
        let (caller, plan) = automatic(graph).unwrap();
        let (text, _) = plan.witness(&caller, "").unwrap();
        assert!(text
            .lines()
            .nth(1)
            .unwrap()
            .starts_with("array 3 0 1 96 1 frame "));
        let child = plan.procedures.values().next().unwrap();
        assert!(child.code.ends_with(&[5, 6, 7, 8]));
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
    fn ordered_array_captures_only_the_live_word() {
        let parsed = crate::graph::parse(GRAPH);
        let g = &parsed.graph;
        let root = parsed.outputs[0];
        let steps = spine(g, root).unwrap();
        let body = ArrayBody::extract(g, root, &steps, 1, 3, 4).unwrap();
        assert_eq!(body.args, [4]);
        let (caller, plan) = body.deploy(&options()).unwrap();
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

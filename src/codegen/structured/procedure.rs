//! Recover the local numbering of a word helper after tidying and CSE.
//! A site proposes a boundary only. All operands must be accounted for,
//! and the ordered witness still checks the arithmetic at every use.
mod array;
mod local;
pub use array::CutCache;
mod steps;
mod unit;
pub(super) use unit::Unit;
use super::*;
use crate::graph::{Body, FGraph, FNode, LoopSpec};
use crate::words::Shared;
use std::sync::Arc;

/// Two different reasons to retain a procedure in a gas layout. A cold
/// call can pay for itself in bytes. A substantial computation can also
/// benefit from an independent stack schedule, even inside a hot loop.
/// Compare both layouts with the fully shared and inline alternatives.
#[derive(Clone, Copy, Debug)]
pub enum ProcedureTrial {
    Cold,
    Substantial,
    /// Keep the outer arithmetic in the caller so its schedule can
    /// consume child results directly, without a second return frame.
    Leaves,
    Declared,
    All,
}

#[derive(Clone, Debug)]
pub struct WordSite {
    procedure: u32,
    args: Vec<u32>,
    results: Vec<u32>,
    declared: Option<Arc<Shape>>,
}

impl WordSite {
    pub fn parse(line: &str) -> Option<Self> {
        let mut fields = line.strip_prefix("PROC ")?.split_whitespace();
        let procedure = fields.next()?.parse().ok()?;
        let count = fields.next()?.parse::<usize>().ok()?;
        let mut args = fields.map(str::parse).collect::<Result<Vec<u32>, _>>().ok()?;
        if !(1..=15).contains(&count) || !(count + 1..=count + 15).contains(&args.len()) {
            return None;
        }
        let results = args.split_off(count);
        Some(Self { procedure, args, results, declared: None })
    }

    /// Each local program is written once in the ordinary word graph
    /// language. Share its graph among all projections of the same helper.
    pub fn read(text: &str) -> Vec<Self> {
        let mut bodies = HashMap::new();
        let mut sites = Vec::new();
        for line in text.lines() {
            if let Some(source) = line.strip_prefix("PROC BODY ") {
                let Some((id, graph)) = source.split_once(' ') else { continue };
                let Ok(procedure) = id.parse::<u32>() else { continue };
                let parsed = crate::graph::parse(&graph.replace('|', "\n"));
                let Ok([body]) = <[Body; 1]>::try_from(parsed.bodies) else { continue };
                let nodes = body.graph.nodes;
                let outputs = body.next;
                bodies.insert(procedure, Arc::new(Shape { procedure, nodes, outputs }));
            } else if let Some(site) = Self::parse(line) {
                sites.push(site);
            }
        }
        for site in &mut sites {
            site.declared = bodies.get(&site.procedure).cloned();
        }
        sites
    }

    fn moved(&self, map: &HashMap<u32,u32>) -> Option<Self> {
        let ids = |xs: &[u32]| xs.iter().map(|v| map.get(v).copied()).collect::<Option<_>>();
        Some(Self { procedure: self.procedure, args: ids(&self.args)?, results: ids(&self.results)?, declared: self.declared.clone() })
    }

    pub fn after(&self, map: &[u32]) -> Option<Self> {
        let ids = |xs: &[u32]| {
            xs.iter().map(|&x| map.get(x as usize).copied().filter(|&n| n != u32::MAX)).collect::<Option<Vec<_>>>()
        };
        Some(Self { procedure: self.procedure, args: ids(&self.args)?, results: ids(&self.results)?, declared: self.declared.clone() })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Shape {
    procedure: u32,
    nodes: Vec<FNode>,
    outputs: Vec<u32>,
}

impl Shape {
    fn pure(node: &FNode) -> bool {
        use FNode::*;
        matches!(*node, Num(_) | Word(_) | Shr(..) | Eq(..) | Lt(..) | IsZero(_) | And(..) | WAdd(..) | WSub(..) | WMul(..)
                | WDiv(..) | WMod(..) | Or(..) | Xor(..) | Not(_) | Clz(_) | WShl(..) | WAddMod(..) | WMulMod(..)
                | ShlBy(..) | ShrBy(..) | Sar(..) | SDiv(..) | SMod(..) | SLt(..) | Byte(..))
    }

    /// Check that each instruction projects into this caller. Several
    /// formal parameters can denote the same argument. A rewrite across
    /// the boundary may instead require a specialized body.
    fn project(&self, graph: &FGraph, site: &WordSite) -> Option<HashMap<u32, u32>> {
        for (id, node) in self.nodes.iter().enumerate() {
            let valid = if id < site.args.len() {
                *node == FNode::WVar(id as u32)
            } else {
                Self::pure(node) && node.reads().into_iter().all(|i| i < id as u32)
            };
            if !valid { return None; }
        }
        let first = *site.results.iter().min()?;
        if self.nodes.len() < site.args.len() || self.outputs.len() != site.results.len() || site.args.iter().any(|&i| i >= first)
            || site.results.iter().collect::<HashSet<_>>().len() != site.results.len() {
            return None;
        }
        let mut todo: Vec<_> = self.outputs.iter().copied().zip(site.results.iter().copied()).collect();
        let mut image = vec![None; self.nodes.len()];
        let mut local = HashMap::new();
        while let Some((id, caller)) = todo.pop() {
            let entry = image.get_mut(id as usize)?;
            if let Some(seen) = *entry {
                if seen != caller { return None; }
                continue;
            }
            *entry = Some(caller);
            // A nested call must have an unambiguous inverse here. A
            // caller may have identified two different formals via CSE.
            local.entry(caller).and_modify(|i| *i = None).or_insert(Some(id));
            let node = &self.nodes[id as usize];
            if let FNode::WVar(slot) = *node {
                if id != slot || *site.args.get(slot as usize)? != caller { return None; }
                continue;
            }
            let actual = graph.nodes.get(caller as usize)?;
            if node.reading(|_| 0) != actual.reading(|_| 0) { return None; }
            for (input, source) in node.reads().into_iter().zip(actual.reads()) {
                if input >= id || source >= caller { return None; }
                todo.push((input, source));
            }
        }
        // An unused formal is harmless. An extra input load would
        // change the remote calling convention without a caller image.
        if image.iter().zip(&self.nodes).any(|(id, node)| id.is_none() && matches!(node, FNode::Word(_))) {
            return None;
        }
        Some(local.into_iter().filter_map(|(caller, id)| Some((caller, id?))).collect())
    }

    fn of(graph: &FGraph, site: &WordSite) -> Option<(Self, HashMap<u32, u32>)> {
        use FNode::*;
        let start = *site.results.iter().min()?;
        if site.args.iter().any(|&a| a >= start)
            || site.results.iter().collect::<HashSet<_>>().len() != site.results.len()
        {
            return None;
        }
        // Visit in operand order. Interleaved computations in the parent
        // must not affect either the calling convention or the body key.
        let mut local = HashMap::new();
        let mut nodes = Vec::new();
        for &arg in &site.args {
            local.entry(arg).or_insert_with(|| {
                let i = nodes.len() as u32;
                nodes.push(WVar(i));
                i
            });
        }
        let mut todo = site.results.clone();
        while let Some(&id) = todo.last() {
            if local.contains_key(&id) {
                todo.pop();
                continue;
            }
            let node = graph.nodes.get(id as usize)?;
            if !Self::pure(node) {
                return None;
            }
            let mut complete = true;
            for input in node.reads() {
                if input >= id {
                    return None;
                }
                if !local.contains_key(&input) {
                    todo.push(input);
                    complete = false;
                }
            }
            if complete {
                local.insert(id, nodes.len() as u32);
                nodes.push(node.reading(|v| local[&v]));
                todo.pop();
            }
        }
        let outputs = site.results.iter().map(|v| local[v]).collect();
        Some((Self { procedure: site.procedure, nodes, outputs }, local))
    }
}

// Only word arithmetic and fixed input loads move. Branches, loops, buffers and all effect
// predecessor edges retain their original numbering in the caller.
fn factor(
    shared: &Shared,
    sites: &[WordSite],
    heat: &Heat,
    flat: &Lowered,
    objective: &Objective,
    mode: ProcedureTrial,
) -> Option<(FGraph, Vec<Body>)> {
    if !flat.ran.is_empty() {
        return None;
    }
    let mut graph = shared.graph.clone();
    let mut groups = Vec::<(Shape, Vec<WordSite>)>::new();
    let mut keys = HashMap::new();
    for site in sites {
        let Some(mut site) = site.after(&shared.to) else { continue };
        let shape = if matches!(mode, ProcedureTrial::Declared) {
            let Some(body) = site.declared.as_deref() else { continue };
            if body.project(&graph, &site).is_none() { continue; }
            body.clone()
        } else {
            let mut args = HashSet::new();
            site.args.retain(|a| args.insert(*a));
            let Some((body, _)) = Shape::of(&graph, &site) else { continue };
            body
        };
        let Some(id) = flat.at(site.results[0]) else { continue };
        let work = shape.nodes.len().saturating_sub(site.args.len());
        let saved = work * 4;
        if saved <= 24 {
            continue;
        }
        // Two jumps, two destinations and the two address pushes.
        let overhead = 24 + 3 * (site.args.len() + site.results.len());
        match mode {
            ProcedureTrial::Cold if objective.gain(saved as isize - 8, 1, heat.at(id as usize), overhead as u32) <= 0 => continue,
            // Estimate three gas per operation and allow one third of
            // that budget for the call. Layout prices the actual moves.
            ProcedureTrial::Substantial | ProcedureTrial::Leaves if work < overhead => continue,
            _ => {}
        }
        let index = *keys.entry((shape.procedure, shape.nodes.clone(), shape.outputs.clone())).or_insert_with(|| {
            let index = groups.len();
            groups.push((shape, Vec::new()));
            index
        });
        groups[index].1.push(site);
    }
    groups.sort_by_key(|(shape, sites)| std::cmp::Reverse(shape.nodes.len() * sites.len().saturating_sub(1)));
    let mut chosen = Vec::new();
    let mut used = HashSet::new();
    for (shape, group) in groups {
        let mut reserved = HashSet::new();
        let calls: Vec<_> = group
            .into_iter()
            .filter(|site| {
                if site.results.iter().any(|id| used.contains(id) || reserved.contains(id)) {
                    return false;
                }
                reserved.extend(site.results.iter().copied());
                true
            })
            .collect();
        if calls.len() < 2 {
            continue;
        }
        used.extend(reserved);
        chosen.push((shape, calls));
    }

    // The reader numbers dependencies first. Rebase inner calls on the
    // representative of each shape, using the original graph before any
    // results are replaced. An inner operation folded across the boundary
    // can stay inline. Never introduce a forward edge to a sibling.
    chosen.sort_by_key(|(shape, _)| shape.procedure);
    let mut bodies = shared.bodies.clone();
    let mut skipped_parent = false;
    let mut children = HashMap::<u32, (u32, &WordSite)>::new();
    for (shape, calls) in &chosen {
        let body = bodies.len() as u32;
        let mut local = FGraph::over(graph.modulus);
        local.nodes.clone_from(&shape.nodes);
        if !children.is_empty() {
            let map = if matches!(mode, ProcedureTrial::Declared) {
                shape.project(&shared.graph, &calls[0])?
            } else {
                Shape::of(&shared.graph, &calls[0])?.1
            };
            let mut inner = Vec::new();
            for &node in map.keys() {
                let Some(&(callee, site)) = children.get(&node) else { continue };
                if site.procedure >= shape.procedure {
                    continue;
                }
                let rebase = |ids: &[u32]| ids.iter().map(|i| map.get(i).copied()).collect::<Option<Vec<_>>>();
                let (Some(args), Some(results)) = (rebase(&site.args), rebase(&site.results)) else { continue };
                // Never replace an input slot or introduce a cycle.
                let first = *results.iter().min()?;
                if first < calls[0].args.len() as u32 || args.iter().any(|&x| x >= first) {
                    continue;
                }
                inner.push((first, callee, args, results));
            }
            if matches!(mode, ProcedureTrial::Leaves) && !inner.is_empty() {
                skipped_parent = true;
                continue;
            }
            inner.sort_unstable_by_key(|x| x.0);
            for (_, callee, args, results) in inner {
                install(&mut local, callee, args, &results);
            }
        }
        bodies.push(Body::plain(local, shape.outputs.clone()));
        for site in calls {
            children.insert(site.results[0], (body, site));
            install(&mut graph, body, site.args.clone(), &site.results);
        }
    }
    // Without a nested site the substantial trial is identical.
    if matches!(mode, ProcedureTrial::Leaves) && !skipped_parent { return None; }
    (bodies.len() > shared.bodies.len()).then_some((graph, bodies))
}

fn install(graph: &mut FGraph, body: u32, init: Vec<u32>, results: &[u32]) {
    let id = graph.loops.len() as u32;
    graph.loops.push(LoopSpec { body, count: None, init, ainit: Vec::new() });
    for (j, &result) in results.iter().enumerate() {
        graph.nodes[result as usize] = FNode::WLoop(id, j as u32);
    }
}

impl Analysis {
    pub fn procedures(
        &self,
        shared: &Shared,
        sites: &[WordSite],
        places: &Places,
        opt: &Options,
        mode: ProcedureTrial,
    ) -> Option<Self> {
        let heat = layout::procedure_heat(self, places, opt)?;
        let (graph, bodies) = factor(shared, sites, &heat, &self.low, &Objective::gas(opt), mode)?;
        let mut low = crate::lower::lower_structured_with(
            &graph,
            &shared.outputs,
            &bodies,
            &shared.requires,
            crate::lower::Choices { jumps: false, regions: shared.low.is_some() },
        );
        shared.gather(&mut low);
        Some(self.relowered(low))
    }
}

/// The call layout has fewer operations than its witness. Preserve the
/// correspondence of surviving operations, including the loop head hints.
fn positions(old: &Lowered, low: &Lowered, original: &Places) -> Option<Places> {
    let mut out = Places {
        regions: original.regions,
        scalar_state: original.scalar_state,
        shifts: original.shifts.clone(),
        ..Default::default()
    };
    let mut to = HashMap::new();
    let mut prior = Vec::<u32>::new();
    for (k, &node) in low.origin.iter().enumerate() {
        // Lowering introduces words with no graph ID, such as the XOR
        // used by a guard. Match their opcode and already mapped operands.
        let id = if node == u32::MAX {
            let op = low.ops[k];
            let reads: Vec<_> = op.reads(low.word[k]).iter().map(|&(i, _)| prior[i as usize]).collect();
            let mapped = op.reading(&reads);
            // The same difference may occur in several masked choices.
            // Its product uses the copy immediately before that choice.
            // Prefer the matching slot relative to the source operation
            // before falling back to a shared synthetic operand.
            let owner = low.origin[k..].iter().position(|&n| n != u32::MAX)?;
            let expected = old.at(low.origin[k + owner])?.checked_sub(owner as u32);
            let matches = |i: usize| old.origin[i] == u32::MAX && old.ops[i] == mapped;
            expected.filter(|&i| matches(i as usize)).or_else(|| {
                (0..old.ops.len()).find(|&i| matches(i)).map(|i| i as u32)
            })?
        } else {
            old.at(node)?
        };
        prior.push(id);
        to.insert(id, out.node.len() as u32);
        out.node.push(*original.node.get(id as usize)?);
    }
    for (id, target) in &original.updates {
        out.updates.insert(*to.get(id)?, *target);
    }
    for (&test, &(head, up, word)) in &original.feet {
        if let (Some(&test), Some(&head), Some(&up)) = (to.get(&test), to.get(&(head as u32)), to.get(&up)) {
            out.feet.insert(test, (head as usize, up, word));
        }
    }
    for (&id, &inverse) in &original.inverse {
        if let Some(&op) = to.get(&id) {
            out.inverse.insert(op, inverse);
        }
    }
    for (&id, &offset) in &original.offsets {
        if let Some(&op) = to.get(&id) {
            out.offsets.insert(op, offset);
        }
    }
    for (&id, &entry) in &original.entries {
        if let Some(&op) = to.get(&id) {
            out.entries.insert(op, entry);
        }
    }
    // A pre-existing turn keeps its own region and witness indices. A
    // fresh arithmetic body uses local numbering. Both receive frame
    // numbers from the same traversal of the new call graph.
    fn frames(out: &mut Places, low: &Lowered, numbers: crate::lower::Numbers) -> Option<()> {
        out.number = numbers.of;
        if out.inner.is_empty() {
            out.inner = low.loops.iter().map(|lp| Places {
                node: (0..lp.body.ops.len() as u32).collect(), ..Default::default()
            }).collect();
        }
        if out.inner.len() != low.loops.len() || out.node.len() != low.ops.len() { return None; }
        for ((lp, child), nums) in low.loops.iter().zip(&mut out.inner).zip(numbers.inner) {
            frames(child, &lp.body, nums)?;
        }
        Some(())
    }
    for (i, lp) in low.loops.iter().enumerate() {
        let op = low.ops.iter().position(|op| matches!(*op, LOp::LoopOut(l, _) if l as usize == i))?;
        out.inner.push(match old.ops[prior[op] as usize] {
            LOp::LoopOut(l, _) => {
                let earlier = old.loops.get(l as usize)?;
                if earlier.number != lp.number || earlier.body.ops != lp.body.ops { return None; }
                original.inner.get(l as usize)?.clone()
            }
            _ => Places { node: (0..lp.body.ops.len() as u32).collect(), ..Default::default() },
        });
    }
    frames(&mut out, low, crate::lower::Numbering::default().of(low))?;
    Some(out)
}

impl Structured {
    /// Local branches keep the enclosing return address. Nested calls
    /// suspend it until their own continuation. A loop must reach its
    /// head with the same height and return slot on every visit.
    pub(super) fn procedure_sites(&self, low: &Lowered, places: &Places) -> Option<Outlined> {
        let sites = self.frame_sites(low, places, None)?;
        depth::shared(&self.code, &sites).ok()?;
        let bodies = self.calls.iter().map(|&(_, id)| id).collect::<HashSet<_>>().len();
        Some(Outlined {
            bodies, calls: self.calls.len(),
            sites: sites.iter().map(|(pc, n)| format!("{pc} {n}\n")).collect(),
            ..Default::default()
        })
    }

    // A projected frame may still have unresolved calls. Their entries and
    // the final stack check belong to the enclosing account linker.
    fn frame_sites(&self, low: &Lowered, places: &Places, local: Option<usize>) -> Option<Vec<(usize,usize)>> {
        let mut frames = BTreeMap::new();
        gather(low, places, &mut frames);
        let calls: HashMap<_, _> = self.calls.iter().map(|&(at, id)| {
            Some((wide::operand(&self.code, at)?.end, id))
        }).collect::<Option<_>>()?;
        let signature = |id| {
            if let Some(args) = region::arity(id) { return Some((args, region::results(id))); }
            let &(body, _, args, _) = frames.get(&id)?;
            Some((args, body.outputs.len()))
        };
        let mut entries = BTreeMap::new();
        let mut sites = BTreeSet::new();
        if let Some(args) = local { entries.insert(0, (args, region::returned(low).len())); }
        for &(at, id) in &self.calls {
            if region::arity(id).is_some() { continue; }
            let (pc, jump) = wide::target(&self.code, at)?;
            if self.code.get(jump) != Some(&0x56) || self.code.get(pc) != Some(&0x5b) {
                return None;
            }
            sites.insert((jump, 0));
            entries.insert(pc, signature(id)?);
        }
        for (&pc, &(args, results)) in &entries {
            let mut todo = vec![(pc, depth::Frame { height: args + 1, above: 0 })];
            let mut visited = HashMap::new();
            let mut returns = false;
            while let Some((mut cursor, mut frame)) = todo.pop() {
                let mut dest = None;
                loop {
                    if let Some(old) = visited.insert(cursor, frame) {
                        if old != frame { return None; }
                        break;
                    }
                    let op = *self.code.get(cursor)?;
                    let next = cursor + 1 + outline::push_len(op);
                    // A buffer operation can end a checked span at any
                    // instruction, even in the middle of a straight run.
                    if !calls.contains_key(&cursor) && (local.is_some() || op == 0x5b) {
                        sites.insert((cursor, frame.above));
                    }
                    if let Some(callee) = calls.get(&cursor) {
                        let (args, count) = signature(*callee)?;
                        let resume = |n: usize| n.checked_sub(args + 2)?.checked_add(count);
                        frame.above = resume(frame.above)?;
                        frame.height = resume(frame.height)?;
                        if self.code.get(next) != Some(&0x5b) { return None; }
                        todo.push((next, frame));
                        break;
                    }
                    if op == 0x56 && frame.above == 0 {
                        if frame.height != results + 1 { return None; }
                        returns = true;
                        sites.insert((cursor, 0));
                        break;
                    }
                    if op == 0xfd { break; }
                    if matches!(op, 0x00 | 0xf3 | 0xfe | 0xff) { return None; }
                    if matches!(op, 0x56 | 0x57) {
                        let target = dest?;
                        if self.code.get(target) != Some(&0x5b) { return None; }
                        sites.insert((cursor, frame.above));
                        frame.step(op).ok()?;
                        todo.push((target, frame));
                        if op == 0x57 {
                            sites.insert((next, frame.above));
                            todo.push((next, frame));
                        }
                        break;
                    }
                    frame.step(op).ok()?;
                    dest = (0x60..=0x62).contains(&op).then(|| {
                        self.code[cursor+1..next].iter().fold(0usize, |n, &b| n * 256 + b as usize)
                    });
                    cursor = next;
                }
            }
            if !returns { return None; }
        }
        if entries.is_empty() {
            return None;
        }
        Some(sites.into_iter().collect())
    }
}

type Projection = Result<Option<(Structured, Outlined)>, String>;

impl Analysis {
    fn project_procedure(
        &self, shared: &Shared, sites: &[WordSite], places: &Places, opt: &Options, mode: ProcedureTrial,
    ) -> Projection {
        let Some(trial) = self.procedures(shared, sites, places, opt, mode) else { return Ok(None) };
        let Some(positions) = positions(self.low(), trial.low(), places) else { return Ok(None) };
        let built = trial.emit(&positions, opt, 0)?;
        Ok(built.procedure_sites(trial.low(), &positions).map(|outline| (built, outline)))
    }

    pub fn emit_procedures(
        &self,
        shared: &Shared,
        sites: &[WordSite],
        places: &Places,
        opt: &Options,
        mode: ProcedureTrial,
    ) -> Option<(Structured, Outlined)> {
        self.project_procedure(shared, sites, places, opt, mode)
            .map_err(|e| println!("  [procedures] {e}")).ok().flatten()
    }

    /// A trial has its own lowered graph, relocation map and witness.
    /// Keep the first sampling emission on the caller, then use the
    /// same bounded workers and move cache as the inline search.
    pub fn procedure_trials(
        &self, shared: &Shared, sites: &[WordSite], places: &Places,
        trials: &[(ProcedureTrial, Options)],
    ) -> Vec<Projection> {
        self.procedure_trials_with(shared, sites, places, trials, Self::workers())
    }

    pub(super) fn procedure_trials_with(
        &self, shared: &Shared, sites: &[WordSite], places: &Places,
        mut trials: &[(ProcedureTrial, Options)], workers: usize,
    ) -> Vec<Projection> {
        let project = |&(mode, ref opt): &(ProcedureTrial, Options)| {
            // Fast optional projections used to inherit an unlimited move
            // search, even when the caller had already requested a redraw.
            let mut trial = *opt;
            if trial.fast { trial.limit = trial.limit.min(crate::codegen::options::HOT_WORK); }
            crate::codegen::worked(|| self.project_procedure(shared, sites, places, &trial, mode)).0
        };
        let mut results = Vec::with_capacity(trials.len());
        while !trials.is_empty() && self.uniform_jobs(workers) < 2 {
            results.push(project(&trials[0]));
            trials = &trials[1..];
        }
        results.extend(self.ordered_trials(trials, workers, project));
        results
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::words::AtOnce;

    #[test]
    fn a_local_program_projects_only_at_its_declared_arguments_and_results() {
        let graph = crate::graph::parse("W 0\nW 32\nwsub 0 1\nwmul 0 1\nwsub 0 0\nwmul 0 0\nO 2 3 4 5\n").graph;
        let text = "PROC BODY 7 B|WV 0|WV 1|wsub 0 1|wmul 0 1|N 2 3\nPROC 7 2 0 1 2 3\nPROC 7 2 0 0 4 5";
        let sites = WordSite::read(text);
        let body = sites[0].declared.as_ref().unwrap();
        assert!(Arc::ptr_eq(body, sites[1].declared.as_ref().unwrap()));
        assert_eq!(body.project(&graph, &sites[0]).unwrap()[&1], 1);
        assert!(!body.project(&graph, &sites[1]).unwrap().contains_key(&0));
        for change in ["PROC 7 2 1 0 2 3", "PROC 7 2 0 1 3 2", "PROC 7 1 0 2 3"] {
            assert!(body.project(&graph, &WordSite::parse(change).unwrap()).is_none());
        }
        for extra in ["W 32", "WV 2"] {
            let bad = WordSite::read(&text.replace("|N", &format!("|{extra}|N")));
            assert!(bad[0].declared.as_ref().unwrap().project(&graph, &bad[0]).is_none());
        }
    }

    #[test]
    fn repeated_mask_differences_keep_their_own_product() {
        let text = "W 0\nW 32\nW 64\nW 96\nS 0 1\nS 1 0\nT 4 2 3\nT 5 2 3\neffect Return - 6 7\nO 8\n";
        let src = crate::graph::parse(text);
        let low = crate::lower::lower_structured(&src.graph, &src.outputs, &[], &[]);
        assert_eq!(low.ops.iter().filter(|op| matches!(op, LOp::WSub(..))).count(), 2);
        let places = Places { node: (0..low.ops.len() as u32).collect(), ..Default::default() };
        assert_eq!(positions(&low, &low, &places).unwrap().node, places.node);
    }

    #[test]
    fn a_hot_use_can_stay_inline_beside_shared_cold_uses() {
        let mut text = String::from("W 0\nW 32\nW 64\nW 96\n");
        let mut sites = Vec::new();
        for i in 0..3 {
            let mut prior = i;
            for k in 0..10 {
                text += &format!("wadd {prior} 3\n");
                prior = 4 + i * 10 + k;
            }
            sites.push(WordSite { procedure: 0, args: vec![i, 3], results: vec![prior], declared: None });
        }
        text += "effect Return - 13 23 33\nO 34\n";
        let src = crate::graph::parse(&text);
        let shared = Shared::of(&src.graph, &src.outputs, &[], &[], false, AtOnce::Nowhere).unwrap();
        let low = crate::lower::lower_structured(&shared.graph, &shared.outputs, &[], &[]);
        let mut heat = Heat { frequency: vec![1; low.ops.len()], ..Default::default() };
        heat.frequency[low.at(23).unwrap() as usize] = 1000;
        let objective = Objective::gas(&Options { byte_gas: 200, runs: 1, ..Default::default() });
        let (graph, bodies) = factor(&shared, &sites, &heat, &low, &objective, ProcedureTrial::Cold).unwrap();
        assert_eq!(bodies.len(), 1);
        assert_eq!(graph.loops.len(), 2);
        assert_eq!(graph.nodes[23], shared.graph.nodes[23]);
        assert_eq!(graph.nodes[13], FNode::WLoop(0, 0));
        assert_eq!(graph.nodes[33], FNode::WLoop(1, 0));
    }
}

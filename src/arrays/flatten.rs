use super::analysis::{
    array_readers, conditional_store, loop_update, materializes, read_back, stores_of, taken, used, Store, Use,
};
use super::layout::Unit;
use super::{allocation_bounds, Flat, Options, Site, Why};
use crate::graph::{Body, FGraph, FNode, LoopSpec, Requirement};
use ruint::aliases::U256;
use std::collections::HashMap;

pub(crate) fn flatten_with(
    graph: &FGraph,
    bodies: &[Body],
    requires: &[Requirement],
    options: Options,
) -> Result<Flat, String> {
    crate::verify_ir::graph(graph, &[], bodies, requires)?;
    let mut uses: Vec<Use> = Vec::new();
    for body in bodies {
        uses.push(used(body, &uses));
    }
    // Only bodies that use the tail of memory (directly or through a
    // callee) need another invariant argument after the array lengths.
    let readers = array_readers(graph);
    // A byte-prefix call writes its result at the cursor. Fence the next
    // reservation until that scratch is dead, even in a leaf contract.
    let last_alloc = graph
        .nodes
        .iter()
        .rposition(|n| matches!(n, FNode::ANew(..)))
        .unwrap_or(0);
    let before_alloc = &graph.nodes[..last_alloc];
    let prefix_before_alloc = before_alloc
        .iter()
        .any(|n| matches!(n, FNode::Pre(_, _, crate::graph::CallInput::BytePrefix, ..)));
    let filled = graph.nodes.iter().any(|node| {
        matches!(*node, FNode::ANew(_, v)
        if graph.nodes[v as usize] != FNode::Num(U256::ZERO))
    });
    let nested_heap = graph.loops.iter().any(|l| uses[l.body as usize].heap);
    // A cursor fence between methods would force the preceding call on
    // every path. Literal heap buffers can be initialized independently
    // of their users. Nonempty tables live in code and need no cursor.
    let dispatch_buffers = (graph.loops.is_empty() || filled)
        && !nested_heap
        // Dispatch can also have unconditional call-value and length checks.
        && requires
            .iter()
            .any(|&(r, ..)| matches!(graph.nodes[r as usize], FNode::Ite(..)))
        && before_alloc.iter().any(|n| matches!(n, FNode::Pre(..)))
        && graph.nodes.iter().all(|op| match *op {
            FNode::ANew(n, v) => {
                matches!(graph.nodes[n as usize], FNode::Num(_))
                    && matches!(graph.nodes[v as usize], FNode::Num(_))
            }
            FNode::ALit(t) => !graph.tables[t as usize].is_empty(),
            FNode::AIte(..) | FNode::HashData(..) | FNode::HashArr(..) => false,
            _ => true,
        });
    let dynamic = dispatch_buffers || prefix_before_alloc || graph.nodes.iter().any(|node| matches!(*node, FNode::AIte(c, x, y) if materializes(graph, &readers, None, c, x, y)))
        || nested_heap || filled;
    // After the final reservation, atomic scratch users can reuse the
    // same address. Chaining them through After would merge their guards.
    let last_reservation = graph.nodes.iter().rposition(|node| match *node {
        FNode::ANew(..) | FNode::AIte(..) => true,
        FNode::ALit(t) => graph.tables[t as usize].is_empty(),
        FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
            uses[graph.loops[l as usize].body as usize].heap
        }
        _ => false,
    });
    let remote: std::collections::BTreeSet<_> = std::iter::once(graph)
        .chain(bodies.iter().map(|b| &b.graph))
        .flat_map(|g| &g.loops)
        .filter(|l| options.satellites && l.count.is_none())
        .map(|l| l.body as usize)
        .collect();
    // A word function or a transform that updates its input cannot return a
    // pointer to its private allocations. Reclaim that scratch on return
    // so its ABI is the same as a transform with no nested allocations.
    let scoped = |i: usize| remote.contains(&i) && uses[i].roots.iter().all(Option::is_some);
    let mut needs: Vec<bool> = Vec::new();
    let mut scalar = Vec::with_capacity(bodies.len());
    for b in bodies {
        // Body references are topologically ordered. A counted turn is
        // internal too, but a remote descendant would need payload space.
        let pure = !b.graph.has_arrays()
            && b.anext.is_empty()
            && !b
                .graph
                .nodes
                .iter()
                .any(|n| matches!(n, FNode::Hash(..) | FNode::HashOf(..) | FNode::Rom(..)))
            && b.graph
                .loops
                .iter()
                .all(|lp| lp.ainit.is_empty() && scalar[lp.body as usize]);
        scalar.push(pure);
        // A local word leaf can borrow the caller's frame without
        // touching its allocation frontier. Keep the cursor for any
        // potential remote payload, nested calls or scratch operations.
        let word_leaf = options.hot
            && !b.graph.has_arrays()
            && b.graph.loops.is_empty()
            && b.anext.is_empty()
            && !b
                .graph
                .nodes
                .iter()
                .any(|x| matches!(x, FNode::HashData(..) | FNode::Pre(..)));
        needs.push(
            (remote.contains(&needs.len()) && !word_leaf && !(options.specialize && pure))
                || uses[needs.len()].heap
                || b.graph.nodes.iter().any(|x| {
                    matches!(
                        x,
                        FNode::HashData(..) | FNode::Pre(..) | FNode::HashArr(_, _, _, 1..=31)
                    )
                })
                || b.graph.loops.iter().any(|lp| needs[lp.body as usize]),
        );
    }
    let sizes = allocation_bounds(graph, bodies, requires);
    let found = crate::bounds::find_options(graph, bodies, requires, options);
    let mut sites: Vec<Vec<Site>> = bodies.iter().map(|_| Vec::new()).collect();
    // Full expansion leaves the old parent in the body table for replay.
    // Its arguments still need lowering, but it cannot supply a base at
    // runtime. Propagate reachability in the same caller-first order.
    let mut reachable = vec![false; bodies.len() + 1];
    reachable[0] = true;
    let mut flats: Vec<
        Option<(
            FGraph,
            Vec<u32>,
            Vec<u32>,
            Vec<u32>,
            Option<u32>,
            HashMap<u32, Why>,
        )>,
    > = (0..=bodies.len()).map(|_| None).collect();
    // The kernel, then each body after every unit that may name it.
    for unit in std::iter::once(0).chain((1..=bodies.len()).rev()) {
        let body = unit.checked_sub(1).map(|b| &bodies[b]);
        let g = body.map_or(graph, |body| &body.graph);
        // A body's words and its arrays. The length of each array is a
        // word more after the bases, also where a word of the body's own
        // is that length: the checker knows a length by its place.
        let (mut words, mut arrays, mut call) = (0usize, 0u32, false);
        if let Some(body) = body {
            let mine = &sites[unit - 1];
            arrays = mine
                .first()
                .map_or_else(|| taken(body), |site| site.lens.len()) as u32;
            call = mine.iter().any(|site| site.call);
            words = mine.first().map_or(body.next.len(), |site| site.words);
            if mine.iter().any(|site| {
                site.call != call || site.words != words || site.lens.len() != arrays as usize
            }) {
                return Err(format!(
                    "body {} is given other numbers of words or of arrays in different places",
                    unit - 1
                ));
            }
            // Each place that names it gives the lengths.
            for site in mine {
                flats
                    .get_mut(site.unit)
                    .and_then(Option::as_mut)
                    .ok_or("unflattened caller")?
                    .0
                    .loops
                    .get_mut(site.at)
                    .ok_or("missing caller loop")?
                    .init
                    .extend(
                        site.lens
                            .iter()
                            .copied()
                            .chain(site.scratch.iter().copied()),
                    );
            }
        }
        let carries = body.is_some() && needs[unit - 1];
        let heap = body.map_or(dynamic, |_| uses[unit - 1].heap);
        let extras = arrays + u32::from(carries) + u32::from(heap && !call);
        let n = g.nodes.len();
        let mut flat = FGraph::over(g.modulus);
        flat.tables = g.tables.clone();
        let mut fixed = HashMap::new();
        if !dynamic && unit == 0 {
            let mut start = 0usize;
            for (id, node) in g.nodes.iter().enumerate() {
                let FNode::ANew(count, _) = *node else {
                    continue;
                };
                let FNode::Num(len) = g.nodes[count as usize] else {
                    break;
                };
                let Ok(len) = u32::try_from(len) else { break };
                let Some(end) = (len as usize)
                    .checked_mul(32)
                    .and_then(|d| start.checked_add(d))
                else {
                    break;
                };
                fixed.insert(id as u32, (start, len as usize));
                start = end;
            }
        } else if unit > 0 {
            let callers = sites[unit - 1].iter().filter(|s| reachable[s.unit]);
            for k in 0..arrays as usize {
                let Some(loc) = callers.clone().next().and_then(|s| s.fixed[k]) else {
                    continue;
                };
                if callers.clone().all(|s| s.fixed[k] == Some(loc)) {
                    fixed.insert(k as u32, loc);
                }
            }
        }
        let mut u = Unit {
            g,
            flat,
            fixed,
            entries: HashMap::new(),
            to: vec![u32::MAX; n],
            len: vec![u32::MAX; n],
            root: vec![None; n],
            stores: Vec::new(),
            born: vec![0; n],
            stale: vec![false; n],
            clock: 0,
            written: HashMap::new(),
            ran: HashMap::new(),
            loops: HashMap::new(),
            why: HashMap::new(),
            holds: Vec::new(),
        };
        let mut scratch = carries.then(|| u.word(FNode::WVar(words as u32 + 2 * arrays)));
        if heap && body.is_none() {
            scratch = Some(u.word(FNode::Base(None)));
        }
        let floor = (heap && body.is_some() && !call)
            .then(|| u.word(FNode::WVar(words as u32 + 2 * arrays + 1)));
        // An entry set only for a choice of arrays to take or leave is
        // stored by the choice, under its test.
        let readers = array_readers(g);
        for id in 0..n {
            let here = stores_of(g, &readers, body, &uses, &u.stores, id);
            u.stores.push(here);
        }
        let left = |id: usize| body.is_some_and(|body| body.anext.contains(&(id as u32)));
        let chosen = |id| conditional_store(g, &readers, body, id);
        let cuts = &found.cuts[unit];
        let by_choice: std::collections::HashSet<u32> =
            found.stores[unit].values().map(|(set, _)| *set).collect();
        let mut stored = vec![false; n];
        // The array made last, and the node each array of the kernel is now.
        let mut next_base = None;
        let mut call_bases = HashMap::new();
        let (mut last, mut now): (Option<u32>, HashMap<u32, u32>) = (None, HashMap::new());
        // Literal lengths and fills have no dependencies. Reserve the
        // buffers in source order before filling any of them.
        let buffers_first = unit == 0 && dispatch_buffers;
        let order = buffers_first.then(|| {
            let mut order: Vec<_> = (0..n).collect();
            order.sort_by_key(|&id| match g.nodes[id] {
                FNode::Num(_) => 0,
                FNode::ANew(..) => 1,
                _ => 2,
            });
            order
        });
        for id in (0..n).map(|i| order.as_ref().map_or(i, |ids| ids[i])) {
            let node = &g.nodes[id];
            // Node numbers change during sharing. Include the access's
            // ordinal within its body for diagnostics in the project driver.
            let location = |op: &str, why: &str| {
                let nth = g.nodes[..id]
                    .iter()
                    .filter(|n| std::mem::discriminant(*n) == std::mem::discriminant(node))
                    .count();
                format!("unit {unit} {op} {nth}: {why}")
            };
            u.born[id] = usize::MAX;
            let at = match *node {
                FNode::ALit(t) if heap && g.tables[t as usize].is_empty() => {
                    let zero = u.word(FNode::Num(U256::ZERO));
                    u.len[id] = zero;
                    u.root[id] = Some(arrays + id as u32);
                    let base = u.word(FNode::Reserve(
                        scratch.ok_or("missing scratch address")?,
                        zero,
                    ));
                    scratch = Some(base);
                    base
                }
                FNode::ALit(t) => {
                    if left(id)
                        || readers[id].iter().any(|&r| {
                            !matches!(g.nodes[r],
                        FNode::ALen(a) | FNode::AGet(a, _) if a == id as u32)
                        })
                    {
                        return Err(
                            "a literal array is read-only and supports only aget and alen".into(),
                        );
                    }
                    // No region or allocation. The length is also the only
                    // word needed by an unfurled alen.
                    u.len[id] = u.word(FNode::Num(U256::from(g.tables[t as usize].len())));
                    u.len[id]
                }
                FNode::ANew(count, value) => {
                    if !heap && g.nodes[value as usize] != FNode::Num(U256::ZERO) {
                        return Err(location(
                            "anew",
                            "a new array of entries that are not the number 0 is not laid out",
                        ));
                    }
                    if heap {
                        let n = u.to[count as usize];
                        u.len[id] = n;
                        u.root[id] = Some(arrays + id as u32);
                        let header = scratch.ok_or("missing scratch address")?;
                        let size = u.sized(id as u32);
                        let base = if g.nodes[value as usize] == FNode::Num(U256::ZERO) {
                            u.made(FNode::Reserve(header, n), Why::Plain)
                        } else {
                            u.made(FNode::Fill(header, n, u.to[value as usize]), Why::Plain)
                        };
                        scratch = Some(u.made(FNode::WAdd(base, size), Why::Plain));
                        base
                    } else {
                        if sizes[count as usize].is_none() {
                            return Err(location("anew", "an array is as long as a node says that no requirement of the kernel holds below 2^32"));
                        }
                        let end = match last {
                            Some(_) if next_base.is_some() => next_base.take(),
                            None => None,
                            Some(before) => {
                                let held = now[&before];
                                u.live(held, "a new array, which lies after the one before it,")?;
                                let size = u.sized(held);
                                Some(u.made(FNode::WAdd(u.to[held as usize], size), Why::Plain))
                            }
                        };
                        (u.len[id], u.root[id], last) =
                            (u.to[count as usize], Some(id as u32), Some(id as u32));
                        u.word(FNode::Base(end))
                    }
                }
                FNode::AVar(j) => {
                    if j >= arrays {
                        return Err("an array parameter outside a body".into());
                    }
                    u.len[id] = u.word(FNode::WVar(words as u32 + arrays + j));
                    u.root[id] = Some(j);
                    u.word(FNode::WVar(words as u32 + j))
                }
                FNode::ASet(a, i, v) => {
                    u.live(a, "a store").map_err(|e| location("aset", &e))?;
                    (u.len[id], u.root[id]) = (u.len[a as usize], u.root[a as usize]);
                    let original = u.to[a as usize];
                    // A recycled base must follow the final observation of
                    // the previous payload, even under late scheduling.
                    if let Some(&read) = readers[a as usize]
                        .iter()
                        .rev()
                        .find(|&&r| r < id && matches!(g.nodes[r], FNode::Pre(..)))
                    {
                        u.to[a as usize] = u.word(FNode::After(original, u.to[read]));
                    }
                    let put = if let Some(test) = read_back(g, &readers, body, id) {
                        u.write(a);
                        let fresh = u.flat.nodes.len();
                        let put = if found.free[unit].contains(&(id as u32)) {
                            let address = u.address(a, i, true);
                            u.made(
                                FNode::MStore(address, u.to[v as usize], original),
                                Why::Put(id as u32, v),
                            )
                        } else {
                            u.store(a, i, v, None, id as u32)
                        };
                        u.hold(put, put as usize >= fresh, &[test]);
                        put
                    } else if by_choice.contains(&(id as u32)) {
                        // Stored by its choice, on the side that sets it.
                        u.to[a as usize]
                    } else if chosen(id) {
                        // Stored here under the choice's test, where that
                        // is computed by now: what a turn leaves is then
                        // there before its first branch. Else by the choice.
                        match readers[id][..] {
                            [choice] if matches!(g.nodes[choice], FNode::AIte(c, ..) if (c as usize) < id) =>
                            {
                                let FNode::AIte(c, x, _) = g.nodes[choice] else {
                                    return Err("unexpected array node".into());
                                };
                                let test = if x as usize == id {
                                    u.bit(c)
                                } else {
                                    u.word(FNode::IsZero(u.to[c as usize]))
                                };
                                u.write(a);
                                stored[id] = true;
                                u.store(a, i, v, Some(test), choice as u32)
                            }
                            _ => u.to[a as usize],
                        }
                    } else if found.free[unit].contains(&(id as u32)) {
                        u.write(a);
                        let address = u.address(a, i, true);
                        u.made(
                            FNode::MStore(address, u.to[v as usize], u.to[a as usize]),
                            Why::Put(id as u32, v),
                        )
                    } else {
                        u.write(a);
                        u.store(a, i, v, None, id as u32)
                    };
                    u.to[a as usize] = original;
                    put
                }
                FNode::AIte(c, x, y) => {
                    (u.len[id], u.root[id]) = (u.len[x as usize], u.root[x as usize]);
                    let set = |side: u32, other: u32| match g.nodes[side as usize] {
                        FNode::ASet(a, i, v) if a == other && chosen(side as usize) => {
                            Some((a, i, v))
                        }
                        _ => None,
                    };
                    if x == y {
                        u.same(id, x);
                        u.to[x as usize]
                    } else if g.nodes[c as usize] == FNode::Num(U256::from(1))
                        && matches!(g.nodes[y as usize], FNode::ANew(n, _) if g.nodes[n as usize] == FNode::ALen(x))
                    {
                        u.live(x, "a snapshot source")?;
                        u.live(y, "a snapshot destination")?;
                        u.write(y);
                        u.root[id] = u.root[y as usize];
                        let bytes = u.sized(x);
                        u.made(
                            FNode::MemCopy(u.to[x as usize], bytes, u.to[y as usize]),
                            Why::Copy(id as u32),
                        )
                    } else if let Some((new, guard)) =
                        body.and_then(|b| loop_update(b, &uses, &readers, id))
                    {
                        u.live(new, "a guarded loop result")?;
                        u.same(id, new);
                        u.hold(u.to[new as usize], true, &[guard]);
                        u.len[id] = u.choice(cuts, c, u.len[x as usize], u.len[y as usize]);
                        u.choice(cuts, c, u.to[x as usize], u.to[y as usize])
                    } else if read_back(g, &readers, body, x as usize).is_some()
                        || read_back(g, &readers, body, y as usize).is_some()
                    {
                        // The later of the two is the one the store leaves.
                        u.same(id, x.max(y));
                        u.choice(cuts, c, u.to[x as usize], u.to[y as usize])
                    } else if let Some((set, tests)) = found.stores[unit].get(&(id as u32)) {
                        // The store its side alone makes, with no test:
                        // of a turn that goes on, made past its stop, or
                        // one the side's tests show the index of. The
                        // array is as it was on the other side.
                        let FNode::ASet(a, i, v) = g.nodes[*set as usize] else {
                            return Err("expected array store".into());
                        };
                        u.live(a, "a store")?;
                        u.write(a);
                        let address = u.address(a, i, true);
                        let fresh = u.flat.nodes.len();
                        let put = u.made(
                            FNode::MStore(address, u.to[v as usize], u.to[a as usize]),
                            Why::Put(*set, v),
                        );
                        u.hold(put, put as usize >= fresh, tests);
                        let (on, off) = if *set == x {
                            (put, u.to[a as usize])
                        } else {
                            (u.to[a as usize], put)
                        };
                        u.choice(cuts, c, on, off)
                    } else if let Some(&side) = [x, y].iter().find(|&&side| stored[side as usize]) {
                        u.same(id, side);
                        u.to[side as usize]
                    } else if let Some((a, i, v)) = set(x, y) {
                        u.live(a, "a store")?;
                        let test = u.bit(c);
                        u.write(a);
                        u.store(a, i, v, Some(test), id as u32)
                    } else if let Some((a, i, v)) = set(y, x) {
                        u.live(a, "a store")?;
                        let test = u.word(FNode::IsZero(u.to[c as usize]));
                        u.write(a);
                        u.store(a, i, v, Some(test), id as u32)
                    } else {
                        u.live(x, "a choice")?;
                        u.live(y, "a choice")?;
                        let cursor =
                            scratch.ok_or("a conditional store still has other readers")?;
                        let r = id as u32;
                        let test = u.to[c as usize];
                        let n = u.made(
                            FNode::JoinLen(test, u.len[x as usize], u.len[y as usize], r),
                            Why::Size(r),
                        );
                        u.len[id] = n;
                        u.root[id] = Some(arrays + id as u32);
                        let target = u.word(FNode::Reserve(cursor, n));
                        let size = u.sized(r);
                        let result = u.made(
                            FNode::JoinCopy(test, u.to[x as usize], u.to[y as usize], size, target),
                            Why::Copy(r),
                        );
                        scratch = Some(u.word(FNode::WAdd(result, size)));
                        result
                    }
                }
                FNode::AGet(a, i) if matches!(g.nodes[a as usize], FNode::ALit(_)) => {
                    let FNode::ALit(t) = g.nodes[a as usize] else {
                        return Err("unexpected array node".into());
                    };
                    if g.tables[t as usize].is_empty() {
                        u.len[a as usize]
                    } else {
                        let test = !found.free[unit].contains(&(id as u32));
                        u.made(FNode::Rom(t, u.to[i as usize], test), Why::Read(id as u32))
                    }
                }
                FNode::AGet(a, i) => {
                    let held = found.held[unit].get(&(id as u32));
                    let free = found.free[unit].contains(&(id as u32));
                    // A just-stored word is already live here. Even the
                    // ordinary simplifying layout can use forwardOk without
                    // extending its lifetime across unrelated computations.
                    let adjacent = options.simplify
                        && a + 1 == id as u32
                        && matches!(g.nodes[a as usize], FNode::ASet(_, j, _) if i == j);
                    let writer = (free && (options.forward || adjacent))
                        .then(|| crate::simplify::writer(g, a, i))
                        .flatten();
                    // A forwarded read takes the stored word, not the memory.
                    if writer.is_none() {
                        u.live(a, "a read").map_err(|e| location("aget", &e))?;
                    }
                    if let Some(v) = writer {
                        u.made(
                            FNode::Forward(u.to[v as usize], id as u32),
                            Why::Read(id as u32),
                        )
                    } else if free || held.is_some() {
                        let address = u.address(a, i, false);
                        let fresh = u.flat.nodes.len();
                        let read = u.made(FNode::MLoad(address), Why::Read(id as u32));
                        u.hold(
                            read,
                            read as usize >= fresh,
                            held.map_or(&[], |tests| tests),
                        );
                        read
                    } else {
                        let (inside, address) = u.entry(a, i);
                        let at = u.made(FNode::WMul(inside, address), Why::Plain);
                        u.made(FNode::MLoad(at), Why::Read(id as u32))
                    }
                }
                FNode::ALen(a) => u.len[a as usize],
                // Every entry at once: as many bytes as 32 times the
                // word the array was made as long as.
                FNode::ACopy(a, off) => {
                    let FNode::ANew(count, _) = g.nodes[a as usize] else {
                        return Err("a copy of the call's data into an array that is not one just made is not laid out".into());
                    };
                    u.live(a, "a copy of the call's data")?;
                    u.write(a);
                    (u.len[id], u.root[id]) = (u.len[a as usize], u.root[a as usize]);
                    let bytes = match g.nodes[count as usize] {
                        FNode::Num(n) if options.simplify => u.word(FNode::Num(n << 5)),
                        _ => u.times32(u.to[count as usize], Why::Off(count)),
                    };
                    u.made(
                        FNode::CdCopy(u.to[off as usize], bytes, u.to[a as usize]),
                        Why::Copy(id as u32),
                    )
                }
                FNode::Pre(a, ok, data, xs, _) => {
                    if ok > 1 && !g.nodes.contains(&FNode::Pre(a, 1, data, xs, None)) {
                        return Err("wide precompile requires a status projection".into());
                    }
                    if ok > 1 && g.nodes.contains(&FNode::Pre(a, 0, data, xs, None)) {
                        return Err(
                            "use one output convention for identical precompile inputs".into()
                        );
                    }
                    let later = !heap && body.is_none() && id < last_alloc;
                    // Static regions are already live in the proof. Use
                    // their common tail for both word and calldata calls.
                    // Only a fixed input can clear a not-yet-sized tail.
                    let clear = later
                        && data == crate::graph::CallInput::Words
                        && g.nodes[id + 1..].iter().any(|n| {
                            matches!(*n, FNode::ANew(k, _)
                            if !matches!(g.nodes[k as usize], FNode::Num(_)))
                        });
                    let base = if later && !clear {
                        u.scratch(&mut scratch)?
                    } else if let Some(before) = last {
                        // A fixed region keeps its capacity across an in-place
                        // loop. Taking the end from its returned descriptor
                        // makes an unrelated selector execute the loop.
                        let held = if u.fixed.contains_key(&before) {
                            before
                        } else {
                            let current = now[&before];
                            u.live(current, "precompile scratch")?;
                            current
                        };
                        let size = u.sized(held);
                        u.made(FNode::WAdd(u.to[held as usize], size), Why::Plain)
                    } else if heap {
                        // Projections of one call share its original cursor,
                        // even when a guard separates two result lanes.
                        *call_bases
                            .entry((a, data, xs))
                            .or_insert(scratch.ok_or("missing scratch address")?)
                    } else {
                        scratch.unwrap_or_else(|| u.word(FNode::Base(None)))
                    };
                    let args = xs.words();
                    let lowered = if data == crate::graph::CallInput::BytePrefix {
                        let array = args[0];
                        u.live(array, "precompile input")?;
                        crate::graph::Parts::new(
                            &[u.to[array as usize], u.sized(array), u.to[args[1] as usize]],
                            &[(0, 32); 3],
                        )
                    } else if data == crate::graph::CallInput::Memory {
                        let (array, start, count) = (args[0], args[1], args[2]);
                        u.live(array, "precompile input")?;
                        if g.nodes[start as usize] != FNode::Num(U256::ZERO)
                            || u.to[count as usize] != u.len[array as usize]
                        {
                            return Err("precompile memory input requires the whole array".into());
                        }
                        crate::graph::Parts::new(
                            &[u.to[array as usize], u.sized(array)],
                            &[(0, 32); 2],
                        )
                    } else {
                        if args.len() > 14 {
                            return Err("precompile input exceeds the stack window".into());
                        }
                        xs.of(&args
                            .into_iter()
                            .map(|x| u.to[x as usize])
                            .collect::<Vec<_>>())
                    };
                    u.made(
                        FNode::Pre(a, ok, data, lowered, Some((base, clear))),
                        Why::Hash(id as u32),
                    )
                }
                FNode::HashData(off, len, pref) => {
                    // The extra word must not wrap the length passed to SHA3.
                    let fits = |x: u32| matches!(g.nodes[x as usize], FNode::Num(n) if n <= U256::MAX - U256::from(32));
                    let bounded = fits(len) || body.is_none() && sizes[len as usize].is_some() || match g.nodes[len as usize] {
                        FNode::And(x, y) => fits(x) || fits(y),
                        FNode::Shr(k, _) => k > 0,
                        FNode::ShrBy(k, _) => matches!(g.nodes[k as usize], FNode::Num(s) if s != U256::ZERO),
                        _ => false,
                    } || body.is_none() && requires.iter().any(|&(r, _, _)| matches!(g.nodes[r as usize], FNode::Lt(x, y) if x == len && fits(y)));
                    if pref.is_some() && !bounded {
                        return Err(
                            "a prefixed calldata hash needs a length bounded below word overflow"
                                .into(),
                        );
                    }
                    let base = u.scratch(&mut scratch)?;
                    let op = FNode::Slice(
                        base,
                        u.to[off as usize],
                        u.to[len as usize],
                        pref.map(|p| u.to[p as usize]),
                    );
                    u.made(op, Why::Hash(id as u32))
                }
                FNode::HashArr(a, start, count, width) => {
                    u.live(a, "a hash")?;
                    let whole = g.nodes[start as usize] == FNode::Num(U256::ZERO)
                        && u.to[count as usize] == u.len[a as usize];
                    if !whole && width == 32 && g.nodes[start as usize] == FNode::Num(U256::ZERO) {
                        u.made(
                            FNode::HashPrefix(
                                u.to[a as usize],
                                u.len[a as usize],
                                u.to[count as usize],
                            ),
                            Why::Hash(id as u32),
                        )
                    } else if !whole && width == 32 {
                        let clamp = !found.windows[unit].contains(&(id as u32));
                        u.made(
                            FNode::HashWindow(
                                u.to[a as usize],
                                u.to[start as usize],
                                u.to[count as usize],
                                clamp.then(|| u.len[a as usize]),
                            ),
                            Why::Hash(id as u32),
                        )
                    } else {
                        let mut base = u.to[a as usize];
                        let bytes = if whole && width == 32 {
                            u.sized(a)
                        } else {
                            // drop(start).take(count) saturates twice. No memory
                            // is observed past the end even for a huge start.
                            let len = u.len[a as usize];
                            let from = u.to[start as usize];
                            let mut min = |x, y| {
                                let lt = u.word(FNode::Lt(x, y));
                                u.word(FNode::Ite(lt, x, y))
                            };
                            let first = min(from, len);
                            let avail = u.word(FNode::WSub(len, first));
                            let take = u.to[count as usize];
                            let lt = u.word(FNode::Lt(take, avail));
                            let used = u.word(FNode::Ite(lt, take, avail));
                            let off = u.times32(first, Why::Plain);
                            base = u.word(FNode::WAdd(base, off));
                            let w = width.min(32) as u8;
                            let unit = u.word(FNode::Num(U256::from(w)));
                            let bytes = u.word(FNode::WMul(unit, used));
                            if (1..32).contains(&w) {
                                let dst = u.scratch(&mut scratch)?;
                                base = u.word(FNode::PackLow(base, bytes, dst, w));
                            }
                            bytes
                        };
                        u.made(FNode::HashMem(base, bytes), Why::Hash(id as u32))
                    }
                }
                FNode::Loop(l, j) | FNode::WLoop(l, j) | FNode::ALoop(l, j) => {
                    let spec = &g.loops[l as usize];
                    let inner = &uses[spec.body as usize];
                    if !u.loops.contains_key(&l) {
                        // Once a frame drops the last region its length tag is
                        // no longer available to justify the next allocation.
                        // Compute the boundary while that region is live.
                        if let Some(before) = last {
                            let held = now[&before];
                            let returns =
                                spec.ainit.iter().position(|&a| a == held).is_some_and(|p| {
                                    g.nodes[id..].contains(&FNode::ALoop(l, p as u32))
                                });
                            if next_base.is_none()
                                && !returns
                                && g.nodes[id..].iter().any(|n| matches!(n, FNode::ANew(..)))
                            {
                                u.live(held, "a pending allocation")?;
                                let bytes = u.sized(held);
                                next_base = Some(
                                    u.made(FNode::WAdd(u.to[held as usize], bytes), Why::Plain),
                                );
                            }
                        }
                        let mut init: Vec<u32> =
                            spec.init.iter().map(|&x| u.to[x as usize]).collect();
                        let mut lens = Vec::new();
                        // Lengths survive every in-place update. A duplicate
                        // parameter that only carries a length cannot observe
                        // the write, even through another counted loop.
                        let writes = |k: usize| inner.writes.get(k) == Some(&true);
                        for (k, &a) in spec.ainit.iter().enumerate() {
                            if spec.count.is_none() && inner.returns(k as u32)
                                || writes(k)
                                || inner.reads.get(k) == Some(&true)
                            {
                                u.live(a, "a loop or a call").map_err(|e| {
                                    format!(
                                        "unit {unit} node {id} body {} input {k}: {e}",
                                        spec.body
                                    )
                                })?;
                                if spec
                                    .ainit
                                    .iter()
                                    .enumerate()
                                    .any(|(i, &b)| i != k && writes(i) && !u.stores[a as usize].is_disjoint(&u.stores[b as usize]))
                                {
                                    return Err(format!("unit {unit} node {id} body {} input {k}: a loop observes another parameter written in place", spec.body));
                                }
                            }
                            lens.push(u.len[a as usize]);
                        }
                        for (_, &a) in spec.ainit.iter().enumerate().filter(|&(k, _)| writes(k)) {
                            u.write(a);
                        }
                        // What it does not write it leaves as it took it,
                        // also where that was already overwritten.
                        let lost = spec.ainit.iter().enumerate().map(|(k, &a)| !writes(k) && u.gone(a)).collect();
                        u.ran.insert(l, (u.clock, lost));
                        init.extend(spec.ainit.iter().map(|&a| u.to[a as usize]));
                        u.flat.loops.push(LoopSpec {
                            body: spec.body,
                            count: spec.count.map(|c| u.to[c as usize]),
                            init,
                            ainit: Vec::new(),
                        });
                        u.loops.insert(l, u.flat.loops.len() as u32 - 1);
                        let mut tail = Vec::new();
                        if needs[spec.body as usize] {
                            let here = u.scratch(&mut scratch)?;
                            tail.push(here);
                            if inner.heap && !scoped(spec.body as usize) {
                                if spec.count.is_some() {
                                    tail.push(here);
                                }
                                let inside = &bodies[spec.body as usize];
                                let out = inside.next.len() + 2 * inside.anext.len();
                                scratch = Some(u.word(FNode::WLoop(u.loops[&l], out as u32)));
                            }
                        }
                        // A non-heap function returns a length per array parameter,
                        // even for borrowed arrays with no source-level result.
                        // Name those extra stack slots so lowering can discard them.
                        if spec.count.is_none() && !inner.heap {
                            let inside = &bodies[spec.body as usize];
                            let base = (inside.next.len() + inside.anext.len()) as u32;
                            for k in 0..spec.ainit.len() as u32 {
                                if !inner.roots.contains(&Some(k)) {
                                    u.word(FNode::WLoop(u.loops[&l], base + k));
                                }
                            }
                        }
                        let fixed = spec.ainit.iter().map(|&a| u.location(a)).collect();
                        reachable[spec.body as usize + 1] |= reachable[unit];
                        sites[spec.body as usize].push(Site {
                            unit,
                            fixed,
                            scratch: tail,
                            at: u.flat.loops.len() - 1,
                            call: spec.count.is_none(),
                            words: spec.init.len(),
                            lens,
                        });
                    }
                    let at = u.loops[&l];
                    match *node {
                        FNode::Loop(..) => u.word(FNode::Loop(at, j)),
                        FNode::WLoop(..) => u.word(FNode::WLoop(at, j)),
                        // A transit-only buffer needs no physical result
                        // slot. Use the incoming descriptor directly when
                        // the callee can neither change nor observe it.
                        _ if dynamic
                            && spec.count.is_some()
                            && inner.roots.get(j as usize) == Some(&Some(j))
                            && inner.writes.get(j as usize) == Some(&false)
                            && inner.reads.get(j as usize) == Some(&false)
                            && !bodies[spec.body as usize].next.is_empty() =>
                        {
                            let a = spec.ainit[j as usize] as usize;
                            u.len[id] = u.len[a];
                            u.root[id] = u.root[a];
                            u.to[a]
                        }
                        _ if inner.heap => {
                            let inside = &bodies[spec.body as usize];
                            let base = inside.next.len() as u32;
                            u.root[id] =
                                if inner.roots.get(j as usize).ok_or("missing array result")?
                                    == &Some(j)
                                {
                                    u.root[spec.ainit[j as usize] as usize]
                                } else {
                                    Some(arrays + id as u32)
                                };
                            u.len[id] =
                                u.word(FNode::WLoop(at, base + inside.anext.len() as u32 + j));
                            u.word(FNode::WLoop(at, base + j))
                        }
                        _ => {
                            // The array it leaves has the place of one it took.
                            let from = inner
                                .roots
                                .get(j as usize)
                                .copied()
                                .flatten()
                                .and_then(|k| spec.ainit.get(k as usize).copied());
                            let Some(from) = from else {
                                return Err("a loop or a function leaves an array that is none it was given".into());
                            };
                            if spec.count.is_some() && inner.roots[j as usize] != Some(j) {
                                return Err(
                                    "a loop leaves an array in the place of another of its state"
                                        .into(),
                                );
                            }
                            // Its length is the word the loop or the
                            // function leaves for it, after the bases.
                            let inside = &bodies[spec.body as usize];
                            let place = inner.roots[j as usize].ok_or("missing input array")?;
                            u.root[id] = u.root[from as usize];
                            u.len[id] = u.word(FNode::WLoop(
                                at,
                                (inside.next.len() + inside.anext.len()) as u32 + place,
                            ));
                            u.word(FNode::WLoop(at, inside.next.len() as u32 + j))
                        }
                    }
                }
                // A choice on a test taken a side at a time is two
                // choices, the second where the first leaves it open.
                FNode::Ite(c, x, y) if cuts.contains_key(&crate::bounds::base(g, c).0) => {
                    u.choice(cuts, c, u.to[x as usize], u.to[y as usize])
                }
                // The turns left come after the state, which is now longer.
                FNode::WVar(j) if body.is_some() && !call && j as usize >= words => {
                    u.word(FNode::WVar(j + arrays + extras))
                }
                FNode::Pick(table, mask, j) if body.is_some() && j as usize >= words => {
                    u.word(FNode::Pick(table, mask, j + arrays + extras))
                }
                node => {
                    let to = &u.to;
                    let copy = node.reading(|x| to[x as usize]);
                    u.word(copy)
                }
            };
            u.to[id] = at;
            // An array is as old as what made it, not as the node that names it.
            if u.born[id] == usize::MAX {
                (u.born[id], u.stale[id]) = match *node {
                    FNode::AVar(_) => (0, false),
                    FNode::ALoop(l, j) => {
                        let spec = &g.loops[l as usize];
                        let (when, lost) = &u.ran[&l];
                        let took = |k: u32| match spec.count {
                            Some(_) => k == j && !u.stores[spec.ainit[k as usize] as usize].is_disjoint(&u.stores[id]),
                            None => uses[spec.body as usize].stores.get(j as usize).is_some_and(|s| s.contains(&Store::Param(k))),
                        };
                        (*when, lost.iter().enumerate().any(|(k, &lost)| lost && took(k as u32)))
                    }
                    _ => (u.clock, false),
                };
            }
            if heap
                && !buffers_first
                && (body.is_some() || last_reservation.is_some_and(|end| id < end))
                && matches!(
                    node,
                    FNode::HashData(..) | FNode::Pre(..) | FNode::HashArr(_, _, _, 1..=31)
                )
            {
                scratch = Some(u.word(FNode::After(scratch.ok_or("missing scratch address")?, at)));
            }
            if let Some(root) = u.root[id].filter(|_| body.is_none() && !u.gone(id as u32)) {
                now.insert(root, id as u32);
            }
        }
        u.held();
        // A body: its bases and the lengths it is given are words of its
        // state or arguments, whether or not it reads them.
        let (mut next, mut asked, mut stop) = (Vec::new(), Vec::new(), None);
        if let Some(body) = body {
            next = body.next.iter().map(|&x| u.to[x as usize]).collect();
            for &a in &body.anext {
                u.live(a, "what a turn or a function leaves")?;
                next.push(u.to[a as usize]);
            }
            if heap {
                if !call && body.anext.len() != arrays as usize {
                    return Err("a loop must return its array arity".into());
                }
                let mut end = scratch.ok_or("missing scratch address")?;
                if let Some(dst) = floor {
                    end = u.pack(body, words, arrays, dst, end, &mut next)?;
                }
                next.extend(body.anext.iter().map(|&a| u.len[a as usize]));
                if !call || !scoped(unit - 1) {
                    next.push(end);
                }
                next.extend(floor);
            } else {
                let given: Vec<u32> = (0..arrays + extras)
                    .map(|k| u.word(FNode::WVar(words as u32 + k)))
                    .collect();
                if !call {
                    if body.anext.len() != arrays as usize
                        || (0..arrays).any(|j| u.root[body.anext[j as usize] as usize] != Some(j))
                    {
                        return Err(
                            "a turn leaves an array in the place of another of its state".into(),
                        );
                    }
                }
                // A length it leaves is the length of the array it leaves in
                // that place: the checker reads it of that array.
                next.extend((0..arrays).map(|k| {
                    let left = body.anext.iter().find(|&&a| u.root[a as usize] == Some(k));
                    left.map_or(given[(arrays + k) as usize], |&a| u.len[a as usize])
                }));
                if carries && !call {
                    next.push(scratch.ok_or("missing carried scratch address")?);
                }
            }
            asked = body
                .requires
                .iter()
                .map(|(r, _, _)| u.to[*r as usize])
                .collect();
            stop = body.stop.map(|s| u.to[s as usize]);
        }
        flats[unit] = Some((u.flat, u.to, next, asked, stop, u.why));
    }
    let mut flats = flats.into_iter();
    let (kernel, to, _, _, _, first) = flats.next().flatten().ok_or("missing flattened kernel")?;
    let (mut out, mut body_to, mut why) = (Vec::new(), Vec::new(), vec![first]);
    for (body, flat) in bodies.iter().zip(flats) {
        let (graph, to, next, asked, stop, made) = flat.ok_or("unflattened body")?;
        let requires = asked
            .into_iter()
            .zip(&body.requires)
            .map(|(r, (_, data, args))| {
                (
                    r,
                    data.clone(),
                    args.iter().map(|&i| to[i as usize]).collect(),
                )
            })
            .collect();
        let ran = body.ran.iter().map(|&(i, r)| (i, to[r as usize])).collect();
        out.push(Body {
            graph,
            next,
            anext: Vec::new(),
            requires,
            ran,
            stop,
            residues: body.residues.clone(),
        });
        body_to.push(to);
        why.push(made);
    }
    let guards = found
        .guards
        .into_iter()
        .map(|(b, lt)| (b, body_to[b][lt as usize]))
        .collect();
    let flat = Flat {
        graph: kernel,
        to,
        bodies: out,
        body_to,
        why,
        bounds: found.lines,
        guards,
    };
    crate::verify_ir::hold("memory", crate::verify_ir::heap::replay(graph, bodies, &flat));
    Ok(flat)
}

//! Describe calls in source coordinates. Only bytecode positions come
//! from the linked program. No scheduled node numbers escape the emitter.
use super::*;
use std::fmt::Write;

fn list(ids: impl IntoIterator<Item = u32>) -> String {
    let mut s = String::new();
    for id in ids {
        if !s.is_empty() {
            s.push(',');
        }
        write!(s, "{id}").unwrap();
    }
    if s.is_empty() {
        s.push('-');
    }
    s
}

struct Names {
    slots: Vec<u32>,
    cursor: u32,
    length: u32,
}

fn push(rows: &mut FGraph, node: FNode) -> u32 {
    let id = rows.nodes.len() as u32;
    rows.nodes.push(node);
    id
}

impl Group {
    fn declare(&self, text: &mut String, k: usize, start: usize, depth: usize) -> Option<Names> {
        let body = &self.body;
        let ids = &body.sites.first()?.ids;
        let size = ids.len();
        let mut graph = FGraph::default();
        let mut slots = vec![0; size];
        let first = 1 + body.params.len() as u32;
        let end = first + depth as u32;
        graph.nodes.extend((0..end).map(FNode::WVar));
        for (arg, &slot) in body.params.iter().enumerate() {
            slots[slot] = 1 + arg as u32;
        }
        let discover::Window { base, count, .. } = self.window;
        let cursor = push(
            &mut graph,
            FNode::Num(U256::from(u64::from(base) + 32 * u64::from(count))),
        );
        let length = push(&mut graph, FNode::Num(U256::from(count)));
        // Matching visits Select after its arms. Restore source order so
        // rebinding a read inside a loop keeps the earlier test's bound.
        let mut order: Vec<_> = (0..size).collect();
        order.sort_unstable_by_key(|&i| ids[i]);
        for i in order {
            let node = &body.shape[i];
            if slots[i] != 0 {
                continue;
            }
            let n = match node {
                FNode::Effect(..) => FNode::WVar(graph.nodes.len() as u32),
                _ => node.reading(|x| slots[x as usize]),
            };
            slots[i] = push(&mut graph, n);
        }
        let results = list(body.results.iter().map(|&r| slots[r as usize]));
        writeln!(
            text,
            "local child {k} {start} {base} {count} {cursor} 0 {} {} {results} {}",
            list(1..first),
            list(first..end),
            graph.nodes.len()
        )
        .ok()?;
        text.push_str(graph.to_text(&[]).strip_suffix("O \n")?);
        Some(Names {
            slots,
            cursor,
            length,
        })
    }

    fn describe(
        &self,
        names: &Names,
        text: &mut String,
        k: usize,
        call: Call<'_>,
        pc: usize,
    ) -> Option<()> {
        let site = call.site;
        let mut pairs: BTreeMap<u32, u32> = site
            .ids
            .iter()
            .copied()
            .zip(names.slots.iter().copied())
            .collect();
        pairs.entry(self.window.fill).or_insert(names.length);
        // The closing cursor is an equality of values, not a projected
        // op. Do not ask the row checker to equate an add with a literal.
        let used = list(pairs.keys().copied());
        if let Some(top) = self.window.top {
            if pairs.insert(top, names.cursor).is_some() {
                return None;
            }
        }
        let params = list(self.body.params.iter().map(|&i| site.ids[i]));
        let results = list(self.body.results.iter().map(|&i| site.ids[i as usize]));
        let mut renaming = String::new();
        for (i, j) in pairs {
            if !renaming.is_empty() {
                renaming.push(',');
            }
            write!(renaming, "{i}:{j}").ok()?;
        }
        let Interval { skip, steps, .. } = call.interval;
        writeln!(
            text,
            "local site {k} root {} {pc} {} {skip} {steps} {} {params} {results} {renaming} {used}",
            list(self.turns(call.interval)),
            pc + 1,
            site.first
        )
        .ok()
    }
}

impl Linked<'_> {
    pub(super) fn witness(&self, children: &[&Child]) -> Option<String> {
        let fill = children.first()?.group.window.fill;
        let mut text = format!("local root {fill}\n");
        let mut sites = String::new();
        let mut order: Vec<_> = (0..self.calls.len()).collect();
        order.sort_unstable_by_key(|&i| self.calls[i].site.first);
        let mut assigned = BTreeMap::new();
        let mut depths = vec![0; children.len()];
        let code = &self.code.code;
        for i in order {
            let call = self.calls[i];
            let group = &children[call.child].group;
            let pc = self.pcs[i];
            let [0x61, bh, bl, 0x61, hi, lo, 0x56, 0x5b] = *code.get(pc.checked_sub(6)?..pc + 2)?
            else {
                return None;
            };
            let start = usize::from(u16::from_be_bytes([hi, lo]));
            if group.window.fill != fill
                || code.get(start) != Some(&0x5b)
                || usize::from(u16::from_be_bytes([bh, bl])) != pc + 1
            {
                return None;
            }
            let key = (call.child, self.quiet[i]);
            let k = assigned.len();
            let (k, target, names) = match assigned.entry(key) {
                std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    depths[call.child] += 1;
                    if depths[call.child] > 2 {
                        return None;
                    }
                    e.insert((k, start, group.declare(&mut text, k, start, self.quiet[i])?))
                }
            };
            if *target != start {
                return None;
            }
            group.describe(names, &mut sites, *k, call, pc)?;
        }
        if depths.contains(&0) {
            return None;
        }
        text.push_str(&sites);
        Some(text)
    }
}

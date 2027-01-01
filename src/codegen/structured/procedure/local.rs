//! A held call borrows one fixed array, with no caller memory facts.
//! Hardware stack words below the arguments are outside the child's frame.
mod discover;
#[cfg(test)]
mod tests;

use super::*;
use crate::graph::Effect::{Carry, Enter, Open};
use discover::{Group, Interval};
use steps::{effect, Site};
use unit::Projection;

struct Child {
    group: Group,
    code: Structured,
    summary: depth::Summary,
}

fn schedule(p: &Projection, targets: &HashMap<u32, usize>, opt: &Options) -> Option<Structured> {
    let mut best: Option<Structured> = None;
    for steady in [false, true] {
        let order = Shared::first_use(&p.graph, &[p.output], &[], false, steady);
        if steady && order.is_none() {
            continue;
        }
        let Ok(schedule) = unit::prepare(p, targets, &[], order.as_ref()) else {
            continue;
        };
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
            let Ok(b) = schedule.trial(opt, true, pin) else {
                continue;
            };
            if b.objects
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
    best
}

impl Child {
    fn compile(g: &FGraph, group: Group, opt: &Options) -> Option<Self> {
        let p = group.body.frame_at(g, Some(group.window.base));
        let code = schedule(
            &p,
            &HashMap::new(),
            &Options {
                region: None,
                frame_order: 0,
                ..*opt
            },
        )?;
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
}

fn assemble<'a>(
    g: &FGraph,
    root: u32,
    children: &[&'a Child],
    opt: &Options,
) -> Option<Linked<'a>> {
    let mut graph = g.clone();
    let mut calls = Vec::new();
    let mut plan = unit::Calls::default();
    let mut bypass = HashMap::new();
    let mut removed = BTreeSet::new();
    let mut callee = Callee {
        args: 0,
        peak: 0,
        gas: 0,
    };
    for (child, c) in children.iter().enumerate() {
        let body = &c.group.body;
        callee.args = callee.args.max(body.params.len());
        callee.peak = callee.peak.max(c.summary.peak);
        callee.gas = callee.gas.max(c.code.gas.try_into().ok()?);
        for (site, interval) in body.sites.iter().zip(&c.group.intervals) {
            if removed.range(site.first..=site.end).next().is_some() || calls.len() >= 1023 {
                return None;
            }
            let args: Vec<_> = body.params.iter().map(|&i| site.ids[i]).collect();
            let results: Vec<_> = body.results.iter().map(|&i| site.ids[i as usize]).collect();
            graph.nodes[site.end as usize] = effect(Enter, Some(site.before), &args);
            plan.targets.insert(site.end, calls.len());
            if !results.is_empty() {
                plan.exported
                    .extend(results.iter().copied().filter(|&r| r != site.end));
                plan.sites.insert(site.end, (0, results));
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
    let replace = |mut x| {
        while let Some(&v) = bypass.get(&x) {
            x = v;
        }
        x
    };
    for n in &mut graph.nodes {
        *n = n.reading(replace);
    }
    let p = unit::project_calls(
        &graph,
        replace(root),
        FGraph::over(g.modulus),
        HashMap::new(),
        |id| !removed.contains(&id),
        &plan,
    )?;
    if p.graph.opens() != g.opens() {
        return None;
    }
    let options = Options {
        region: Some(callee),
        frame_order: 0,
        ..*opt
    };
    let mut code = schedule(&p, &plan.targets, &options)?;
    let mut summaries = HashMap::new();
    for &(_, number) in &code.calls {
        let child = children[calls.get(region::update(number)?)?.child];
        summaries.insert(number, child.summary);
    }
    let mut depths = HashMap::new();
    depth::measure(&code, 0, 0, 0, &summaries, Some(&mut depths)).ok()?;
    let mut quiet = vec![0; calls.len()];
    for &(at, number) in &code.calls {
        quiet[region::update(number)?] = *depths.get(&wide::operand(&code.code, at)?.end)?;
    }
    let frames: Vec<_> = children.iter().map(|c| &c.code).collect();
    let targets: Vec<_> = calls.iter().map(|c| c.child).collect();
    let pcs = code.link_local(&frames, &targets).ok()?;
    Some(Linked {
        code,
        calls,
        pcs,
        quiet,
    })
}

use super::beam::{count_reads, run};
use super::{
    memory_gas, push2, push_bytes, settle, structured, work_done, worked, Builder, Chunk,
    MemoryMap, Objective, Op, Options, State, IMM, UNTRIED, WORK,
};
use crate::lower::{LOp, Lowered};
use crate::period::Period;
use ruint::aliases::U256;
use std::collections::HashSet;
use std::rc::Rc;

pub struct Emitted {
    pub code: Vec<u8>,
    /// Modelled gas of the emitted opcodes.
    pub gas: u64,
}

fn finish(
    state: &State,
    outputs: usize,
    table: &[u8],
    patch: Option<usize>,
    memory_words: u64,
) -> Result<Emitted, String> {
    let mut code = state.bytes();
    code.extend(push_bytes(U256::from(MemoryMap::words(outputs))));
    code.extend([0x5f, 0xf3]);
    if let Some(at) = patch {
        let offset = u16::try_from(code.len()).map_err(|_| "table offset exceeds PUSH2")?;
        code.get_mut(at..at + 2)
            .ok_or("invalid table patch")?
            .copy_from_slice(&offset.to_be_bytes());
    }
    structured::depth::straight(&code, 0)?;
    code.extend_from_slice(table);
    Ok(Emitted {
        code,
        gas: state.cost as u64 + 5 + memory_gas(memory_words.max(outputs as u64)),
    })
}

/// A straight-line kernel as a stack fragment, the body of a Yul `verbatim`:
/// the inputs (calldata offsets, in rising order) are on the stack with the
/// first on top, and the outputs replace them with the last output on top.
/// Nothing below the inputs and no memory is touched.
pub fn emit_fragment(low: &Lowered, inputs: &[u32], opt: &Options) -> Result<Emitted, String> {
    crate::verify_ir::lowered(low)?;
    let opt = &Options { places: 0, ..*opt };
    let mut b = Builder::new(low, opt);
    let mut stack = Vec::new();
    for &offset in inputs.iter().rev() {
        let id = low
            .ops
            .iter()
            .position(|op| *op == LOp::Input(offset))
            .ok_or(format!("input at {offset} is unused"))?;
        b.loaded[id] = true;
        stack.push(id as u32);
    }
    let mut ops = b.pins(0..0);
    for id in 0..low.ops.len() {
        b.node(id, &mut ops)?;
    }
    // Each output is read once more than the operations do: by whoever follows the fragment.
    let mut need = count_reads(&[&ops], b.values());
    for &o in &low.outputs {
        need[o as usize] += 1;
    }
    let beam = run(
        &ops,
        vec![State {
            stack,
            cost: 0,
            code: None,
            mem: vec![],
            top: 0,
            below: 0,
        }],
        &mut need,
        b.p,
        opt,
    )?;
    let (state, cost, bytes) = beam
        .iter()
        .filter_map(|s| {
            settle(&s.stack, &need, |t| t == &low.outputs[..])
                .map(|(_, cost, bytes)| (s, cost, bytes))
        })
        .min_by_key(|(s, cost, _)| s.cost + cost)
        .ok_or("no way to leave exactly the outputs on the stack")?;
    let mut code = state.bytes();
    code.extend(bytes);
    structured::depth::straight(&code, inputs.len())?;
    Ok(Emitted {
        code,
        gas: (state.cost + cost) as u64,
    })
}

/// Try a second scheduling order on the expanded operations. A period
/// is already represented in full in `low`, including each turn's
/// constants. A short one can dispense with the table and the back edge.
pub fn compete(
    mut best: Emitted,
    low: &Lowered,
    looped: Option<&Period>,
    opt: &Options,
) -> Emitted {
    if let Some(lp) = looped {
        if !(2..=4).contains(&lp.reps) || lp.len.saturating_mul(lp.reps) > 96 {
            return best;
        }
    } else if low.ops.len() < 12 {
        return best;
    }
    let work = work_done();
    let untried = UNTRIED.with(|f| f.get());
    for remat in [false, true] {
        let trial = Options {
            pressure: true,
            remat,
            ..*opt
        };
        let Ok(other) = worked(|| emit(low, None, &trial)).0 else {
            continue;
        };
        if other.code.len() <= best.code.len()
            && other.gas <= best.gas
            && (other.gas < best.gas || other.code.len() < best.code.len())
        {
            best = other;
        }
    }
    WORK.with(|f| f.set(work));
    UNTRIED.with(|f| f.set(untried));
    best
}

pub fn emit(low: &Lowered, looped: Option<&Period>, opt: &Options) -> Result<Emitted, String> {
    // Periodic layouts keep all turn-carried values on the stack.
    crate::verify_ir::lowered(low)?;
    let opt = &Options { places: 0, ..*opt };
    let mut b = Builder::new(low, opt);
    let n = low.ops.len();
    let Some(lp) = looped else {
        // With every constant read more than once on the stack, or with only
        // the `keep` most read there and the rest in memory after the outputs.
        let flat = |keep: Option<usize>, spill: bool| -> Result<Emitted, String> {
            let mut b = Builder::new(low, opt);
            if let Some(keep) = keep {
                b.store_beyond(keep, MemoryMap::words(low.outputs.len()));
            }
            let reserved = low.outputs.len() + b.stored.len();
            let search = if spill {
                // Scratch follows the ABI result and every pinned literal.
                Options { kept_from: MemoryMap::words(reserved), places: 15,
                    deep_operands: true, pressure: false, beam: 1, ..*opt }
            } else { *opt };
            let mut ops = b.stores();
            ops.extend(b.pins(0..0));
            for id in 0..n {
                b.node(id, &mut ops)?;
            }
            b.outputs(&mut ops);
            let mut need = count_reads(&[&ops], b.values());
            let beam = run(
                &ops,
                vec![State {
                    stack: vec![],
                    cost: 0,
                    code: None,
                    mem: vec![],
                    top: 0,
                    below: 0,
                }],
                &mut need,
                b.p,
                &search,
            )?;
            let winner = beam.iter().min_by_key(|s| s.cost).ok_or("empty schedule")?;
            finish(
                winner,
                low.outputs.len(),
                &[],
                None,
                (reserved + usize::from(winner.top)) as u64,
            )
        };
        // Memory only where the stack cannot hold them all: a constant there
        // costs twice a copy from the stack at each read. Then the cheapest
        // of a few numbers kept on the stack, by gas and by size.
        return flat(None, false).or_else(|why| {
            let worth = |e: &Emitted| Objective::gas(opt).total(e.code.len(), 1, e.gas.into());
            (0..=12)
                .step_by(2)
                .filter_map(|keep| flat(Some(keep), false).ok())
                .min_by_key(worth)
                .or_else(|| flat(Some(0), true).ok())
                .ok_or(why)
        });
    };

    let start = lp.start;
    let end = lp
        .len
        .checked_mul(lp.reps)
        .and_then(|n| start.checked_add(n))
        .filter(|&end| end <= low.ops.len() && lp.len != 0 && lp.reps != 0)
        .ok_or("invalid loop extent")?;
    if lp
        .carried
        .iter()
        .any(|&(id, off)| id as usize >= start || off >= lp.len)
    {
        return Err("invalid loop carry".into());
    }
    let last = end - lp.len;
    let carried_out = |off: usize| (start + off) as u32;
    if low.outputs.iter().any(|&o| {
        (start..end).contains(&(o as usize))
            && !lp.carried.iter().any(|&(_, off)| o as usize == last + off)
    }) {
        return Err("an output reads inside the loop".into());
    }

    // Constants that differ per iteration go to a table, one row per iteration.
    let columns: Vec<usize> = (0..lp.len)
        .filter(|&j| matches!(low.ops[start + j], LOp::Const(_)))
        .collect();
    for (column, &j) in columns.iter().enumerate() {
        b.columns.insert((start + j) as u32, column);
    }
    let mut table = Vec::new();
    for k in 0..lp.reps {
        for &j in &columns {
            let LOp::Const(c) = low.ops[start + k * lp.len + j] else {
                return Err("invalid loop constant column".into());
            };
            table.extend_from_slice(&c.to_be_bytes::<32>());
        }
    }
    // With a table the pointer walks its rows in memory; without one it counts iterations.
    let dest = MemoryMap::words(low.outputs.len());
    let (first, step, limit) = if columns.is_empty() {
        (0, 1, lp.reps)
    } else {
        (dest, MemoryMap::words(columns.len()), dest + table.len())
    };

    // The body's operations run once a turn.
    b.forgetful = true;
    let mut prefix = b.pins(start..end);
    for id in 0..start {
        b.node(id, &mut prefix)?;
    }
    for id in start..start + lp.len {
        if let LOp::Add(x, y) | LOp::AddMod(x, y) | LOp::MulMod(x, y) | LOp::Mul(x, y) = low.ops[id]
        {
            b.load(x, &mut prefix);
            b.load(y, &mut prefix);
        }
    }
    let mut body = Vec::new();
    for id in start..start + lp.len {
        b.node(id, &mut body)?;
    }
    body.push(Op {
        req: vec![b.ptr, IMM],
        imms: vec![U256::from(step)],
        commutes: true,
        result: Some(b.ptr_next),
        tail: vec![0x01],
        gas: 3,
        wit: None,
        places: vec![],
        more: vec![],
        traits: None,
        call: None,
    });
    let mut suffix = Vec::new();
    for id in end..n {
        b.node(id, &mut suffix)?;
    }
    b.outputs(&mut suffix);

    // Values the body reads but neither makes nor receives must outlive every iteration.
    let made: HashSet<u32> = body.iter().filter_map(|op| op.result).collect();
    let entering: HashSet<u32> = lp.carried.iter().map(|&(id, _)| id).collect();
    let mut need = count_reads(&[&prefix, &body, &suffix], b.values());
    let mut held: HashSet<u32> = body
        .iter()
        .flat_map(|op| op.values())
        .filter(|v| !made.contains(v) && !entering.contains(v) && *v != b.ptr)
        .collect();
    held.extend(lp.carried.iter().map(|&(_, off)| carried_out(off)));
    held.insert(b.ptr_next);
    for &v in &held {
        need[v as usize] += 1;
    }

    let beam = run(
        &prefix,
        vec![State {
            stack: vec![],
            cost: 0,
            code: None,
            mem: vec![],
            top: 0,
            below: 0,
        }],
        &mut need,
        b.p,
        opt,
    )?;
    // Enter the loop with one copy of each live value and nothing else.
    let clean = |stack: &[u32]| {
        stack
            .iter()
            .all(|&v| need[v as usize] > 0 && stack.iter().filter(|&&s| s == v).count() == 1)
    };
    let (entry_state, entry_stack, entry_cost, entry_bytes) = beam
        .iter()
        .filter_map(|s| {
            settle(&s.stack, &need, clean).map(|(stack, cost, bytes)| (s, stack, cost, bytes))
        })
        .min_by_key(|(s, _, cost, _)| s.cost + cost)
        .ok_or("no clean stack layout before the loop")?;
    need[b.ptr as usize] = body
        .iter()
        .flat_map(|op| op.values())
        .filter(|&v| v == b.ptr)
        .count() as u32;

    // Find a layout the body can return to cheaply: start from the natural one,
    // then retry from wherever the body tends to leave things.
    let rename = |stack: &[u32], forward: bool| -> Vec<u32> {
        stack
            .iter()
            .map(|&v| {
                let hit = lp.carried.iter().find(|&&(id, off)| {
                    if forward {
                        id == v
                    } else {
                        carried_out(off) == v
                    }
                });
                match hit {
                    Some(&(id, off)) => {
                        if forward {
                            carried_out(off)
                        } else {
                            id
                        }
                    }
                    None if forward && v == b.ptr => b.ptr_next,
                    None if !forward && v == b.ptr_next => b.ptr,
                    None => v,
                }
            })
            .collect()
    };
    let mut natural = entry_stack.clone();
    natural.push(b.ptr);
    let mut layout = natural.clone();
    let mut tried: Vec<Vec<u32>> = Vec::new();
    let mut best: Option<(u32, Vec<u8>, Vec<u8>, Vec<u32>)> = None;
    for _ in 0..8 {
        if tried.contains(&layout) {
            break;
        }
        tried.push(layout.clone());
        let Some((_, shift_cost, shift_bytes)) = settle(&natural, &need, |s| s == &layout[..])
        else {
            break;
        };
        let target = rename(&layout, true);
        let mut need_after = need.clone();
        let ends = run(
            &body,
            vec![State {
                stack: layout.clone(),
                cost: 0,
                code: None,
                mem: vec![],
                top: 0,
                below: 0,
            }],
            &mut need_after,
            b.p,
            opt,
        )?;
        let closed = ends
            .iter()
            .filter_map(|s| {
                settle(&s.stack, &need_after, |t| t == &target[..])
                    .map(|(_, cost, bytes)| (s.cost + cost, s, bytes))
            })
            .min_by_key(|(cost, _, _)| *cost);
        if let Some((per_iteration, state, back)) = closed {
            let total = shift_cost + per_iteration * lp.reps as u32;
            if best.as_ref().map_or(true, |b| total < b.0) {
                let mut bytes = state.bytes();
                bytes.extend(back);
                best = Some((total, shift_bytes, bytes, target));
            }
        }
        // Next candidate: where the cheapest run ended, mapped back to entry names.
        let Some(free) = ends.iter().min_by_key(|s| s.cost) else {
            break;
        };
        let mut next: Vec<u32> = Vec::new();
        for v in rename(&free.stack, false) {
            if natural.contains(&v) && !next.contains(&v) {
                next.push(v);
            }
        }
        if next.len() != natural.len() {
            break;
        }
        layout = next;
    }
    let (loop_cost, shift_bytes, body_bytes, target) =
        best.ok_or("the loop body cannot return to its entry layout")?;

    // prefix | table copy and pointer | layout | JUMPDEST body back-edge
    let mut code = entry_state.bytes();
    code.extend(entry_bytes);
    let mut setup_gas = 0u32;
    let mut patch = None;
    if !columns.is_empty() {
        code.extend(push2(table.len())?);
        code.push(0x61);
        patch = Some(code.len());
        code.extend([0, 0]);
        code.extend(push_bytes(U256::from(dest)));
        code.push(0x39);
        setup_gas += 12 + 3 * (table.len() as u32 / 32);
    }
    code.extend(push_bytes(U256::from(first)));
    code.extend(shift_bytes);
    let head = code.len();
    code.push(0x5b);
    code.extend(body_bytes);
    let depth = target
        .iter()
        .rev()
        .position(|&v| v == b.ptr_next)
        .ok_or("missing loop pointer")?
        + 1;
    if depth > 15 {
        return Err("loop pointer out of reach".into());
    }
    code.extend(push2(limit)?);
    code.push(0x80 + depth as u8);
    code.push(0x10);
    code.extend(push2(head)?);
    code.push(0x57);

    // After the last iteration the carried slots hold the last segment's values.
    let stack: Vec<u32> = target
        .iter()
        .map(
            |&v| match lp.carried.iter().find(|&&(_, off)| carried_out(off) == v) {
                Some(&(_, off)) => (last + off) as u32,
                None => v,
            },
        )
        .collect();
    let cost = entry_state.cost + entry_cost + setup_gas + 3 + loop_cost + 23 * lp.reps as u32;
    let state = State {
        stack,
        cost,
        code: Some(Rc::new(Chunk {
            restored: 0,
            moves: 0,
            prev: None,
            bytes: code,
            wit: None,
            call: None,
        })),
        mem: vec![],
        top: 0,
        below: 0,
    };
    let mut need = count_reads(&[&suffix], b.values());
    let beam = run(&suffix, vec![state], &mut need, b.p, opt)?;
    let winner = beam.iter().min_by_key(|s| s.cost).ok_or("empty schedule")?;
    finish(
        winner,
        low.outputs.len(),
        &table,
        patch,
        ((dest + table.len()) / 32) as u64,
    )
}

//! A scaled selector is a way, never an ordinary data value. Schedule
//! its input normally (including a destructive last use), and consume
//! the result immediately at the jump. No encoded opcode matching.
use super::*;

pub(super) const STRIDE: usize = 1 << crate::lower::STRIDE_BITS;

impl Switch {
    pub(super) fn diagnostic(&self, mode: &str, reason: &str) {
        if std::env::var("ADDER_OPT_DIAG").as_deref() == Ok("1") {
            println!("opt switch={} mode={mode} reason={reason}", self.sel);
        }
    }

    /// Only materialize table orders when scaled dispatch is unavailable.
    /// A table can precede the selector or be swapped under it at the end.
    pub(super) fn table_orders(
        &self,
        pending: &[Op],
        need: &[u32],
        cascade: bool,
    ) -> Result<Vec<Vec<Op>>, LayoutError> {
        let mark = [0u8; 32];
        let table_push: Vec<u8> = std::iter::once(0x7f).chain(mark).collect();
        let op =
            |req: Vec<u32>, result: Option<u32>, tail: Vec<u8>, gas: u32, wit: Option<u32>| Op {
                req,
                imms: vec![],
                commutes: false,
                result,
                tail,
                gas,
                wit,
                places: vec![],
                more: vec![],
                traits: None,
                call: None,
            };
        let mut swapped = pending.to_vec();
        swapped.push(op(
            vec![self.sel],
            None,
            table_push.iter().copied().chain([0x90, 0x1a]).collect(),
            9,
            Some(self.sel),
        ));
        swapped
            .last_mut()
            .ok_or("missing switch")?
            .relocate(RelocKind::SwitchTable, 0, 33);
        // The operation that makes the node, with those just before it
        // that make what this jump alone reads: the table goes before them.
        let mut wanted = vec![self.sel];
        let made = pending.iter().rposition(|op| op.result == Some(self.sel));
        let mut from = made.map_or(pending.len(), |at| at + 1);
        while from > 0
            && pending[from - 1]
                .result
                .is_some_and(|made| wanted.contains(&made))
            && pending[from - 1].more.is_empty()
            && pending[from - 1].call.is_none()
        {
            from -= 1;
            wanted.extend(pending[from].values().filter(|&v| need[v as usize] == 1));
        }
        let mut push = op(vec![], Some(self.table), table_push, 3, None);
        push.relocate(RelocKind::SwitchTable, 0, 33);
        let read = op(
            vec![self.table, self.sel],
            None,
            vec![0x1a],
            3,
            Some(self.sel),
        );
        let mut orders: Vec<Vec<Op>> = vec![swapped];
        if let Some(made) = made.filter(|&at| from <= at) {
            let (before, rest) = pending.split_at(from);
            let (own, after) = rest.split_at(made + 1 - from);
            orders.push(
                before
                    .iter()
                    .chain([&push])
                    .chain(own)
                    .chain(after)
                    .chain([&read])
                    .cloned()
                    .collect(),
            );
            let makes = |v: u32| own.iter().any(|op| op.result == Some(v));
            if !after.is_empty() && !after.iter().any(|op| op.values().any(makes)) {
                orders.push(
                    before
                        .iter()
                        .chain(after)
                        .chain([&push])
                        .chain(own)
                        .chain([&read])
                        .cloned()
                        .collect(),
                );
            }
        }
        if made.is_none() && cascade {
            // A surrounding guard may have computed the selector already.
            // Keep a live selector below the table and DUP it directly.
            orders.push(pending.iter().chain([&push, &read]).cloned().collect());
        }
        Ok(orders)
    }

    pub(super) fn ordered(&self, low: &Lowered) -> bool {
        mask_of(low, self.sel) == Some(self.links.len())
            && self.links.iter().enumerate().all(|(i, l)| l.1 == i)
    }

    pub(super) fn scaled(
        &self,
        low: &Lowered,
        shifts: &HashMap<(u32, u8), u32>,
        pending: &[Op],
        need: &[u32],
    ) -> Result<(Vec<Op>, Vec<u32>), &'static str> {
        if !self.ordered(low) {
            return Err("partial-or-unordered");
        }
        let LOp::And(s, _) = low.ops[self.sel as usize] else {
            return Err("unmasked");
        };
        let LOp::ShrBy(k, x) = low.ops[s as usize] else {
            return Err("no-shift");
        };
        let LOp::Num(b) = low.ops[k as usize] else {
            return Err("variable-shift");
        };
        let a = u8::try_from(b)
            .ok()
            .and_then(|b| b.checked_sub(crate::lower::STRIDE_BITS))
            .ok_or("shift-range")?;
        let &r = shifts.get(&(x, a)).ok_or("no-witness")?;
        let mut ops = pending.to_vec();
        let at = |v| {
            pending
                .iter()
                .position(|op| op.result == Some(v))
                .ok_or("selector-already-live")
        };
        let (shift, mask) = (at(s)?, at(self.sel)?);
        if shift >= mask
            || need[s as usize] != 1
            || need[self.sel as usize] != 1
            || ops[shift].req != [x, IMM]
            || ops[mask].req != [s, IMM]
            || [shift, mask]
                .iter()
                .any(|&i| ops[i].call.is_some() || !ops[i].more.is_empty())
        {
            return Err("shared-or-pinned-selector");
        }
        let mut left = need.to_vec();
        left[self.sel as usize] -= 1;
        let mut consume = ops.remove(mask);
        consume.result = None;
        consume.commutes = false;
        consume.imms = vec![U256::from(self.links.len() * STRIDE)];
        consume.places.clear();
        consume.wit = Some(self.sel);
        // When another consumer already needs the shifted word, its
        // existing definition can feed both the ordinary use and the way.
        if at(r).is_ok() {
            ops.remove(shift);
            left[x as usize] -= 1;
            left[s as usize] -= 1;
            left[r as usize] += 1;
            consume.req[0] = r;
        } else {
            ops[shift].imms = vec![U256::from(a)];
            ops[shift].places.clear();
            ops[shift].wit = Some(r);
        }
        ops.push(consume);
        Ok((ops, left))
    }
}

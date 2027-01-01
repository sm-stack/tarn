use super::*;

pub(super) fn fold(g: &FGraph, op: FNode) -> Option<U256> {
    let at = |i| literal(g, i);
    Some(match op {
        WAdd(a, b) => at(a)?.wrapping_add(at(b)?),
        WSub(a, b) => at(a)?.wrapping_sub(at(b)?),
        WMul(a, b) => at(a)?.wrapping_mul(at(b)?),
        WDiv(a, b) => at(a)?.checked_div(at(b)?).unwrap_or_default(),
        WMod(a, b) => at(a)?.checked_rem(at(b)?).unwrap_or_default(),
        And(a, b) => at(a)? & at(b)?,
        Or(a, b) => at(a)? | at(b)?,
        Xor(a, b) => at(a)? ^ at(b)?,
        Clz(a) => U256::from(at(a)?.leading_zeros()),
        Not(a) => !at(a)?,
        Lt(a, b) => U256::from(at(a)? < at(b)?),
        Eq(a, b) => U256::from(at(a)? == at(b)?),
        IsZero(a) => U256::from(at(a)?.is_zero()),
        ShlBy(s, a) | ShrBy(s, a) => {
            let k = usize::try_from(at(s)?).unwrap_or(256).min(256);
            if matches!(op, ShlBy(..)) {
                at(a)? << k
            } else {
                at(a)? >> k
            }
        }
        _ => return None,
    })
}

fn exponent(g: &mut FGraph, p: u32) -> Option<u32> {
    match g.nodes[p as usize] {
        Num(n) if n.is_power_of_two() => Some(g.node(Num(U256::from(n.trailing_zeros())))),
        ShlBy(k, one)
            if literal(g, one) == Some(U256::ONE) && upper(g, k, 12)? < U256::from(256) =>
        {
            Some(k)
        }
        _ => None,
    }
}

// Emit the unpacking as ordinary checked IR. The scheduler can share
// both the scaled index and the packed word across multiple reads.
fn packed(g: &mut FGraph, a: u32, i: u32) -> Option<u32> {
    let ALit(t) = g.nodes[a as usize] else {
        return None;
    };
    let xs = &g.tables[t as usize];
    let n = xs.len();
    if n == 0 || literal(g, i).is_some() {
        return None;
    }
    let bits = xs
        .iter()
        .map(|x| x.bit_len())
        .max()?
        .max(1)
        .next_power_of_two();
    let lanes = 256 / bits;
    if n > 4 * lanes {
        return None;
    }
    let words: Vec<_> = xs
        .chunks(lanes)
        .map(|chunk| chunk.iter().rev().fold(U256::ZERO, |p, x| (p << bits) | *x))
        .collect();
    let mut data = g.node(Num(*words.last()?));
    for j in (1..words.len()).rev() {
        let limit = g.node(Num(U256::from(j * lanes)));
        let cond = g.node(Lt(i, limit));
        let word = g.node(Num(words[j - 1]));
        data = g.ite(cond, word, data);
    }
    let slot = if words.len() == 1 {
        i
    } else {
        let mask = g.node(Num(U256::from(lanes - 1)));
        g.node(And(i, mask))
    };
    let entry = if bits == 256 {
        data
    } else {
        let lg = g.node(Num(U256::from(bits.trailing_zeros())));
        let shift = g.node(ShlBy(lg, slot));
        let value = g.node(ShrBy(shift, data));
        let mask = g.node(Num(U256::MAX >> (256 - bits)));
        g.node(And(value, mask))
    };
    if matches!(g.nodes[entry as usize], And(..))
        && upper(g, i, 12).is_some_and(|m| m < U256::from(n))
    {
        return Some(entry);
    }
    let len = g.node(Num(U256::from(n)));
    let ok = g.node(Lt(i, len));
    let zero = g.node(Num(U256::ZERO));
    Some(g.ite(ok, entry, zero))
}

pub(super) fn reduce(g: &mut FGraph, op: FNode, index: bool) -> Option<u32> {
    if let Some(n) = fold(g, op) {
        return Some(g.node(Num(n)));
    }
    match op {
        AGet(a, i) => packed(g, a, i),
        WDiv(x, p) => exponent(g, p).map(|k| g.node(ShrBy(k, x))),
        WMul(a, b) if !index => exponent(g, b)
            .map(|k| g.node(ShlBy(k, a)))
            .or_else(|| exponent(g, a).map(|k| g.node(ShlBy(k, b)))),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::parse;

    #[test]
    fn strength_checks_the_shift_and_preserves_index_products() {
        let mut p = parse("W 0\nW 32\nU ff\nD 1 2\nU 1\nshlby 3 4\nwdiv 0 5\nwmul 5 0\nshlby 1 4\nwdiv 0 8\nU 100\nshlby 10 4\nO 6 7 9 11\n");
        let old = p.graph.clone();
        let t = unit(
            &mut p.graph,
            &p.outputs,
            true,
            false,
            Algebra {
                reduce: true,
                ..Default::default()
            },
        );
        assert_eq!(p.graph.nodes[t[6] as usize], ShrBy(t[3], t[0]));
        assert_eq!(p.graph.nodes[t[7] as usize], ShlBy(t[3], t[0]));
        assert!(matches!(p.graph.nodes[t[9] as usize], WDiv(..)));
        assert_eq!(literal(&p.graph, t[11]), Some(U256::ZERO));
        assert_eq!(reduce(&mut p.graph, WMul(t[5], t[0]), true), None);
        for k in [U256::ZERO, U256::from(255), U256::from(256), U256::MAX] {
            let cd = [U256::MAX, k].map(|x| x.to_be_bytes::<32>()).concat();
            let vals = p.graph.eval(&cd);
            assert_eq!(old.eval(&cd), map_values(&vals, &t));
        }
    }

    fn map_values(v: &[U256], t: &[u32]) -> Vec<U256> {
        t.iter().map(|&i| v[i as usize]).collect()
    }

    #[test]
    fn full_width_entries_select_the_word_before_guarding_the_index() {
        let mut g = parse("W 0\nalit 0\nO 0\n").graph;
        std::sync::Arc::make_mut(&mut g.tables)[0] = vec![U256::MAX, U256::ONE, U256::ZERO, U256::ONE << 255];
        let y = packed(&mut g, 1, 0).unwrap();
        g.nodes[1] = Num(U256::ZERO);
        for i in 0..=4 {
            let value = g.eval(&U256::from(i).to_be_bytes::<32>())[y as usize];
            assert_eq!(value, g.tables[0].get(i).copied().unwrap_or_default());
        }
    }

    #[test]
    fn packed_reads_guard_wrapping_indices_and_every_word_boundary() {
        for n in [1, 32, 33, 64, 65, 97, 128, 129] {
            let mut g = parse("W 0\nalit 0\nO 0\n").graph;
            std::sync::Arc::make_mut(&mut g.tables)[0] = (0..n).map(|i| U256::from(255 - i)).collect();
            let Some(y) = packed(&mut g, 1, 0) else {
                assert_eq!(n, 129);
                continue;
            };
            // The unpacked value cannot depend on the original array.
            g.nodes[1] = Num(U256::ZERO);
            for i in (0..=n).map(U256::from).chain([U256::MAX, U256::ONE << 253]) {
                let expected = usize::try_from(i)
                    .ok()
                    .and_then(|k| g.tables[0].get(k))
                    .copied()
                    .unwrap_or_default();
                assert_eq!(g.eval(&i.to_be_bytes::<32>())[y as usize], expected);
            }
        }
    }
}

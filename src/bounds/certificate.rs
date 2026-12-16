use super::linear::WORD;
use super::{Bound, Cert, Ctx, Qty, Side, Uses, Why};

impl<'a> Ctx<'a> {
    /// The bounds `goals` rest on, put in order: those that are given,
    /// then those with a reason, each place renamed.
    pub(super) fn cert(&self, goals: &[Uses]) -> Cert {
        let mut live = vec![false; self.known.len()];
        let mut stack: Vec<usize> = goals.iter().flatten().map(|u| u.0).collect();
        while let Some(at) = stack.pop() {
            if !std::mem::replace(&mut live[at], true) {
                if let Some((_, needs)) = &self.from[at] {
                    stack.extend(needs.iter().copied());
                }
            }
        }
        let given: Vec<usize> = (0..self.known.len())
            .filter(|&at| live[at] && self.from[at].is_none())
            .collect();
        let made: Vec<usize> = (0..self.known.len())
            .filter(|&at| live[at] && self.from[at].is_some())
            .collect();
        let name = |at: usize| match given.iter().position(|&g| g == at) {
            Some(place) => place,
            None => {
                given.len()
                    + made
                        .iter()
                        .position(|&m| m == at)
                        .expect("a bound that is kept")
            }
        };
        let renamed = |uses: &Uses| -> Uses { uses.iter().map(|&(at, n)| (name(at), n)).collect() };
        let whys = made
            .iter()
            .map(
                |&at| match &self.from[at].as_ref().expect("a bound with a reason").0 {
                    Why::Flip(i) => Why::Flip(name(*i)),
                    Why::Neither(i, first) => Why::Neither(name(*i), *first),
                    Why::Same(i, d) => Why::Same(name(*i), *d),
                    Why::Strict(i, uses) => Why::Strict(name(*i), renamed(uses)),
                    Why::Below(i) => Why::Below(name(*i)),
                    Why::SizeDown(x, uses) => Why::SizeDown(*x, renamed(uses)),
                    Why::SubUp(x, uses) => Why::SubUp(*x, renamed(uses)),
                    Why::SubDown(x, uses, word) => Why::SubDown(*x, renamed(uses), renamed(word)),
                    Why::AlignedStepUp(x, s, y, a, d, one, k, u, v) => {
                        Why::AlignedStepUp(*x, *s, *y, *a, *d, *one, *k, renamed(u), renamed(v))
                    }
                    Why::ShrBound(x, s, a, k, u, v) => {
                        Why::ShrBound(*x, *s, *a, *k, renamed(u), renamed(v))
                    }
                    Why::ShlBound(x, k, u) => Why::ShlBound(*x, *k, renamed(u)),
                    Why::MulDown(x, word) => Why::MulDown(*x, renamed(word)),
                    Why::AddDown(x, word) => Why::AddDown(*x, renamed(word)),
                    Why::Pick(i, x, up) => Why::Pick(name(*i), *x, *up),
                    other => other.clone(),
                },
            )
            .collect();
        Cert {
            hyps: given.iter().map(|&at| self.known[at].clone()).collect(),
            whys,
            uses: goals.iter().map(renamed).collect(),
        }
    }
}

pub(super) fn qty_text(q: Qty) -> String {
    match q {
        Qty::Node(x) => format!("n{x}"),
        Qty::Len(a) => format!("l{a}"),
        Qty::Ghost(i) => format!("g{i}"),
    }
}

fn side_text(s: &Side) -> String {
    let mut text = if s.k == WORD as u128 {
        "115792089237316195423570985008687907853269984665640564039457584007913129639936".to_owned()
    } else {
        s.k.to_string()
    };
    for &(q, a) in &s.ts {
        text += &format!(",{a}:{}", qty_text(q));
    }
    text
}

pub(super) fn bound_text(b: &Bound) -> String {
    match b {
        Bound::Le(l, r) => format!("{}/{}", side_text(l), side_text(r)),
        Bound::Sign(x, nz) => format!("s{x}:{}", *nz as u8),
    }
}

fn uses_text(uses: &Uses) -> String {
    if uses.is_empty() {
        return "-".into();
    }
    uses.iter()
        .map(|(at, n)| format!("{at}*{n}"))
        .collect::<Vec<_>>()
        .join(".")
}

fn why_text(why: &Why) -> String {
    match why {
        Why::Known(x) => format!("known:{x}"),
        Why::Flip(i) => format!("flip:{i}"),
        Why::Neither(i, first) => format!("neither:{i}:{}", *first as u8),
        Why::Fixed(x, up) => format!("fixed:{x}:{}", *up as u8),
        Why::SizeWord(x) => format!("sizeWord:{x}"),
        Why::Size(x) => format!("size:{x}"),
        Why::Same(i, d) => format!("same:{i}:{}", *d as u8),
        Why::Strict(i, uses) => format!("strict:{i}:{}", uses_text(uses)),
        Why::Below(i) => format!("below:{i}"),
        Why::Num(x, up) => format!("num:{x}:{}", *up as u8),
        Why::Turns(x) => format!("turns:{x}"),
        Why::SizeDown(x, uses) => format!("sizeDown:{x}:{}", uses_text(uses)),
        Why::SubUp(x, uses) => format!("subUp:{x}:{}", uses_text(uses)),
        Why::SubDown(x, uses, word) => {
            format!("subDown:{x}:{}:{}", uses_text(uses), uses_text(word))
        }
        Why::AddUp(x) => format!("addUp:{x}"),
        Why::AddDown(x, word) => format!("addDown:{x}:{}", uses_text(word)),
        Why::MulDown(x, word) => format!("mulDown:{x}:{}", uses_text(word)),
        Why::ShlBound(x, k, u) => format!("shlBound:{x}:{k}:{}", uses_text(u)),
        Why::ShlUp(x) => format!("shlUp:{x}"),
        Why::MulUp(x) => format!("mulUp:{x}"),
        Why::MulRight(x) => format!("mulRight:{x}"),
        Why::ShrShlLe(x, s, y, a) => format!("shrShlLe:{x}:{s}:{y}:{a}"),
        Why::AlignedStepUp(x, s, y, a, d, one, k, u, v) => format!(
            "alignedStepUp:{x}:{s}:{y}:{a}:{d}:{one}:{k}:{}:{}",
            uses_text(u),
            uses_text(v)
        ),
        Why::ShrBound(x, s, a, k, u, v) => {
            format!("shrBound:{x}:{s}:{a}:{k}:{}:{}", uses_text(u), uses_text(v))
        }
        Why::ShrUp(x) => format!("shrUp:{x}"),
        Why::Literal(a) => format!("literal:{a}"),
        Why::MaskVar(x, m) => format!("maskVar:{x}:{m}"),
        Why::DivUp(x) => format!("divUp:{x}"),
        Why::Mask(x, m) => format!("mask:{x}:{m}"),
        Why::Made(a, up) => format!("made:{a}:{}", *up as u8),
        Why::Long(a, b) => format!("long:{a}:{b}"),
        Why::Pick(i, x, up) => format!("pick:{i}:{x}:{}", *up as u8),
    }
}

pub(super) fn join<T>(items: &[T], text: impl Fn(&T) -> String) -> String {
    items.iter().map(text).collect::<Vec<_>>().join(" ")
}

pub(super) fn cert_text(cert: &Cert) -> String {
    format!(
        "{} ; {} ; {}",
        join(&cert.hyps, bound_text),
        join(&cert.whys, why_text),
        join(&cert.uses, uses_text)
    )
}

pub(super) fn nums(ns: &[u32]) -> String {
    if ns.is_empty() {
        return "-".into();
    }
    ns.iter()
        .map(|n| n.to_string())
        .collect::<Vec<_>>()
        .join(",")
}

/* The bounds of a loop and of a function. */

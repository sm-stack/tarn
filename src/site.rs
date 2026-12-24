//! The place in a kernel that an error speaks of, as one marker in its text:
//! `TARN_SITE unit=<u> node=<n> pc=<p>: <why>`, with `?` for what is unknown.
//!
//! Unit 0 is the entry and unit b+1 is body b. A `pc` is an offset in the
//! runtime. The generators in Lean write the same marker (`atSite` in
//! `Gen.lean`). Nothing here knows the source: `project/spans.rs` turns a
//! marker into a frame and a line, and is the only place that does.

use std::collections::HashMap;

const TAG: &str = "TARN_SITE unit=";

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Site {
    pub unit: Option<usize>,
    pub node: Option<usize>,
    pub pc: Option<usize>,
}

impl Site {
    pub fn unit(unit: usize) -> Self {
        Self { unit: Some(unit), ..Self::default() }
    }

    pub fn node(unit: usize, node: usize) -> Self {
        Self { node: Some(node), ..Self::unit(unit) }
    }

    pub fn pc(pc: usize) -> Self {
        Self { pc: Some(pc), ..Self::default() }
    }

    /// `why` with this place. A place already in it is the more precise one
    /// and stays.
    pub fn mark(self, why: impl std::fmt::Display) -> String {
        let why = why.to_string();
        if marked(&why) { why } else { format!("{self}: {why}") }
    }

    /// What a reader without the project's sources can use.
    fn plain(self) -> String {
        let unit = self.unit.map(|u| match u.checked_sub(1) {
            None => "the entry".into(),
            Some(body) => format!("body {body}"),
        });
        let parts = [unit, self.node.map(|n| format!("node {n}")), self.pc.map(|p| format!("byte {p}"))];
        parts.into_iter().flatten().collect::<Vec<_>>().join(", ")
    }
}

impl std::fmt::Display for Site {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let show = |x: Option<usize>| x.map_or("?".into(), |x| x.to_string());
        write!(f, "{TAG}{} node={} pc={}", show(self.unit), show(self.node), show(self.pc))
    }
}

pub fn marked(text: &str) -> bool {
    text.contains(TAG)
}

/// The first marker of `text`: where it starts, where it ends, its place.
fn next(text: &str) -> Option<(usize, usize, Site)> {
    let mut from = 0;
    while let Some(at) = text[from..].find(TAG).map(|i| from + i) {
        let mut end = at + TAG.len();
        let mut field = |label: &str| -> Option<Option<usize>> {
            let rest = text[end..].strip_prefix(label)?;
            let len = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
            let value = if len > 0 { Some(rest[..len].parse().ok()?) } else { rest.strip_prefix('?').map(|_| None)? };
            end += label.len() + len.max(1);
            Some(value)
        };
        let site = (|| Some(Site { unit: field("")?, node: field(" node=")?, pc: field(" pc=")? }))();
        if let Some(site) = site {
            return Some((at, end, site));
        }
        from = at + TAG.len();
    }
    None
}

/// The place of the first marker in `text`.
pub fn first(text: &str) -> Option<Site> {
    next(text).map(|(_, _, site)| site)
}

/// `text` with each marker replaced by what `name` says of its place. Where
/// that is nothing, the colon after the marker goes too.
pub fn replace(text: &str, mut name: impl FnMut(Site) -> String) -> String {
    let (mut out, mut rest) = (String::new(), text);
    while let Some((at, end, site)) = next(rest) {
        out.push_str(&rest[..at]);
        let name = name(site);
        rest = &rest[end..];
        if name.is_empty() {
            rest = rest.strip_prefix(": ").unwrap_or(rest);
        }
        out.push_str(&name);
    }
    out + rest
}

/// `text` with each node renumbered: from a copy of the kernel back to the
/// graph it was made of. A node that no source node became is left out.
pub fn renumber(text: &str, source: impl Fn(usize, usize) -> Option<usize>) -> String {
    replace(text, |site| {
        let node = site.unit.zip(site.node).and_then(|(unit, node)| source(unit, node));
        Site { node, ..site }.to_string()
    })
}

/// `text` for a command that has a graph and no sources.
pub fn plain(text: &str) -> String {
    replace(text, Site::plain)
}

/// `text` without the checker's state, which the generators write after
/// `; state: ` to the end of a line. It has only numbers of the copy.
pub fn brief(text: &str) -> String {
    text.split('\n').map(|line| line.split("; state: ").next().unwrap_or(line)).collect::<Vec<_>>().join("\n")
}

/// The rows `<tag> <unit> <to> ..` of a witness: where each node went.
pub fn moves(text: &str, tag: &str) -> HashMap<(usize, usize), usize> {
    let mut map = HashMap::new();
    for line in text.lines() {
        let mut it = line.split_whitespace();
        if it.next() != Some(tag) {
            continue;
        }
        let Some(unit) = it.next().and_then(|x| x.parse().ok()) else {
            continue;
        };
        for (i, x) in it.enumerate() {
            if let Ok(to) = x.parse() {
                map.insert((unit, i), to);
            }
        }
    }
    map
}

/// The first node of `unit` that `map` sends to `node`.
pub fn origin(map: &HashMap<(usize, usize), usize>, unit: usize, node: usize) -> Option<usize> {
    map.iter().filter(|&(&(u, _), &to)| u == unit && to == node).map(|(&(_, from), _)| from).min()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_innermost_place_stays_and_a_marker_reads_back() {
        // Arrange
        let inner = Site::node(3, 12).mark("no room");

        // Act
        let outer = Site::unit(1).mark(&inner);

        // Assert
        assert_eq!(inner, "TARN_SITE unit=3 node=12 pc=?: no room");
        assert_eq!(outer, inner);
        assert_eq!(first(&format!("Refused with: {outer}")), Some(Site::node(3, 12)));
        assert_eq!(first(&Site::pc(7).mark("x")), Some(Site::pc(7)));
    }

    #[test]
    fn a_place_of_which_nothing_is_known_leaves_only_the_reason() {
        // Arrange
        let text = format!("run · {}", Site::default().mark("no room: 3 words"));

        // Act
        let shown = plain(&text);

        // Assert
        assert_eq!(text, "run · TARN_SITE unit=? node=? pc=?: no room: 3 words");
        assert_eq!(shown, "run · no room: 3 words");
        assert_eq!(plain(&Site::default().to_string()), "");
    }

    #[test]
    fn every_marker_is_replaced_and_text_that_is_none_is_kept() {
        // Arrange
        let text = format!("a {} b {}: c TARN_SITE unit=x, TARN_SITE", Site::node(0, 4), Site::unit(2));

        // Act
        let shown = plain(&text);
        let moved = renumber(&text, |unit, node| (unit == 0).then_some(node + 5));
        let lost = renumber(&text, |_, _| None);

        // Assert
        assert_eq!(shown, "a the entry, node 4 b body 1: c TARN_SITE unit=x, TARN_SITE");
        assert_eq!(first(&moved), Some(Site::node(0, 9)));
        assert_eq!(first(&lost), Some(Site::unit(0)));
        assert_eq!(brief("no JUMP; state: [.is 4]\nnext"), "no JUMP\nnext");
    }
}

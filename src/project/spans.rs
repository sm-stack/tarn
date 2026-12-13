//! Debug metadata only. Unit 0 is the entry, unit b+1 is body b.
//! Lean records syntax in evaluation order within each declaration and
//! loop. Match by operation within that scope, before sharing or rewriting.
use super::*;
use adder::graph::{FGraph, FNode, Parsed};
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::fmt::Write;

struct Site {
    unit: usize,
    node: usize,
    kind: &'static str,
    line: usize,
}

fn kind(n: &FNode) -> &'static str {
    use FNode::*;
    match n {
        AGet(..) => "aget",
        ASet(..) => "aset",
        ANew(..) => "anew",
        WAdd(..) => "wadd",
        WMul(..) => "wmul",
        WSub(..) => "wsub",
        Lt(..) => "lt",
        Eq(..) => "eq",
        WLoop(..) | ALoop(..) | Loop(..) => "loop",
        _ => "",
    }
}

fn graph(p: &Parsed, unit: usize) -> &FGraph {
    if unit == 0 {
        &p.graph
    } else {
        &p.bodies[unit - 1].graph
    }
}

struct Source {
    sites: Vec<Site>,
    entry: usize,
    result: usize,
    bodies: Vec<usize>,
}

fn locations(module: &str, entry: &str) -> Result<Source> {
    let text = fs::read_to_string(format!("{module}.source"))?;
    let names = fs::read_to_string(format!("{module}.frames"))?;
    let p = crate::read_graph(&format!("{module}.graph"));
    let mut scopes = HashMap::<_, Vec<_>>::new();
    for row in text.lines() {
        let fields: Vec<_> = row.split_whitespace().collect();
        if let [scope, op, line, nested] = fields[..] {
            scopes
                .entry((scope, op))
                .or_default()
                .push((line.parse::<usize>()?, nested));
        }
    }
    let rows = |name, op| {
        scopes
            .get(&(name, op))
            .map(Vec::as_slice)
            .unwrap_or_default()
    };
    let start = rows(entry, "def").first().map_or(1, |r| r.0);
    let result = rows(entry, "return").last().map_or(start, |r| r.0);
    let mut work = vec![(0, entry, start)];
    let mut sites = Vec::new();
    let mut bodies = vec![0; p.bodies.len() + 1];
    while let Some((unit, scope, base)) = work.pop() {
        if bodies[unit] != 0 {
            continue;
        }
        bodies[unit] = base;
        let g = graph(&p, unit);
        let mut loops = rows(scope, "loop").iter();
        let mut headers = Vec::new();
        for lp in &g.loops {
            let body = lp.body as usize;
            let (line, child) = if lp.count.is_some() {
                loops.next().copied().unwrap_or((base, ""))
            } else {
                let name = names.lines().nth(body).unwrap_or("");
                (rows(name, "def").first().map_or(base, |r| r.0), name)
            };
            headers.push((line, lp.count.is_some()));
            work.push((body + 1, child, line));
        }
        let mut counts = HashMap::new();
        for n in &g.nodes {
            *counts.entry(kind(n)).or_insert(0) += 1usize;
        }
        let mut index = HashMap::new();
        for (node, n) in g.nodes.iter().enumerate() {
            let mut op = kind(n);
            if op.is_empty() {
                continue;
            }
            let line = match n {
                FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
                    let (line, counted) = headers[*l as usize];
                    if !counted {
                        op = "call";
                    }
                    line
                }
                _ => {
                    let matches = rows(scope, op);
                    // Macros and inlining can change multiplicity. Do not
                    // attribute a synthesized operation to a different line.
                    if matches.len() != counts[op] {
                        continue;
                    }
                    let i = index.entry(op).or_insert(0usize);
                    *i += 1;
                    matches[*i - 1].0
                }
            };
            sites.push(Site {
                unit,
                node,
                kind: op,
                line,
            });
        }
    }
    Ok(Source {
        sites,
        entry: start,
        result,
        bodies,
    })
}

pub(super) fn diagnostic(module: &str, entry: &str, error: &str) -> String {
    let Ok(src) = locations(module, entry) else {
        return error.into();
    };
    let mut line = src.entry;
    let body_line = |unit| src.bodies.get(unit).copied().filter(|&line| line != 0);
    if let Some((_, rest)) = error.split_once("unit ") {
        let mut words = rest.split_whitespace();
        let unit = words.next().and_then(|x| x.parse().ok()).unwrap_or(0);
        line = body_line(unit).unwrap_or(line);
        let op = words.next().unwrap_or("");
        let nth = words
            .next()
            .and_then(|x| x.trim_end_matches(':').parse().ok())
            .unwrap_or(0);
        if op == "node" && words.next() == Some("body") {
            line = words
                .next()
                .and_then(|s| s.parse::<usize>().ok())
                .and_then(|body| body_line(body + 1))
                .unwrap_or(line);
        } else if let Some(s) = src
            .sites
            .iter()
            .filter(|s| s.unit == unit && s.kind == op)
            .nth(nth)
        {
            line = s.line;
        }
    }
    let (why, hint) = if error.contains("exceeds EIP-170") {
        (
            "The runtime exceeds the EIP-170 size limit.",
            "Try `adder build --runs 0` to favor smaller code or split the contract.",
        )
    } else if error.contains("below 2^32") {
        (
            "Cannot prove the array length is below 2^32.",
            "Add `require! n < 4294967296` before allocation, or use a smaller application limit.",
        )
    } else if error.contains("written in place") || error.contains("another of its state") {
        (
            "This array is still used after an in-place update.",
            "Read the old value before set! and carry only the updated array through the loop.",
        )
    } else if error.contains("not the number 0") {
        (
            "This allocation needs zero-initialized memory.",
            "Open Adder.Prelude and use `Array.fill n value` for a nonzero fill.",
        )
    } else if error.contains("stack window") {
        (
            "Too many inputs to a precompile.",
            "Keep the precompile input within 14 words.",
        )
    } else if error.contains("stack arrangement")
        || error.contains("swaps and pops")
        || error.contains("stack layout")
        || error.contains("outputs on the stack")
    {
        // A stack search position is a scheduled instruction, not an IR
        // node. Point at the result being laid out, not a guessed node.
        line = ["loop body ", "straight turn ", "function "]
            .iter()
            .find_map(|prefix| {
                let (_, rest) = error.rsplit_once(prefix)?;
                let (number, _) = rest.split_once(':')?;
                body_line(number.parse::<usize>().ok()?.checked_add(1)?)
            })
            .unwrap_or(src.result);
        (
            "Cannot arrange the live values on the EVM stack for this result.",
            "Use fewer simultaneous temporaries or move part of the calculation into an @[plain_fn] helper. If you used --fast, retry with adder build.",
        )
    } else if error.contains("no test of its index") {
        (
            "Cannot establish the array index bound on this path.",
            "Move `require! i < n` before the access or iterate over [0:n].",
        )
    } else {
        let detail = error
            .lines()
            .find_map(|s| {
                s.split_once("not laid out: ")
                    .or_else(|| s.split_once("not emitted: "))
                    .map(|(_, reason)| reason)
            })
            .unwrap_or(error.trim());
        return format!("src/Main.lean:{line}: cannot lay out {entry}\n{detail}");
    };
    format!("src/Main.lean:{line}: {why}\n  How to fix: {hint}")
}

// Carry source positions through the proof's MAP (rewrite), M (sharing)
// and A (memory lowering) witnesses. Never infer guards from syntax.
type Id = (usize, usize);

fn remap(text: &str, tag: &str) -> HashMap<Id, usize> {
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

// The lowerer guards an MLOAD by multiplying its address by a flag.
// Follow the actual address, since sharing can reuse the comparison for
// a different array version. A guarded ROM lookup carries its own flag.
fn guarded_reads(ir: &str) -> std::collections::HashSet<Id> {
    let mut guarded = std::collections::HashSet::new();
    let mut products = Vec::new();
    let (mut unit, mut body) = (0, 0);
    for line in ir.lines() {
        let mut fields = line.split_whitespace();
        match fields.next() {
            Some("B") => {
                body += 1;
                unit = body;
                products.clear();
            }
            Some("N") => {
                unit = 0;
                products.clear();
            }
            Some("P" | "Q" | "stop" | "AN" | "O") | None => (),
            Some(op) => {
                let masked = match op {
                    "mload" => fields
                        .next()
                        .and_then(|s| s.parse::<usize>().ok())
                        .and_then(|i| products.get(i))
                        .copied()
                        .unwrap_or(false),
                    "rom" => fields.last() == Some("1"),
                    _ => false,
                };
                if masked {
                    guarded.insert((unit, products.len()));
                }
                products.push(op == "wmul");
            }
        }
    }
    guarded
}

fn lowered(facts: &str, low: &Parsed, ir: &str) -> HashMap<Id, (usize, bool)> {
    let mut result = HashMap::new();
    let guarded = guarded_reads(ir);
    for line in facts.lines() {
        let mut f = line.split_whitespace();
        let (
            Some("A"),
            Some(unit),
            Some(at),
            Some(op @ ("read" | "store" | "put" | "is")),
            Some(n),
        ) = (f.next(), f.next(), f.next(), f.next(), f.next())
        else {
            continue;
        };
        let (Ok(u), Ok(at), Ok(n)) = (unit.parse(), at.parse(), n.parse::<usize>()) else {
            continue;
        };
        let nodes = &graph(low, u).nodes;
        if let (Some(FNode::AIte(_, x, y)), "store") = (nodes.get(n), op) {
            for j in [*x, *y] {
                if matches!(nodes[j as usize], FNode::ASet(..)) {
                    result.insert((u, j as usize), (at, true));
                }
            }
        }
        result.insert((u, n), (at, op == "store" || guarded.contains(&(u, at))));
    }
    result
}

// Scalar proofs have direct "IR is source" facts, scoped by B and N.
fn scalar(facts: &str) -> HashMap<Id, (usize, bool)> {
    let mut result = HashMap::new();
    let mut unit = 0;
    for line in facts.lines() {
        let mut f = line.split_whitespace();
        match (f.next(), f.next(), f.next()) {
            (Some("B"), Some(body), _) => unit = body.parse::<usize>().map_or(0, |b| b + 1),
            (Some("N"), _, _) => unit = 0,
            (Some(at), Some("is"), Some(n)) => {
                if let (Ok(at), Ok(n)) = (at.parse(), n.parse()) {
                    result.insert((unit, n), (at, false));
                }
            }
            _ => (),
        }
    }
    result
}

pub(super) fn fingerprint(entry: &str, code: &[u8]) -> Result<String> {
    let mut hash = Sha256::new();
    hash.update(entry);
    hash.update(Sha256::digest(fs::read("../src/Main.lean")?));
    hash.update(code);
    Ok(format!("{:x}", hash.finalize()))
}

pub(super) fn save(dst: &Path, module: &str, entry: &str, code: &[u8]) -> Result<()> {
    let src = locations(module, entry)?;
    let facts = fs::read_to_string(dst.with_extension("facts"))?;
    let rewrite = remap(
        &fs::read_to_string(dst.with_extension("rewrite")).unwrap_or_default(),
        "MAP",
    );
    let shared = remap(&facts, "M");
    let arrays = dst.with_extension("low").exists();
    let ir_nodes = if arrays {
        let low = crate::read_graph(dst.with_extension("low").to_str().unwrap());
        lowered(&facts, &low, &fs::read_to_string(dst.with_extension("ir"))?)
    } else {
        scalar(&facts)
    };
    let mut text = format!(
        "{}\nentry src/Main.lean:{}\n",
        fingerprint(entry, code)?,
        src.entry
    );
    for s in src.sites {
        let u = s.unit;
        let node = rewrite.get(&(u, s.node)).copied().unwrap_or(s.node);
        let kept = if arrays {
            shared.get(&(u, node)).copied()
        } else {
            Some(node)
        };
        let (ir, guard) = kept
            .and_then(|x| ir_nodes.get(&(u, x)))
            .map(|(i, g)| (i.to_string(), *g))
            .unwrap_or(("-".into(), false));
        writeln!(
            text,
            "{u} {} {} src/Main.lean:{} {ir} {}",
            s.node,
            s.kind,
            s.line,
            if guard { "guard" } else { "-" }
        )?;
    }
    fs::write(dst.with_extension("spans"), text)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refusals_use_access_body_and_result_locations() {
        let dir = tempfile::tempdir().unwrap();
        let module = dir.path().join("Export");
        fs::write(module.with_extension("frames"), "").unwrap();
        fs::write(
            module.with_extension("source"),
            "f def 4 -\nf loop 8 inner\ninner aget 9 -\nf return 12 -\n",
        )
        .unwrap();
        fs::write(
            module.with_extension("graph"),
            "B\nAV 0\nU 0\naget 0 1\nAN 0\nN 2\nU 2\nU 0\nanew 0 1\nXL 0 0 w 0 1 | 2\nO 3\n",
        )
        .unwrap();
        let explain = |why| diagnostic(module.to_str().unwrap(), "f", why);
        let alias = explain("unit 1 aget 0: a read reads array node 0 after an entry of it was set: an array is written in place");
        assert!(
            alias.contains("src/Main.lean:9") && alias.contains("before set!"),
            "{alias}"
        );
        let stack =
            explain("not emitted: loop body 0: operation 25: no stack arrangement within reach");
        assert!(
            stack.contains("src/Main.lean:8")
                && stack.contains("@[plain_fn]")
                && !stack.contains("operation 25"),
            "{stack}"
        );
        let result = explain("operation 25: no stack arrangement within reach");
        assert!(result.contains("src/Main.lean:12"), "{result}");
    }
}

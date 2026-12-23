//! A hint for the Spec of a stateful project: claims of what a call that
//! returned has done hold of a contract that always reverts. This reads the
//! text of formal/Spec.lean and nothing else, so it can miss a claim or take
//! one for more than it says. It never fails a command and no proof rests on
//! it. That a success is claimed of every method is not checked.
use std::{fs, path::Path};

const COMMANDS: [&str; 16] = [
    "theorem", "def", "abbrev", "structure", "inductive", "instance", "example", "namespace", "section", "end",
    "open", "variable", "set_option", "private", "noncomputable", "#",
];

/// How a run ends that is neither a revert nor a halt.
const SUCCESSES: [&str; 3] = [".pure", ".raw", ".destroys"];

/// Warn where Spec.lean, in the current directory, has only such claims.
pub(super) fn warn() {
    let Ok(text) = fs::read_to_string(Path::new("Spec.lean")) else { return };
    if vacuous(&text) {
        eprintln!("{}", message());
    }
}

fn message() -> &'static str {
    "warning: formal/Spec.lean says what a call that succeeds has done, and never that one succeeds.\n  \
     A contract that always reverts satisfies such claims. For each method, add a theorem that a call\n  \
     under stated conditions returns: `Succeeds P x Q`, or `∃ t, method cd s = .pure out t`."
}

/// Names, symbols and brackets, without comments and literals.
fn tokens(text: &str) -> Vec<String> {
    let name = |c: char| c.is_alphanumeric() || "_'!?".contains(c);
    let cs: Vec<char> = text.chars().collect();
    let at = |i: usize| cs.get(i).copied().unwrap_or('\0');
    let (mut out, mut i, mut depth) = (vec![], 0, 0);
    while i < cs.len() {
        let (c, next) = (cs[i], at(i + 1));
        if c == '/' && next == '-' {
            depth += 1;
            i += 2;
        } else if depth > 0 {
            let closes = c == '-' && next == '/';
            depth -= usize::from(closes);
            i += 1 + usize::from(closes);
        } else if c == '-' && next == '-' {
            while i < cs.len() && cs[i] != '\n' {
                i += 1;
            }
        } else if c == '"' {
            i += 1;
            while i < cs.len() && cs[i] != '"' {
                i += 1 + usize::from(cs[i] == '\\');
            }
            i += 1;
        } else if name(c) || (c == '.' && name(next)) {
            let start = i;
            i += 1;
            while name(at(i)) || (at(i) == '.' && name(at(i + 1))) {
                i += 1;
            }
            out.push(cs[start..i].iter().collect());
        } else {
            let pair = matches!((c, next), (':', '=') | ('=', '>') | ('-', '>'));
            if !c.is_whitespace() {
                out.push(cs[i..i + 1 + usize::from(pair)].iter().collect());
            }
            i += 1 + usize::from(pair);
        }
    }
    out
}

/// How a token changes the depth of brackets.
fn nests(token: &str) -> i32 {
    match token {
        "(" | "[" | "{" | "⟨" => 1,
        ")" | "]" | "}" | "⟩" => -1,
        _ => 0,
    }
}

/// The first of these tokens outside of brackets. A `:=` of a `let` in a
/// statement does not end it.
fn outside(ts: &[String], wanted: &str) -> Option<usize> {
    let (mut depth, mut bound) = (0, 0);
    for (i, t) in ts.iter().enumerate() {
        depth += nests(t);
        if depth == 0 && matches!(t.as_str(), "let" | "have") {
            bound += 1;
        } else if depth == 0 && t == wanted {
            if t != ":=" || bound == 0 {
                return Some(i);
            }
            bound -= 1;
        }
    }
    None
}

/// Whether what stands at `i` is assumed: an arrow follows it that no
/// quantifier in between has to itself.
fn assumed(ts: &[String], i: usize) -> bool {
    let (mut depth, mut least, mut quantified) = (0, 0, false);
    for t in &ts[i + 1..] {
        depth += nests(t);
        if depth < least {
            (least, quantified) = (depth, false);
        }
        match t.as_str() {
            "→" | "->" if depth == least && !quantified => return true,
            "∀" | "∃" | "fun" if depth == least => quantified = true,
            _ => {}
        }
    }
    false
}

/// An arm of a postcondition that some revert fails. What an arm asks of the
/// bytes is not read, only that it is not `True`.
fn limits_reverts(ts: &[String]) -> bool {
    ts.windows(2).enumerate().any(|(i, w)| {
        let before = &ts[..i];
        let arm = before.iter().rposition(|t| t == "=>").map_or(0, |j| j + 1);
        w[0] == "=>" && before[arm..].split(|t| t == "|").skip(1).any(|p| {
            p == ["_"] && w[1] == "False" || p.first().is_some_and(|t| t.ends_with(".reverts")) && w[1] != "True"
        })
    })
}

/// Whether some call is said to succeed, by a run that is `.pure` or ends in
/// another way than a revert, a postcondition that a revert fails, or one of
/// the `names` for these.
fn succeeds(ts: &[String], names: &[String]) -> bool {
    let has = |word: &str| ts.iter().any(|t| t == word);
    let either = has("∨") && ts.iter().any(|t| t.ends_with(".reverts"));
    limits_reverts(ts) || ts.iter().enumerate().any(|(i, t)| {
        let pure = SUCCESSES.iter().any(|end| t.ends_with(end)) && !either && (i == 0 || !["|", "≠"].contains(&ts[i - 1].as_str()));
        (pure || names.iter().any(|n| last(t) == n)) && !assumed(ts, i)
    })
}

fn last(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// Whether the text claims something of calls that succeed, or of what any
/// call leaves, and nowhere that one succeeds.
fn vacuous(text: &str) -> bool {
    let ts = tokens(text);
    let mut starts: Vec<usize> = (0..ts.len()).filter(|&i| COMMANDS.contains(&ts[i].as_str())).collect();
    starts.push(ts.len());
    let mut names = vec!["Succeeds".to_owned(), "RefinesTotal".to_owned()];
    let mut partial = false;
    for w in starts.windows(2) {
        let (kind, rest) = (ts[w[0]].as_str(), &ts[w[0] + 1..w[1]]);
        // A private theorem is a step of a proof, not a claim.
        if rest.is_empty() || w[0] > 0 && ts[w[0] - 1] == "private" && kind == "theorem" {
            continue;
        }
        let said = match kind {
            "theorem" => &rest[..outside(rest, ":=").unwrap_or(rest.len())],
            "def" | "abbrev" | "structure" => rest,
            _ => continue,
        };
        let claim = outside(said, ":").map_or(said, |i| &said[i + 1..]);
        if kind != "theorem" {
            let body = outside(rest, ":=").map_or(claim, |i| &rest[i + 1..]);
            if succeeds(body, &names) {
                names.push(last(&rest[0]).to_owned());
            }
        } else if succeeds(claim, &names) {
            return false;
        }
        partial |= said.iter().any(|t| matches!(last(t), "OnSuccess" | "Refines" | "wp") || t.ends_with(".pure"));
    }
    partial
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn claims_of_calls_that_succeed_alone_are_warned_of() {
        for spec in [
            "theorem f_ok : OnSuccess P f Q := by simp",
            "theorem f_ok : Refines P f spec := by simp",
            "theorem f_ok (h : f cd s = .pure out t) : t = s := by cases h",
            "theorem f_ok : ∀ t, f cd s = .pure out t → t = s := by simp",
            "theorem f_ok : Run.wp allowed (f cd s) fun\n  | .returns out t => t = s\n  | .raw .. | .destroys .. => False\n  | .reverts _ | .halts => True := by simp",
            "def Ok : Resolved → Prop\n  | .returns .. => True\n  | .raw .. => False\n  | _ => True\ntheorem f_ok : Run.wp allowed (f cd s) Ok := by simp",
            "theorem f_ok : (∃ t, f cd s = .pure out t) ∨ ∃ e, f cd s = .reverts e := by simp",
        ] {
            assert!(vacuous(spec), "{spec}");
        }
        // What stands in a comment, a string, a proof or a step is no claim.
        for more in [
            "-- theorem live : Succeeds P f Q",
            "/- theorem live : /- -/ Succeeds P f Q -/",
            "def text := \"theorem live : Succeeds P f Q\"",
            "private theorem step : f cd s = .pure out t := by simp",
            "theorem other : 1 = 1 := by\n  have h : f cd s = .pure out t := rfl\n  rfl",
        ] {
            assert!(vacuous(&format!("theorem f_ok : OnSuccess P f Q := by simp\n{more}\n")), "{more}");
        }
        assert!(["always reverts", "Succeeds", ".pure"].iter().all(|word| message().contains(word)));
    }

    #[test]
    fn a_claim_that_some_call_succeeds_is_enough() {
        let partial = "theorem f_ok : OnSuccess P f Q := by simp\n";
        assert!(vacuous(partial));
        for live in [
            "theorem live : Succeeds P f Q := by simp",
            "theorem live : RefinesTotal P f spec := by simp",
            "theorem live (h : Ready cd s) : ∃ t, f cd s = .pure [1] t ∧ ∀ q, q ≠ 0 → t.slot q = s.slot q := by simp",
            "theorem live : f cd s = .pure out t ↔ Ready cd s := by simp",
            "theorem live : let sent := input cd\n  Runs sent s code (.pure [1] s) := by simp",
            "def Returns (r : Run) : Prop := ∃ out t, r = .pure out t\ntheorem live (h : Ready cd) : Returns (f cd s) := by simp",
            "def Done : Resolved → Prop\n  | .returns .. => True\n  | _ => False\ntheorem live : Run.wp allowed (f cd s) Done := by simp",
            "theorem live : Run.wp allowed (f cd s) fun\n  | .returns .. | .raw .. => True\n  | .reverts _ | .halts => False := by simp",
            "theorem live : Run.wp allowed (f cd s) fun\n  | .returns .. => True\n  | .reverts e => Refused cd s e\n  | _ => True := by simp",
            "theorem live (h : Owner cd) : close cd s = .destroys 1 s := by simp",
        ] {
            assert!(!vacuous(&format!("{partial}{live}\n")), "{live}");
        }
        // Nothing is claimed of a call, so nothing holds emptily.
        assert!(!vacuous("theorem name : encode \"T\" = [84] := by decide +kernel"));
        assert!(!vacuous(""));
    }

    #[test]
    fn the_projects_with_a_claim_of_success_are_clean() {
        let read = |project: &str| fs::read_to_string(format!("tests/{project}/formal/Spec.lean")).unwrap();
        for project in ["erc20", "vault"] {
            assert!(!vacuous(&read(project)), "{project}");
        }
        // Each of these says of its methods what a call that returned did.
        for project in ["batch", "erc721", "payouts", "permit"] {
            assert!(vacuous(&read(project)), "{project}");
        }
    }
}

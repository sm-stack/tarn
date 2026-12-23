//! Public diagnostic codes. Keep the original tool output (including
//! reader call paths and snippets) and prefer its more specific fix.
use std::{fmt, fs, path::Path};

pub(super) const STACK_HINT: &str = "Optimizer v2 spills segment values automatically. Check for deep live loop state or excessive precompile arity (at most 14 input words).";

#[derive(Debug)]
struct Diag<'a> {
    code: &'static str,
    location: &'a str,
    message: &'a str,
    hint: &'static str,
}

pub(super) fn source_location(message: &str) -> Option<&str> {
    // Lake can print warnings before the error, and a reader call path
    // can precede a more precise expression site.
    message
        .lines()
        .filter_map(|line| {
            let at = line.split_whitespace().find_map(|word| {
                let token = &word[word.rfind("src/")?..];
                let (file, suffix) = token.split_once(".lean:")?;
                let digits = |s: &str| s.bytes().take_while(u8::is_ascii_digit).count();
                let n = digits(suffix);
                if n == 0 || suffix[..n].parse::<usize>().ok()? == 0 {
                    return None;
                }
                let col = suffix[n..].strip_prefix(':').map_or(0, digits);
                let len = file.len() + ".lean:".len() + n + if col > 0 { col + 1 } else { 0 };
                Some(&token[..len])
            })?;
            let rank = if line.contains(&format!("{at} in ")) {
                0
            } else if line.starts_with("error:") {
                1
            } else {
                2
            };
            Some((rank, at))
        })
        .min_by_key(|(rank, _)| *rank)
        .map(|(_, at)| at)
}

pub(super) fn snippet(root: &Path, at: &str) -> Option<String> {
    let (path, suffix) = at.split_once(':')?;
    let index = suffix
        .split(':')
        .next()?
        .parse::<usize>()
        .ok()?
        .checked_sub(1)?;
    let src = root.join("src").canonicalize().ok()?;
    let file = src.join(path.strip_prefix("src/")?).canonicalize().ok()?;
    if !file.starts_with(src) || !path.ends_with(".lean") || !file.is_file() {
        return None;
    }
    Some(
        fs::read_to_string(file)
            .ok()?
            .lines()
            .nth(index)?
            .trim()
            .to_owned(),
    )
}

impl<'a> Diag<'a> {
    fn wants_source(&self) -> bool {
        matches!(self.code, "E001" | "E007" | "E008" | "E009" | "E017")
    }

    fn classify(message: &'a str) -> Option<Self> {
        let at = source_location(message);
        let has = |keys: &[&str]| keys.iter().any(|key| message.contains(key));
        // Inspect refusal text before generic reader/Lake errors. Usage and
        // unrelated failures retain the CLI's original message.
        // The scan has one name in Lean's failed `decide` and in the build.
        let (code, context, hint) = if has(&["copiesKnown"]) && has(&["`decide` proved", "copiesKnown refuses"]) {
            (
                "E018",
                "Tarn.toml",
                "Move the literal tables to a ROM: set external_rom = true under [build] and rebuild. A contract with satellites cannot have one, so change or reorder the table there.",
            )
        } else if has(&[
            "core hash mismatch",
            "runtime mismatch at byte",
            "wrong kernel type",
            "compiled Verified.",
            "Statements.lean differs",
            "changed during",
            "code hash changed",
            "proof manifest",
            "missing proof dependency",
            "Verified.code literal",
        ]) {
            ("E015", ".tarn", "Compare the source, pinned library and runtime with a trusted copy before rebuilding and running tarn audit.")
        } else if has(&[
            "prohibited Lean token",
            "reserved Verified.Tarn",
            "multiline string",
            "unterminated block comment",
        ]) {
            (
                "E014",
                "src",
                "Remove the flagged declaration or token and rerun tarn audit.",
            )
        } else if (has(&["failed to synthesize", "synthInstanceFailed"]) && has(&["CallCtx"]))
            || has(&[
                "MonadLiftT Pure",
                "MonadLiftT Surface.Pure",
                "MonadLiftT Tarn.Surface.Pure",
            ])
            || (has(&["Type mismatch", "Application type mismatch"])
                && has(&[
                    "has type\n  Pure ",
                    "has type\n  Surface.Pure ",
                    "has type\n  Tarn.Surface.Pure ",
                ])
                && !has(&[
                    "expected to have type\n  Pure ",
                    "expected to have type\n  Surface.Pure ",
                    "expected to have type\n  Tarn.Surface.Pure ",
                ]))
        {
            (
                "E017",
                "src/Main.lean",
                "Stage violation. Pure helpers may use [ChainCtx] for oracles only. Return Pure and bind calldata reads with let x ← Pure.wordAt offset.",
            )
        } else if has(&["precompile failure", "revert on none"]) {
            (
                "E004",
                "src/Main.lean",
                "Use throw [] on none. EIP-150 lets a caller force subcall OOG. Match Precompiles.tryWord only if that failure is acceptable.",
            )
        } else if has(&[
            "unknown constant 'contract'",
            "Unknown constant `contract`",
            "unknown declaration 'contract'",
            "missing project entry",
            "missing ABI attribute",
            "include ABI signatures",
            "unknown ABI function",
        ]) {
            ("E002", "src/Main.lean", "Add @[external] to the entry function or set entry in Tarn.toml to an existing Lean definition.")
        } else if has(&[
            "ABI parameters",
            "ABI signature",
            "ABI declares",
            "ABI type",
            "ABI result",
            "ABI boundary",
            "duplicate selector",
            "expects selector",
            "ambiguous ABI function",
            "error signature",
            "error arguments",
        ]) {
            ("E003", "src/Main.lean", "Match the ABI inputs and outputs to the Lean types and give each route a distinct selector.")
        } else if has(&[
            "written in place",
            "in-place update",
            "another of its state",
            "aliased memory",
        ]) {
            (
                "E005",
                "src/Main.lean",
                "Read old values before updating the array and keep only the new version.",
            )
        } else if has(&[
            "below 2^32",
            "dynamic memory",
            "zero-initialized memory",
            "dynamic allocation",
        ]) {
            (
                "E006",
                "src/Main.lean",
                "Bound the length before allocation and use zeros or Array.fill.",
            )
        } else if has(&["array index bound", "no test of its index"]) {
            (
                "E007",
                "src/Main.lean",
                "Guard the access with require! i < n.",
            )
        } else if has(&[
            "stack window",
            "EVM stack",
            "stack arrangement",
            "stack layout",
            "stack too deep",
            "swaps and pops",
            "spill budget",
            "outputs on the stack",
            "too many inputs to a precompile",
            "Too many inputs to a precompile",
        ]) {
            ("E008", "src/Main.lean", STACK_HINT)
        } else if has(&["EIP-170", "EIP-3860", "contract may have 24576"]) {
            (
                "E009",
                "src/Main.lean",
                "Try tarn build --runs 0 or split the contract.",
            )
        } else if has(&["cannot read a loop", "inside a loop's body", "nested loop"]) {
            (
                "E010",
                "src/Main.lean",
                "Use a bounded for loop and put nested loops in an @[internal] helper.",
            )
        } else if has(&["Nat's own arithmetic", "a word is below 2^256"]) {
            (
                "E011",
                "src/Main.lean",
                "Use word operations and literals in the range 0 through 2^256 - 1.",
            )
        } else if has(&[
            "tarn_path",
            "tarn_rev",
            "cannot run \"lake\"",
            "different Tarn package",
            "lean-toolchain",
        ]) {
            (
                "E013",
                "Tarn.toml",
                "Check the Tarn dependency and install the pinned Lean toolchain with elan.",
            )
        } else if has(&[
            "TOML parse error",
            "cannot read Tarn.toml",
            "entry must be",
            "theorems must contain",
            "must be empty in stateless mode",
            "name must contain",
            "proof_split_segments",
            "weight belongs",
            "calldata_file",
            "either fn or selector",
            "expected a four-byte selector",
            "value exceeds the revm test sender",
            "exactly one of returns",
            "add a [[test]]",
            "missing src/Main.lean",
        ]) {
            (
                "E012",
                "Tarn.toml",
                "Check the project files and test fields against a tarn init project.",
            )
        } else if has(&[
            "While reading ",
            "reader cannot read",
            "unsupported static parameter",
            "cannot lay out",
            "A May function",
        ]) || at.is_some()
        {
            ("E001", "src/Main.lean", "Use a supported Tarn.Surface construct and run tarn check to isolate the failing expression.")
        } else if has(&[
            "proof files",
            "cannot read runtime",
            "proof generation failed",
            "leanchecker",
            "kernel type check did not run",
            "missing Verified.",
            "build\" \"+Statements",
            "unverified artifact",
        ]) {
            ("E016", ".tarn", "Run tarn build and tarn verify, then audit the resulting runtime before deployment.")
        } else {
            return None;
        };
        Some(Self {
            code,
            location: at.unwrap_or(context),
            message,
            hint,
        })
    }
}

impl fmt::Display for Diag<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] ", self.code)?;
        let header = if self.wants_source() {
            self.message.lines().next().unwrap_or_default()
        } else {
            self.message
        };
        if !header.contains(self.location) {
            write!(f, "{} — ", self.location)?;
        }
        write!(f, "{}", self.message.trim_end())?;
        if !self.message.contains("How to fix:") {
            write!(f, "\n  Hint: {}", self.hint)?;
        }
        Ok(())
    }
}

pub(super) fn render(message: &str) -> String {
    render_at(Path::new(".."), message)
}

// Most errors already have a more precise site from the reader or graph.
// For refusals outside layout (including size checks), consult the matching
// published runtime, then the current export's declaration positions.
pub(super) fn locate(
    p: &super::Project,
    cmd: &str,
    error: Box<dyn std::error::Error>,
) -> Box<dyn std::error::Error> {
    let message = error.to_string();
    if !Diag::classify(&message).is_some_and(|d| d.wants_source() && !d.location.contains(':')) {
        return error;
    }
    let dir = if cmd == "test" { "test" } else { "out" };
    if let Some(site) = super::spans::saved(p, dir, &message) {
        return format!("{site} in {}: {message}", p.entry).into();
    }
    let module = if cmd == "check" || message.contains("+DryRun") {
        "DryRun"
    } else {
        "Export"
    };
    if let Some(source) = current_source(module) {
        if let Some((name, at)) = declaration(&source, &p.entry, &message) {
            return format!("{at} in {name}: {message}").into();
        }
    }
    error
}

// A failed elaboration can leave a previous run's side file behind.
fn current_source(module: &str) -> Option<String> {
    let path = format!("{module}.source");
    let written = fs::metadata(&path).ok()?.modified().ok()?;
    for file in super::sources().ok()? {
        if fs::metadata(file).ok()?.modified().ok()? > written {
            return None;
        }
    }
    fs::read_to_string(path).ok()
}

fn declaration<'a>(source: &'a str, entry: &str, message: &str) -> Option<(&'a str, &'a str)> {
    let root = super::spans::wrapper(source).unwrap_or(entry);
    let mut target = root;
    let mut fallback = None;
    for row in source.lines() {
        let mut fields = row.split_whitespace();
        let (Some(name), Some(op), Some(at)) = (fields.next(), fields.next(), fields.next()) else {
            continue;
        };
        if root != entry && name == root && op == "apply" && target == root {
            target = fields.next()?;
        }
        if op == "site.def" {
            if message
                .split_whitespace()
                .any(|s| s.trim_end_matches(':') == name)
            {
                return Some((name, at));
            }
            if name == target || name == root {
                fallback = Some((name, at));
            }
        }
    }
    fallback
}

fn render_at(root: &Path, message: &str) -> String {
    let Some(d) = Diag::classify(message) else {
        return message.to_owned();
    };
    let mut rendered = d.to_string();
    if d.wants_source() {
        if let Some(code) = snippet(root, d.location) {
            if !code.is_empty() && !message.contains(&code) {
                rendered.push_str(&format!("\n  {} | {code}", d.location));
            }
        }
    }
    rendered
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn located_diagnostics_keep_the_expression_and_prefer_the_error() {
        let tmp = tempfile::tempdir().unwrap();
        fs::create_dir_all(tmp.path().join("src/Lib")).unwrap();
        fs::write(
            tmp.path().join("src/Lib/Math.lean"),
            "def f :=\n  xs[i]! + α\n",
        )
        .unwrap();
        for (code, why) in [
            ("E001", "Unknown identifier `α`"),
            ("E007", "no test of its index"),
            ("E008", "no stack arrangement"),
            ("E009", "exceeds EIP-170"),
        ] {
            let msg =
                format!("warning: src/X.lean:1:0: unused\nerror: ../src/Lib/Math.lean:2:3: {why}");
            let rendered = render_at(tmp.path(), &msg);
            assert!(
                rendered.starts_with(&format!("[{code}] src/Lib/Math.lean:2:3")),
                "{rendered}"
            );
            assert!(rendered.contains("xs[i]! + α") && rendered.contains(why));
        }
        assert_eq!(
            source_location("(src/Lib/Math.lean:2),"),
            Some("src/Lib/Math.lean:2")
        );
        assert_eq!(source_location("src/X.lean:0:1"), None);
        assert_eq!(
            source_location("While reading f at src/X.lean:1:4\nsrc/X.lean:4:0 in f: broken"),
            Some("src/X.lean:4:0")
        );
        assert!(render("exceeds EIP-170").starts_with("[E009] src/Main.lean"));
        let stack = render("stack too deep in f");
        for part in [
            "Optimizer v2",
            "spills",
            "live loop state",
            "precompile arity",
        ] {
            assert!(stack.contains(part), "{stack}");
        }
    }

    #[test]
    fn declaration_follows_dispatch_and_named_helpers() {
        let rows = "add.entry wrapper\nadd.entry apply src/Main.lean:2 add\nadd site.def src/Main.lean:3:4 add\nf site.def src/Math.lean:5:4 f";
        assert_eq!(
            declaration(rows, "add", "EIP-170"),
            Some(("add", "src/Main.lean:3:4"))
        );
        assert_eq!(
            declaration(rows, "add", "atomic frame f exceeds EIP-170"),
            Some(("f", "src/Math.lean:5:4"))
        );
    }

    #[test]
    fn public_codes_and_hints() {
        for (i, message) in [
            "While reading f, the reader cannot read this expression",
            "unknown ABI function check",
            "duplicate selector for foo",
            "While reading f, precompile failure (none) must revert",
            "This array is still used after an in-place update.",
            "Cannot prove the array length is below 2^32.",
            "Cannot establish the array index bound on this path.",
            "Cannot arrange the live values on the EVM stack for this result.",
            "The runtime exceeds the EIP-170 size limit.",
            "the reader cannot read a loop",
            "Nat's own arithmetic",
            "TOML parse error at line 2",
            "check tarn_path in Tarn.toml",
            "src/A.lean:2: prohibited Lean token",
            "core hash mismatch for Check.lean",
            "missing or inconsistent proof files",
            "failed to synthesize instance of type class\n  CallCtx",
            "error: Statements.lean:33:75: Tactic `decide` proved that the proposition\n  Tarn.EVM.copiesKnown pinned.has code = true\nis false",
        ]
        .iter()
        .enumerate()
        {
            let d = Diag::classify(message).unwrap();
            assert_eq!(d.code, format!("E{:03}", i + 1));
            assert!(d.to_string().contains(message) && d.to_string().contains("Hint: "));
        }
        let table = render(&tarn::copies::refusal(7));
        assert!(table.starts_with("[E018] Tarn.toml") && table.contains("external_rom = true"), "{table}");
        let msg =
            "src/Math.lean:12:4 in f: stack arrangement\n  How to fix: shorten the expression";
        let d = Diag::classify(msg).unwrap();
        assert_eq!(d.location, "src/Math.lean:12:4");
        assert_eq!(d.to_string(), format!("[E008] {msg}"));
        assert!(Diag::classify("Usage: tarn").is_none());
    }
}

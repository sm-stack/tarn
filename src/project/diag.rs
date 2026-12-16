//! Public diagnostic codes. Keep the original tool output (including
//! reader call paths and snippets) and prefer its more specific fix.
use std::fmt;

#[derive(Debug)]
struct Diag<'a> {
    code: &'static str,
    location: &'a str,
    message: &'a str,
    hint: &'static str,
}

fn source_location(message: &str) -> Option<&str> {
    message.split_whitespace().find_map(|word| {
        let pos = word.find("src/")?;
        let token = word[pos..].trim_end_matches([':', ',', ')']);
        let (_, suffix) = token.split_once(".lean:")?;
        suffix
            .split(':')
            .all(|n| n.parse::<usize>().is_ok())
            .then_some(token)
    })
}

impl<'a> Diag<'a> {
    fn classify(message: &'a str) -> Option<Self> {
        let has = |keys: &[&str]| keys.iter().any(|key| message.contains(key));
        // Inspect refusal text before generic reader/Lake errors. Usage and
        // unrelated failures retain the CLI's original message.
        let (code, context, hint) = if has(&[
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
            ("E015", ".adder", "Compare the source, pinned library and runtime with a trusted copy before rebuilding and running adder audit.")
        } else if has(&[
            "prohibited Lean token",
            "reserved Verified.Adder",
            "multiline string",
            "unterminated block comment",
        ]) {
            (
                "E014",
                "src",
                "Remove the flagged declaration or token and rerun adder audit.",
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
            ("E002", "src/Main.lean", "Add @[abi \"...\"] to the entry function or set entry in Adder.toml to an existing Lean definition.")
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
            "spill budget",
            "outputs on the stack",
            "too many inputs to a precompile",
            "Too many inputs to a precompile",
        ]) {
            (
                "E008",
                "src/Main.lean",
                "Reduce live temporaries or move a calculation into a @[plain_fn] helper.",
            )
        } else if has(&["EIP-170", "EIP-3860", "contract may have 24576"]) {
            (
                "E009",
                "Adder.toml",
                "Try adder build --runs 0 or split the contract.",
            )
        } else if has(&["cannot read a loop", "inside a loop's body", "nested loop"]) {
            (
                "E010",
                "src/Main.lean",
                "Use a bounded for loop and put nested loops in a @[plain_fn] helper.",
            )
        } else if has(&["Nat's own arithmetic", "a word is below 2^256"]) {
            (
                "E011",
                "src/Main.lean",
                "Use word operations and literals in the range 0 through 2^256 - 1.",
            )
        } else if has(&[
            "adder_path",
            "adder_rev",
            "cannot run \"lake\"",
            "different Adder package",
            "lean-toolchain",
        ]) {
            (
                "E013",
                "Adder.toml",
                "Check the Adder dependency and install the pinned Lean toolchain with elan.",
            )
        } else if has(&[
            "TOML parse error",
            "cannot read Adder.toml",
            "entry must be",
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
                "Adder.toml",
                "Check the project files and test fields against an adder init project.",
            )
        } else if has(&[
            "While reading ",
            "reader cannot read",
            "unsupported static parameter",
            "cannot lay out",
            "A May function",
            "src/Main.lean:",
        ]) {
            ("E001", "src/Main.lean", "Use a supported Adder.Prelude construct and run adder check to isolate the failing expression.")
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
            ("E016", ".adder", "Run adder build and adder verify, then audit the resulting runtime before deployment.")
        } else {
            return None;
        };
        Some(Self {
            code,
            location: source_location(message).unwrap_or(context),
            message,
            hint,
        })
    }
}

impl fmt::Display for Diag<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] ", self.code)?;
        if !self.message.contains(self.location) {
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
    Diag::classify(message).map_or_else(|| message.to_owned(), |d| d.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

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
            "check adder_path in Adder.toml",
            "src/A.lean:2: prohibited Lean token",
            "core hash mismatch for Check.lean",
            "missing or inconsistent proof files",
        ]
        .iter()
        .enumerate()
        {
            let d = Diag::classify(message).unwrap();
            assert_eq!(d.code, format!("E{:03}", i + 1));
            assert!(d.to_string().contains(message) && d.to_string().contains("Hint: "));
        }
        let msg =
            "src/Math.lean:12:4 in f: stack arrangement\n  How to fix: shorten the expression";
        let d = Diag::classify(msg).unwrap();
        assert_eq!(d.location, "src/Math.lean:12:4");
        assert_eq!(d.to_string(), format!("[E008] {msg}"));
        assert!(Diag::classify("Usage: adder").is_none());
    }
}

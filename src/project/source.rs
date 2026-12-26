use std::path::Path;

// Keep new prohibited spellings out of source diffs, including test data.
// These patterns are exact, compile-time strings.
const SKIP_KERNEL_TC: &str = concat!("skip", "KernelTC");
const IMPLEMENTED_BY: &str = concat!("implemented", "_by");

// This is an extra source hygiene check, independent of Lean's transitive
// axiom check. Ignore ordinary string literals, line and nested block comments.
pub fn scan(file: &Path, source: &str) -> Result<(), String> {
    check(file, source, false)
}

// How the library registers the types of an action, the one command that
// runs in either of these files a stateful statement reads.
const REGISTERS: [(&str, &str); 2] = [
    (
        "Tx/Actions.lean",
        concat!(
            "open Lean in\nrun_",
            "cmd modifyEnv fun env =>\n  \
             Forward.actionTypes.addEntry (Forward.actionTypes.addEntry env ``Tx) ``View\n"
        ),
    ),
    ("Tx/Query.lean", concat!("run_", "cmd modifyEnv fun env => Forward.actionTypes.addEntry env ``Query\n")),
];

/// Scan a pinned file of the library that a statement reads. Where a file
/// registers an action, exactly those lines may stand, whole and once.
pub fn library(name: &str, source: &str) -> Result<(), String> {
    let known = REGISTERS.iter().find(|(file, _)| *file == name).and_then(|&(_, text)| {
        let whole = |&(at, _): &(usize, &str)| at == 0 || source.as_bytes()[at - 1] == b'\n';
        source.match_indices(text).find(whole)
    });
    let Some((at, text)) = known else { return scan(Path::new(name), source) };
    // The lines stay, so that a report names the right one.
    let blank = "\n".repeat(text.lines().count());
    scan(Path::new(name), &[&source[..at], &blank, &source[at + text.len()..]].concat())
}

/// Unpinned Tarn imports must also be free of frontend extensions.
/// Share the lexer and token policy between the CLI and the closure test.
pub fn unpinned(file: &Path, source: &str) -> Result<(), String> {
    check(file, source, true)
}

fn check(file: &Path, source: &str, library: bool) -> Result<(), String> {
    let mut depth = 0;
    let mut after_hash = false;
    // Between `attribute` and the bracket that closes its list.
    let mut attribute = false;
    for (line, text) in source.lines().enumerate() {
        let mut quoted = false;
        let mut chars = text.chars().peekable();
        while let Some(ch) = chars.next() {
            if quoted {
                match ch {
                    '\\' => {
                        chars.next();
                    }
                    '"' => quoted = false,
                    _ => {}
                }
            } else if ch == '/' && chars.next_if_eq(&'-').is_some() {
                depth += 1;
            } else if depth > 0 {
                if ch == '-' && chars.next_if_eq(&'/').is_some() {
                    depth -= 1;
                }
            } else if ch == '-' && chars.next_if_eq(&'-').is_some() {
                break;
            } else if ch == '\'' && chars.clone().take(2).eq(['"', '\'']) {
                after_hash = false;
                chars.nth(1); // the character literal '"'
            } else if ch == '"' {
                after_hash = false;
                quoted = true;
            } else if ch.is_alphanumeric() || ch == '_' {
                let mut token = ch.to_string();
                while let Some(c) =
                    chars.next_if(|c| c.is_alphanumeric() || matches!(c, '_' | '\''))
                {
                    token.push(c);
                }
                if after_hash && token == "eval" {
                    token.insert(0, '#');
                }
                after_hash = false;
                attribute |= token == "attribute";
                // An operator of the project's own could stand for `+`, and
                // so could an instance of the library that is not in force.
                let operator = matches!(token.as_str(), "infix" | "infixl" | "infixr" | "prefix" | "postfix");
                let enabled = attribute && matches!(token.as_str(), "instance" | "default_instance");
                if operator || enabled || matches!(
                    token.as_str(),
                    "sorry" | "sorryAx" | "admit" | "axiom" | "native_decide" | "unsafe"
                ) || matches!(
                    token.as_str(),
                    "macro_rules"
                        | "macro"
                        | "elab"
                        | "elab_rules"
                        | "notation"
                        | "syntax"
                        | "run_cmd"
                        | "run_meta"
                        | "run_elab"
                        | "by_elab"
                        | SKIP_KERNEL_TC
                        | "ofReduceBool"
                        | IMPLEMENTED_BY
                        | "extern"
                        | "opaque"
                        | "csimp"
                        | "initialize"
                        | "builtin_initialize"
                        | "run_tac"
                        | "command_elab"
                        | "#eval"
                        | "term_elab"
                        | "tactic"
                        | "declare_syntax_cat"
                        | "syntax_cat"
                        | "local_macro"
                        | "delab"
                        | "app_delab"
                        | "app_unexpander"
                        | "formatter"
                        | "parenthesizer"
                        | "category_parenthesizer"
                        | "combinator_formatter"
                        | "combinator_parenthesizer"
                ) || library
                    && matches!(
                        token.as_str(),
                        "instance" | "attribute" | "simproc" | "unif_hint" | "default_instance"
                    )
                {
                    return Err(format!(
                        "{}:{}: prohibited Lean token {token}",
                        file.display(),
                        line + 1
                    ));
                }
            } else if !ch.is_whitespace() {
                after_hash = ch == '#';
                attribute &= ch != ']';
            }
        }
        if quoted {
            return Err(format!(
                "{}:{}: unterminated or multiline string",
                file.display(),
                line + 1
            ));
        }
    }
    if depth != 0 {
        return Err(format!("{}: unterminated block comment", file.display()));
    }
    Ok(())
}

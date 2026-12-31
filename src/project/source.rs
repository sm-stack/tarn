use std::path::Path;

// Keep new prohibited spellings out of source diffs, including test data.
// These patterns are exact, compile-time strings.
const SKIP_KERNEL_TC: &str = concat!("skip", "KernelTC");
const IMPLEMENTED_BY: &str = concat!("implemented", "_by");

// This is an extra source hygiene check, independent of Lean's transitive
// axiom check. Ignore ordinary string literals, line and nested block comments.
pub fn scan(file: &Path, source: &str) -> Result<(), String> {
    check(file, source, Policy::Standard)
}

/// Scan a pinned file of the library that a statement reads. It may have an
/// instance, which `unpinned` refuses, and runs no command.
pub fn library(name: &str, source: &str) -> Result<(), String> {
    scan(Path::new(name), source)
}

/// Unpinned Tarn imports must also be free of frontend extensions.
/// Share the lexer and token policy between the CLI and the closure test.
pub fn unpinned(file: &Path, source: &str) -> Result<(), String> {
    check(file, source, Policy::Unpinned)
}

/// Tier 1 permits instances and term arguments such as `rfl`, but no
/// separate lemmas or tactic proofs, including inside a definition.
pub fn semantic(name: &str, source: &str) -> Result<(), String> {
    check(Path::new(name), source, Policy::Semantic)
}

/// Tier 2 may supply a caller-side decision as a binder default. Plain
/// definitions also have the extension restrictions of unpinned imports.
pub fn optional(name: &str, source: &str) -> Result<(), String> {
    check(Path::new(name), source, Policy::Optional)
}

pub fn plain(name: &str, source: &str) -> Result<(), String> {
    check(Path::new(name), source, Policy::Plain)
}

/// Check declaration tokens at any depth, including after modifiers and
/// comments. The bounds modules can contain proofs but no definitions.
#[cfg(test)]
pub(super) fn bounds(name: &str, source: &str) -> Result<(), String> {
    check(Path::new(name), source, Policy::Bounds)
}

#[derive(PartialEq)]
enum Policy {
    Standard,
    Unpinned,
    Semantic,
    Optional,
    Plain,
    #[cfg(test)]
    Bounds,
}

fn check(file: &Path, source: &str, policy: Policy) -> Result<(), String> {
    let text = source.chars().collect();
    Lexer { file, text, at: 0, policy, last: Last::Start, binders: vec![], list: 0, attribute: false, message: false }.code(false)
}

/// The tokens of Lean, Std and the library with more than one character that no
/// word begins. The longest wins, as in Lean. A source adds none. `#'` is one
/// in some namespaces.
pub(super) const SYMBOLS: &str = "#' != !~> #[ #v[ %[ && &&& *... *...* *...< *...= *> ++ ,* ,*,? ,+ ,+,? -> .( \
    .. ... ...* ...< ...= .{ // /\\ :: := :=~ :=ₐ :=ₛ :~ :ₐ :ₛ ;* <$> <&&> <&> <* \
    <*> <+: <- <-> <... <...* <...< <...= <:+ <:+: <;> <<< <= <=< <| <|> <||> \
    =/= =<< == => =?= =~ =ₐ =ₛ >= >=> >> >>= >>> @& @[ \\/ ]' ^^ ^^^ |* |> |>. || \
    ||| ~> ~~~ ×' ×* Σ' ⁻¹ →ₑ ∧ₑ ⊕'";

/// The words that may touch a `#`: the commands of Lean, Std and the library
/// that a source may have. A source declares none of its own.
pub(super) const HASHED: [&str; 26] = [
    "check",
    "check_assertions",
    "check_failure",
    "check_simp",
    "check_tactic",
    "check_tactic_failure",
    "discr_tree_key",
    "discr_tree_simp_key",
    "dump_async_env_state",
    "exit",
    "grind_lint",
    "guard",
    "guard_expr",
    "guard_msgs",
    "guard_panic",
    "import_path",
    "info_trees",
    "measure_tx",
    "print",
    "reduce",
    "show_deprecated_modules",
    "synth",
    "time",
    "version",
    "where",
    "with_exporting",
];

/// Keywords with a message that is interpolated and may come after arguments.
const MESSAGES: [&str; 11] = [
    "throwError",
    "throwErrorAt",
    "throwNamedError",
    "throwNamedErrorAt",
    "logNamedError",
    "logNamedErrorAt",
    "logNamedWarning",
    "logNamedWarningAt",
    "dbg_trace",
    "trace",
    "trace_goal",
];

/// What stands before a token, as far as it says how to read the next one.
#[derive(Clone, Copy, PartialEq)]
enum Last {
    /// Nothing, or `module` alone.
    Start,
    Dot,
    Attribute,
    OpenParen,
    BinderName,
    BinderDefault,
    /// `s!`, `m!` or `f!`: a string after it is interpolated.
    Interpolates,
    /// Another word with `!`: a string after it may be.
    Bang,
    Other,
}

/// Reads a source the way the lexer of Lean 4.36 does (`tokenFn` in
/// `Lean/Parser/Basic.lean`), without its parser. Where the parser decides how
/// a text is read, both ways have to agree, or the text is refused.
struct Lexer<'a> {
    file: &'a Path,
    text: Vec<char>,
    at: usize,
    policy: Policy,
    last: Last,
    /// For each open parenthesis, whether it began with `(name :` and
    /// has yet to see a default at that depth.
    binders: Vec<bool>,
    /// The open brackets of `@[..]` or `attribute [..]`.
    list: usize,
    /// It is the list of `attribute`.
    attribute: bool,
    /// One of `MESSAGES` has occurred.
    message: bool,
}

/// `isIdFirst` of Lean. `λ`, `Π` and `Σ` are tokens of their own.
pub(super) fn starts_word(c: char) -> bool {
    c.is_ascii_alphabetic()
        || c == '_'
        || matches!(c, 'α'..='ω' | 'Α'..='Ω') && !matches!(c, 'λ' | 'Π' | 'Σ')
        || matches!(c, 'ϊ'..='ϻ' | '\u{1f00}'..='\u{1ffe}' | '\u{2100}'..='\u{214f}' | '\u{1d49c}'..='\u{1d59f}')
        || matches!(c, 'À'..='ÿ' | 'Ā'..='ſ') && !matches!(c, '×' | '÷')
}

/// `isIdRest` of Lean.
fn continues_word(c: char) -> bool {
    starts_word(c)
        || c.is_ascii_digit()
        || matches!(c, '\'' | '!' | '?')
        || matches!(c, '\u{2080}'..='\u{2089}' | '\u{2090}'..='\u{209c}' | '\u{1d62}'..='\u{1d6a}' | '\u{2c7c}')
}

fn numeral(word: &str) -> bool {
    let digits = |s: &str, radix| s.contains(|c: char| c != '_') && s.chars().all(|c| c == '_' || c.is_digit(radix));
    match word.get(..2) {
        Some("0x" | "0X") => digits(&word[2..], 16),
        Some("0b" | "0B") => digits(&word[2..], 2),
        Some("0o" | "0O") => digits(&word[2..], 8),
        _ => match word.split_once(['e', 'E']) {
            Some((mantissa, exponent)) => digits(mantissa, 10) && digits(exponent, 10),
            None => digits(word, 10),
        },
    }
}

impl Lexer<'_> {
    fn peek(&self, ahead: usize) -> Option<char> {
        self.text.get(self.at + ahead).copied()
    }

    fn follows(&self, text: &str) -> bool {
        text.chars().enumerate().all(|(i, c)| self.peek(i) == Some(c))
    }

    fn take(&mut self, accepts: impl Fn(char) -> bool) -> String {
        let from = self.at;
        while self.peek(0).is_some_and(&accepts) {
            self.at += 1;
        }
        self.text[from..self.at].iter().collect()
    }

    fn refuse(&self, at: usize, what: &str) -> Result<(), String> {
        let line = 1 + self.text[..at].iter().filter(|&&c| c == '\n').count();
        Err(format!("{}:{line}: {what}", self.file.display()))
    }

    /// Everything to the end or, `inside` an interpolated string, to the brace
    /// that closes the term.
    fn code(&mut self, inside: bool) -> Result<(), String> {
        let (from, mut braces) = (self.at, 0usize);
        while let Some(c) = self.peek(0) {
            if c.is_whitespace() {
                self.at += 1;
                continue;
            } else if self.follows("--") {
                self.take(|c| c != '\n');
                continue;
            } else if self.follows("/-") {
                self.comment()?;
                continue;
            } else if self.raw_string()? || self.word()? {
                continue;
            }
            let last = std::mem::replace(&mut self.last, Last::Other);
            match c {
                '"' => self.string(last)?,
                '\'' => self.character()?,
                '0'..='9' => {
                    let start = self.at;
                    let word = self.take(|c| c == '_' || c.is_alphanumeric());
                    let signed = word.strip_suffix(['e', 'E']).is_some_and(numeral)
                        && matches!(self.peek(0), Some('+' | '-'))
                        && self.peek(1).is_some_and(|c| c.is_ascii_digit());
                    if !signed && !numeral(&word) {
                        return self.refuse(start, "a number runs into a word");
                    }
                }
                _ if self.symbol(last, inside.then_some(&mut braces))? => return Ok(()),
                _ => {}
            }
        }
        if inside { self.refuse(from, "unterminated term in a string") } else { Ok(()) }
    }

    /// A token that no word begins. Counts the `braces` in an interpolated
    /// string and says whether this one closes the term.
    fn symbol(&mut self, last: Last, braces: Option<&mut usize>) -> Result<bool, String> {
        let longest = SYMBOLS.split_whitespace().filter(|s| self.follows(s)).max_by_key(|s| s.len());
        let single = self.text[self.at].to_string();
        let symbol = longest.unwrap_or(&single);
        // Tokens in some namespaces alone.
        if self.follows("+1]'") && self.literal(3) || symbol == "#'" && (self.peek(2) == Some('\\') || self.peek(3) == Some('\'')) {
            self.refuse(self.at, "a quote that can be read in two ways")?;
        }
        if symbol == "~" && self.peek(1) == Some('m') && self.peek(2).is_some_and(|c| c == '.' || continues_word(c)) {
            self.refuse(self.at, "prohibited Lean token ~m before a word")?;
        }
        let start = self.at;
        self.at += symbol.chars().count();
        self.last = match symbol {
            "(" => {
                self.binders.push(false);
                Last::OpenParen
            }
            ")" => {
                self.binders.pop();
                Last::Other
            }
            ":" if last == Last::BinderName => {
                if let Some(binder) = self.binders.last_mut() { *binder = true; }
                Last::Other
            }
            ":=" if self.binders.last_mut().is_some_and(std::mem::take) => Last::BinderDefault,
            _ if symbol.ends_with('.') => Last::Dot,
            _ => Last::Other,
        };
        match symbol {
            "@[" if self.list == 0 => (self.list, self.attribute) = (1, false),
            "[" if last == Last::Attribute => (self.list, self.attribute) = (1, true),
            _ if symbol.contains('[') && self.list > 0 => self.list += 1,
            _ if symbol.contains(']') => self.list = self.list.saturating_sub(1),
            _ => {}
        }
        if symbol == "#" && self.peek(0).is_some_and(starts_word) {
            let word = self.take(continues_word);
            if !HASHED.contains(&&*word) {
                self.refuse(start, &format!("prohibited Lean token #{word}"))?;
            }
            self.last = Last::Other;
        }
        let Some(braces) = braces else { return Ok(false) };
        if symbol == "}" && *braces == 0 {
            return Ok(true);
        }
        *braces += symbol.matches('{').count();
        *braces -= symbol.matches('}').count();
        Ok(false)
    }

    /// A block comment. In `/--` and `/-!` the third character is part of the
    /// token, so that `/--/` is open.
    fn comment(&mut self) -> Result<(), String> {
        self.at += if matches!(self.peek(2), Some('-' | '!')) { 3 } else { 2 };
        let mut depth = 1;
        while depth > 0 {
            if self.follows("-/") {
                depth -= 1;
                self.at += 2;
            } else if self.follows("/-") {
                depth += 1;
                self.at += 2;
            } else if self.peek(0).is_some() {
                self.at += 1;
            } else {
                return Err(format!("{}: unterminated block comment", self.file.display()));
            }
        }
        Ok(())
    }

    /// `r"..."` or `r#"..."#`, with any number of `#` and no escapes.
    fn raw_string(&mut self) -> Result<bool, String> {
        let start = self.at;
        if self.peek(0) != Some('r') {
            return Ok(false);
        }
        self.at += 1;
        let close = format!("\"{}", self.take(|c| c == '#'));
        if self.peek(0) != Some('"') {
            self.at = start;
            return Ok(false);
        }
        if self.last == Last::Dot {
            // A field `r` and a string, or a raw string.
            self.refuse(start, "a string that can be read in two ways")?;
        }
        self.at += 1;
        while !self.follows(&close) {
            if self.peek(0).is_none() {
                self.refuse(start, "unterminated raw string")?;
            }
            self.at += 1;
        }
        self.at += close.chars().count();
        self.last = Last::Other;
        Ok(true)
    }

    /// Whether the quote `ahead` could begin a character literal that is more
    /// than the end of a name such as `h'`.
    fn literal(&self, ahead: usize) -> bool {
        let word = |i| self.peek(ahead + i).is_some_and(continues_word);
        self.peek(ahead + 1) == Some('\\') || self.peek(ahead + 2) == Some('\'') && (!word(1) || word(3))
    }

    fn character(&mut self) -> Result<(), String> {
        let start = self.at;
        self.at += 1;
        match self.peek(0) {
            Some('\\') => self.escape(false)?,
            Some('\'') | None => {}
            Some(_) => self.at += 1,
        }
        if self.at == start + 1 || self.peek(0) != Some('\'') {
            return self.refuse(start, "a quote that begins no character");
        }
        self.at += 1;
        Ok(())
    }

    fn escape(&mut self, interpolated: bool) -> Result<(), String> {
        let hex = |n: usize| (2..2 + n).all(|i| self.peek(i).is_some_and(|c| c.is_ascii_hexdigit()));
        self.at += match self.peek(1) {
            Some('\\' | '"' | '\'' | 'r' | 'n' | 't') => 2,
            Some('{') if interpolated => 2,
            Some('x') if hex(2) => 4,
            Some('u') if hex(4) => 6,
            Some('\n') | None => return self.refuse(self.at, "unterminated or multiline string"),
            Some(_) => return self.refuse(self.at, "invalid escape in a string"),
        };
        Ok(())
    }

    fn string(&mut self, last: Last) -> Result<(), String> {
        let start = self.at;
        if last == Last::Interpolates {
            return self.quoted(true);
        }
        self.quoted(false)?;
        if last == Last::Bang || self.message {
            let end = std::mem::replace(&mut self.at, start);
            // `\{` is an escape in one reading only.
            self.quoted(true)?;
            if self.at != end {
                return self.refuse(start, "a string that can be read in two ways");
            }
        }
        Ok(())
    }

    /// A string on one line. The terms of an interpolated one are code.
    fn quoted(&mut self, interpolated: bool) -> Result<(), String> {
        let start = self.at;
        self.at += 1;
        loop {
            match self.peek(0) {
                Some('"') => break,
                Some('\\') => self.escape(interpolated)?,
                Some('{') if interpolated => {
                    self.at += 1;
                    let list = std::mem::take(&mut self.list);
                    self.last = Last::Other;
                    self.code(true)?;
                    self.list = list;
                }
                Some('\n') | None => return self.refuse(start, "unterminated or multiline string"),
                Some(_) => self.at += 1,
            }
        }
        self.at += 1;
        self.last = Last::Other;
        Ok(())
    }

    /// An identifier with its dots, a keyword or a quoted name.
    fn word(&mut self) -> Result<bool, String> {
        let begins = |c: Option<char>| c.is_some_and(|c| starts_word(c) || c == '«');
        let name = self.peek(0) == Some('`') && begins(self.peek(1));
        if !name && !begins(self.peek(0)) {
            return Ok(false);
        }
        self.at += usize::from(name);
        let (start, last) = (self.at, self.last);
        loop {
            let from = self.at;
            if self.peek(0) == Some('«') {
                let text = self.take(|c| c != '»');
                if self.peek(0).is_none() {
                    self.refuse(from, "unterminated name")?;
                }
                self.at += 1;
                for part in text.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '\'') {
                    self.allow(from, part, Last::Other)?;
                }
            } else {
                let part = self.take(continues_word);
                self.allow(from, part.split(['!', '?']).next().unwrap_or(""), last)?;
            }
            if self.peek(0) != Some('.') || !begins(self.peek(1)) {
                break;
            }
            self.at += 1;
        }
        let word: String = self.text[start..self.at].iter().filter(|c| !matches!(c, '«' | '»')).collect();
        // An attribute is looked up by its whole name.
        if self.list > 0 && attribute_runs(&word) || word == "sat.solver" {
            self.refuse(start, &format!("prohibited Lean token {word}"))?;
        }
        self.last = match word.as_str() {
            "attribute" if !name => Last::Attribute,
            "module" if last == Last::Start => Last::Start,
            "s!" | "m!" | "f!" if !name && last != Last::Dot => Last::Interpolates,
            _ if word.ends_with('!') => Last::Bang,
            _ if last == Last::OpenParen && !name => Last::BinderName,
            _ => Last::Other,
        };
        Ok(true)
    }

    fn allow(&mut self, at: usize, token: &str, last: Last) -> Result<(), String> {
        self.message |= MESSAGES.contains(&token);
        // The scan assumes the tokens of Init. Past the header it is a name.
        let bare = last == Last::Start && token == "prelude";
        // An operator of the project's own could stand for `+`, and
        // so could an instance of the library that is not in force.
        let operator = matches!(token, "infix" | "infixl" | "infixr" | "prefix" | "postfix");
        let enabled = self.list > 0 && self.attribute && matches!(token, "instance" | "default_instance");
        // These change how the rest of a source is read: they add tokens, or
        // make code of comments (`doc.verso`).
        let reads = token.ends_with("_parser")
            || matches!(token, "binder_predicate" | "declare_simp_like_tactic" | "verso");
        #[cfg(test)]
        if self.policy == Policy::Bounds && matches!(token,
            "def" | "abbrev" | "structure" | "inductive" | "coinductive" | "class" | "instance" | "deriving" | "example"
        ) {
            return self.refuse(at, &format!("prohibited Lean token {token}"));
        }
        // A deriving clause also creates instances.
        let extends = (matches!(self.policy, Policy::Unpinned | Policy::Plain)
            && matches!(token, "instance" | "attribute" | "simproc" | "unif_hint" | "default_instance"))
            || (self.policy == Policy::Plain && token == "deriving");
        // Only the complete default `:= by decide)` is elaborated at the
        // call site. A proof in a definition or a named argument is not.
        let auto = matches!(self.policy, Policy::Optional | Policy::Plain)
            && last == Last::BinderDefault && token == "by" && self.at == at + 2 && self.follows(" decide)");
        let proof = matches!(self.policy, Policy::Semantic | Policy::Optional | Policy::Plain)
            && matches!(token, "theorem" | "lemma" | "by" | "decreasing_by") && !auto;
        if bare || operator || enabled || reads || extends || proof || PROHIBITED.contains(&token) || RUNS.contains(&token) {
            return self.refuse(at, &format!("prohibited Lean token {token}"));
        }
        Ok(())
    }
}

const PROHIBITED: [&str; 39] = [
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "macro_rules",
    "macro",
    "elab",
    "elab_rules",
    "notation",
    "syntax",
    "run_cmd",
    "run_meta",
    "run_elab",
    "by_elab",
    SKIP_KERNEL_TC,
    "ofReduceBool",
    IMPLEMENTED_BY,
    "extern",
    "opaque",
    "csimp",
    "initialize",
    "builtin_initialize",
    "run_tac",
    "command_elab",
    "term_elab",
    "tactic",
    "declare_syntax_cat",
    "syntax_cat",
    "local_macro",
    "delab",
    "app_delab",
    "app_unexpander",
    "formatter",
    "parenthesizer",
    "category_parenthesizer",
    "combinator_formatter",
    "combinator_parenthesizer",
];

/// Commands of Lean 4.36 that run code of the source, there or where the module
/// is imported, or that expand to one that does. `simproc` and its kind run in
/// `simp`. The option `sat.solver` names a program and is refused as well.
const RUNS: [&str; 45] = [
    "simproc",
    "dsimproc",
    "cbv_simproc",
    "simproc_decl",
    "dsimproc_decl",
    "cbv_simproc_decl",
    "simproc_pattern",
    "cbv_simproc_pattern",
    "builtin_simproc",
    "builtin_dsimproc",
    "builtin_cbv_simproc",
    "builtin_simproc_decl",
    "builtin_dsimproc_decl",
    "builtin_cbv_simproc_decl",
    "builtin_simproc_pattern",
    "builtin_cbv_simproc_pattern",
    "declare_uint_simprocs",
    "declare_sint_simprocs",
    "grind_propagator",
    "builtin_grind_propagator",
    "register_option",
    "register_builtin_option",
    "register_simp_attr",
    "register_sym_simp_attr",
    "register_grind_attr",
    "register_label_attr",
    "register_linter_set",
    "register_parser_alias",
    "register_error_explanation",
    "elab_stx_quot",
    "def_eval_config_item",
    "derive_eval_expr_instance_using_meta_eval",
    "set_library_suggestions",
    "postprocess_traces",
    "docs_to_verso",
    "test_extern",
    "idbg",
    "show_panel_widgets",
    "with_panel_widgets",
    "declare_config_elab",
    "declare_config_elab_legacy",
    "declare_command_config_elab",
    "declare_command_config_elab_legacy",
    "declare_core_config_elab",
    "declare_term_config_elab",
];

/// Attributes of Lean 4.36 that evaluate the declaration they are on. Many are
/// ordinary names elsewhere, so only a list of attributes is held to this.
/// `security::attributes_commands_and_symbols_of_lean_are_sorted` has the others.
fn attribute_runs(name: &str) -> bool {
    name.starts_with("builtin_") || name.starts_with("doc_") || name.starts_with("sevalproc")
        || matches!(
            name,
            "init"
                | "simprocAttr"
                | "simprocBuiltinAttr"
                | "cbvSimprocAttr"
                | "cbvSimprocBuiltinAttr"
                | "grindPropagatorBuiltinAttr"
                | "cpass"
                | "code_action_provider"
                | "command_code_action"
                | "hole_code_action"
                | "server_rpc_method"
                | "widget_module"
                | "deferred_doc_check"
                | "doElem_elab"
                | "doElem_control_info"
                | "inductive_elab"
                | "grind_tactic"
                | "sym_simproc"
                | "sym_dsimproc"
                | "sym_discharger"
                | "try_tactic"
                | "try_suggestion"
                | "quot_precheck"
                | "frameproc"
                | "missing_docs_handler"
                | "unused_variables_ignore_fn"
                | "library_suggestions"
                | "package_code_quality_check"
                | "run_parser_attribute_hooks"
                | "run_builtin_parser_attribute_hooks"
        )
}

//! Public diagnostic codes. Keep the original tool output (including
//! reader call paths and snippets) and prefer its more specific fix.
use std::{fmt, fs, path::Path};

pub(super) const STACK_HINT: &str = "Optimizer v2 spills segment values automatically. Check for deep live loop state or excessive precompile arity (at most 14 input words).";

/// For a layout that ran past the limit on its work, which says nothing of
/// what would fit on the stack.
pub(super) const LIMIT_HINT: &str = "The layout search reached the work limit of the compiler. This is not an error in the source. Please report it.";

const TX_UNBOUND: &str = "This is an action and not its value yet. A checked `+`, `-`, `*`, `/` or `%` can revert, and a read asks the storage, so bind each with `←`: `let c ← old + x`, not `let c := old + x`, and then use c. Or bind it in place: `let d ← (← a * b) + c`.";

/// Whether an action stands where its value is expected, as a `Tx U256` for a
/// `U256` does.
fn unbound(text: &str) -> bool {
    let types = || {
        let (found, expected) = text.split_once("has type\n  ")?.1.split_once("\nbut is expected to have type\n  ")?;
        let value = ["Tx ", "View ", "Query ", "May "].iter().find_map(|action| found.strip_prefix(action))?;
        let bare = |s: &str| s.lines().next().unwrap_or_default().trim_matches(['(', ')']).to_owned();
        Some(bare(value) == bare(expected))
    };
    types().unwrap_or(false)
}

/// What Lean prints for the type of a number.
#[derive(Clone, Copy, PartialEq)]
enum Number {
    Signed(u16),
    Unsigned(u16),
    Nat,
}

fn number(text: &str) -> Option<Number> {
    let text = text.trim_matches(['(', ')']);
    let bits = |prefix: &str| text.trim_start_matches("Tarn.").strip_prefix(prefix)?.parse().ok();
    if text == "Nat" { return Some(Number::Nat) }
    bits("IntN ").or_else(|| bits("I")).map(Number::Signed).or_else(|| bits("U").map(Number::Unsigned))
}

/// What to write where a signed word meets a number of another type, or is
/// negated with `-`. The text is Lean's: an operator without an instance, or
/// a comparison whose second side has the wrong type.
fn signed(text: &str, tx: bool) -> Option<&'static str> {
    if ["checked unary minus", "\n  Neg I", "\n  Neg (IntN"].iter().any(|key| text.contains(key)) {
        return Some(if tx {
            "`-x` of a signed word is `← x.neg`, which panics for the least number as Solidity does. A constant below zero is `(.ofInt (-60) : I24)`."
        } else {
            "`-x` of a signed word is `← 0 - x`, which panics for the least number as Solidity does: `let y ← 0 - x`."
        });
    }
    let operator = || ["HAdd ", "HSub ", "HMul ", "HDiv ", "HMod "].iter().find_map(|op| {
        let rest = text.split_once(&format!("instance of type class\n  {op}"))?.1;
        let first = if rest.starts_with('(') { rest.find(')')? + 1 } else { rest.find(' ')? };
        let (a, rest) = rest.split_at(first);
        let rest = rest.trim_start();
        let second = if rest.starts_with('(') { rest.find(')')? + 1 } else { rest.find([' ', '\n'])? };
        Some((number(a)?, number(&rest[..second])?))
    });
    let mismatch = || {
        let (found, expected) = text.split_once("has type\n  ")?.1.split_once("\nbut is expected to have type\n  ")?;
        Some((number(found)?, number(expected.lines().next()?)?))
    };
    Some(match operator().or_else(mismatch)? {
        (Number::Unsigned(n), _) | (_, Number::Unsigned(n)) if n != 256 => {
            "U8 to U248 are types of storage fields and members of structs. A value of one is a U256: write `(x : U256)`, and the width in the signature, as in `@[external \"f(uint128)(uint256)\"]`."
        }
        (Number::Signed(a), Number::Signed(b)) if a != b => if tx {
            "Both sides have one width. Widen the narrower one, which always fits: `let c ← a.toI256 + b`. A narrower type takes a wide number through a check: `let n ← x.toI24`."
        } else {
            "Both sides have one width. Widen the narrower one, which always fits: `let wide : I256 := .ofWord a.val`, and then `let c ← wide + b`."
        },
        (Number::Signed(_), Number::Unsigned(_)) | (Number::Unsigned(_), Number::Signed(_)) => if tx {
            "One side has a sign and the other has none. Turn the U256 into a signed word, which reverts if it does not fit: `let s ← x.toI256`. The other way it is `let u ← s.toU256`."
        } else {
            "One side has a sign and the other has none. Turn the U256 into a signed word once it is known to fit: `require! x.val < 2 ^ 255`, and then `let s : I256 := .ofWord x.val`."
        },
        (Number::Signed(_), Number::Nat) | (Number::Nat, Number::Signed(_)) => "Give the number the type of the other side: `let c ← a + (1 : I256)`.",
        _ => return None,
    })
}

/// What a stateful project refuses, by the text of Lean's error, and what to
/// write instead. A more specific text comes before the one that contains it.
const TX_HINTS: &[(&str, &[&str], &str)] = &[
    ("E019", &["did not finish an equation"], "Give the kernel more work: write `set_option tarn.kernelHeartbeats 2000000` on the line before tx_dispatch. Helpers need no splitting for this."),
    ("E019", &["has type\n  Address\nbut is expected to have type\n  Nat", "has type\n  Nat\nbut is expected to have type\n  Address"], "`caller` returns a word (Nat), and a field or parameter of type address is an Address. Turn the word into one: `owner = Address.ofWord sender`. Where a word is asked for, as in a List Nat, write `owner.val`."),
    ("E019", &["calls itself, and an action cannot"], "A `for` carries each `let mut` from turn to turn."),
    ("E019", &["HAdd U256 Nat", "HSub U256 Nat", "HMul U256 Nat", "HDiv U256 Nat", "HMod U256 Nat", "HAdd Nat U256", "HSub Nat U256", "HMul Nat U256", "HDiv Nat U256", "HMod Nat U256", "Nat Nat (Tx ", "Nat Nat (View ", "Nat Nat (Query "], "Both sides of a checked `+`, `-`, `*`, `/` or `%` are U256. Give a literal its type, and leave .val out: `let c ← old + (1 : U256)`."),
    ("E019", &["HAdd ", "HSub ", "HMul ", "HDiv ", "HMod "], TX_UNBOUND),
    ("E019", &["a cast is to a width", "a cast names a literal width", "a signed word has a literal width"], "Write the width as a number: `x.toI24`, `x.toU160` or `x.toInt 40`."),
    ("E019", &["the text of Error(string)"], "Write the text between quotes: `stringPayload \"not the owner\"`. What a call computes goes into an error!."),
    ("E019", &["Tx primitive @throw", "Tx primitive @Core.req", "a revert has no data"], "A revert has no data, `throw []`, that of an error! or bytes as `returnBytes` takes them. Declare the error with error! and write `if old >= 100 then throw (MyError old)` or `Core.req (old < 100) (MyError old)`."),
    ("E019", &["Tx primitive @View.toTx", "Tx primitive @Query.toTx", "MonadTarn View", "to have type\n  View ", "to have type\n  Query "], "A View reads, computes and returns. A read-only method that also tests, with Core.req or if, is a Query, and one that writes, calls or runs a loop is a Tx."),
    ("E019", &["ambiguous identifier"], "The library has this name too. Give yours another, or write `_root_.<name>` here."),
    ("E019", &[".match_"], "Write the match as if and else on words."),
    ("E019", &["unsupported Tx primitive"], "If this is a helper of another file, write `tx_inline <helper>` before tx_dispatch. If not, no rule reads it: use the storage, call and event actions of Tarn.Tx."),
    ("E019", &["tests two numbers with", "a condition compares words", "no rule for the condition", "unsupported pure helper"], "Write the test in place, and compare two U256, two Address or two Bool: `old < 100`. A test is =, ≠, <, ≤, > or ≥, and !, && and || join tests."),
    ("E019", &["try is unsupported", "no rule for a handler"], "Leave out try and catch, since a revert undoes the whole call. To go on after an external call that failed, use Tx.tryCall."),
    ("E019", &["a loop carries U256"], "Declare each `let mut` that a loop updates as one of these types, with the type written: `let mut any : Bool := false`."),
    ("E019", &["expected a read, got", "expected a state update, got", "unsupported ordered link", "expected a terminal return"], "Write the body in tarn_do, one action to a line: bind each read with `let x ← ..` and end each path in return or throw. What it throws is `[]` or an error of error!, as in `throw (MyError old)`."),
    ("E019", &["expected @[external]"], "Put @[external \"name(types)(results)\"] before each function that tx_dispatch lists."),
    ("E019", &["expected Tx, View or Query with"], "Give the function one parameter for each type of its signature, and the result Tx, View or Query."),
    ("E019", &["unsupported Tx argument"], "The parameter types are uint8 to uint256, int8 to int256, address, bool, bytes32, uint256[], bytes32[], address[], bytes, a tuple of an abi_struct! and an array of such tuples."),
    ("E019", &["a method that returns", "a method returns Unit"], "Return the one value itself: a U256, Address, Bool, Bytes32 or signed word. A U256 can have a narrower type in the signature, uint8 to uint248, and reverts if it does not fit. For several return List Nat, one word for each, and write their types in @[external \"..\"]. A method without results returns Unit."),
    ("E019", &["a constructor takes U256", "expected Address, Bool or U256"], "Use U256, Address or Bool here."),
    ("E019", &["with struct! to keep it in storage", "with abi_struct! to use it here"], "abi_struct! is for arguments, events and errors, and struct! for the values of a mapping. A struct that is both is declared twice, under two names."),
    ("E019", &["has type\n  Nat\nbut is expected to have type\n  At ", "has type\n  At "], "A handle comes from `at`: `let m ← Vault.market.at id`, then `Market.fee.getAt m`. A slot that is a number is no handle, and the handle of one struct is none of another."),
    ("E019", &["inside a Mapping or a Vector, as in", "give a field of struct! the type", "give the struct a field"], "Write `market : Mapping Bytes32 Market` or `markets : Vector Market 8` in storage!. The fields of the struct are words and parts of a word. A mapping, an array or a struct cannot be one."),
    ("E019", &["a Vector has", "the length of a Vector", "an element of a Vector is", "of an array in one slot"], "A vector is a field of storage!, `weights : Vector U256 8` or `markets : Vector Market 8`: a word of more than 16 bytes or a struct of struct!, and its length as a number. Give narrower words a struct with one field, or pack them in one by hand."),
    ("E019", &["the parameters and the answer are those of", "to have it as an answer", "a view method takes no array with"], "A method of interface! is `\"transfer(address,uint256)(bool)\" (to : Address) (amount : U256) : Bool`, with `view` after the signature for a STATICCALL and `Unit` for no answer. Several values are `U256 × Address`, and an array is `(CallArray Item)`. A parameter or an answer may be a CallBytes, a CallArray of Address, U256, Bytes32 or an abi_struct!, or an abi_struct! with such a member. A view takes no array with an Address or a number below 256 bits. Send any other call with `call` or `static`."),
    ("E019", &["an indexed parameter is a word", "an array to write is one of", "expected the name of a type or a CallArray", "a call and an event write no array of"], "A parameter of event! that is not indexed may be a CallBytes, a CallArray of Address, U256, Bytes32 or an abi_struct! of words, or an abi_struct! with such a member, an argument of the method. Log a list that a loop wrote with logBytes and encoded, and an array of structs that have tails as a list of words with their places first."),
    ("E019", &["unsupported storage type", "a byte-aligned U8", "expected Mapping key value", "a key of Mapping is"], "Storage fields are Bool, Address, Bytes32, U8 to U256 and I8 to I256 in steps of eight bits, Mapping from Address, U256, Bytes32 or a signed type to one of these or to a struct of struct!, and Vector T n of words or of structs, which no Mapping holds."),
    ("E019", &["expected Address, Bool, U256, Bytes32", "a member of abi_struct!", "which an error cannot test"], "Use one of these types. An event or an error also takes a struct of `abi_struct!` whose members are words. An error takes no U8 to U248: declare a U256 there."),
    ("E019", &["is no place of one"], "A struct with a list, bytes or a struct in it is a parameter `(order : Order)`, and an array of structs `(orders : Places Order.abi)`, with the tuple of the members of Order in the signature."),
    ("E019", &["is a place in the calldata"], "Read the members that you need, and write those. An event and a call of interface! take the place itself."),
    ("E019", &["Element Tx.Byte"], "A CallBytes is not read by the byte. Test its `.len`, and send it on with `Tx.forward`."),
    ("E019", &["the input of a call is"], "`Tx.forward` writes `bytes` as the last argument, and nothing goes after it. Words go into its list, before the bytes."),
    ("E019", &["a hash takes at most"], "`Core.hashPacked` takes seven parts. `hashBytes` takes any number: write `hashBytes (wordsBytes [a, b])` for whole words and join shorter pieces with `++`, as in `bytesOf 20 owner.val ++ bytesOf 32 id.val`."),
    ("E019", &["LOG data exceeds", "LOG takes at most"], "An event takes seven data words and three indexed fields. Split it."),
    ("E019", &["a reply is read after", "a reply from before"], "Bind the words of a reply before the next external call."),
    ("E019", &["an entry embeds one initcode"], "Create every child of an entry from one initcode."),
    ("E019", &["name the blocks"], "In Statements.lean the list of names after `states` is one of your choice. Without it each block of the code is called after its method."),
    ("E019", &["two parameters are called"], "The ABI and Solidity know a parameter by its name. Give each its own."),
    // The first is that of a large entry, which is checked in stretches, and
    // the last a number of blocks that the witness does not have.
    ("E016", &["Stretch.ok tries witness", "DAG.upper fused.nodes witness", "DAG.upper tidied.nodes witness", "states.length ="], "The generated proof is of another source. Run tarn build."),
    ("E019", &["the reader cannot read"], "Lean's own arithmetic on .val has no opcode. On U256 write `let r ← x % (2 : U256)` in place of x.val % 2, and on words (.val) use wmul, wdiv, wmod, wand, wor, wshl and wshr. A test is a comparison of words."),
];

const TWO_256: &str = "115792089237316195423570985008687907853269984665640564039457584007913129639936";

/// The same for a stateless project, where the text is the reader's own.
const PURE_HINTS: &[(&[&str], &str)] = &[
    (&["marked with `[match_pattern]`"], "An array takes a value with `:=`, and `←` binds what an action answers. Bind it first: `let v ← x + y`, and then `a[i] := v.val`."),
    (&["cannot read Tarn.Domain."], "An array in memory holds words and not U256. Allocate it with `Array.replicate 4 0`, store `x.val`, and make a U256 of what `let v ← a[i]` reads with `Checked.Operand.pack v`."),
    (&["unsupported ABI array operation"], "`Array U256` is a parameter and has no `xs[i]` in a loop. Take a `CallArray U256` and read it with `let x ← xs.get i`."),
    (&["which arm of a match", "Nat.succ _", "remaining term:\n  StdDo.run\n    (match", "StdDo.run\n  (match"], "Lean's own numbers, lists and options are not read where the call decides them. Write a match as `if` and `else`, and compute on U256: `let k ← n % 6`, and then `for i in [0:k.val] do`."),
    (&["Unknown constant `Tarn.U256.of", "Unknown constant `Tarn.Word256.of"], "Make a U256 of a word with `Checked.Operand.pack v`."),
    (&["cannot compile Nat.pow"], "`^` of two Nat has no bound. Write `Tarn.wexp a b` on words, which wraps."),
    (&["unsupported pure helper"], "The reader has no rule for this function. Write what it does with `if`, `for` and the operations of U256, in a helper of your own."),
    (&["unbounded loops are unsupported"], "Write `for i in [0:n] do` with the most turns that it takes, and leave it early with `break`."),
];

/// Whose error it is. Every code has one, and an error without a code can
/// say its own.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Class {
    /// The command line. The exit code is 2, and 1 for all others.
    Usage,
    /// Tarn.toml, the toolchain or the library it names.
    Config,
    /// The Lean source, or a limit of the EVM or of Tarn that it exceeds.
    Source,
    /// A test or profile that the source does not satisfy, or that needs more
    /// gas than a transaction has.
    Workload,
    /// The runtime of a trial answers what the source does not.
    Miscompile,
    /// A trial or a proof failed where it should not.
    Internal,
}

impl fmt::Display for Class {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Usage => "usage error",
            Self::Config => "config error",
            Self::Source => "source error",
            Self::Workload => "workload error",
            Self::Miscompile => "miscompile",
            Self::Internal => "internal error",
        })
    }
}

/// An error that knows its class, whatever words are in it.
#[derive(Debug)]
pub(super) struct Failure {
    class: Class,
    message: String,
}

impl Failure {
    pub(super) fn new(class: Class, message: impl Into<String>) -> Self {
        Self { class, message: message.into() }
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for Failure {}

/// The class of a code, by its three digits.
fn class_of(code: &str) -> Class {
    match code {
        "012" | "013" | "015" | "018" => Class::Config,
        "016" => Class::Internal,
        _ => Class::Source,
    }
}

/// What the command line prints of an error, and its class where one is known.
pub(super) fn report(error: &(dyn std::error::Error + 'static)) -> (String, Option<Class>) {
    let message = error.to_string();
    let (text, class) = match error.downcast_ref::<Failure>() {
        Some(f) if f.class == Class::Config => (render(&message), Some(f.class)),
        // Words of a user's test must not pick a code for these.
        Some(f) => (message, Some(f.class)),
        None => {
            let text = render(&message);
            let class = text.strip_prefix("[E").and_then(|t| t.get(..3)).map(class_of);
            (text, class)
        }
    };
    match class {
        // The help is a page and not a line.
        None | Some(Class::Usage) => (text, class),
        Some(c) => (format!("{c} · {text}"), class),
    }
}

#[derive(Debug)]
struct Diag<'a> {
    code: &'static str,
    location: String,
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
    // The sources of a stateful project are in `formal/`.
    let (dir, path) = path.split_once('/').filter(|(dir, _)| matches!(*dir, "src" | "formal"))?;
    let src = root.join(dir).canonicalize().ok()?;
    let file = src.join(path).canonicalize().ok()?;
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
        matches!(self.code, "E001" | "E007" | "E008" | "E009" | "E017" | "E019")
    }

    fn classify(message: &'a str) -> Option<Self> {
        // A usage names every option, and so words of other errors.
        if message.starts_with("Usage: ") {
            return None;
        }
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
        } else if let Some(hint) = signed(message, false) {
            ("E001", "src/Main.lean", hint)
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
        } else if has(&[crate::PAST_LIMIT]) {
            // Its message counts stack layouts, which the next ones look for.
            ("E008", "src/Main.lean", LIMIT_HINT)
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
                "Try tarn build --runs 0, or opt = \"size\" in Tarn.toml of a stateful project, or split the contract. To measure the code as it is, build with --allow-oversize.",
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
                if has(&[TWO_256]) {
                    "`Word256.ofNat v` divides by 2^256, which is no word. Make a U256 of a word with `Checked.Operand.pack v`."
                } else {
                    "Use word operations and literals in the range 0 through 2^256 - 1."
                },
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
            "[[profile]] weight overflow",
            "has both [[bench]] and [[profile]]",
            "calldata_file",
            "either fn or selector",
            "expected a four-byte selector",
            "value exceeds the revm test sender",
            "exactly one of returns",
            " in Tarn.toml: ",
            "build.frames",
            "max_module_bytes must be",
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
            let known = PURE_HINTS.iter().find(|(keys, _)| has(keys)).map(|(_, hint)| *hint);
            ("E001", "src/Main.lean", known.unwrap_or("Use a supported Tarn.Surface construct and run tarn check to isolate the failing expression."))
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
            ("E016", ".tarn", "Run tarn build, then tarn audit before deployment.")
        } else {
            return None;
        };
        Some(Self {
            code,
            location: at.unwrap_or(context).to_owned(),
            message,
            hint,
        })
    }

    /// The same for a stateful project, whose sources Lean names from formal/.
    /// The first error decides: those below it often follow from it. Many
    /// stand at the command that reads the entry, such as `tx_dispatch`.
    fn classify_tx(message: &'a str) -> Option<Self> {
        let lines = format!("\n{message}");
        let first = lines.split("\nerror: ").skip(1).find_map(|error| {
            let (file, rest) = error.split_once(".lean:")?;
            let mut parts = rest.splitn(3, ':');
            let (line, column, text) = (parts.next()?, parts.next()?, parts.next()?);
            let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
            (digits(line) && digits(column))
                .then(|| (format!("formal/{file}.lean:{line}:{column}"), text))
        });
        if let Some((location, text)) = first {
            if unbound(text) {
                return Some(Self { code: "E019", location, message, hint: TX_UNBOUND });
            }
            if let Some(hint) = signed(text, true) {
                return Some(Self { code: "E019", location, message, hint });
            }
            let known = |keys: &[&str]| keys.iter().any(|key| text.contains(key));
            if let Some((code, _, hint)) = TX_HINTS.iter().find(|(_, keys, _)| known(keys)) {
                return Some(Self { code, location, message, hint });
            }
        }
        // A code that is not split is over the limit first, whatever else is said.
        let size = message.split_once(super::facets::NO_SPLIT).and_then(|(size, _)| Self::classify(size));
        let mut other = size.map(|size| Self { message, ..size }).or_else(|| Self::classify(message))?;
        if other.location.starts_with("src") {
            other.location = other.location.replacen("src", "formal", 1);
        }
        Some(other)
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
        if !header.contains(&self.location) {
            write!(f, "{} — ", self.location)?;
        }
        write!(f, "{}", self.message.trim_end())?;
        if !self.message.contains("How to fix:") {
            write!(f, "\n  Hint: {}", self.hint)?;
        }
        Ok(())
    }
}

/// Keeps what `tx` has rendered.
pub(super) fn render(message: &str) -> String {
    if message.starts_with("[E") {
        return message.to_owned();
    }
    render_at(Path::new(".."), message)
}

/// An error of a stateful project, with its hint.
pub(super) fn tx(error: Box<dyn std::error::Error>) -> Box<dyn std::error::Error> {
    if error.is::<Failure>() {
        return error;
    }
    let message = error.to_string();
    match Diag::classify_tx(&message) {
        Some(d) => match at_dispatch(Path::new(".."), &d.location).filter(|l| l.starts_with("tx_") || !d.hint.contains("tx_dispatch")) {
            Some(line) => format!("{d}\n  {line}").into(),
            None => match snippet(Path::new(".."), &d.location).filter(|code| !code.is_empty()) {
                Some(code) => format!("{d}\n  {} | {code}", d.location).into(),
                None => d.to_string().into(),
            },
        },
        None => error,
    }
}

/// What the place `at` in a list of `tx_dispatch` says. The library puts an
/// error at the method that has it, and one of the whole table at column 0.
fn at_dispatch(root: &Path, at: &str) -> Option<String> {
    let (file, rest) = at.split_once(".lean:")?;
    let mut place = rest.split(':').map_while(|s| s.parse::<usize>().ok());
    let (row, column) = (place.next()?.checked_sub(1)?, place.next()?);
    let source = fs::read_to_string(root.join(format!("{file}.lean"))).ok()?;
    let lines: Vec<_> = source.lines().collect();
    // The list can go on below the line of the command.
    let command = lines.get(..=row)?.iter().rposition(|l| l.starts_with("tx_dispatch "))?;
    if lines[command + 1..=row].iter().any(|l| !l.starts_with(' ')) {
        return None;
    }
    if (row, column) == (command, 0) {
        return Some("The line is that of tx_dispatch, which reads every method. Take methods out of its list to find the one at fault.".into());
    }
    let name: String = lines[row].chars().skip(column).take_while(|c| !c.is_whitespace() && !",]".contains(*c)).collect();
    Some(format!("tx_dispatch reads `{name}` here, with the helpers it uses."))
}

/// `message` with its place in the source, by the spans of the build in `dir`.
fn in_build(p: &super::Project, dir: &str, message: &str) -> Option<String> {
    let site = super::spans::saved(p, dir, message)?;
    Some(format!("{site} in {}: {message}", p.entry))
}

/// An error about the layout in `dir`, located before the layout is gone.
pub(super) fn placed(p: &super::Project, dir: &Path, error: Box<dyn std::error::Error>) -> Box<dyn std::error::Error> {
    let message = error.to_string();
    let open = Diag::classify(&message).is_some_and(|d| d.wants_source() && !d.location.contains(':'));
    match dir.to_str().filter(|_| open && !error.is::<Failure>() && !error.is::<super::Unfinished>()).and_then(|dir| in_build(p, dir, &message)) {
        Some(located) => located.into(),
        None => error,
    }
}

// Most errors already have a more precise site from the reader or graph.
// For refusals outside layout (including size checks), consult the matching
// published runtime, then the current export's declaration positions.
pub(super) fn locate(
    p: &super::Project,
    cmd: &str,
    error: Box<dyn std::error::Error>,
) -> Box<dyn std::error::Error> {
    let error = super::optimize::surface(error);
    if error.is::<Failure>() {
        return error;
    }
    let message = error.to_string();
    if refused(&message) {
        if let Some(places) = p.blame() {
            let (at, name) = &places[0];
            let calls: String = places[1..].iter().map(|(at, name)| format!("\n  called at {at} in {name}")).collect();
            return format!("{at} in {name}: {}{calls}", reason(&message)).into();
        }
    }
    if !Diag::classify(&message).is_some_and(|d| d.wants_source() && !d.location.contains(':')) {
        return elaborated(&message).map_or(error, Into::into);
    }
    let dir = if cmd == "test" { "test" } else { "out" };
    if let Some(located) = in_build(p, dir, &message) {
        return located.into();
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

/// Whether the reader refuses the source and names no expression of it.
fn refused(message: &str) -> bool {
    let named = message.lines().any(|line| source_location(line).is_some_and(|at| line.contains(&format!("{at} in "))));
    !named && ["While reading ", "the reader cannot", "tarn_do: ", "unsupported ABI array operation"].iter().any(|key| message.contains(key))
}

/// Whether a line is of Lake and says nothing of the source.
fn of_lake(line: &str) -> bool {
    line.starts_with('"')
        || line.contains(" has an error of its own above")
        || ["✖", "✔", "ℹ", "⚠", "trace: ", "Some required targets", "- DryRun", "- Export", "error: build failed"].iter().any(|key| line.starts_with(key))
}

/// What the reader says, without the lines of Lake around it and without its
/// places, which are of the module that Tarn writes.
fn reason(message: &str) -> String {
    let mut kept = Vec::new();
    for line in message.lines().filter(|line| !of_lake(line) && !line.starts_with("warning: ")) {
        let text = line.strip_prefix("error: ").and_then(|l| l.split_once(".lean:")).and_then(|(_, l)| l.splitn(3, ':').nth(2));
        let text = text.map_or(line, str::trim_start);
        if !(text.starts_with("While reading ") && text.contains(" at DryRun.lean:")) {
            kept.push(text);
        }
    }
    kept.join("\n").trim().to_owned()
}

/// Lean's own errors of the source, which name their places, or the message
/// as it is where there is none.
fn elaborated(message: &str) -> Option<String> {
    let kept: Vec<_> = message.lines().filter(|line| !of_lake(line)).collect();
    let first = kept.iter().position(|line| line.starts_with("error: src/"))?;
    let text = kept[first..].join("\n");
    Some(text.trim_start_matches("error: ").trim_end().to_owned())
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
        if let Some(code) = snippet(root, &d.location) {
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
    fn a_refusal_without_a_place_is_the_readers_to_find() {
        // Arrange
        let entry = "While reading f.entry at DryRun.lean:39:0\nthe reader cannot read Tarn.Domain.uint: it is no number";
        let lake = "\"lake\" \"build\" \"+DryRun\" failed\n✖ [109/110] Building DryRun (1.0s)\ntrace: .> LEAN_PATH=/x lean\nerror: DryRun.lean:37:0: unsupported ABI array operation. Use size\nSome required targets logged failures:\n- DryRun\nerror: build failed";
        let placed = "src/Main.lean:4:2 in f: While reading f\nthe reader cannot read this";
        let own = "\"lake\" \"build\" \"+DryRun\" failed\n✖ [109/110] Building DryRun (1.0s)\nerror: src/Main.lean:9:4: Invalid pattern\n  a\nerror: DryRun.lean:27:0: f has an error of its own above: the contract is not read\nerror: build failed";

        // Act and assert
        assert!(refused(entry) && refused(lake) && !refused(placed) && !refused(own) && !refused("out of memory"));
        assert_eq!(reason(entry), "the reader cannot read Tarn.Domain.uint: it is no number");
        assert_eq!(reason(lake), "unsupported ABI array operation. Use size");
        assert_eq!(elaborated(own).unwrap(), "src/Main.lean:9:4: Invalid pattern\n  a");
        assert_eq!(elaborated(lake), None);
    }

    #[test]
    fn pure_hints_match_texts_of_the_library() {
        for (text, part) in [
            ("src/A.lean:1:2: Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`", "a[i] := v.val"),
            ("the reader cannot read Tarn.Domain.uint: it is not a number", "Array.replicate 4 0"),
            ("src/A.lean:1:2: unsupported ABI array operation. Use size", "CallArray U256"),
            ("the reader cannot read _: which arm of a match it takes is not known", "`if` and `else`"),
            ("the reader cannot read Nat.succ _: it is not a number", "`if` and `else`"),
            ("While reading f, the reader cannot compile Nat.pow on runtime values", "Tarn.wexp"),
            ("src/A.lean:1:2 in f: tarn_do: unsupported pure helper 'Nat.gcd'", "a helper of your own"),
            ("src/A.lean:1:2: Tarn: unbounded loops are unsupported", "for i in [0:n] do"),
            (&format!("the reader cannot read the number {TWO_256}: a word is below 2^256"), "Checked.Operand.pack"),
        ] {
            let d = Diag::classify(text).unwrap();
            assert!(d.hint.contains(part), "{text}: {}", d.hint);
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
        let limit = format!("no deployable layout (EIP-170 limit 24576 B)\n{} 7 stack layouts and 3 sums of bounds", crate::PAST_LIMIT);
        let d = Diag::classify(&limit).unwrap();
        assert_eq!((d.code, d.hint), ("E008", LIMIT_HINT));
        assert!(Diag::classify("Usage: tarn").is_none());
        for usage in [super::super::cli::HELP, super::super::cli::help("build").unwrap()] {
            assert_eq!(render(usage), usage);
        }
    }

    #[test]
    fn every_error_with_a_code_or_a_class_says_whose_it_is() {
        // Arrange: what a user's test is called must not pick a code.
        let typed = |class, text: &str| -> Box<dyn std::error::Error> { Failure::new(class, text).into() };
        let cases: [(Box<dyn std::error::Error>, &str, Option<Class>); 9] = [
            (typed(Class::Usage, super::super::cli::HELP), "Usage: tarn <command>", Some(Class::Usage)),
            (typed(Class::Config, "unknown ABI function f"), "config error · [E002]", Some(Class::Config)),
            ("a: returns in Tarn.toml: bad digit".into(), "config error · [E012]", Some(Class::Config)),
            ("build.frames: unknown definition f".into(), "config error · [E012]", Some(Class::Config)),
            ("exceeds EIP-170".into(), "source error · [E009]", Some(Class::Source)),
            (typed(Class::Workload, "test 'EIP-170' differs"), "workload error · test", Some(Class::Workload)),
            (typed(Class::Miscompile, "test 'EIP-170' differs"), "miscompile · test", Some(Class::Miscompile)),
            (typed(Class::Internal, "timeout"), "internal error · timeout", Some(Class::Internal)),
            ("3 failed".into(), "3 failed", None),
        ];

        for (error, text, class) in cases {
            // Act
            let (shown, found) = report(&*error);

            // Assert
            assert!(shown.starts_with(text), "{shown}");
            assert_eq!(found, class, "{shown}");
        }
    }

    /// What Lake prints around the errors of a Main.lean.
    fn failed(errors: &str) -> String {
        format!("\"lake\" \"build\" \"+Main\" failed\n✖ Building Main\n{errors}\nerror: Main.lean:16:0: cannot evaluate code because 'dispatch.specialized.ap' contains errors\nerror: build failed")
    }

    #[test]
    fn tx_errors_name_what_to_write() {
        for (error, hint) in [
            ("unsupported Tx primitive h", "tx_inline"),
            ("Lean's kernel did not finish an equation in 200 million heartbeats (`set_option tarn.kernelHeartbeats`). Try splitting the function into smaller `internal` helpers.", "set_option tarn.kernelHeartbeats 2000000"),
            ("unsupported Tx primitive @throw", "then throw (MyError old)`"),
            ("a revert has no data, that of an error! or bytes", "then throw (MyError old)`"),
            ("failed to synthesize instance of type class\n  HAdd U256 Nat (Tx U256)", "old + (1 : U256)"),
            ("failed to synthesize instance of type class\n  HSub U256 Nat (Tx U256)", "old + (1 : U256)"),
            ("failed to synthesize instance of type class\n  HAdd Nat Nat (Tx U256)", "leave .val out"),
            ("failed to synthesize instance of type class\n  HMul U256 Nat (Tx U256)", "old + (1 : U256)"),
            ("failed to synthesize instance of type class\n  HDiv U256 Nat U256", "old + (1 : U256)"),
            ("failed to synthesize instance of type class\n  HMul (View U256) (View U256) ?m.4", "bind each with `←`"),
            ("failed to synthesize instance of type class\n  HAdd U256 (May U256) ?m.10", "bind each with `←`"),
            ("Type mismatch\n  old / 3\nhas type\n  May U256\nbut is expected to have type\n  U256", "bind each with `←`"),
            ("Type mismatch\n  owner\nhas type\n  Address\nbut is expected to have type\n  Nat", "`owner = Address.ofWord sender`"),
            ("Type mismatch\n  sender\nhas type\n  Nat\nbut is expected to have type\n  Address", "`owner = Address.ofWord sender`"),
            ("Application type mismatch: The argument\n  sender\nhas type\n  Nat\nbut is expected to have type\n  Address\nin the application\n  Seen.emit sender", "`owner = Address.ofWord sender`"),
            ("failed to synthesize instance of type class\n  HAdd (May U256) U256 ?m.8", "`let d ← (← a * b) + c`"),
            ("up (this file:9) calls itself, and an action cannot. Write it as a loop: `for i in [0:n] do`.", "each `let mut`"),
            ("failed to synthesize instance of type class\n  HAdd (View U256) U256 (Tx U256)", "bind each with `←`"),
            ("Type mismatch\n  old + x\nhas type\n  Tx U256\nbut is expected to have type\n  U256", "bind each with `←`"),
            ("Application type mismatch: The argument\n  c\nhas type\n  Tx (List Nat)\nbut is expected to have type\n  List Nat\nin the application\n  f c", "bind each with `←`"),
            ("the reader cannot read _ =\n  _: a `do` function tests two numbers with `<`, `≤`, `>`, `≥`, `=` or `≠`", "compare two U256"),
            ("unsupported Tx primitive @View.toTx", "is a Query"),
            ("Type mismatch\n  xs.item i\nhas type\n  Tx U256\nbut is expected to have type\n  View ?m.3", "runs a loop is a Tx"),
            ("a cast is to a width of 8, 16, .. or 256 bits, not 20", "`x.toI24`"),
            ("the text of Error(string) is a literal, not toString x", "between quotes"),
            ("a method that returns Unit has the results (), not (uint256)", "returns Unit"),
            ("ambiguous identifier ``times`, possible interpretations: [Tarn.times, times]", "_root_."),
            ("unsupported Tx primitive m.match_1", "if and else"),
            ("no rule for the condition Weird x", "compare two U256"),
            ("a condition compares words, or joins such tests with `!`, `||` and `&&`, not big x", "compare two U256"),
            ("tarn_do: 'big' → 'Tarn.U256' uses unsupported pure helper 'Tarn.Domain.uint'", "compare two U256"),
            ("a loop carries U256, Address, Bool, Bytes32 and signed values, not List Nat", "let mut any : Bool"),
            ("expected a read, got f x", "one action to a line"),
            ("expected a state update, got f x", "one action to a line"),
            ("Tarn: try is unsupported, reverts must propagate", "Tx.tryCall"),
            ("the reader cannot read _: which arm of a match it takes is not known as the function is read", "let r ← x % (2 : U256)"),
            ("two parameters are called to", "Give each its own"),
            ("declare MarketParams with struct! to keep it in storage: abi_struct! is for arguments, events and errors", "declared twice"),
            ("declare Market with abi_struct! to use it here: struct! is for storage", "declared twice"),
            ("declare the struct Market inside a Mapping or a Vector, as in Mapping Bytes32 Market", "in storage!"),
            ("has type\n  Nat\nbut is expected to have type\n  At Market", "comes from `at`"),
            ("has type\n  At Position\nbut is expected to have type\n  At Market", "comes from `at`"),
            ("Solidity puts several uint128 of an array in one slot, which Vector does not. A struct! with this field has a slot for each", "a struct with one field"),
            ("give a field of struct! the type Bool, Address, Bytes32, U8 through U256 or I8 through I256, not mapping(address=>uint256)", "words and parts of a word"),
            ("the parameters and the answer are those of f(address)(bool), not of f(address)", "A method of interface!"),
            ("declare Market with abi_struct! to have it as an answer: struct! is for storage", "A method of interface!"),
            ("a view method takes no array with an address or a narrow number: a Query has no loop to test them", "A view takes no array with an Address"),
            ("an array to write is one of Address, U256, Bytes32 or an abi_struct!", "logBytes and encoded"),
            ("a call and an event write no array of (address,bytes), whose elements have tails. Write it with `encoded`", "their places first"),
            ("Order is a place in the calldata, which an error does not write", "take the place itself"),
            ("expected @[external]", "name(types)(results)"),
            ("unsupported Tx argument string", "address[]"),
            ("failed to synthesize instance of type class\n  Element Tx.Byte", "Tx.forward"),
            ("expected Address, Bool, U256, Bytes32 or I8 through I256", "An error takes no U8"),
            ("the input of a call is wordsBytes, callData, what Tx.forward gives or all of calldata, not input ++ wordsBytes [1]", "the last argument"),
        ] {
            let message = failed(&format!("error: Main.lean:16:0: {error}"));
            let d = Diag::classify_tx(&message).unwrap();
            assert_eq!((d.code, d.location.as_str()), ("E019", "formal/Main.lean:16:0"), "{error}");
            assert!(d.hint.contains(hint), "{error}: {}", d.hint);
            let shown = d.to_string();
            assert!(shown.starts_with("[E019] formal/Main.lean:16:0") && shown.contains(error), "{shown}");
            assert_eq!(render(&shown), shown);
        }
    }

    #[test]
    fn signed_arithmetic_says_what_to_write() {
        // Arrange: the texts of Lean, and what each kind of project is told.
        let class = "failed to synthesize instance of type class\n  ";
        let cases = [
            ("Tarn: checked unary minus requires an explicit bind, use ← Checked.Arithmetic.sub 0 x".to_owned(), "`← x.neg`", "`← 0 - x`"),
            (format!("{class}Neg I24"), "`← x.neg`", "`← 0 - x`"),
            (format!("{class}Neg (IntN 24)"), "`← x.neg`", "`← 0 - x`"),
            (format!("{class}HAdd I24 I256 ?m.5"), "a.toI256 + b", ".ofWord a.val"),
            (format!("{class}HMul I256 (IntN 24) ?m.7"), "a.toI256 + b", ".ofWord a.val"),
            ("Type mismatch\n  b\nhas type\n  I256\nbut is expected to have type\n  I24".to_owned(), "a.toI256 + b", ".ofWord a.val"),
            (format!("{class}HSub I256 U256 ?m.5"), "`let s ← x.toI256`", "require! x.val < 2 ^ 255"),
            (format!("{class}HSub I24 Nat (Query ?m.2)"), "(1 : I256)", "(1 : I256)"),
            (format!("{class}HAdd U128 U256 ?m.5"), "write `(x : U256)`", "write `(x : U256)`"),
        ];
        for (error, stateful, stateless) in cases {
            // Act
            let (own, other) = (format!("error: Main.lean:7:10: {error}\n"), format!("error: src/Main.lean:5:10: {error}\n"));
            let (tx, pure) = (Diag::classify_tx(&own).unwrap(), Diag::classify(&other).unwrap());

            // Assert
            assert_eq!((tx.code, tx.location.as_str()), ("E019", "formal/Main.lean:7:10"), "{error}");
            assert_eq!((pure.code, pure.location.as_str()), ("E001", "src/Main.lean:5:10"), "{error}");
            assert!(tx.hint.contains(stateful), "{error}: {}", tx.hint);
            assert!(pure.hint.contains(stateless), "{error}: {}", pure.hint);
        }
        // Two of one type wait to be bound, and one type is no mistake of width.
        for other in ["HAdd U256 U256 ?m.5", "HAdd I24 I24 (Tx U256)", "HAdd Address U256 ?m.5", "Neg Address"] {
            assert!(signed(&format!("{class}{other}"), true).is_none(), "{other}");
        }
    }

    #[test]
    fn the_first_tx_error_decides() {
        let helper = concat!("error: Main.lean:16:0: unsupported Tx primitive sor", "ryAx");
        let own = failed(&format!("error: Main.lean:10:9: Unknown identifier `y`\n{helper}"));
        assert!(Diag::classify_tx(&own).is_none());
        let try_ = failed(&format!("error: Main.lean:10:2: Tarn: try is unsupported, reverts must propagate\n{helper}"));
        let d = Diag::classify_tx(&try_).unwrap();
        assert_eq!(d.location, "formal/Main.lean:10:2");

        let blocks = "error: Statements.lean:17:48: dispatch has 3 blocks to name and 2 names. Leave the list out, or name the blocks: one for each method in the order of the table, and one more for each way to go on after a call";
        assert!(Diag::classify_tx(blocks).unwrap().hint.contains("after its method"));
        // `tx_segments` checks `tidied` where there is one, and a large entry
        // in stretches.
        for check in ["DAG.upper fused.nodes witness", "DAG.upper tidied.nodes witness", "DAG.Stretch.ok tries witness DAG.Stretch.rewrite 0 512",
            "fused.body.methods.length = 3 ∧ states.length = 3"] {
            let stale = format!("error: Statements.lean:17:0: Tactic `decide` proved that the proposition\n  {check} = true\nis false");
            let d = Diag::classify_tx(&stale).unwrap();
            assert!(d.code == "E016" && d.hint.contains("Run tarn build"), "{d:?}");
        }
        // One action for another is no value that waits to be bound.
        let other = "error: Main.lean:9:2: Type mismatch\n  c\nhas type\n  Tx U256\nbut is expected to have type\n  Tx (List Nat)";
        assert!(Diag::classify_tx(other).is_none());

        // A stateless project keeps its codes.
        let reader = "error: src/Main.lean:3:0: the reader cannot read f";
        assert_eq!(Diag::classify(reader).unwrap().code, "E001");
        let oversize = Diag::classify_tx("the runtime has 24577 B and exceeds EIP-170 (24576 B)").unwrap().to_string();
        assert!(oversize.starts_with("[E009] formal/Main.lean"), "{oversize}");
        assert!(oversize.contains("opt = \"size\"") && oversize.contains("--allow-oversize"), "{oversize}");
        let unsplit = crate::project::facets::no_split(24577, 24576, "asked for Facet0: no stack arrangement");
        let unsplit = Diag::classify_tx(&unsplit).unwrap().to_string();
        assert!(unsplit.starts_with("[E009]") && unsplit.contains("--allow-oversize") && unsplit.contains("no stack arrangement"), "{unsplit}");
    }

    #[test]
    fn an_error_at_the_dispatch_says_how_to_go_on() {
        let tmp = tempfile::tempdir().unwrap();
        fs::create_dir(tmp.path().join("formal")).unwrap();
        fs::write(tmp.path().join("formal/Main.lean"), "def m := 0\ntx_dispatch dispatch [m,\n  pay]\ndef n := 0\n").unwrap();
        for (at, expected) in [("2:0", "every method"), ("2:22", "reads `m` here"), ("3:2", "reads `pay` here")] {
            let said = at_dispatch(tmp.path(), &format!("formal/Main.lean:{at}")).unwrap();
            assert!(said.contains(expected), "{said}");
        }
        for at in ["formal/Main.lean:1:4", "formal/Main.lean:4:0", "formal/Main.lean:9:0", "Tarn.toml"] {
            assert_eq!(at_dispatch(tmp.path(), at), None, "{at}");
        }
    }

    /// The library is not told of the hints, so a reworded error would lose
    /// its own without a word.
    #[test]
    fn tx_hints_match_texts_of_the_library() {
        fn read(dir: &Path, out: &mut String) {
            for entry in fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    read(&path, out);
                } else if path.extension().is_some_and(|e| e == "lean") {
                    out.push_str(&fs::read_to_string(path).unwrap());
                }
            }
        }
        let mut library = String::new();
        read(&Path::new(env!("CARGO_MANIFEST_DIR")).join("formal/Tarn"), &mut library);
        // Names that Lean prints in place of a hole of the text.
        let printed = ["Tx primitive @", "Neg ", "Element Tx", "HAdd ", "HSub ", "HMul ", "HDiv ", "HMod ", "Nat Nat (", "Stretch.ok", "MonadTarn View", "to have type", "has type\n", "ambiguous identifier", ".match_", "states.length", "DAG.upper"];
        for key in TX_HINTS.iter().flat_map(|(_, keys, _)| *keys) {
            assert!(printed.iter().any(|p| key.starts_with(p)) || library.contains(key), "{key}");
        }
    }
}

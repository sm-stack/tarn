//! A code made ready for a Solidity project: the init code that deploys it,
//! a Solidity file with an interface, the address, the code's hash and a
//! check of it, and a forge test and script of those, which need no library
//! of forge's. Text from what it is given: the hash and the address come
//! from `evmrun deploy`, since nothing here computes Keccak-256, and no
//! theorem is about anything this writes.

use std::collections::BTreeSet;

/// The most bytes a contract's code may have (EIP-170).
pub const CODE_LIMIT: usize = 24_576;

/// The bytes that EVM.mark appends to a facet.
pub const FACET_STUB: usize = 12;

/// Deployment ceiling, including the smaller one used by split tests.
pub fn facet_limit() -> usize {
    let given = std::env::var("TARN_SPLIT_LIMIT").ok().and_then(|n| n.parse().ok());
    given.map_or(CODE_LIMIT, |n: usize| n.min(CODE_LIMIT))
}

/// The init code of `runtime`: ten bytes that return what follows them.
/// PUSH2 length, DUP1, PUSH1 10, PUSH0, CODECOPY, PUSH0, RETURN.
pub fn init_code(runtime: &[u8]) -> Result<Vec<u8>, String> {
    if runtime.len() > CODE_LIMIT {
        return Err(format!("the code is {} bytes, and a contract may have {CODE_LIMIT}", runtime.len()));
    }
    let length = runtime.len();
    let mut init = vec![0x61, (length >> 8) as u8, length as u8, 0x80, 0x60, 0x0a, 0x5f, 0x39, 0x5f, 0xf3];
    init.extend_from_slice(runtime);
    Ok(init)
}

/// A type of the ABI: a word's worth, or an array of a type, of a fixed
/// length or of any.
#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    Tuple(Vec<Param>),
    Word(String),
    /// `bytes` and `string`.
    Bytes(String),
    Array(Box<Type>, Option<usize>),
}

impl Type {
    fn parse(text: &str) -> Result<Type, String> {
        if let Some(inner) = text.strip_suffix(']') {
            let (element, length) = inner.rsplit_once('[').ok_or(format!("`{text}` closes a bracket it does not open"))?;
            let length = match length {
                "" => None,
                digits => Some(digits.parse::<usize>().ok().filter(|&n| n > 0).ok_or(format!("`{text}`: an array of `{digits}`"))?),
            };
            return Ok(Type::Array(Box::new(Type::parse(element)?), length));
        }
        if let Some(inner) = text.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
            let fields = params(inner, "field")?;
            if fields.is_empty() { return Err("empty tuple".into()); }
            return Ok(Type::Tuple(fields));
        }
        let sized = |prefix: &str, ok: &dyn Fn(usize) -> bool| {
            text.strip_prefix(prefix).and_then(|n| n.parse::<usize>().ok()).is_some_and(|n| ok(n) && text == format!("{prefix}{n}"))
        };
        if text == "bytes" || text == "string" {
            Ok(Type::Bytes(text.into()))
        } else if text == "address" || text == "bool" || sized("uint", &|n| n % 8 == 0 && (8..=256).contains(&n))
            || sized("int", &|n| n % 8 == 0 && (8..=256).contains(&n))
            || sized("bytes", &|n| (1..=32).contains(&n))
        {
            Ok(Type::Word(text.into()))
        } else {
            Err(format!("`{text}` is no type of the ABI as a signature writes it (`uint256`, not `uint`)"))
        }
    }

    /// Whether the head holds an offset to it and not the value itself.
    pub fn dynamic(&self) -> bool {
        match self {
            Type::Tuple(ps) => ps.iter().any(|p| p.ty.dynamic()),
            Type::Word(_) => false,
            Type::Bytes(_) => true,
            Type::Array(element, length) => length.is_none() || element.dynamic(),
        }
    }

    /// The words it takes of the head.
    pub fn head_words(&self) -> usize {
        match self {
            Type::Tuple(ps) if !self.dynamic() => ps.iter().map(|p| p.ty.head_words()).sum(),
            Type::Array(element, Some(length)) if !self.dynamic() => length * element.head_words(),
            _ => 1,
        }
    }

    pub fn text(&self) -> String {
        match self {
            Type::Tuple(ps) => format!("({})", ps.iter().map(|p| p.ty.text()).collect::<Vec<_>>().join(",")),
            Type::Word(name) | Type::Bytes(name) => name.clone(),
            Type::Array(element, None) => format!("{}[]", element.text()),
            Type::Array(element, Some(length)) => format!("{}[{length}]", element.text()),
        }
    }

    /// As Solidity declares a parameter of it: a value type alone, anything
    /// else with where it lies.
    pub fn declared(&self, place: &str) -> String {
        match self {
            Type::Word(name) => name.clone(),
            _ => format!("{} {place}", self.text()),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub ty: Type,
    pub name: String,
}

/// `name(type [name], ...)(type [name], ...)`: a function, what it takes and
/// what it returns.
#[derive(Debug, PartialEq)]
pub struct Signature {
    pub name: String,
    pub inputs: Vec<Param>,
    pub outputs: Vec<Param>,
}

fn identifier(text: &str) -> bool {
    text.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_') && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn boundary(s: &str, delimiter: impl Fn(char) -> bool) -> Result<usize, String> {
    let mut depth = 0;
    for (i, c) in s.char_indices() {
        if depth == 0 && delimiter(c) { return Ok(i); }
        match c {
            '(' => depth += 1,
            ')' if depth == 0 => return Err("unexpected ')'".into()),
            ')' => depth -= 1,
            _ => {}
        }
    }
    if depth != 0 { return Err("missing ')'".into()); }
    Ok(s.len())
}

fn params(list: &str, unnamed: &str) -> Result<Vec<Param>, String> {
    let list = list.trim();
    if list.is_empty() {
        return Ok(vec![]);
    }
    let mut rest = list;
    let mut result = Vec::new();
    loop {
        let end = boundary(rest, |c| c == ',')?;
        let one = rest[..end].trim();
        let split = boundary(one, char::is_whitespace)?;
        let ty = Type::parse(&one[..split])?;
        let name = one[split..].trim();
        let name = if name.is_empty() { format!("{unnamed}{}", result.len()) } else { name.into() };
        if !identifier(&name) { return Err(format!("`{one}` is not a type and a name")); }
        result.push(Param { ty, name });
        if end == rest.len() { return Ok(result); }
        rest = &rest[end+1..];
    }
}

impl Signature {
    pub fn parse(text: &str) -> Result<Signature, String> {
        let shape = || format!("`{text}` is not `name(types)(types)`");
        let (name, rest) = text.split_once('(').ok_or_else(shape)?;
        let end = boundary(rest, |c| c == ')')?;
        let inputs = &rest[..end];
        let rest = rest.get(end+1..).ok_or_else(shape)?;
        let outputs = match rest.trim() {
            "" => "",
            rest => rest.strip_prefix('(').and_then(|rest| rest.strip_suffix(')')).ok_or_else(shape)?,
        };
        if !identifier(name.trim()) {
            return Err(shape());
        }
        Ok(Signature { name: name.trim().into(), inputs: params(inputs, "a")?, outputs: params(outputs, "r")? })
    }

    /// The words of the head: what lies from offset 4 of a call's data
    /// before any array's own data.
    pub fn head_words(&self) -> usize {
        self.inputs.iter().map(|p| p.ty.head_words()).sum()
    }
}

/// The offsets of the calldata words a kernel of words reads at a literal
/// offset, and the number of words it returns: `W <offset>` and the last
/// `O ...` among the lines of one function (`functions` below) of the file
/// `tarn lean` writes beside a code.
pub fn reads(kernel: &str) -> (BTreeSet<usize>, Option<usize>) {
    let mut offsets = BTreeSet::new();
    let mut returned = None;
    for line in kernel.lines() {
        let mut words = line.split_whitespace();
        match words.next() {
            Some("W") => offsets.extend(words.next().and_then(|n| n.parse::<usize>().ok())),
            Some("O") => returned = Some(words.count()),
            _ => {}
        }
    }
    (offsets, returned)
}

/// Whether the signature's head is the words the kernel takes from the call:
/// it reads every word of the head, at the ABI's offsets, and a word past
/// the head only where an argument has data there.
pub fn head_agrees(signature: &Signature, kernel: &str) -> Result<(), String> {
    let (offsets, returned) = reads(kernel);
    let head = signature.head_words();
    let end = 4 + 32 * head;
    let inside: Vec<usize> = offsets.iter().copied().filter(|&at| at < end).collect();
    let expected: Vec<usize> = (0..head).map(|i| 4 + 32 * i).collect();
    let show = |offsets: &[usize]| offsets.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
    if inside != expected {
        return Err(format!(
            "the signature's head is {head} words, at offsets {}, and of those the kernel reads {}: at {}",
            show(&expected),
            inside.len(),
            show(&inside)
        ));
    }
    let beyond: Vec<usize> = offsets.iter().copied().filter(|&at| at >= end).collect();
    if !beyond.is_empty() && !signature.inputs.iter().any(|p| p.ty.dynamic()) {
        return Err(format!(
            "the signature's head is {head} words and no argument has data after it, and the kernel reads {} more: at {}",
            beyond.len(),
            show(&beyond)
        ));
    }
    let answer: usize = signature.outputs.iter().map(|p| p.ty.head_words()).sum();
    if let Some(returned) = returned.filter(|&n| n != answer && !signature.outputs.iter().any(|p| p.ty.dynamic())) {
        return Err(format!("the signature returns {answer} words and the kernel {returned}"));
    }
    Ok(())
}

/// The kernels of words in the file beside a code, one for each function:
/// a contract behind a dispatcher has an `X <selector>` line before each,
/// in the order the code tests them, and a code that is one function has
/// none. With each its selector, if it has one.
pub fn functions(kernel: &str) -> Vec<(Option<&str>, String)> {
    let mut out: Vec<(Option<&str>, String)> = vec![(None, String::new())];
    for line in kernel.lines() {
        match line.strip_prefix("X ") {
            Some(selector) if out.len() == 1 && out[0].1.is_empty() => out[0].0 = Some(selector.trim()),
            Some(selector) => out.push((Some(selector.trim()), String::new())),
            None => {
                let lines = &mut out.last_mut().expect("a function").1;
                *lines += line;
                lines.push('\n');
            }
        }
    }
    out
}

/// A function of the code: its signature, and the selector the code answers
/// it under where the code looks at one.
#[derive(Debug, PartialEq)]
pub struct Function {
    pub selector: Option<String>,
    pub signature: Signature,
}

/// The functions of the code as `signatures` names them: one signature, or
/// one for each function of a contract with `;` between, in the order of
/// the code's selectors. Each is held to its own function's kernel of
/// words. That a name and its types give the selector is not known here,
/// where nothing computes Keccak-256: solc says so in the test `forge_test`
/// writes.
pub fn matched(signatures: &str, kernel: &str) -> Result<Vec<Function>, String> {
    let kernels = functions(kernel);
    let texts: Vec<&str> = signatures.split(';').map(str::trim).filter(|text| !text.is_empty()).collect();
    let selectors: Vec<&str> = kernels.iter().filter_map(|(selector, _)| *selector).collect();
    if selectors.len() != kernels.len() && kernels.len() > 1 {
        return Err("the kernel of words has lines before its first selector".into());
    }
    if let Some(bad) = selectors.iter().find(|s| s.len() != 8 || !s.chars().all(|c| c.is_ascii_hexdigit())) {
        return Err(format!("`{bad}` in the kernel of words is no selector: 8 digits"));
    }
    if texts.len() != kernels.len() {
        let given = match texts.len() {
            1 => "1 signature is given".to_string(),
            n => format!("{n} signatures are given"),
        };
        return Err(match selectors.len() {
            0 => format!("the code is one function and looks at no selector, and {given}"),
            n => format!(
                "the code answers {n} selector{} ({}), and {given}: one for each, in that order, with `;` between",
                if n == 1 { "" } else { "s" },
                selectors.join(", ")
            ),
        });
    }
    let mut out: Vec<Function> = vec![];
    for (text, (selector, lines)) in texts.iter().zip(&kernels) {
        let signature = Signature::parse(text)?;
        head_agrees(&signature, lines).map_err(|why| match selector {
            Some(selector) => format!("`{}`, held to the function under the selector {selector}: {why}", signature.name),
            None => why,
        })?;
        if out.iter().any(|known| known.signature.name == signature.name) {
            return Err(format!("two functions are named `{}`: the test of the selectors tells them apart by name", signature.name));
        }
        out.push(Function { selector: selector.map(str::to_string), signature });
    }
    Ok(out)
}

/// The forks, in order, an instruction of the code may have come with.
const FORKS: [&str; 6] = ["Frontier", "Byzantium", "Constantinople", "Shanghai", "Cancun", "Osaka"];

/// An opcode the model of `Evm.lean` has: its name, how many bytes follow
/// it, and the fork it came with as an index of `FORKS`. Nothing for any
/// other byte. When the model learns an instruction, so must this:
/// `opcodes` below is held to the model's list.
pub(crate) fn instruction(op: u8) -> Option<(String, usize, usize)> {
    let plain = |name: &str, fork: usize| Some((name.to_string(), 0, fork));
    match op {
        0x01 => plain("ADD", 0),
        0x02 => plain("MUL", 0),
        0x03 => plain("SUB", 0),
        0x04 => plain("DIV", 0),
        0x05 => plain("SDIV", 0),
        0x06 => plain("MOD", 0),
        0x07 => plain("SMOD", 0),
        0x08 => plain("ADDMOD", 0),
        0x09 => plain("MULMOD", 0),
        0x0a => plain("EXP", 0),
        0x10 => plain("LT", 0),
        0x11 => plain("GT", 0),
        0x12 => plain("SLT", 0),
        0x13 => plain("SGT", 0),
        0x14 => plain("EQ", 0),
        0x15 => plain("ISZERO", 0),
        0x16 => plain("AND", 0),
        0x17 => plain("OR", 0),
        0x18 => plain("XOR", 0),
        0x19 => plain("NOT", 0),
        0x1a => plain("BYTE", 0),
        0x1b => plain("SHL", 2),
        0x1c => plain("SHR", 2),
        0x1d => plain("SAR", 2),
        0x1e => plain("CLZ", 5),
        0x20 => plain("KECCAK256", 0),
        0x34 => plain("CALLVALUE", 0),
        0x35 => plain("CALLDATALOAD", 0),
        0x36 => plain("CALLDATASIZE", 0),
        0x37 => plain("CALLDATACOPY", 0),
        0x39 => plain("CODECOPY", 0),
        0x3c => plain("EXTCODECOPY", 0),
        0x50 => plain("POP", 0),
        0x51 => plain("MLOAD", 0),
        0x52 => plain("MSTORE", 0),
        0x53 => plain("MSTORE8", 0),
        0x56 => plain("JUMP", 0),
        0x57 => plain("JUMPI", 0),
        0x5b => plain("JUMPDEST", 0),
        0x5e => plain("MCOPY", 4),
        0x5f => plain("PUSH0", 3),
        0x60..=0x7f => Some((format!("PUSH{}", op - 0x5f), (op - 0x5f) as usize, 0)),
        0x80..=0x8f => plain(&format!("DUP{}", op - 0x7f), 0),
        0x90..=0x9f => plain(&format!("SWAP{}", op - 0x8f), 0),
        0xf3 => plain("RETURN", 0),
        0xfa => plain("STATICCALL", 1),
        0xfd => plain("REVERT", 1),
        _ => None,
    }
}

/// Each opcode `instruction` knows, with the bytes its instruction takes, a
/// line each: what `formal/scripts/Opcodes.lean` prints of the model. `make rules`
/// requires the two to be equal, so that a code is read here as there.
pub fn opcodes() -> String {
    (0..=255u8).filter_map(|op| instruction(op).map(|(_, pushed, _)| format!("{op} {}\n", 1 + pushed))).collect()
}

/// What the code needs of a chain: the latest fork any of its instructions
/// came with, each instruction that is not Frontier's with its fork and how
/// often it stands in the code, and where the instructions stop. They are
/// read in order from the first byte, as the checker's table of
/// instructions is, up to the first byte that is none the model has: what
/// follows is data. Data that reads as instructions can only make the
/// answer a later fork.
pub fn needs(code: &[u8]) -> (&'static str, Vec<(String, &'static str, usize)>, usize) {
    let mut later: Vec<(String, &'static str, usize)> = vec![];
    let (mut at, mut latest) = (0, 0);
    while let Some((name, pushed, fork)) = code.get(at).and_then(|&op| instruction(op)) {
        at += 1 + pushed;
        latest = latest.max(fork);
        if fork > 0 {
            match later.iter_mut().find(|(known, ..)| *known == name) {
                Some(entry) => entry.2 += 1,
                None => later.push((name, FORKS[fork], 1)),
            }
        }
    }
    later.sort_by_key(|(_, fork, _)| FORKS.iter().position(|known| known == fork));
    (FORKS[latest], later, at.min(code.len()))
}

/// `MimcSponge` as a constant is named: `MIMC_SPONGE`.
pub fn constant(name: &str) -> String {
    let mut out = String::new();
    for (i, c) in name.chars().enumerate() {
        if c.is_ascii_uppercase() && i > 0 {
            out.push('_');
        }
        out.push(c.to_ascii_uppercase());
    }
    out
}

/// What is known of the code beside its bytes, each as given.
pub struct Known<'a> {
    /// `0x` and 40 digits, with the capitals Solidity asks of an address.
    pub address: &'a str,
    /// `0x` and 64 digits: the Keccak-256 of the code.
    pub hash: &'a str,
    /// The theorem about the code and the file that states it, if named.
    pub theorem: Option<&'a str>,
    pub statements: Option<&'a str>,
}

fn hex_of(text: &str, digits: usize) -> bool {
    text.strip_prefix("0x").is_some_and(|rest| rest.len() == digits && rest.chars().all(|c| c.is_ascii_hexdigit()))
}

fn wrapped(text: &str, lead: &str) -> String {
    let mut out = String::new();
    let mut line = String::new();
    for word in text.split_whitespace() {
        if !line.is_empty() && lead.len() + line.len() + 1 + word.len() > 79 {
            out += &format!("{lead}{line}\n");
            line.clear();
        }
        if !line.is_empty() {
            line.push(' ');
        }
        line += word;
    }
    out + &format!("{lead}{line}\n")
}

/// What the interface says of one parameter: where the code reads it, and
/// that Solidity's decoder is not in the code while the source's own
/// requirements are. Only what follows from the signature.
fn parameter_note(param: &Param, word: usize) -> String {
    let at = 4 + 32 * word;
    let read = match &param.ty {
        ty if ty.dynamic() => format!(
            "`{}`: the word at offset {at} of the call's data, which the ABI makes the place of its data, counted from offset 4. Solidity's decoder is not in the code: what the code tests of that word and of what lies there is what its source requires, no more and no less.",
            ty.text()
        ),
        ty if ty.head_words() > 1 => format!(
            "`{}`: the {} words from offset {at} of the call's data, as they are. Solidity's decoder is not in the code: what the code tests of them is what its source requires, no more and no less.",
            ty.text(),
            ty.head_words()
        ),
        ty => format!(
            "`{}`: the word at offset {at} of the call's data, as it is. Solidity's decoder is not in the code: what the code tests of it is what its source requires, no more and no less.",
            ty.text()
        ),
    };
    wrapped(&format!("@param {} {read}", param.name), "    /// ")
}

/// The Solidity file: the interface, the address, the hash and the check.
pub fn interface(name: &str, functions: &[Function], code: &[u8], known: &Known) -> Result<String, String> {
    if !identifier(name) || !name.starts_with(|c: char| c.is_ascii_uppercase()) {
        return Err(format!("`{name}` is no name for a contract: a capital, then letters and digits"));
    }
    if !hex_of(known.address, 40) {
        return Err(format!("`{}` is no address: 0x and 40 digits", known.address));
    }
    if !hex_of(known.hash, 64) {
        return Err(format!("`{}` is no hash: 0x and 64 digits", known.hash));
    }
    let upper = constant(name);
    let (fork, later, stop) = needs(code);
    let proved = match (known.theorem, known.statements) {
        (Some(theorem), Some(file)) => format!("the theorem `{theorem}`, stated in `{file}`"),
        (Some(theorem), None) => format!("the theorem `{theorem}`, in the kernel's `Statements.lean`"),
        (None, Some(file)) => format!("the theorem stated in `{file}`"),
        (None, None) => "the theorem in the kernel's `Statements.lean`".to_string(),
    };
    let instructions = if later.is_empty() {
        "Every instruction in the code is Frontier's: any chain runs it.".to_string()
    } else {
        let list: Vec<String> = later.iter().map(|(name, fork, count)| format!("{name} ({fork}, {count} in the code)")).collect();
        format!("Needs {fork} or a later fork. Of the instructions in the code, not Frontier's: {}.", list.join(", "))
    };
    let data = if stop < code.len() {
        format!(" The instructions are the first {stop} bytes; the {} after them are data.", code.len() - stop)
    } else {
        String::new()
    };
    let mut text = String::new();
    text += HEAD;
    text.push('\n');
    text += &wrapped(&format!("A code compiled from Lean, as a contract of its own: {} bytes, in `tarn/{name}.hex`.", code.len()), "/// ");
    text += "///\n";
    text += &wrapped(
        &format!(
            "What is proved of the code is {proved}: what it returns, or reverts with, on every call. That file says for which inputs the function is the one it stands in for. Nothing is proved of this file, of the Solidity that calls through it, or of how the code comes to its address."
        ),
        "/// ",
    );
    text += "///\n";
    let chooses = if functions.iter().any(|f| f.selector.is_some()) {
        "The code answers each function below under the selector written with it, the first four bytes of a call's data (zeros where the data ends sooner), and reverts with no data on a call under any other. Of the rest of the data it checks only what its source requires."
    } else {
        "The code does not look at the selector, and checks of a call's data only what its source requires."
    };
    text += &wrapped(
        &format!(
            "{chooses} It reads each argument as the words the ABI puts in its place. That a word is a value of the type written here (a `uint8` below 256, an `address` of 160 bits, an offset that points into the data) is the calling encoder's doing: solc's writes every value so, and a call made another way gets the function of the words as they are."
        ),
        "/// ",
    );
    text += "///\n";
    text += &wrapped(&format!("{instructions}{data}"), "/// ");
    text += &format!("interface I{name} {{\n");
    for (i, Function { selector, signature }) in functions.iter().enumerate() {
        if i > 0 {
            text.push('\n');
        }
        if let Some(selector) = selector {
            text += &wrapped(&format!("@notice The code answers this under the selector 0x{selector}."), "    /// ");
        }
        let mut word = 0;
        for param in &signature.inputs {
            text += &parameter_note(param, word);
            word += param.ty.head_words();
        }
        if !signature.outputs.is_empty() {
            text += &wrapped(
                "@dev The answer is the words the code returns. solc reads them as the types below and reverts where a word is no value of its type.",
                "    /// ",
            );
        }
        let inputs: Vec<String> = signature.inputs.iter().map(|p| format!("{} {}", p.ty.declared("calldata"), p.name)).collect();
        let outputs: Vec<String> = signature.outputs.iter().map(|p| p.ty.declared("memory")).collect();
        let returns = if outputs.is_empty() { String::new() } else { format!(" returns ({})", outputs.join(", ")) };
        text += &format!("    function {}({}) external pure{returns};\n", signature.name, inputs.join(", "));
    }
    text += "}\n\n";
    text += &wrapped(
        &format!(
            "Where the init code `tarn/{name}.init.hex` puts the code when it is sent to the deterministic deployment proxy (0x4e59b44847b379578588920cA78FbF26c0B4956C) with a salt of zero: the same address on every chain that has the proxy."
        ),
        "// ",
    );
    text += &format!("address constant {upper} = {};\n\n", known.address);
    text += &wrapped(&format!("The Keccak-256 of the code, `tarn/{name}.hex`."), "// ");
    text += &format!("bytes32 constant {upper}_CODEHASH = {};\n\n", known.hash);
    text += &format!("error {name}CodeMismatch(address at, bytes32 found);\n\n");
    text += &wrapped(
        "Reverts unless the code at the address is the code proved. Once is enough, in the constructor of the contract that calls: a code at an address does not change.",
        "/// ",
    );
    text += &format!("function check{name}() view {{\n");
    text += &format!("    bytes32 found = {upper}.codehash;\n");
    text += &format!("    if (found != {upper}_CODEHASH) revert {name}CodeMismatch({upper}, found);\n}}\n");
    Ok(text)
}

/// The text of a template with the code's names in it: `<Name>` as given,
/// `<NAME>` as its constants are named.
fn named(template: &str, name: &str) -> String {
    template.replace("<Name>", name).replace("<NAME>", &constant(name))
}

/// What both templates have of forge and of the proxy. The proxy's hash is
/// the Keccak-256 of the 69 bytes at its address on mainnet, as `cast
/// keccak` gave it: the test below holds it to the proxy forge runs.
const PROXY: &str = "    address private constant PROXY = 0x4e59b44847b379578588920cA78FbF26c0B4956C;
    bytes32 private constant PROXY_CODEHASH = 0x2fa86add0aed31f33a762c9d88e807c475bd51d0f52bd0955754b2608f7e4989;
";

const HEAD: &str = "// SPDX-License-Identifier: MIT
// Written by `tarn pack`. Do not edit: run it again.
pragma solidity ^0.8.4;
";

const TEST: &str = r#"
import {I<Name>, <NAME>, <NAME>_CODEHASH, check<Name>} from "../src/I<Name>.sol";

/// The cheatcodes of forge this file uses, declared here: it needs no library.
interface <Name>Vm {
    function readFile(string calldata path) external view returns (string memory);
    function trim(string calldata text) external pure returns (string memory);
    function parseBytes(string calldata text) external pure returns (bytes memory);
    function etch(address target, bytes calldata code) external;
}

/// Puts the code at its address as a chain would have it: the init code
/// sent to the deterministic deployment proxy with a salt of zero. A test
/// of a contract that calls the code inherits this and deploys first.
abstract contract <Name>Deployed {
    <Name>Vm private constant VM = <Name>Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
<proxy>
    function file<Name>(string memory path) internal view returns (bytes memory) {
        return VM.parseBytes(VM.trim(VM.readFile(path)));
    }

    function deploy<Name>() internal returns (address at) {
        require(PROXY.codehash == PROXY_CODEHASH, "the deployment proxy is not at its address");
        (bool made, bytes memory answer) = PROXY.call(bytes.concat(bytes32(0), file<Name>("tarn/<Name>.init.hex")));
        require(made && answer.length == 20, "the proxy made no contract");
        // The answer is 20 bytes: the cast drops none.
        // forge-lint: disable-next-line(unsafe-typecast)
        at = address(bytes20(answer));
    }

    function etch<Name>(address at, bytes memory code) internal {
        VM.etch(at, code);
    }
}

contract <Name>Test is <Name>Deployed {
    function check() external view {
        check<Name>();
    }

    /// A call through the interface, every argument the zero of its type.
    function ask() external pure {
<ask>    }
<selectors>
    function test_the_init_code_puts_the_code_at_the_address() public {
        address at = deploy<Name>();

        require(at == <NAME>, "the init code goes to another address");
        require(keccak256(at.code) == keccak256(file<Name>("tarn/<Name>.hex")), "the code there is not the file's");
        require(at.codehash == <NAME>_CODEHASH, "the code there has another hash");
        check<Name>();
    }

    function test_the_check_reverts_on_another_code() public {
        address at = deploy<Name>();
        bytes memory other = at.code;
        other[other.length - 1] = bytes1(uint8(other[other.length - 1]) ^ 1);
        etch<Name>(at, other);

        (bool passed,) = address(this).staticcall(abi.encodeCall(this.check, ()));

        require(!passed, "the check passes on another code");
    }

    function test_the_check_reverts_where_no_code_is() public view {
        (bool passed,) = address(this).staticcall(abi.encodeCall(this.check, ()));

        require(!passed, "the check passes with no code at the address");
    }

    function test_a_call_reverts_where_no_code_is() public view {
        (bool answered,) = address(this).staticcall(abi.encodeCall(this.ask, ()));

        require(!answered, "a call of an address with no code is answered");
    }
}
"#;

const SCRIPT: &str = r#"
import {<NAME>, check<Name>} from "../src/I<Name>.sol";

/// The cheatcodes of forge this file uses, declared here: it needs no library.
interface Deploy<Name>Vm {
    function readFile(string calldata path) external view returns (string memory);
    function trim(string calldata text) external pure returns (string memory);
    function parseBytes(string calldata text) external pure returns (bytes memory);
    function startBroadcast() external;
    function stopBroadcast() external;
}

/// Sends the init code to the deterministic deployment proxy with a salt of
/// zero, unless the code is at its address already, and requires the code
/// there to be the file's. `forge script script/Deploy<Name>.s.sol` runs it
/// against no chain; with `--rpc-url` it is run against that chain, and
/// nothing is sent without `--broadcast`.
contract Deploy<Name> {
    Deploy<Name>Vm private constant VM = Deploy<Name>Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
<proxy>
    function file(string memory path) private view returns (bytes memory) {
        return VM.parseBytes(VM.trim(VM.readFile(path)));
    }

    function run() external {
        if (<NAME>.code.length == 0) {
            require(PROXY.codehash == PROXY_CODEHASH, "the deployment proxy is not at its address on this chain");
            bytes memory init = file("tarn/<Name>.init.hex");
            VM.startBroadcast();
            (bool made, bytes memory answer) = PROXY.call(bytes.concat(bytes32(0), init));
            VM.stopBroadcast();
            require(made && answer.length == 20, "the proxy made no contract");
            // The answer is 20 bytes: the cast drops none.
            // forge-lint: disable-next-line(unsafe-typecast)
            require(address(bytes20(answer)) == <NAME>, "the init code goes to another address");
        }
        check<Name>();
        require(keccak256(<NAME>.code) == keccak256(file("tarn/<Name>.hex")), "the code at the address is not the file's");
    }
}
"#;

/// The forge test of what `interface` wrote: the init code goes to the
/// address, the code there is the file's and has the hash, the check
/// reverts on another code and on none, and a call reverts where no code
/// is. Where the code looks at a selector, that solc gives each function of
/// the interface the selector the code answers it under. What the code
/// answers is not tested: nothing here knows it. The call asked is of the
/// first function.
pub fn forge_test(name: &str, functions: &[Function]) -> String {
    let signature = &functions[0].signature;
    let mut selectors = String::new();
    for Function { selector, signature } in functions {
        if let Some(selector) = selector {
            let called = &signature.name;
            selectors += &format!(
                "        require(I<Name>.{called}.selector == bytes4(0x{selector}), \"the code answers {called} under another selector\");\n"
            );
        }
    }
    if !selectors.is_empty() {
        selectors = format!("\n    function test_the_selectors_are_the_codes() public pure {{\n{selectors}    }}\n");
    }
    let mut ask = String::new();
    for param in &signature.inputs {
        ask += &format!("        {} {};\n", param.ty.declared("memory"), param.name);
    }
    let names: Vec<&str> = signature.inputs.iter().map(|p| p.name.as_str()).collect();
    ask += &format!("        I<Name>(<NAME>).{}({});\n", signature.name, names.join(", "));
    named(&format!("{HEAD}{}", TEST.replace("<proxy>", PROXY).replace("<ask>", &ask).replace("<selectors>", &selectors)), name)
}

/// The forge script that deploys the code, or finds it deployed.
pub fn forge_script(name: &str) -> String {
    named(&format!("{HEAD}{}", SCRIPT.replace("<proxy>", PROXY)), name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_signature_gives_its_head_in_words() {
        let text = "verify(uint256 root, uint8[] path, bytes32[2] pair, uint256[2][] rows)(bool)";

        let signature = Signature::parse(text).expect("a signature");

        assert_eq!(signature.name, "verify");
        assert_eq!(signature.inputs.iter().map(|p| p.ty.head_words()).collect::<Vec<_>>(), [1, 1, 2, 1]);
        assert_eq!(signature.head_words(), 5);
        assert_eq!(signature.inputs[1].name, "path");
        assert_eq!(signature.outputs[0].ty, Type::Word("bool".into()));
    }

    #[test]
    fn a_parameter_with_no_name_is_given_one() {
        let signature = Signature::parse("f(uint256,address)").expect("a signature");

        let names: Vec<&str> = signature.inputs.iter().map(|p| p.name.as_str()).collect();

        assert_eq!(names, ["a0", "a1"]);
        assert!(signature.outputs.is_empty());
    }

    #[test]
    fn nested_tuple_signature() {
        let sig = Signature::parse("f((bytes header, bytes[] nodes)[] proofs,uint256[][] rows,(uint256,bytes32) pair)()").unwrap();
        assert_eq!(sig.head_words(), 4);
        assert_eq!(sig.inputs[0].ty.text(), "(bytes,bytes[])[]");
        assert_eq!(sig.inputs[1].ty.text(), "uint256[][]");
    }

    #[test]
    fn a_type_the_abi_does_not_write_is_refused() {
        let texts = ["f(uint)", "f(uint7)", "f(bytes33)", "f((uint256,uint256)", "f(uint256[0])", "f(uint256", "f(uint256 a b)"];

        let parsed: Vec<bool> = texts.iter().map(|text| Signature::parse(text).is_ok()).collect();

        assert_eq!(parsed, [false; 7]);
    }

    #[test]
    fn the_head_agrees_with_a_kernel_that_reads_each_of_its_words() {
        let signature = Signature::parse("f(uint256,uint256[])(uint256)").unwrap();
        let kernel = "W 4\nW 36\nU 4\nwadd 1 2\nread 3\nO 4\n";

        let agrees = head_agrees(&signature, kernel);

        assert_eq!(agrees, Ok(()));
    }

    #[test]
    fn a_head_of_another_number_of_words_is_refused() {
        let kernel = "W 4\nW 36\nW 68\nO 2\n";
        let fewer = Signature::parse("f(uint256,uint256)(uint256)").unwrap();
        let more = Signature::parse("f(uint256,uint256,uint256,uint256)(uint256)").unwrap();

        let refused = [head_agrees(&fewer, kernel), head_agrees(&more, kernel)];

        assert!(refused[0].as_ref().is_err_and(|why| why.contains("reads 1 more")));
        assert!(refused[1].as_ref().is_err_and(|why| why.contains("the kernel reads 3")));
    }

    #[test]
    fn an_answer_of_another_number_of_words_is_refused() {
        let signature = Signature::parse("f(uint256)(uint256)").unwrap();

        let refused = head_agrees(&signature, "W 4\nO 0 0\n");

        assert!(refused.is_err_and(|why| why.contains("returns 1 words and the kernel 2")));
    }

    #[test]
    fn the_fork_is_the_latest_of_any_instruction() {
        // PUSH1 1, PUSH1 2, SHL, PUSH0, MSTORE, PUSH0, PUSH0, REVERT, then data.
        let code = [0x60, 0x01, 0x60, 0x02, 0x1b, 0x5f, 0x52, 0x5f, 0x5f, 0xfd, 0x00, 0x5e];

        let (fork, later, stop) = needs(&code);

        assert_eq!(fork, "Shanghai");
        assert_eq!(later, [("REVERT".to_string(), "Byzantium", 1), ("SHL".to_string(), "Constantinople", 1), ("PUSH0".to_string(), "Shanghai", 3)]);
        assert_eq!(stop, 10);
    }

    #[test]
    fn a_code_of_frontier_instructions_needs_no_fork() {
        // PUSH1 42, PUSH1 0, MSTORE, PUSH1 32, PUSH1 0, RETURN.
        let code = [0x60, 0x2a, 0x60, 0x00, 0x52, 0x60, 0x20, 0x60, 0x00, 0xf3];

        let (fork, later, stop) = needs(&code);

        assert_eq!((fork, later.len(), stop), ("Frontier", 0, 10));
    }

    #[test]
    fn a_code_over_the_limit_has_no_init_code() {
        let code = vec![0x5b; CODE_LIMIT + 1];

        let init = init_code(&code);

        assert!(init.is_err_and(|why| why.contains("24577 bytes")));
    }

    #[test]
    fn an_init_code_is_ten_bytes_and_the_code() {
        let code = vec![0x5b; 0x1234];

        let init = init_code(&code).expect("an init code");

        assert_eq!(init[..10], [0x61, 0x12, 0x34, 0x80, 0x60, 0x0a, 0x5f, 0x39, 0x5f, 0xf3]);
        assert_eq!(init[10..], code[..]);
    }

    #[test]
    fn the_file_names_the_address_and_the_hash_it_was_given() {
        let functions = matched("hash(uint256[2] inputs)(uint256)", "W 4\nW 36\nO 2\n").unwrap();
        let address = format!("0x{}", "aB".repeat(20));
        let hash = format!("0x{}", "01".repeat(32));
        let known = Known { address: &address, hash: &hash, theorem: Some("hash_bytecode"), statements: None };

        let text = interface("TwoWords", &functions, &[0x5f, 0x5f, 0xfd], &known).expect("a file");

        assert!(text.contains(&format!("address constant TWO_WORDS = {address};")));
        assert!(text.contains(&format!("bytes32 constant TWO_WORDS_CODEHASH = {hash};")));
        assert!(text.contains("function hash(uint256[2] calldata inputs) external pure returns (uint256);"));
        assert!(text.contains("the 2 words from offset 4"));
        let note = text.replace("\n    /// ", " ");
        assert!(note.contains("Solidity's decoder is not in the code: what the code tests of them is what its source requires"));
        assert!(text.contains("Needs Shanghai or a later fork."));
        assert!(text.contains("function checkTwoWords() view {"));
        assert!(text.contains("The code does not look at the selector"));
    }

    #[test]
    fn the_test_asks_with_an_argument_of_each_type() {
        let kernel = "W 4\nW 36\nW 68\nW 100\nO 5\n";
        let functions = matched("verify(uint256 root, uint8[] path, bytes32[2] pair)(bool)", kernel).unwrap();

        let text = forge_test("ImtVerify", &functions);

        assert!(text.contains("        uint256 root;\n        uint8[] memory path;\n        bytes32[2] memory pair;\n"));
        assert!(text.contains("        IImtVerify(IMT_VERIFY).verify(root, path, pair);\n"));
        assert!(text.contains("contract ImtVerifyTest is ImtVerifyDeployed {"));
        assert!(text.contains("fileImtVerify(\"tarn/ImtVerify.init.hex\")"));
        assert!(!text.contains("selector"));
        assert!(!text.contains('<'));
    }

    /// Two functions behind a dispatcher: of two words that return one, and
    /// of three that return none.
    const TWO: &str = "X 0a1b2c3d\nW 4\nW 36\nO 2\nX 00ff00ff\nU 7\nW 4\nW 36\nW 68\nO \nQ 3\n";

    #[test]
    fn a_kernel_is_cut_at_each_selector() {
        let cut = functions(TWO);

        assert_eq!(cut.len(), 2);
        assert_eq!((cut[0].0, cut[0].1.as_str()), (Some("0a1b2c3d"), "W 4\nW 36\nO 2\n"));
        assert_eq!((cut[1].0, cut[1].1.as_str()), (Some("00ff00ff"), "U 7\nW 4\nW 36\nW 68\nO \nQ 3\n"));
        assert_eq!(functions("W 4\nO 0\n"), [(None, "W 4\nO 0\n".to_string())]);
    }

    #[test]
    fn each_signature_is_held_to_its_own_function() {
        let both = "pair(uint256 x, uint256 y)(uint256); triple(uint256 a, uint256 b, uint256 c)()";
        let turned = "triple(uint256 a, uint256 b, uint256 c)(); pair(uint256 x, uint256 y)(uint256)";

        let (taken, refused) = (matched(both, TWO), matched(turned, TWO));

        let taken = taken.expect("two functions");
        assert_eq!(taken[0].selector.as_deref(), Some("0a1b2c3d"));
        assert_eq!((taken[1].selector.as_deref(), taken[1].signature.name.as_str()), (Some("00ff00ff"), "triple"));
        let why = refused.expect_err("the first function reads two words");
        assert!(why.contains("`triple`, held to the function under the selector 0a1b2c3d"), "{why}");
        assert!(why.contains("of those the kernel reads 2"), "{why}");
    }

    #[test]
    fn a_number_of_signatures_that_is_not_the_functions_is_refused() {
        let one = "pair(uint256 x, uint256 y)(uint256)";
        let two = "pair(uint256 x, uint256 y)(uint256); other(uint256 x, uint256 y)(uint256)";

        let refused = [matched(one, TWO), matched(two, "W 4\nW 36\nO 2\n"), matched("", TWO)];

        assert!(refused[0].as_ref().is_err_and(|why| why.contains("answers 2 selectors (0a1b2c3d, 00ff00ff), and 1 signature is given")));
        assert!(refused[1].as_ref().is_err_and(|why| why.contains("looks at no selector, and 2 signatures are given")));
        assert!(refused[2].as_ref().is_err_and(|why| why.contains("and 0 signatures are given")));
    }

    #[test]
    fn two_functions_of_one_name_are_refused() {
        let kernel = "X 0a1b2c3d\nW 4\nO 0\nX 00ff00ff\nW 4\nW 36\nO 0\n";

        let refused = matched("f(uint256)(uint256); f(uint256,uint256)(uint256)", kernel);

        assert!(refused.is_err_and(|why| why.contains("two functions are named `f`")));
    }

    #[test]
    fn a_contract_gets_one_interface_that_says_the_code_reads_the_selector() {
        let functions = matched("pair(uint256 x, uint256 y)(uint256); triple(uint256 a, uint256 b, uint256 c)()", TWO).unwrap();
        let address = format!("0x{}", "aB".repeat(20));
        let hash = format!("0x{}", "01".repeat(32));
        let known = Known { address: &address, hash: &hash, theorem: None, statements: None };

        let text = interface("Both", &functions, &[0x5f, 0x5f, 0xfd], &known).expect("a file");

        assert_eq!(text.matches("interface IBoth {").count(), 1);
        assert!(text.contains("    /// @notice The code answers this under the selector 0x0a1b2c3d.\n"));
        assert!(text.contains("    function pair(uint256 x, uint256 y) external pure returns (uint256);\n\n"));
        assert!(text.contains("selector 0x00ff00ff.\n"));
        assert!(text.contains("    function triple(uint256 a, uint256 b, uint256 c) external pure;\n}\n"));
        assert!(text.contains("reverts with no data on a call under any other"));
        assert!(!text.contains("does not look at the selector"));
    }

    #[test]
    fn the_test_holds_each_selector_to_the_codes() {
        let functions = matched("pair(uint256 x, uint256 y)(uint256); triple(uint256 a, uint256 b, uint256 c)()", TWO).unwrap();

        let text = forge_test("Both", &functions);

        assert!(text.contains("    function test_the_selectors_are_the_codes() public pure {\n"));
        assert!(text.contains("        require(IBoth.pair.selector == bytes4(0x0a1b2c3d), \"the code answers pair under another selector\");\n"));
        assert!(text.contains("        require(IBoth.triple.selector == bytes4(0x00ff00ff), "));
        assert!(text.contains("        IBoth(BOTH).pair(x, y);\n"));
        assert!(!text.contains("IBoth(BOTH).triple("));
        assert!(!text.contains('<'));
    }

    #[test]
    fn the_script_sends_nothing_where_the_code_is() {
        let text = forge_script("TwoWords");

        let (before, after) = text.split_once("if (TWO_WORDS.code.length == 0) {").expect("a test of the code's length");

        assert!(!before.contains("VM.startBroadcast();"));
        assert!(after.contains("VM.startBroadcast();"));
        assert!(after.contains("file(\"tarn/TwoWords.init.hex\")"));
        assert!(!text.contains("<Name>") && !text.contains("<NAME>") && !text.contains("<proxy>"));
    }

    #[test]
    fn an_address_or_a_hash_of_another_length_is_refused() {
        let functions = matched("f(uint256)(uint256)", "W 4\nO 0\n").unwrap();
        let hash = format!("0x{}", "01".repeat(32));
        let known = Known { address: "0x1234", hash: &hash, theorem: None, statements: None };

        let refused = interface("Name", &functions, &[0x00], &known);

        assert!(refused.is_err_and(|why| why.contains("no address")));
    }
}

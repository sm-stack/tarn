//! Grammar-guided tests of the Lean surface. A seed writes a contract of
//! several ordered methods: nested branches over typed inputs, a loop
//! that breaks, requires and throws over a mutable array, `@[internal]`
//! frames, a table, and precompiles under a condition beside the rest. Each
//! contract goes through `tarn check`, both builds, randomized calldata checks
//! and, where asked, `tarn build --proof-only`. revm then runs the fast and the
//! optimized runtime on edge inputs: they must agree, call a precompile
//! only where the source asks for one, and the optimized one must not cost
//! a quarter more. A failure names its stage, its seed and the shape of
//! each method, and a stage past its time is stopped with all it started
//! and counted as a timeout; nothing here repairs or proves anything.
//! --frontend pairs nested fallible frames with five-way array choices
//! and wide arithmetic in every seed. Both suites use the same checks.
//! Replay one with
//! cargo run --release --bin surface_fuzz -- --start 17 --seeds 1 --verify
use ruint::aliases::U256;
use std::{
    collections::BTreeMap,
    env, fs,
    os::unix::process::CommandExt,
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

struct Rng(u64);
impl Rng {
    fn pick(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
        (self.0 >> 32) as usize % n
    }

    fn of<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.pick(items.len())]
    }

    // Keep intermediates in the word algebra and pack the returned U256.
    fn expr(&mut self, depth: usize) -> String {
        if depth == 0 {
            return match self.pick(3) {
                0 => "x.val".into(),
                1 => "y.val".into(),
                _ => (1 + self.pick(257)).to_string(),
            };
        }
        let op = self.of(&["wadd", "wsub", "wmul", "wxor", "wand", "wor"]);
        let a = self.expr(depth - 1);
        let d = self.pick(depth);
        let b = self.expr(d);
        format!("(Tarn.{op} {a} {b})")
    }

    // A condition over the inputs of `gate`.
    fn cond(&mut self, k: u64) -> String {
        match self.pick(5) {
            0 => "b".into(),
            1 => "a.val = 0".into(),
            2 => format!("x.val < {k}"),
            3 => "y.val < x.val".into(),
            _ => "x.val = y.val".into(),
        }
    }

    // A branch of `gate`: a tree of conditions over leaves that return,
    // require first, or throw.
    fn branch(&mut self, depth: usize, indent: usize, k: u64, used: &mut Vec<&'static str>) -> String {
        let pad = "  ".repeat(indent);
        if depth == 0 {
            return match self.pick(8) {
                0 => {
                    used.push("throw");
                    format!("{pad}throw [{}]", 1 + self.pick(200))
                }
                1 => {
                    used.push("require");
                    let c = self.cond(k);
                    format!("{pad}require! {c}\n{pad}return Word256.ofNat {}", self.expr(1))
                }
                _ => {
                    let d = 1 + self.pick(2);
                    format!("{pad}return Word256.ofNat {}", self.expr(d))
                }
            };
        }
        let c = self.cond(k);
        let then = self.branch(depth - 1, indent + 1, k, used);
        let other = self.pick(depth);
        let other = self.branch(other, indent + 1, k, used);
        format!("{pad}if {c} then\n{then}\n{pad}else\n{other}")
    }
}

/// A call and what it is held to: the value sent and the STATICCALLs to
/// a precompile the source asks for on it.
struct Call {
    args: Vec<U256>,
    value: u64,
    pre: u64,
}

struct Method {
    /// The production and the choices made in it, for a report.
    shape: String,
    source: String,
    signature: &'static str,
    calls: Vec<Call>,
}

fn word(n: u64) -> U256 {
    U256::from(n)
}

fn gate(r: &mut Rng) -> Method {
    let k = 2 + r.pick(29) as u64;
    let depth = 1 + r.pick(3);
    let mut used = vec![];
    let body = r.branch(depth, 1, k, &mut used);
    used.sort();
    used.dedup();
    let (z, o) = (U256::ZERO, U256::ONE);
    let mut calls = vec![];
    for (i, x) in [z, o, U256::MAX, word(k - 1), word(k), o, z, word(k + 1), word(3), U256::MAX].into_iter().enumerate() {
        let y = [!x, x, z, o][i % 4];
        // A dirty address and a dirty flag, once each.
        let a = if i == 2 { o << 200 } else { word(i as u64 % 3) };
        let b = if i == 4 { word(2) } else { word(i as u64 % 2) };
        calls.push(Call { args: vec![x, y, a, b], value: u64::from(i == 6), pre: 0 });
    }
    Method {
        shape: format!("gate(depth {depth}{})", used.iter().map(|u| format!(", {u}")).collect::<String>()),
        source: format!("def gate (x y : U256) (a : Address) (b : Bool) : Tx U256 := tarn_do\n{body}\n"),
        signature: "gate(uint256,uint256,address,bool)",
        calls,
    }
}

fn read(r: &mut Rng) -> Method {
    let k = 2 + r.pick(29);
    let (name, body) = match r.pick(3) {
        0 => ("require", format!("  Core.req (decide (i.val < xs.len)) []\n  return Word256.ofNat (Tarn.wadd (← xs.item i.val).val {k})")),
        1 => ("if", format!("  if i.val < xs.len then\n    return Word256.ofNat (Tarn.wadd (← xs.item i.val).val {k})\n  else\n    return {k}")),
        _ => ("default", format!("  if i.val < xs.len then return ← xs.item i.val else return {k}")),
    };
    let mut calls = vec![];
    // Two entries, read inside and out; then a length past the data and
    // an offset past everything.
    for (i, at) in [U256::ZERO, U256::ONE, word(2), U256::MAX].into_iter().enumerate() {
        calls.push(Call { args: vec![word(64), at, word(2), U256::ONE, U256::MAX], value: u64::from(i == 1), pre: 0 });
    }
    calls.push(Call { args: vec![word(64), U256::ZERO, word(5), U256::ONE], value: 0, pre: 0 });
    calls.push(Call { args: vec![U256::MAX, U256::ZERO], value: 0, pre: 0 });
    Method {
        shape: format!("read({name})"),
        source: format!("def readAt (xs : CallArray U256) (i : U256) : View U256 := do\n{body}\n"),
        signature: "readAt(uint256[],uint256)",
        calls,
    }
}

fn table(r: &mut Rng) -> Method {
    let k = 2 + r.pick(29);
    let n = r.of(&[16usize, 32, 64]);
    let entries = (0..n).map(|_| r.pick(65536).to_string()).collect::<Vec<_>>().join(", ");
    let mask = n - 1;
    let (name, body) = match r.pick(2) {
        0 => ("one", format!("Tarn.wadd (← Core.tableGet table (Tarn.wand i.val {mask})) {k}")),
        _ => ("two", format!("Tarn.wadd (Tarn.wxor (← Core.tableGet table (Tarn.wand i.val {mask})) (← Core.tableGet table (Tarn.wand (Tarn.wshr 8 i.val) {mask}))) 0")),
    };
    let calls = [U256::ZERO, U256::ONE, word(mask as u64), word(n as u64), word(0x1234), U256::MAX]
        .into_iter()
        .enumerate()
        .map(|(i, x)| Call { args: vec![x], value: u64::from(i == 3), pre: 0 })
        .collect();
    Method {
        shape: format!("table({n}, {name})"),
        source: format!(
            "def table : Array Nat := #[{entries}]\ndef lookup (i : U256) : Tx U256 := do\n  return Word256.ofNat ({body})\n"
        ),
        signature: "lookup(uint256)",
        calls,
    }
}

fn frame(r: &mut Rng) -> Method {
    let k = 2 + r.pick(29);
    let mix = r.of(&["Tarn.wadd (Tarn.wmul a K) b", "Tarn.wxor (Tarn.wadd a b) (Tarn.wmul b K)", "Tarn.wsub (Tarn.wmul a a) (Tarn.wand b K)"]);
    let mix = mix.replace('K', &k.to_string());
    let (name, more, body) = match r.pick(4) {
        0 => ("twice", "", "Tarn.wadd (mix x.val y.val) (mix y.val x.val)".to_string()),
        1 => ("nested", "", "mix (mix x.val y.val) x.val".to_string()),
        2 => ("frame in a frame", "@[internal] def twice (a : Nat) := mix (mix a a) a\n", "Tarn.wadd (twice x.val) (mix y.val x.val)".to_string()),
        _ => ("product", "", format!("Tarn.wmul (mix x.val {k}) (mix y.val x.val)")),
    };
    let (z, o) = (U256::ZERO, U256::ONE);
    let calls = [(z, z), (o, z), (U256::MAX, o), (word(5), U256::MAX), (U256::MAX, U256::MAX), (word(0xabcdef), word(77))]
        .into_iter()
        .enumerate()
        .map(|(i, (x, y))| Call { args: vec![x, y], value: u64::from(i == 5), pre: 0 })
        .collect();
    Method {
        shape: format!("frame({name})"),
        source: format!(
            // The sum with 0 is a word whatever `mix` ends in.
            "@[internal] def mix (a b : Nat) := {mix}\n{more}def framed (x : U256) (y : Bytes32) : Pure U256 :=\n  pure (Word256.ofNat ({body}))\n"
        ),
        signature: "framed(uint256,bytes32)",
        calls,
    }
}

fn turns(r: &mut Rng) -> Method {
    let k = 2 + r.pick(29);
    let m = 3 + r.pick(4);
    let mut guards = vec![];
    let mut said = vec![];
    if r.pick(3) != 0 {
        guards.push("  require! decide (n ≠ 5)\n");
        said.push("require");
    }
    if r.pick(3) != 0 {
        guards.push("  if n = 6 then throw [7]\n");
        said.push("throw");
    }
    if r.pick(2) == 0 {
        guards.reverse();
    }
    let array = r.pick(3) != 0;
    // A break beside an array and an array that starts nonzero are each
    // one known refusal: they are kept, and kept rare.
    let stops = if array { r.pick(4) == 0 } else { r.pick(3) != 0 };
    let guarded = r.pick(2) == 0;
    let init = if r.pick(4) == 0 { k } else { 0 };
    let mut body = guards.concat();
    if array {
        said.push(if init == 0 { "array" } else { "array from a nonzero value" });
        body += &format!("  let mut xs : Array U256 := #[]\n  for _ in [0:{m}] do xs := xs.push {init}\n");
    }
    body += &format!("  let mut acc := {}\n  for i in [0:{m}] do\n", r.pick(3));
    if stops {
        said.push("break");
        body += "    if i = n then break\n";
    }
    if array {
        if guarded {
            said.push("set under a condition");
            body += &format!("    if i < n then xs ← Checked.set xs i (Word256.ofNat (Tarn.wadd n {k}))\n");
        } else {
            body += "    xs ← Checked.set xs i (Word256.ofNat (Tarn.wadd n i))\n";
        }
        body += "    let item ← Checked.get xs i\n    acc := Tarn.wadd acc item.val\n";
    } else {
        body += &format!("    acc := Tarn.wadd (Tarn.wmul acc {k}) i\n");
    }
    let calls = (0..8)
        .map(word)
        .chain([U256::MAX])
        .enumerate()
        .map(|(i, x)| Call { args: vec![x], value: u64::from(i == 3), pre: 0 })
        .collect();
    Method {
        shape: format!("loop({m} turns{})", said.iter().map(|s| format!(", {s}")).collect::<String>()),
        source: format!(
            "def turns (n : Nat) : Tx Nat := tarn_do\n{body}  return acc\ndef walk (x : U256) : Tx U256 := tarn_do\n  let z ← turns x.val\n  return Word256.ofNat z\n"
        ),
        signature: "walk(uint256)",
        calls,
    }
}

/// The flags of the calls of a method with a `Bool`: clean ones, and a
/// dirty one that the decoder refuses before anything is called.
const FLAGS: [u64; 7] = [0, 1, 0, 1, 2, 1, 0];

/// `sha256` or `datacopy` of a slice of the call's data, under a flag.
fn slice(r: &mut Rng, copy: bool) -> Method {
    let k = 2 + r.pick(29);
    let (call, other, returns) = if copy {
        ("echoCopy input", "returnBytes (encoded [.ofBytes (← input.bytes)])".to_string(), "List Nat")
    } else {
        ("return Word256.ofNat (← precompileSlice .sha256 input.off input.len)", format!("return {k}"), "Bytes32")
    };
    let choice = r.pick(3);
    let (name, body) = match choice {
        0 => ("then", format!("  if b then {call} else {other}")),
        1 => ("else", format!("  if b then {other} else {call}")),
        _ => ("after require", format!("  Core.req b []\n  {call}")),
    };
    let calls = FLAGS
        .into_iter()
        .zip([0usize, 3, 32, 33, 1, 0, 65])
        .enumerate()
        .map(|(i, (b, n))| {
            let mut args = vec![word(64), word(b), word(n as u64)];
            args.extend(vec![U256::MAX; n.div_ceil(32)]);
            let asked = b < 2 && (b == 1) != (choice == 1);
            Call { args, value: u64::from(i == 6), pre: u64::from(asked) }
        })
        .collect();
    let helper = if copy {
        "def echoCopy (input : Tarn.Tx.CallBytes) : Tx (List Nat) := do\n  let r ← precompileSliceReply .identity input.off input.len\n  let n ← replySize r\n  Core.req (decide (n < 2^64)) []\n  returnBytes (encoded [.ofBytes (replyBytes r)])\n"
    } else { "" };
    let (def, signature) = if copy { ("echo", "echo(bytes,bool)") } else { ("digest", "digest(bytes,bool)") };
    Method {
        shape: format!("{}({name})", if copy { "datacopy" } else { "sha256" }),
        source: format!("{helper}def {def} (input : Tarn.Tx.CallBytes) (b : Bool) : Tx ({returns}) := do\n{body}\n"),
        signature,
        calls,
    }
}

fn power(r: &mut Rng) -> Method {
    let k = 2 + r.pick(29);
    let bound = 2 + r.pick(6) as u64;
    let choice = r.pick(4);
    let (name, body) = match choice {
        0 => ("then", format!("  if b then modexp x {k} 97 else return x")),
        1 => ("else", format!("  if b then return x else modexp x {k} 97")),
        2 => ("nested", format!("  if b then\n    if x.val < {bound} then modexp x {k} 97 else return x\n  else return {k}")),
        _ => ("after require", format!("  Core.req b []\n  modexp x {k} 97")),
    };
    let calls = FLAGS
        .into_iter()
        .zip([U256::ZERO, U256::ONE, U256::MAX, word(5), word(6), U256::MAX, U256::ZERO])
        .enumerate()
        .map(|(i, (b, x))| {
            let asked = b < 2
                && match choice {
                    1 => b == 0,
                    2 => b == 1 && x < word(bound),
                    _ => b == 1,
                };
            Call { args: vec![x, word(b)], value: u64::from(i == 6), pre: u64::from(asked) }
        })
        .collect();
    Method {
        shape: format!("modexp({name})"),
        source: format!("def modexp (x k m : U256) : Tx U256 := do\n  return Word256.ofNat (← precompile .modexp [32,32,32,x.val,k.val,m.val])\ndef power (x : U256) (b : Bool) : Tx U256 := do\n{body}\n"),
        signature: "power(uint256,bool)",
        calls,
    }
}

fn stages(r: &mut Rng) -> Method {
    let limit = 6 + r.pick(20) as u64;
    let rejected = 1 + r.pick(4) as u64;
    Method {
        shape: format!("nested require(x < {limit}, x != {rejected})"),
        source: format!(r#"@[internal] def innerStage (a : Array U256) (x : Nat) : Tx Nat := tarn_do
  Core.req (decide (x < {limit})) []
  return Tarn.wadd (← Checked.get a 0).val x
@[internal] def outerStage (a : Array U256) (x : Nat) : Tx Nat := tarn_do
  let y ← innerStage a x
  Core.req (decide (x ≠ {rejected})) []
  return Tarn.wadd y x
def staged (x : U256) : Tx (List Nat) := tarn_do
  let mut a : Array U256 := #[]
  for _ in [0:2] do a := a.push x
  let z ← outerStage a x.val
  returnBytes (wordsBytes [Tarn.wadd z 1])
"#),
        signature: "staged(uint256)",
        calls: [0, rejected, limit - 1, limit].into_iter().map(word).chain([U256::MAX])
            .map(|x| Call { args: vec![x], value: 0, pre: 0 }).collect(),
    }
}

fn branches(r: &mut Rng) -> Method {
    let wide = (1u128 << 127) | ((r.pick(1 << 30) as u128) << 64) | r.pick(1 << 30) as u128;
    let k = 2 + r.pick(29);
    let op = r.of(&["wadd", "wmul", "wxor"]);
    Method {
        shape: format!("five pairs({op} callback, rhs {wide})"),
        source: format!(r#"def chooseArray (f : Nat → Nat → Nat) (p q : Nat) : Tx (List Nat) := do
  let mut xs : Array U256 := #[]
  for i in [0:2] do
    if i = 0 then xs := xs.push (Word256.ofNat p)
    else xs := xs.push (Word256.ofNat q)
  let z := f (← Checked.get xs 0).val (← Checked.get xs 1).val
  returnBytes (wordsBytes [z])
def choose (input : U256) : Tx (List Nat) := do
  let x := input.val
  if x = 0 then return ← chooseArray Tarn.{op} x (Tarn.wadd x {k})
  if x = 1 then return ← chooseArray Tarn.{op} (Tarn.wadd x 1) x
  if x = 2 then return ← chooseArray Tarn.{op} x (Tarn.wmul x {k})
  if x = 3 then return ← chooseArray Tarn.{op} (Tarn.wadd x {k}) x
  chooseArray Tarn.{op} (Tarn.wadd x {wide}) x
"#),
        signature: "choose(uint256)",
        calls: (0..5).map(word).chain([U256::MAX])
            .map(|x| Call { args: vec![x], value: 0, pre: 0 }).collect(),
    }
}

fn mixed(seed: u64, mut rng: Rng) -> Vec<Method> {
    let mut pool: Vec<usize> = (0..8).collect();
    let mut kinds = vec![];
    // One seed in three has two precompiles behind sibling selectors.
    if seed % 3 == 0 {
        for _ in 0..2 {
            let at = 5 + rng.pick(pool.len() - 5);
            kinds.push(pool.remove(at));
        }
    }
    for _ in 0..2 + rng.pick(3) - kinds.len().min(1) {
        kinds.push(pool.swap_remove(rng.pick(pool.len())));
    }
    let shift = rng.pick(kinds.len());
    kinds.rotate_left(shift);
    kinds
        .into_iter()
        .map(|kind| match kind {
            0 => gate(&mut rng),
            1 => read(&mut rng),
            2 => table(&mut rng),
            3 => frame(&mut rng),
            4 => turns(&mut rng),
            5 => slice(&mut rng, false),
            6 => slice(&mut rng, true),
            _ => power(&mut rng),
        })
        .collect()
}

fn generate(seed: u64, frontend: bool) -> (String, Vec<Method>) {
    let mut rng = Rng(seed ^ 0xadd31234);
    let methods = if frontend {
        // Group the fallible frame calls before the array joins. Reversing
        // these selectors currently needs unsupported grouped tests.
        vec![stages(&mut rng), branches(&mut rng)]
    } else {
        mixed(seed, rng)
    };
    let mut src = String::from("import Tarn\nopen Tarn hiding dispatch lookup choose\nopen Tarn.Surface hiding digest\nopen Tarn.Tx\nopen scoped Tarn.Surface.Unchecked\n\n");
    for m in &methods {
        src += &m.source;
        src.push('\n');
    }
    let routes: Vec<_> = methods.iter().map(|m| {
        let name = m.signature.split_once('(').unwrap().0;
        let ret = match name {
            "echo" => "bytes",
            "digest" => "bytes32",
            _ => "uint256",
        };
        format!("{name} \"{}({ret})\"", m.signature)
    }).collect();
    src += &format!("contract dispatch [{}]\n", routes.join(", "));
    (src, methods)
}

fn shapes(methods: &[Method]) -> String {
    methods.iter().map(|m| m.shape.as_str()).collect::<Vec<_>>().join(" + ")
}

/// What a stage past its time says first in its log.
const TIMEOUT: &str = "no end within";

/// Runs `tarn` in a project and gives its log; an error holds the log.
/// The run is a process group of its own: past its time the whole group
/// is killed, so that no `lake` or `lean` it started goes on alone.
fn execute(bin: &Path, dir: &Path, args: &[&str], seconds: u64) -> std::result::Result<String, String> {
    let path = dir.join("stage.log");
    let file = fs::File::create(&path).map_err(|e| e.to_string())?;
    let mut child = Command::new(bin)
        .args(args)
        .current_dir(dir)
        .stdout(Stdio::from(file.try_clone().map_err(|e| e.to_string())?))
        .stderr(Stdio::from(file))
        .process_group(0)
        .spawn()
        .map_err(|e| e.to_string())?;
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            break Some(status);
        }
        if started.elapsed().as_secs() >= seconds {
            let _ = Command::new("kill").args(["-9", &format!("-{}", child.id())]).status();
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let log = fs::read_to_string(&path).unwrap_or_default();
    match status {
        Some(status) if status.success() => Ok(log),
        Some(_) => Err(log),
        None => Err(format!("{TIMEOUT} {seconds} s\n{log}")),
    }
}

/// The line of a log that says what failed. Where it only says that
/// Lean failed, the reason is the line after it, or Lean's own error.
fn why(log: &str) -> String {
    let lines: Vec<&str> = log.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
    let at = lines.iter().position(|l| l.contains("[E") || l.contains("error:") || l.contains("tarn:") || l.contains("panicked")).unwrap_or(0);
    let mut said: String = lines.get(at).copied().unwrap_or("no message").into();
    if said.contains("\"lake\"") {
        let reason = match lines.get(at + 1) {
            Some(next) if !next.starts_with('✖') && !next.starts_with("trace:") => Some(*next),
            _ => lines.iter().skip(at + 1).find(|l| l.contains("error: ") && !l.contains("Lean exited") && !l.contains("build failed")).copied(),
        };
        if let Some(reason) = reason {
            said = format!("{said} · {reason}");
        }
    }
    said.chars().take(320).collect()
}

/// STATICCALLs that entered no other contract: those to a precompile.
fn precompile_calls(profile: &evmrun::Profile) -> u64 {
    let all = profile.ops.get("STATICCALL").map_or(0, |x| x.1);
    let own = profile.contracts.first().map(|c| c.1);
    let entered = profile.contracts.iter().filter(|c| Some(c.1) != own).count() as u64;
    all.saturating_sub(entered)
}

struct Options {
    frontend: bool,
    /// How many contracts that build are also verified.
    verify: u64,
    fuzz: u64,
    keep: Option<std::path::PathBuf>,
    /// Seconds a stage may take, and a proof.
    stage: u64,
    proof: u64,
}

/// A stage that failed: a timeout is a kind of its own, named by its stage.
fn failed(stage: &'static str, log: &str) -> Failure {
    match log.strip_prefix(TIMEOUT) {
        Some(rest) => ("Timeout", format!("{stage}: {TIMEOUT}{}", rest.lines().next().unwrap_or("")), String::new()),
        None => (stage, why(log), String::new()),
    }
}

/// A stage, what failed in it, and the method and call or the line that
/// shows it.
type Failure = (&'static str, String, String);

/// What a failure says with its numbers and its call left out: its kind.
fn kind(what: &str) -> String {
    let what = what.split("; the first:").next().unwrap_or(what);
    what.chars().filter(|c| !c.is_ascii_digit()).take(150).collect()
}

#[path = "../project/fixture.rs"]
mod fixture;

/// One seed through every stage, and each failure met.
fn run(bin: &Path, seed: u64, options: &Options, verified: &mut u64) -> Result<Vec<Failure>> {
    let (source, methods) = generate(seed, options.frontend);
    let dir = tempfile::Builder::new().prefix("surface-").tempdir()?;
    let dir = dir.path();
    fixture::package(dir, "sample", "dispatch", &source);
    let mut failures: Vec<Failure> = vec![];
    let runtime = || fs::read_to_string(dir.join("out/Witness.hex")).map(|s| evmrun::from_hex(s.trim()));
    // Without both runtimes there is nothing to compare: the seed ends.
    let mut codes = vec![];
    for (stage, args) in [("check", vec!["check"]), ("build --fast", vec!["build", "--fast"]), ("build", vec!["build", "--no-verify"])] {
        if let Err(log) = execute(bin, dir, &args, options.stage) {
            failures.push(failed(stage, &log));
            break;
        }
        if stage != "check" {
            codes.push(runtime()?);
        }
    }
    if let [fast, opt] = &codes[..] {
        if *verified < options.verify {
            *verified += 1;
            match execute(bin, dir, &["build", "--proof-only"], options.proof) {
                Ok(_) => println!("seed {seed} verified"),
                Err(log) => failures.push(failed("verify", &log)),
            }
        }
        // No selector, and one that no method has.
        let mut calls: Vec<(String, Vec<u8>, u64, u64)> =
            vec![("no data".into(), vec![], 0, 0), ("unknown selector".into(), vec![0xde, 0xad, 0xbe, 0xef, 0, 0, 0, 1], 1, 0)];
        for method in &methods {
            let selector = &evmrun::keccak(method.signature.as_bytes())[..4];
            for call in &method.calls {
                let data = selector.iter().copied().chain(call.args.iter().flat_map(|w| w.to_be_bytes::<32>())).collect();
                calls.push((method.shape.clone(), data, call.value, call.pre));
            }
        }
        // A mutation can change which branch runs. Compare both answers
        // and the number of calls. Original cases also have a source oracle.
        let mut rng = Rng(seed ^ 0x37de8f);
        for _ in 0..options.fuzz {
            let (shape, data, value, _) = &calls[rng.pick(calls.len())];
            let mut data = data.clone();
            if !data.is_empty() {
                let at = rng.pick(data.len());
                data[at] ^= 1 << rng.pick(8);
            }
            let execute = |code: &[u8]| {
                let (out, profile) = evmrun::World::new(code).sending(U256::from(*value)).profile(&data);
                (out.reverted, out.output, out.error, precompile_calls(&profile))
            };
            let (a,b) = (execute(fast),execute(opt));
            if a != b || (!a.0 && a.2.is_some()) {
                failures.push(("mutation", "fast and optimized must agree without halting".into(),
                    format!("{shape} on 0x{} value {value}", evmrun::to_hex(&data))));
            }
        }
        for (shape, data, value, asked) in calls {
            // A call that sends value is refused before anything is asked.
            let expected = if value > 0 { 0 } else { asked };
            let on = format!("on 0x{} value {value}", evmrun::to_hex(&data));
            let mut results = vec![];
            for (label, code) in [("fast", fast), ("optimized", opt)] {
                let (out, profile) = evmrun::World::new(code).sending(U256::from(value)).profile(&data);
                let made = precompile_calls(&profile);
                if !out.reverted && out.error.is_some() {
                    failures.push(("halt", format!("the {label} runtime halts ({:?})", out.error), format!("{shape} {on}")));
                }
                if made != expected {
                    let more = if made > expected { "more STATICCALLs to precompiles than" } else { "fewer STATICCALLs to precompiles than" };
                    failures.push((
                        "precompile calls",
                        format!("the {label} runtime makes {more} the source asks for"),
                        format!("{shape}: {made} made, {expected} asked for, {on}"),
                    ));
                }
                results.push(out);
            }
            let (a, b) = (&results[0], &results[1]);
            if (a.reverted, &a.output) != (b.reverted, &b.output) {
                failures.push((
                    "fast against optimized",
                    "the two runtimes differ".to_string(),
                    format!(
                        "{shape}: fast {} 0x{}, optimized {} 0x{}, {on}",
                        if a.reverted { "reverts" } else { "returns" },
                        evmrun::to_hex(&a.output),
                        if b.reverted { "reverts" } else { "returns" },
                        evmrun::to_hex(&b.output)
                    ),
                ));
            }
            // No more than a quarter and 500 gas over the fast runtime.
            if 4 * b.gas > 5 * a.gas + 2000 {
                failures.push(("gas", "the optimized runtime costs over a quarter more".to_string(), format!("{shape}: fast {} gas, optimized {}, {on}", a.gas, b.gas)));
            }
        }
    }
    if !failures.is_empty() {
        if let Some(keep) = &options.keep {
            fs::create_dir_all(keep)?;
            fs::write(keep.join(format!("seed-{seed}.lean")), &source)?;
        }
    }
    Ok(failures)
}

fn main() -> Result<()> {
    let mut args = env::args().skip(1);
    let (mut start, mut seeds) = (0u64, 60u64);
    let mut options = Options { frontend: false, verify: 0, fuzz: 48, keep: None, stage: 60, proof: 120 };
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--seeds" => seeds = args.next().ok_or("missing count")?.parse()?,
            "--start" => start = args.next().ok_or("missing seed")?.parse()?,
            "--frontend" => options.frontend = true,
            "--verify" => options.verify = u64::MAX,
            "--verify-first" => options.verify = args.next().ok_or("missing count")?.parse()?,
            "--fuzz" => options.fuzz = args.next().ok_or("missing count")?.parse()?,
            "--keep" => options.keep = Some(args.next().ok_or("missing directory")?.into()),
            "--stage-seconds" => options.stage = args.next().ok_or("missing seconds")?.parse()?,
            "--verify-seconds" => options.proof = args.next().ok_or("missing seconds")?.parse()?,
            "--print" => {
                for seed in start..start + seeds {
                    let (source, methods) = generate(seed, options.frontend);
                    println!("-- seed {seed}: {}\n{source}", shapes(&methods));
                }
                return Ok(());
            }
            _ => {
                return Err(
                    "usage: surface_fuzz [--frontend] [--start N] [--seeds N] [--verify | --verify-first N] [--fuzz N] [--keep DIR] [--stage-seconds N] [--verify-seconds N] [--print]"
                        .into()
                )
            }
        }
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let bin = env::current_exe()?.with_file_name("tarn");
    if !bin.exists() {
        let mut cmd = Command::new("cargo");
        cmd.current_dir(root).args(["build", "--bin", "tarn"]);
        if !cfg!(debug_assertions) {
            cmd.arg("--release");
        }
        if !cmd.status()?.success() {
            return Err("tarn build failed".into());
        }
    }
    let (mut failed, mut verified) = (0, 0);
    // Each kind of failure, and the seeds that show it.
    let mut kinds: BTreeMap<(&'static str, String), Vec<u64>> = BTreeMap::new();
    for seed in start..start.checked_add(seeds).ok_or("seed overflow")? {
        let began = Instant::now();
        let failures = run(&bin, seed, &options, &mut verified)?;
        let shape = shapes(&generate(seed, options.frontend).1);
        if failures.is_empty() {
            println!("seed {seed} passed ({} s) {shape}", began.elapsed().as_secs());
            continue;
        }
        failed += 1;
        println!("seed {seed} FAILED ({} s) {shape}", began.elapsed().as_secs());
        // A failure is said once a seed, with the first call that shows it.
        let mut said: Vec<(&'static str, String, String, usize)> = vec![];
        for (stage, what, shown) in failures {
            match said.iter_mut().find(|s| s.0 == stage && s.1 == what) {
                Some(same) => same.3 += 1,
                None => said.push((stage, what, shown, 1)),
            }
        }
        for (stage, what, shown, times) in said {
            match times {
                1 if shown.is_empty() => println!("  {stage}: {what}"),
                _ => println!("  {stage}: {what} · {times} calls, the first: {shown}"),
            }
            kinds.entry((stage, kind(&what))).or_default().push(seed);
        }
    }
    println!("{seeds} seeds, {failed} failed, {verified} taken to a proof");
    for ((stage, kind), seeds) in &kinds {
        println!("  {stage} · seeds {seeds:?} · {kind}");
    }
    if failed != 0 {
        return Err("surface regressions".into());
    }
    Ok(())
}

//! Tarn-Smith: small stateful methods that combine what a method holds in
//! memory, how it goes on, what it does and what bounds its loops, and the
//! ledger of which of them compile (`tests/smith/ledger.txt`).
//!
//! Every pair of atoms of two axes is in some case. Each case is read (O1), laid
//! out and followed by the checker (O2). Those that the ledger gives a peak of
//! memory are also proved by the kernel (O3) and run against `Case::expected`,
//! which computes the answer from the atoms and not from the Lean source (O4).
//! The other cases that the ledger says prove have not been through the kernel.
use evmrun::{keccak, World, TARGET};
use ruint::aliases::U256;
use std::collections::{BTreeMap, BTreeSet};
use std::{env, fmt::Write, fs, path::Path, path::PathBuf, process::Command};

const LEDGER: &str = "tests/smith/ledger.txt";
/// No proof of a case takes more memory, in MB.
const ROOM: u64 = 4000;

/// What a method holds: how it is made, element `{i}`, the bytes that an effect
/// takes and those that the end takes, the region on top first.
struct Data {
    name: &'static str,
    made: &'static str,
    item: &'static str,
    bytes: &'static str,
    last: &'static [&'static str],
}

const TABLE: &str = "let mut t : Array U256 := #[]\nfor i in [0:m] do t := t.push (← xs.item i)\n";
const SUM: &str = "let mut s : U256 := 0\nfor i in [0:m] do s := Word256.ofNat (wadd s.val (← xs.item i).val)\n";

const DATA: [Data; 9] = [
    Data { name: "word", made: SUM, item: "s", bytes: "wordsBytes [s.val]", last: &["wordsBytes [s.val]"] },
    Data { name: "struct", made: "", item: "p.fst", bytes: "wordsBytes [p.fst.val, p.snd.val]", last: &["wordsBytes [p.fst.val, p.snd.val]"] },
    Data { name: "view", made: "", item: "← xs.item {i}", bytes: "(← data.bytes)", last: &["(← data.bytes)"] },
    Data { name: "table", made: TABLE, item: "← Checked.get t {i}", bytes: "wordsBytes (t.toList.map (·.val))", last: &["wordsBytes (t.toList.map (·.val))"] },
    Data {
        name: "list",
        made: "let mut l : List Nat := []\nfor i in [0:m] do l := l ++ [(← xs.item i).val]\n",
        item: "← xs.item {i}",
        bytes: "wordsBytes l",
        last: &["wordsBytes l"],
    },
    Data { name: "pieces", made: SUM, item: "s", bytes: "(bytesOf 2 0x1901 ++ bytesOf 32 s.val)", last: &["(bytesOf 2 0x1901 ++ bytesOf 32 s.val)"] },
    Data {
        name: "reply",
        made: "let r ← Tx.call to.val 0 (← gas) (wordsBytes [m])\nlet k ← replySize r.2\nCore.req (decide (k < 2^64)) []\n",
        item: "← replyWord r.2 (wmul 32 {i})",
        bytes: "replyBytes r.2",
        last: &["replyBytes r.2"],
    },
    // Two lists of one loop.
    Data {
        name: "lists",
        made: "let mut a : List Nat := []\nlet mut l : List Nat := []\nfor i in [0:m] do\n  let x ← xs.item i\n  a := a ++ [x.val, i]\n  l := l ++ [x.val]\n",
        item: "← xs.item {i}",
        bytes: "wordsBytes a",
        last: &["wordsBytes a", "wordsBytes l"],
    },
    // A list that a loop writes from a table (K1).
    Data {
        name: "both",
        made: "let mut t : Array U256 := #[]\nfor i in [0:m] do t := t.push (← xs.item i)\nlet mut l : List Nat := []\nfor i in [0:m] do l := l ++ [i, (← Checked.get t i).val]\n",
        item: "← Checked.get t {i}",
        bytes: "wordsBytes l",
        last: &["wordsBytes l", "wordsBytes (t.toList.map (·.val))"],
    },
];

/// How a method goes on around its effect `@`, and the index there.
const CONTROL: [(&str, &str, &str); 8] = [
    ("seq", "@", "0"),
    ("join", "if n.val > 3 then\n  @", "0"),
    ("exit", "if n.val = 2 then return ← returnBytes (wordsBytes [7])\n@", "0"),
    ("require", "Core.req (decide (n.val ≠ 3)) (Bad n)\n@", "0"),
    ("for", "for i in [0:m] do\n  @", "i"),
    ("break", "for i in [0:m] do\n  if i = 2 then break\n  @", "i"),
    ("for-if", "for i in [0:m] do\n  if n.val > i then\n    @", "i"),
    ("for-for", "for i in [0:m] do\n  for j in [0:2] do\n    @", "i"),
];

/// What a method does with element `x` or the bytes `{b}`, while what it holds
/// is still to be used by the end. `return` hands the bytes back there.
const EFFECT: [(&str, &str); 9] = [
    ("sload", "let y ← S.map.get x\nz := Word256.ofNat (wadd z.val y.val)"),
    ("sstore", "S.map.set (Word256.ofNat {i}) x"),
    ("log", "logWords [1] [x.val]"),
    ("log-bytes", "logBytes [2] (wordsBytes [x.val] ++ {b})"),
    ("call", "let c ← Tx.call to.val 0 (← gas) (wordsBytes [x.val])\nCore.req c.1 []"),
    ("call-reply", "let c ← Tx.call to.val 0 (← gas) (wordsBytes [x.val])\nCore.req c.1 []\nlet y ← replyWord c.2 32\nz := Word256.ofNat (wadd z.val y.val)"),
    // The bytes with others behind them, and then again without (K2).
    ("trailing", "let c ← Tx.call to.val 0 (← gas) (wordsBytes [x.val] ++ {b} ++ wordsBytes [1, 2])\nCore.req c.1 []\nlogBytes [3] ({b})"),
    ("keccak", "z := Word256.ofNat (← hashBytes (wordsBytes [x.val, z.val]))"),
    ("return", ""),
];

const GUARD: &str = "Core.req (decide (n.val < 2^64)) []\n";
/// Where the count `m` of the loops comes from. That of the last two follows
/// from a test of `n` alone (N1).
const BOUND: [(&str, &str); 4] =
    [("literal", "let m := 5\n"), ("guard", "let m := n.val\n"), ("third", "let m := wdiv (wadd n.val 2) 3\n"), ("power", "let m := wshl (wsub 256 (wclz n.val)) 1\n")];

/// Patterns that contracts have and the axes do not make: a name, the limit of
/// the design that it meets, if any, and the source.
const NAMED: [(&str, &str, &str); 11] = [
    ("K1-conduit", "", "let mut t : Array U256 := #[]\nfor i in [0:m] do t := t.push (← xs.item i)\nlet mut l : List Nat := []\nfor i in [0:m] do\n  let x ← Checked.get t i\n  if x.val = 7 then\n    let c ← Tx.call to.val 0 (← gas) (wordsBytes l)\n    Core.req c.1 []\n    l := []\n  l := l ++ [1, x.val]\nlet c ← Tx.call to.val 0 (← gas) (wordsBytes l)\nreturnBytes (wordsBytes [1])"),
    ("K2-zone-event", "", "let mut l : List Nat := []\nfor i in [0:m] do l := l ++ [(← xs.item i).val]\nlet c ← Tx.call to.val 0 (← gas) (wordsBytes [m] ++ wordsBytes l ++ wordsBytes [1, 2])\nCore.req c.1 []\nlogBytes [1] (wordsBytes [m] ++ wordsBytes l)\nreturnBytes (wordsBytes [1])"),
    ("K4-two-tables", "", "let mut t : Array U256 := #[]\nfor i in [0:m] do t := t.push (← xs.item i)\nlet mut u : Array U256 := #[]\nfor i in [0:m] do u := u.push (← Checked.get t i)\nreturnBytes (wordsBytes (u.toList.map (·.val)))"),
    ("N1-base64", "", "let k := wdiv (wadd n.val 2) 3\nlet mut l : List Nat := []\nfor i in [0:k] do l := l ++ [(← data.wordAt (wmul 3 i)).val]\nreturnBytes (wordsBytes [32, wmul 4 k] ++ wordsBytes l)"),
    ("N1-sort-room", "", "let k := wshl (wsub 256 (wclz n.val)) 1\nlet mut t : Array U256 := #[]\nfor _ in [0:k] do t := t.push 0\nfor i in [0:xs.len] do\n  let x ← xs.item i\n  t ← Checked.set t (wmod x.val k) x\nreturnBytes (wordsBytes (t.toList.map (·.val)))"),
    ("R2-two-unbounded", "R2", "let mut a : List Nat := []\nlet mut l : List Nat := []\nfor i in [0:m] do\n  a := a ++ [i]\n  for j in [0:m] do l := l ++ [(← xs.item j).val]\nlogBytes [1] (wordsBytes a)\nreturnBytes (wordsBytes l)"),
    ("R2-three", "R2", "let mut a : List Nat := []\nlet mut b : List Nat := []\nlet mut l : List Nat := []\nfor i in [0:m] do\n  a := a ++ [i]\n  b := b ++ [i, i]\n  l := l ++ [(← xs.item i).val]\nlogBytes [1] (wordsBytes a)\nlogBytes [2] (wordsBytes b)\nreturnBytes (wordsBytes l)"),
    ("R3-bytes", "", "let mut l : List Nat := []\nfor i in [0:m] do l := l ++ bytesOf 1 (← xs.item i).val\nreturnBytes l"),
    ("R3-replicate", "", "let mut t : Array U256 := Array.replicate m 0\nfor i in [0:m] do t ← Checked.set t i (← xs.item i)\nreturnBytes (wordsBytes (t.toList.map (·.val)))"),
    ("R4a-lock", "", "let mut l : List Nat := []\nfor i in [0:m] do\n  let x ← xs.item i\n  S.map.set (Word256.ofNat i) x\n  l := l ++ [x.val]\nS.cell.set 1\nlogBytes [1] (wordsBytes l)\nreturnBytes (wordsBytes [1])"),
    ("R4b-joins", "", "let mut l : List Nat := []\nfor i in [0:m] do l := l ++ [(← xs.item i).val]\nlet mut z : U256 := 0\nif n.val > 3 then z ← z + (← S.map.get (Word256.ofNat 3))\nif n.val > 5 then z ← z + (← S.map.get (Word256.ofNat 5))\nif n.val > 9 then z ← z + (← S.map.get (Word256.ofNat 9))\nif n.val > 17 then z ← z + (← S.map.get (Word256.ofNat 17))\nif n.val > 33 then z ← z + (← S.map.get (Word256.ofNat 33))\nif n.val > 65 then z ← z + (← S.map.get (Word256.ofNat 65))\nif n.val > 129 then z ← z + (← S.map.get (Word256.ofNat 129))\nif n.val > 257 then z ← z + (← S.map.get (Word256.ofNat 257))\nreturnBytes (wordsBytes [z.val] ++ wordsBytes l)"),
];

/// Atoms by their places in the axes: data, control, effect and bound.
type Atoms = [usize; 4];
const AXES: Atoms = [DATA.len(), CONTROL.len(), EFFECT.len(), BOUND.len()];

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Case {
    Made(Atoms),
    Named(usize),
}

fn indent(text: &str, by: usize) -> String {
    text.replace('\n', &format!("\n{}", " ".repeat(by)))
}

impl Case {
    fn id(self) -> String {
        match self {
            Case::Made([d, c, e, b]) => format!("{}/{}/{}/{}", DATA[d].name, CONTROL[c].0, EFFECT[e].0, BOUND[b].0),
            Case::Named(i) => NAMED[i].0.into(),
        }
    }

    fn body(self) -> String {
        let [d, c, e, b] = match self {
            Case::Made(atoms) => atoms,
            Case::Named(i) => return format!("{GUARD}let m := n.val\n{}", NAMED[i].2),
        };
        let (data, (_, around, i), (effect, does)) = (&DATA[d], CONTROL[c], EFFECT[e]);
        // `return` has no effect before the end, and its element still a use.
        let does = if effect == "return" { "Core.req (decide (x.val ≠ 9)) []" } else { does };
        let does = format!("let x := {}\n{does}", data.item).replace(":= ←", "←").replace("{i}", i).replace("{b}", data.bytes);
        let at = around.lines().last().map_or(0, |l| l.len() - l.trim_start().len());
        let mut out = format!("{GUARD}{}{}", BOUND[b].1, data.made);
        out += "let mut z : U256 := 0\n";
        out += &around.replace('@', &indent(&does, at));
        let (end, first) = data.last.split_last().expect("bytes");
        for bytes in first {
            write!(out, "\nz := Word256.ofNat (← hashBytes (wordsBytes [z.val] ++ {bytes}))").unwrap();
        }
        let whole = format!("wordsBytes [m, z.val] ++ {end}");
        out + &if effect == "return" { format!("\nreturnBytes ({whole})") } else { format!("\nlet h ← hashBytes ({whole})\nreturnBytes (wordsBytes [h])") }
    }

    /// The method, called `name`, and its entry.
    fn source(self, name: &str) -> String {
        format!(
            "@[external \"{name}(address,uint256,uint256[],bytes,(uint256,uint256))(bytes32)\"]\n\
             def {name} (to : Address) (n : U256) (xs : CallArray U256) (data : CallBytes) (p : Pair) : Tx (List Nat) := tarn_do\n  {}\n\
             tx_dispatch {name}_entry [{name}]\n",
            indent(&self.body(), 2)
        )
    }
}

/// xorshift64*. It breaks ties and picks the last cases, always alike.
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 33) as usize % n
    }
}

type Pair = (usize, usize, usize, usize);

fn pairs(atoms: Atoms) -> impl Iterator<Item = Pair> {
    (0..4).flat_map(move |i| (i + 1..4).map(move |j| (i, atoms[i], j, atoms[j])))
}

fn all_pairs() -> BTreeSet<Pair> {
    (0..4).flat_map(|i| (i + 1..4).flat_map(move |j| (0..AXES[i]).flat_map(move |a| (0..AXES[j]).map(move |b| (i, a, j, b))))).collect()
}

/// Every pair of atoms at least once, some triples more, and the named ones.
fn cases() -> Vec<Case> {
    let (mut random, mut open, mut made) = (Random(0x7461_726e), all_pairs(), BTreeSet::new());
    while let Some(&(i, a, j, b)) = open.first() {
        let mut best = (0, [0; 4]);
        for _ in 0..200 {
            let mut atoms = AXES.map(|n| random.below(n));
            (atoms[i], atoms[j]) = (a, b);
            let new = pairs(atoms).filter(|p| open.contains(p)).count();
            if new > best.0 { best = (new, atoms); }
        }
        pairs(best.1).for_each(|p| { open.remove(&p); });
        made.insert(best.1);
    }
    let covered = made.len();
    while made.len() < covered + 6 { made.insert(AXES.map(|n| random.below(n))); }
    made.into_iter().map(Case::Made).chain((0..NAMED.len()).map(Case::Named)).collect()
}

/// The gaps by what a refusal says, from the design of the next phases.
const CAUSES: [(&str, &str); 16] = [
    ("a loop writes a list while a table is there", "K1"),
    ("a list was handed over with other bytes behind it before", "K2"),
    ("a loop makes a table while a list or another table is there", "K4"),
    ("ends at a count the path knows nothing of", "N1"),
    ("up to a count", "N1"),
    ("a turn adds words to the end of its list", "R3"),
    ("a loop makes a table from an empty one", "R3"),
    ("It writes no storage, and no two of its paths meet", "R4a"),
    ("a loop writes a list that nothing takes", "R4b"),
    ("a loop writes at most two lists", "R2"),
    ("of two lists that a loop writes", "R2-order"),
    ("the list of a loop is handed over before another loop", "table-end"),
    ("a reply is read after another call replaced it", "reply-gone"),
    ("a reply from before a loop is read", "reply-gone"),
    ("the bytes of a reply are written once their length is known", "reply-size"),
    (" PC ", "witness"),
];

#[derive(Clone, Debug, PartialEq, Eq)]
enum Status {
    /// With the peak of memory in MB where the kernel proved it and it ran.
    Proves(Option<u64>),
    Refused(String),
    Inherent(String, String),
}

impl Status {
    fn proves(&self) -> bool { matches!(self, Status::Proves(_)) }

    fn cause(&self) -> &str {
        match self {
            Status::Proves(_) => "",
            Status::Inherent(limit, _) => limit,
            Status::Refused(why) => CAUSES.iter().find(|(said, _)| why.contains(said)).map_or("other", |c| c.1),
        }
    }

    fn read(text: &str) -> Status {
        if let Some(why) = text.strip_prefix("refused:") { return Status::Refused(why.into()); }
        if let Some((limit, why)) = text.strip_prefix("inherent:").and_then(|t| t.split_once(':')) { return Status::Inherent(limit.into(), why.into()); }
        let rest = text.strip_prefix("proves").unwrap_or_else(|| panic!("no status: {text}"));
        Status::Proves(rest.trim().strip_prefix("rss:").map(|mb| mb.parse().expect("MB")))
    }
}

impl std::fmt::Display for Status {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Status::Proves(None) => write!(f, "proves"),
            Status::Proves(Some(mb)) => write!(f, "proves rss:{mb}"),
            Status::Refused(why) => write!(f, "refused:{why}"),
            Status::Inherent(limit, why) => write!(f, "inherent:{limit}:{why}"),
        }
    }
}

fn root() -> PathBuf { env!("CARGO_MANIFEST_DIR").into() }

fn ledger() -> BTreeMap<String, Status> {
    let text = fs::read_to_string(root().join(LEDGER)).unwrap_or_default();
    text.lines().filter(|l| !l.starts_with('#') && !l.is_empty())
        .map(|l| l.split_once(" | ").map(|(id, status)| (id.trim().into(), Status::read(status))).expect("a line of the ledger")).collect()
}

/// The Lean files of a run, under `target/smith`.
fn work(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_BIN_EXE_tarn")).parent().unwrap().parent().unwrap().join("smith").join(name);
    let _ = fs::remove_dir_all(&dir);
    for part in ["formal", "out"] { fs::create_dir_all(dir.join(part)).unwrap(); }
    fs::copy(root().join("formal/lean-toolchain"), dir.join("formal/lean-toolchain")).unwrap();
    dir
}

/// Read each case and lay it out, one Lean after another. A refusal of one is
/// its status and says nothing of the others.
fn attempt(name: &str, cases: &[Case]) -> Vec<Status> {
    let dir = work(name);
    let head = include_str!("../tests/smith/Head.lean");
    let mut all = Vec::new();
    for (at, some) in cases.chunks(30).enumerate() {
        let (mut text, mut starts) = (head.to_string(), Vec::new());
        for (i, case) in some.iter().enumerate() {
            starts.push(text.lines().count() + 1);
            write!(text, "{}#eval Smith.lay \"c{i}\" {:?} c{i}_entry.ap (embedded_image% c{i}_entry).length\n\n", case.source(&format!("c{i}")), env!("CARGO_BIN_EXE_tarn")).unwrap();
        }
        fs::write(dir.join(format!("formal/Cases{at}.lean")), text).unwrap();
        let out = Command::new("lean").current_dir(dir.join("formal")).env("LEAN_PATH", root().join("formal/.lake/build/lib/lean"))
            .args(["--json", &format!("Cases{at}.lean")]).output().expect("lean of the pinned toolchain");
        let mut found: Vec<Option<Status>> = vec![None; some.len()];
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            let Ok(said) = serde_json::from_str::<serde_json::Value>(line) else { panic!("{line}") };
            let text = said["data"].as_str().unwrap().split_whitespace().collect::<Vec<_>>().join(" ");
            // Without the state of the stack, which says nothing of the cause.
            let text = text.split(", ⟨").next().unwrap().to_string();
            let from = said["pos"]["line"].as_u64().unwrap() as usize;
            let slot = starts.partition_point(|&start| start <= from).checked_sub(1).unwrap_or_else(|| panic!("{text}"));
            // Of a case the first error counts: `Smith.lay` has no entry after it.
            if found[slot].is_some() { continue; }
            if said["severity"] == "error" { found[slot] = Some(Status::Refused(text)); }
            else if let Some(status) = text.strip_prefix("smith ") { found[slot] = Some(Status::read(status)); }
        }
        all.extend(found.into_iter().zip(some).map(|(status, case)| {
            let status = status.unwrap_or_else(|| panic!("{} has no status: {}", case.id(), String::from_utf8_lossy(&out.stderr)));
            match (case, status) {
                (Case::Named(i), Status::Refused(why)) if !NAMED[*i].1.is_empty() => Status::Inherent(NAMED[*i].1.into(), why),
                (_, status) => status,
            }
        }));
    }
    all
}

/// The fewest atoms that are still refused, with the first of each other axis
/// in place of the rest.
fn shrink(atoms: Atoms) -> Option<String> {
    let sets: Vec<Case> = (0..16usize).map(|set| Case::Made([0, 1, 2, 3].map(|i| if set >> i & 1 == 1 { atoms[i] } else { 0 }))).collect();
    let status = attempt("shrink", &sets);
    let least = (0..16usize).filter(|&set| !status[set].proves()).min_by_key(|set| set.count_ones())?;
    let names = [DATA[atoms[0]].name, CONTROL[atoms[1]].0, EFFECT[atoms[2]].0, BOUND[atoms[3]].0];
    Some(format!("{} ({})", (0..4).filter(|i| least >> i & 1 == 1).map(|i| names[i]).collect::<Vec<_>>().join(" + "), status[least]))
}

/// What the ledger said against what is so now: every case that proved does.
fn hold(cases: &[Case], now: &[Status]) {
    let before = ledger();
    let mut worse = Vec::new();
    for (case, now) in cases.iter().zip(now) {
        // Of a new case the ledger says nothing: a unit test asks for it.
        let Some(was) = before.get(&case.id()) else { continue };
        if was.proves() && !now.proves() {
            let least = if let Case::Made(atoms) = case { shrink(*atoms) } else { None };
            worse.push(format!("{} proved before: {now}\n  the least that is refused: {}", case.id(), least.unwrap_or_else(|| "the case".into())));
        } else if was.to_string() != now.to_string() && !(was.proves() && now.proves()) {
            println!("{} is no longer {was}\n  but {now}: run make smith-ledger", case.id());
        }
    }
    assert!(worse.is_empty(), "{}", worse.join("\n"));
}

fn words(xs: &[U256]) -> Vec<u8> { xs.iter().flat_map(|x| x.to_be_bytes::<32>()).collect() }
fn n(x: usize) -> U256 { U256::from(x) }
fn hash(bytes: &[u8]) -> U256 { U256::from_be_bytes(keccak(bytes)) }

/// The arguments of every run, apart from `n`.
fn items() -> Vec<U256> { (0..40).map(|i| n(i * 37 % 23 + 10)).collect() }
const BYTES: &[u8] = b"an odd number of bytes, more than 32";
const PAIR: [usize; 2] = [5, 6];

/// Logs what it is given and answers 64 words, 11 and up.
fn answers() -> Vec<u8> {
    let code = [0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xa0, 0x61, 8, 0, 0x60, 16, 0x5f, 0x39, 0x61, 8, 0, 0x5f, 0xf3];
    let mut code = code.to_vec();
    code[11] = code.len() as u8;
    code.extend(words(&reply()));
    code
}
fn reply() -> Vec<U256> { (0..64).map(|i| n(i + 11)).collect() }
fn held(i: usize) -> U256 { n(1000 + i) }

/// Who logged it (the method itself or who it calls), the topics and the bytes.
type Log = (bool, Vec<U256>, Vec<u8>);

/// What a run leaves: the bytes that it returned, or reverted with, the logs
/// and what `S.map` has at 0 to 63.
#[derive(Debug, PartialEq, Default)]
struct End {
    output: Vec<u8>,
    reverts: bool,
    logs: Vec<Log>,
    map: BTreeMap<usize, U256>,
}

impl Case {
    /// What a call with `count` for `n` has to do, from the atoms.
    fn expected(self, count: usize) -> End {
        let Case::Made([d, c, e, b]) = self else { panic!("a named case has no model") };
        let xs = items();
        let m = match BOUND[b].0 {
            "literal" => 5,
            "guard" => count,
            "third" => count.div_ceil(3),
            _ => 1 << (usize::BITS - count.leading_zeros()),
        };
        let mut end = End::default();
        let taken = &xs[..m];
        let sum: U256 = taken.iter().sum();
        let flat = |f: &dyn Fn(usize) -> [U256; 2]| words(&(0..m).flat_map(f).collect::<Vec<_>>());
        let pair = words(&PAIR.map(n));
        let (item, last): (&dyn Fn(usize) -> Option<U256>, Vec<Vec<u8>>) = match DATA[d].name {
            "word" => (&|_| Some(sum), vec![words(&[sum])]),
            "struct" => (&|_| Some(n(PAIR[0])), vec![pair]),
            "view" => (&|i| Some(xs[i]), vec![BYTES.into()]),
            "table" => (&|i| taken.get(i).copied(), vec![words(taken)]),
            "list" => (&|i| Some(xs[i]), vec![words(taken)]),
            "pieces" => (&|_| Some(sum), vec![[&[0x19, 1][..], &words(&[sum])].concat()]),
            "reply" => {
                end.logs.push((false, vec![], words(&[n(m)])));
                (&|i| Some(n(i + 11)), vec![words(&reply())])
            }
            "lists" => (&|i| Some(xs[i]), vec![flat(&|i| [xs[i], n(i)]), words(taken)]),
            _ => (&|i| taken.get(i).copied(), vec![flat(&|i| [n(i), xs[i]]), words(taken)]),
        };
        let turns: Vec<usize> = match CONTROL[c].0 {
            "join" if count <= 3 => vec![],
            "exit" if count == 2 => return End { output: words(&[n(7)]), ..end },
            "require" if count == 3 => return End { output: [&keccak(b"Bad(uint256)")[..4], &words(&[n(3)])].concat(), reverts: true, ..End::default() },
            "seq" | "join" | "exit" | "require" => vec![0],
            "break" => (0..m.min(2)).collect(),
            "for-if" => (0..m.min(count)).collect(),
            "for-for" => (0..m).flat_map(|i| [i, i]).collect(),
            _ => (0..m).collect(),
        };
        let mut z = U256::ZERO;
        for i in turns {
            // An index past the table: Panic(0x32).
            let Some(x) = item(i) else { return End { output: [&[0x4e, 0x48, 0x7b, 0x71][..], &words(&[n(0x32)])].concat(), reverts: true, ..End::default() } };
            let call = |bytes: &[u8]| (false, vec![], bytes.to_vec());
            match EFFECT[e].0 {
                "sload" => z = z.wrapping_add(if x < n(64) { held(x.to()) } else { U256::ZERO }),
                "sstore" => drop(end.map.insert(i, x)),
                "log" => end.logs.push((true, vec![n(1)], words(&[x]))),
                "log-bytes" => end.logs.push((true, vec![n(2)], [words(&[x]), last[0].clone()].concat())),
                "call" => end.logs.push(call(&words(&[x]))),
                "call-reply" => {
                    end.logs.push(call(&words(&[x])));
                    z = z.wrapping_add(n(12));
                }
                "trailing" => {
                    end.logs.push(call(&[words(&[x]), last[0].clone(), words(&[n(1), n(2)])].concat()));
                    end.logs.push((true, vec![n(3)], last[0].clone()));
                }
                "keccak" => z = hash(&words(&[x, z])),
                _ => {}
            }
        }
        let (final_, first) = last.split_last().unwrap();
        for bytes in first { z = hash(&[&words(&[z])[..], bytes].concat()); }
        let whole = [&words(&[n(m), z])[..], final_].concat();
        end.output = if EFFECT[e].0 == "return" { whole } else { words(&[hash(&whole)]) };
        end
    }

    /// Run the code of the case with `count` for `n`.
    fn run(self, name: &str, code: &[u8], count: usize) -> End {
        let mut world = World::new(code);
        let other = evmrun::Address::repeat_byte(0x77);
        world.deploy(other, &answers());
        let slot = |i: usize| hash(&words(&[n(i), n(1)]));
        (0..64).for_each(|i| world.set_storage(TARGET, slot(i), held(i)));
        let xs = items();
        let mut data = keccak(format!("{name}(address,uint256,uint256[],bytes,(uint256,uint256))").as_bytes())[..4].to_vec();
        let to = U256::from_be_slice(other.as_slice());
        data.extend(words(&[to, n(count), n(0xc0), n(0xe0 + 32 * xs.len()), n(PAIR[0]), n(PAIR[1]), n(xs.len())]));
        data.extend(words(&xs));
        data.extend(words(&[n(BYTES.len())]));
        data.extend(BYTES);
        data.resize(data.len().next_multiple_of(32) + 4, 0);
        let result = world.transact(evmrun::Address::repeat_byte(0x11), U256::ZERO, &data).0;
        let logs = result.logs().iter().map(|log| (log.address == TARGET, log.data.topics().iter().map(|t| U256::from_be_bytes(t.0)).collect(), log.data.data.to_vec()));
        let now = world.storage(TARGET);
        End {
            output: result.output().unwrap_or_else(|| panic!("{}: {result:?}", self.id())).to_vec(),
            reverts: !result.is_success(),
            logs: logs.collect(),
            map: (0..64).filter_map(|i| now.get(&slot(i)).filter(|v| **v != held(i)).map(|v| (i, *v))).collect(),
        }
    }
}

#[test]
fn every_pair_of_atoms_is_in_a_case_and_every_case_in_the_ledger() {
    // Act
    let cases = cases();
    // Assert
    let mut open = all_pairs();
    for case in &cases { if let Case::Made(atoms) = case { pairs(*atoms).for_each(|p| { open.remove(&p); }); } }
    assert!(open.is_empty(), "{open:?}");
    let ids: BTreeSet<_> = cases.iter().map(|c| c.id()).collect();
    assert_eq!(ids.len(), cases.len());
    assert_eq!(ids, ledger().into_keys().collect(), "run make smith-ledger");
}

/// Prove `some` as the methods of one project and run each. The peak of memory
/// in MB is of the whole build: `time` waits for Lake and Lean too.
fn prove(some: &[Case]) -> Result<u64, String> {
    let dir = work("proof");
    let head = include_str!("../tests/smith/Head.lean").split_once("/-- As TxExport").expect("the part that lays out").0;
    let write = |file: &str, text: &str| fs::write(dir.join(file), text).unwrap();
    let names: Vec<_> = (0..some.len()).map(|i| format!("c{i}")).collect();
    let methods: String = some.iter().zip(&names).map(|(case, name)| case.source(name).split_once("tx_dispatch").unwrap().0.to_string()).collect();
    write("Tarn.toml", "kind = \"tx\"\nname = \"smith\"\nentry = \"dispatch\"\noptimizer_runs = 200\n");
    write("formal/Main.lean", &format!("{}{methods}tx_dispatch dispatch [{}]\n", head.replace("import Tarn.Tx.Generate\n", ""), names.join(", ")));
    write("formal/lakefile.toml", &format!(
        "name = \"smith\"\ndefaultTargets = [\"Statements\"]\n\n[[require]]\nname = \"tarn\"\npath = {:?}\n\n[[lean_lib]]\nname = \"Statements\"\nroots = [\"Main\", \"Statements\", \"Witness\"]\n",
        root().join("formal")
    ));
    write("formal/Statements.lean",
        "import Main\nimport Witness\nimport Tarn.Tx.Segments\nopen Tarn.Tx\nnamespace Verified\ntx_segments dispatch code witness cuts states\n\
         example : ∀ (cd : TxCall) (pre : Own), Runs cd pre code (dispatch cd pre) := bytecode\n\
         /-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/\n#guard_msgs in #print axioms Verified.bytecode\nend Verified\n");
    let flag = if cfg!(target_os = "macos") { "-l" } else { "-v" };
    let out = Command::new("/usr/bin/time").arg(flag).args([env!("CARGO_BIN_EXE_tarn"), "build"]).current_dir(&dir).env("TARN_STRICT_TRIALS", "1").output().unwrap();
    let said = [&out.stdout, &out.stderr].map(|t| String::from_utf8_lossy(t)).concat();
    let ids = some.iter().map(|c| c.id()).collect::<Vec<_>>().join(", ");
    if !out.status.success() { return Err(format!("no proof of {ids}: {said}")); }
    let peak = said.lines().rev().find_map(|l| {
        let l = l.trim();
        l.strip_suffix("maximum resident set size").map(|x| x.trim().parse::<u64>().unwrap() >> 20)
            .or(l.strip_prefix("Maximum resident set size (kbytes): ").map(|x| x.parse::<u64>().unwrap() >> 10))
    }).unwrap_or_else(|| panic!("no peak: {said}"));
    assert!(peak < ROOM, "{ids}: {peak} MB");
    let code = evmrun::load_code(dir.join("out/Witness.hex").to_str().unwrap());
    for (case, name) in some.iter().zip(&names) {
        // On each side of what the controls test, and no more than `xs` has.
        for count in [0, 1, 2, 3, 4, 7, 12] { assert_eq!(case.run(name, &code, count), case.expected(count), "{} with n = {count}", case.id()); }
    }
    Ok(peak)
}

/// Of the cases that prove, some that have every atom of them.
fn chosen(cases: &[Case], now: &[Status]) -> Vec<Case> {
    let atoms = |c: &Case| if let Case::Made(atoms) = c { atoms.iter().copied().enumerate().collect() } else { BTreeSet::new() };
    let proved: Vec<_> = cases.iter().zip(now).filter(|(_, s)| s.proves()).map(|(c, _)| *c).collect();
    let (mut open, mut out): (BTreeSet<_>, _) = (proved.iter().flat_map(atoms).collect(), vec![]);
    while !open.is_empty() {
        let best = *proved.iter().max_by_key(|c| (atoms(c).intersection(&open).count(), std::cmp::Reverse(**c))).unwrap();
        atoms(&best).iter().for_each(|a| { open.remove(a); });
        out.push(best);
    }
    out
}

/// All four stages. The status of each case, with the peak of those proved.
fn full(cases: &[Case]) -> Vec<Status> {
    let start = std::time::Instant::now();
    let mut now = attempt("all", cases);
    println!("O1 and O2: {} cases in {:.0?}", cases.len(), start.elapsed());
    hold(cases, &now);
    let (start, some) = (std::time::Instant::now(), chosen(cases, &now));
    for group in some.chunks(4) {
        let peaks = prove(group).map(|peak| vec![peak; group.len()]).unwrap_or_else(|why| {
            // The code of one table can be refused where that of each method is not.
            println!("One at a time: {}", why.lines().filter(|l| l.contains("no proof of") || l.contains("exception")).collect::<Vec<_>>().join("\n  "));
            group.iter().map(|case| prove(&[*case]).unwrap_or_else(|why| panic!("{why}"))).collect()
        });
        for (case, peak) in group.iter().zip(peaks) { now[cases.iter().position(|c| c == case).unwrap()] = Status::Proves(Some(peak)); }
    }
    println!("O3 and O4: {} cases in {:.0?}", some.len(), start.elapsed());
    now
}

/// The cases whose names have one of the parts that `SMITH` lists, or all.
fn asked() -> Vec<Case> {
    let parts = env::var("SMITH").unwrap_or_default();
    cases().into_iter().filter(|c| parts.split(',').any(|part| c.id().contains(part))).collect()
}

/// Print the source of the cases that `SMITH` names, how each ends and the
/// least of its atoms that is refused.
#[test]
#[ignore = "requires the pinned Lean toolchain"]
fn show() {
    let cases = asked();
    for (case, now) in cases.iter().zip(attempt("show", &cases)) {
        println!("{}\n{} | {now}", case.source("method"), case.id());
        if let (Case::Made(atoms), false) = (case, now.proves()) { println!("least: {}", shrink(*atoms).expect("a refusal")); }
    }
}

/// The ledger holds, and the cases that it says are proved are proved again.
#[test]
#[ignore = "requires the pinned Lean toolchain"]
fn every_case_ends_as_the_ledger_says() {
    let now = full(&cases());
    assert!(now.iter().any(|s| matches!(s, Status::Proves(Some(_)))));
}

/// One case of each cause and some that prove, in seconds, for a pull request.
#[test]
#[ignore = "requires the pinned Lean toolchain"]
fn slice() {
    // Arrange
    let (before, mut seen) = (ledger(), BTreeSet::new());
    let cases: Vec<_> = cases().into_iter().filter(|c| match &before[&c.id()] {
        Status::Proves(peak) => peak.is_some(),
        gap => seen.insert(gap.cause().to_string()),
    }).collect();
    // Act
    let now = attempt("slice", &cases);
    // Assert
    hold(&cases, &now);
    // A table and a write to storage, whatever the control and the bound.
    if let Some(least) = shrink([3, 4, 1, 1]) { assert!(least.starts_with("table + sstore (refused:"), "{least}"); }
}

/// Write the ledger anew, unless a case that proved is refused now.
#[test]
#[ignore = "requires the pinned Lean toolchain and rewrites the ledger"]
fn record() {
    let cases = cases();
    let now = full(&cases);
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for status in &now { *counts.entry(status.cause()).or_default() += 1; }
    let proves = counts.remove("").unwrap_or_default();
    let inherent = now.iter().filter(|s| matches!(s, Status::Inherent(..))).count();
    let peaks: Vec<_> = now.iter().filter_map(|s| if let Status::Proves(Some(mb)) = s { Some(*mb) } else { None }).collect();
    let mut text = format!(
        "# Generated by `make smith-ledger`. Do not edit. docs/design/testing.md says what it holds.\n\
         # {} cases: {proves} prove, {} are refused and {inherent} meet a limit of the design.\n\
         # The kernel proved the {} with a peak of memory, and they ran. That of the others is not checked.\n# By cause: {}\n\n",
        cases.len(), cases.len() - proves - inherent, peaks.len(),
        counts.iter().map(|(cause, n)| format!("{cause} {n}")).collect::<Vec<_>>().join(", ")
    );
    for (case, status) in cases.iter().zip(&now) { writeln!(text, "{} | {status}", case.id()).unwrap(); }
    fs::write(root().join(LEDGER), text).unwrap();
}

/// Prove and run the cases that `SMITH` names, together in one table.
#[test]
#[ignore = "requires the pinned Lean toolchain"]
fn together() {
    let start = std::time::Instant::now();
    println!("{} MB, {:.0?}", prove(&asked()).unwrap(), start.elapsed());
}

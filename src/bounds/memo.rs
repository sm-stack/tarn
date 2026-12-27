//! What the search for a sum of bounds answered, so that the same question is
//! searched for once. The passes over a kernel, and the trials of a build, ask
//! most of theirs again.
//!
//! A question is all that the search reads: the bounds known, in their order,
//! by the terms that each adds (`State`), the sum that is asked for and the
//! limits. It names no graph, so two graphs with one body share its answers.
//! An answer has the work that it took, which counts each time it is given:
//! `effort` does not depend on what was asked before.
//!
//! The trials of a build are processes. They leave their answers for each
//! other in the directory that `SHARED` names. What is there when a trial looks
//! depends on time, but only its time depends on that.
use super::linear::{Delta, Key, Terms};
use super::Uses;
use rustc_hash::FxHashMap;
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::ffi::OsString;
use std::path::{Path, PathBuf};

type Sum = [u8; 32];

/// The bounds that are known, as one number.
#[derive(Clone, Default)]
pub(super) struct State(Sum);

impl State {
    /// One more bound is known.
    pub(super) fn known(&mut self, delta: &Delta) {
        self.add(0, |sum| delta.digest(sum));
    }

    /// The bound at `at` is the one to replace `key` by, from above or below.
    pub(super) fn leads(&mut self, above: bool, key: Key, at: usize) {
        self.add(1 + u8::from(above), |sum| {
            key.digest(sum);
            sum.update((at as u64).to_le_bytes());
        });
    }

    fn add(&mut self, kind: u8, more: impl FnOnce(&mut Sha256)) {
        let mut sum = Sha256::new();
        sum.update(self.0);
        sum.update([kind]);
        more(&mut sum);
        self.0 = sum.finalize().into();
    }

    pub(super) fn question(&self, goal: &Terms, hot: bool, hyps: bool, budget: u32) -> Question {
        let mut sum = Sha256::new();
        sum.update(self.0);
        sum.update([u8::from(hot), u8::from(hyps)]);
        sum.update(budget.to_le_bytes());
        digest_terms(goal, &mut sum);
        Question(sum.finalize().into())
    }
}

pub(super) fn digest_terms(terms: &Terms, sum: &mut Sha256) {
    sum.update((terms.len() as u64).to_le_bytes());
    for (key, v) in terms {
        key.digest(sum);
        sum.update(v.to_le_bytes());
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Question(Sum);

struct Answer {
    uses: Option<Uses>,
    sums: u64,
}

/// What is read from a file and written to one.
type Line = (Sum, u64, Option<Uses>);

/// The variable that names the directory of the answers of a build.
pub const SHARED: &str = "TARN_BOUNDS";

/// An answer that took fewer sums is found again sooner than it is read.
const WORTH: u64 = 256;

#[derive(Default)]
struct Memo {
    known: FxHashMap<Question, Answer>,
    /// The files read or written.
    files: BTreeSet<OsString>,
    /// The answers that no file has.
    fresh: Vec<Question>,
}

thread_local! {
    static MEMO: RefCell<Memo> = RefCell::default();
}

/// The answer to `question`, by `search` where it was not asked before.
pub(super) fn answer(question: Question, search: impl FnOnce() -> Option<Uses>) -> Option<Uses> {
    let known = MEMO.with_borrow(|memo| memo.known.get(&question).map(|a| (a.uses.clone(), a.sums)));
    if let Some((uses, sums)) = known {
        crate::effort::sums(sums);
        return uses;
    }
    let before = crate::effort::done().sums;
    let uses = search();
    let sums = crate::effort::done().sums - before;
    MEMO.with_borrow_mut(|memo| {
        memo.known.insert(question, Answer { uses: uses.clone(), sums });
        if sums >= WORTH {
            memo.fresh.push(question);
        }
    });
    uses
}

/// `run` with the answers in `dir` that the other trials have left, and its own
/// left for them. A file that cannot be read or written costs time alone.
pub(super) fn shared<T>(dir: Option<PathBuf>, run: impl FnOnce() -> T) -> T {
    let Some(dir) = dir else { return run() };
    MEMO.with_borrow_mut(|memo| memo.read(&dir));
    let result = run();
    let _ = MEMO.with_borrow_mut(|memo| memo.write(&dir));
    result
}

impl Memo {
    fn read(&mut self, dir: &Path) {
        for file in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let name = file.file_name();
            if name.as_encoded_bytes().starts_with(b".") || !self.files.insert(name) {
                continue;
            }
            let lines = std::fs::read(file.path()).ok().and_then(|text| serde_json::from_slice::<Vec<Line>>(&text).ok());
            for (question, sums, uses) in lines.into_iter().flatten() {
                self.known.entry(Question(question)).or_insert(Answer { uses, sums });
            }
        }
    }

    fn write(&mut self, dir: &Path) -> std::io::Result<()> {
        let fresh = std::mem::take(&mut self.fresh);
        if fresh.is_empty() {
            return Ok(());
        }
        let lines: Vec<Line> = fresh.iter().map(|q| (q.0, self.known[q].sums, self.known[q].uses.clone())).collect();
        let name = format!("{}-{}", std::process::id(), self.files.len());
        // Another trial may be reading, so it gets its name once it is whole.
        let part = dir.join(format!(".{name}"));
        std::fs::create_dir_all(dir)?;
        std::fs::write(&part, serde_json::to_vec(&lines)?)?;
        std::fs::rename(part, dir.join(&name))?;
        self.files.insert(name.into());
        Ok(())
    }
}

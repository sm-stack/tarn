//! What the searches of one layout have done, counted over the whole process,
//! and a limit on it. A limit on work is a limit on time that gives the same
//! build on any machine, however many layouts run beside it.
//!
//! It is not `codegen::Options::limit`: that one is part of what a search is
//! asked, so with it no answer is used twice, and `WORK` is set back between
//! the builds that it compares. This count only goes up.
use std::cell::Cell;

/// Work of the two searches that can take long. A step of the second can
/// take five times as long as one of the first, so each has a limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Effort {
    /// Stack layouts reached while operands and joins are arranged.
    pub layouts: u64,
    /// Sums of known bounds tried to show that a sum is a word.
    pub sums: u64,
}

impl Effort {
    pub const NONE: Self = Self { layouts: u64::MAX, sums: u64::MAX };

    /// Whether `self` is past `limit`.
    fn past(self, limit: Self) -> bool {
        self.layouts > limit.layouts || self.sums > limit.sums
    }
}

impl std::fmt::Display for Effort {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} {}", self.layouts, self.sums)
    }
}

impl std::str::FromStr for Effort {
    type Err = String;
    fn from_str(text: &str) -> Result<Self, String> {
        let mut words = text.split_whitespace().map(str::parse);
        match (words.next(), words.next(), words.next()) {
            (Some(Ok(layouts)), Some(Ok(sums)), None) => Ok(Self { layouts, sums }),
            _ => Err(format!("no effort: {text:?}")),
        }
    }
}

thread_local! {
    static LIMIT: Cell<(Effort, Option<fn(Effort) -> !>)> = const { Cell::new((Effort::NONE, None)) };
    static DONE: Cell<Effort> = const { Cell::new(Effort { layouts: 0, sums: 0 }) };
}

/// Past `limit`, `end` is called with what was done. It ends the process, since
/// a search that is refused would have the next one tried in its place.
pub fn limit(limit: Effort, end: fn(Effort) -> !) {
    LIMIT.set((limit, Some(end)));
}

pub(crate) fn limited() -> bool {
    LIMIT.get().1.is_some()
}

pub fn done() -> Effort {
    DONE.get()
}

/// Charge a batch of visits, stopping one past the limit as for single visits.
pub(crate) fn layouts(n: u64) {
    let last = LIMIT.get().0.layouts.saturating_add(1);
    count(|done| done.layouts = done.layouts.saturating_add(n).min(last));
}

pub(crate) fn sum() {
    sums(1);
}

/// So many sums at once, which a search did before. It ends where that search
/// would have: one past the limit.
pub(crate) fn sums(n: u64) {
    let last = LIMIT.get().0.sums.saturating_add(1);
    count(|done| done.sums = done.sums.saturating_add(n).min(last));
}

fn count(add: impl Fn(&mut Effort)) {
    let mut done = DONE.get();
    add(&mut done);
    DONE.set(done);
    let (limit, end) = LIMIT.get();
    if let Some(end) = end.filter(|_| done.past(limit)) {
        end(done);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_kind_of_work_has_its_own_limit() {
        // Arrange
        let limit = Effort { layouts: 100, sums: 3 };

        // Act and Assert
        assert!(!Effort { layouts: 100, sums: 3 }.past(limit));
        assert!(Effort { layouts: 101, sums: 0 }.past(limit));
        assert!(Effort { layouts: 0, sums: 4 }.past(limit));
        assert!(!Effort { layouts: u64::MAX, sums: u64::MAX }.past(Effort::NONE));
    }

    #[test]
    fn sums_at_once_end_where_they_would_one_by_one() {
        // Arrange
        limit(Effort { sums: 10, ..Effort::NONE }, |done| panic!("ended at {done}"));

        // Act
        sums(7);
        sums(3);
        let ended = std::panic::catch_unwind(|| sums(500)).unwrap_err();

        // Assert
        assert_eq!(ended.downcast_ref::<String>().unwrap(), "ended at 0 11");
    }

    #[test]
    fn past_the_limit_the_end_is_told_what_was_done() {
        // Arrange: the end of a trial never returns.
        limit(Effort { layouts: 2, sums: 1 }, |done| panic!("ended at {done}"));

        // Act
        let ended = std::panic::catch_unwind(|| { layouts(1); sum(); layouts(1); layouts(40) }).unwrap_err();

        // Assert
        assert_eq!(ended.downcast_ref::<String>().unwrap(), "ended at 3 1");
        assert_eq!("3 1".parse(), Ok(done()));
        assert!("3".parse::<Effort>().is_err() && "3 1 2".parse::<Effort>().is_err());
    }
}

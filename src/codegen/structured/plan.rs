use std::cell::OnceCell;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum PlanLine {
    Seg {
        steps: usize,
        witness: String,
    },
    Then,
    Else,
    Into,
    Case(usize),
    Body(String),
    // Only these records carry a frame or loop number subject to remapping.
    Numbered {
        head: &'static str,
        id: usize,
        rest: String,
    },
    Raw(String),
}

impl PlanLine {
    pub(super) fn empty(steps: usize) -> Self {
        Self::Seg {
            steps,
            witness: String::new(),
        }
    }

    pub(super) fn wire(&self) -> String {
        match self {
            Self::Seg { steps, witness } => format!("SEG {steps} : {witness}"),
            Self::Then => "THEN".into(),
            Self::Else => "ELSE".into(),
            Self::Into => "INTO".into(),
            Self::Case(i) => format!("CASE {i}"),
            Self::Body(rest) => format!("BODY {rest}"),
            Self::Numbered { head, id, rest } => format!("{head} {id} {rest}"),
            Self::Raw(line) => line.clone(),
        }
    }

    pub(super) fn trim_end(&mut self) {
        match self {
            Self::Body(s) | Self::Numbered { rest: s, .. } | Self::Raw(s) => {
                s.truncate(s.trim_end().len())
            }
            Self::Seg { steps, witness } if witness.is_empty() => {
                *self = Self::Raw(format!("SEG {steps} :"))
            }
            _ => {}
        }
    }
}

/// Keep the existing slice API for CLI consumers. Only materialize the
/// wire strings when a finished plan is read.
#[derive(Clone, Default)]
pub struct Plan {
    lines: Vec<PlanLine>,
    wire: OnceCell<Vec<String>>,
}

impl Plan {
    pub(super) fn lines(&self) -> &[PlanLine] {
        &self.lines
    }

    pub(super) fn lines_mut(&mut self) -> &mut Vec<PlanLine> {
        self.wire.take();
        &mut self.lines
    }
}

impl From<Vec<PlanLine>> for Plan {
    fn from(lines: Vec<PlanLine>) -> Self {
        Self {
            lines,
            wire: OnceCell::new(),
        }
    }
}

impl std::ops::Deref for Plan {
    type Target = [String];
    fn deref(&self) -> &[String] {
        self.wire
            .get_or_init(|| self.lines.iter().map(PlanLine::wire).collect())
    }
}

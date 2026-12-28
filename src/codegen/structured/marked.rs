//! Room for the mark of a facet (`Tarn/Tx/Marking.lean`). The generator turns
//! each REVERT of a proved code into a jump to one that also tells of a revert
//! with no data. A jump takes four bytes, so a facet is laid out with three
//! zeros after each REVERT. Nothing runs them: every path keeps its gas.
//!
//! The mark itself is put in by Lean, after the proof of this code.
use super::outline::{Item, Program, Step};
use super::*;

/// The bytes after a REVERT that a mark takes.
const ROOM: usize = 3;

impl Structured {
    /// Leave the room in a finished ordered frame. `sites` are the lines that a
    /// code with shared parts has, and come back as they are afterwards.
    pub fn leave_room(&mut self, sites: &str) -> Result<String, String> {
        let known = |line: &str| line.split_once(' ').and_then(|(pc, above)| Some((pc.parse().ok()?, above.parse().ok()?)));
        let known: HashMap<usize, usize> = sites.lines().map(known).collect::<Option<_>>().ok_or("a site that is no pair of numbers")?;
        let mut program = Program::read(self)?;
        program.widen(&known, |item| if *item == Item::Code(vec![0xfd]) { vec![Item::Code(vec![0]); ROOM] } else { vec![] }, self);
        self.replace(&program).map_err(|why| { let (depth::Unfit::Overflow(why) | depth::Unfit::Broken(why)) = why; format!("room after a REVERT: {why}") })
    }
}

impl Program {
    /// Put `after` behind each instruction. `sites` says of places in the code
    /// that the program was read from how many words lie above a return address.
    fn widen(&mut self, sites: &HashMap<usize, usize>, after: impl Fn(&Item) -> Vec<Item>, built: &Structured) {
        let thin: HashSet<usize> = built.thin.iter().copied().collect();
        let mut at = 0;
        let mut steps = Vec::new();
        for mut step in std::mem::take(&mut self.steps) {
            step.above = sites.get(&at).copied();
            // A narrow push of a label has one byte less than `size` says.
            at += step.item.size() - usize::from(thin.contains(&(at + 1)));
            let more = after(&step.item);
            steps.push(step);
            steps.extend(more.into_iter().map(Step::of));
        }
        self.steps = steps;
        self.by = vec![0; self.steps.len()];
        self.index();
    }
}

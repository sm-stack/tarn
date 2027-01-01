//! Room for the mark of a facet (`Tarn/Tx/Marking.lean`). The generator turns
//! each REVERT of a proved code into a jump to one that also tells of a revert
//! with no data. A jump takes four bytes, so a facet is laid out with three
//! zeros after each REVERT, also after the one inside of a closed call. Nothing runs
//! them: every path keeps its gas.
//!
//! The mark itself is put in by Lean, after the proof of this code.
use super::outline::{push_len, Item, Program, Step};
use super::*;

/// The bytes after a REVERT that a mark takes.
const ROOM: usize = 3;

impl Structured {
    /// Linked runtime size and whether it fits before outlining. TxSplit
    /// already reserves the mark suffix in --fit, but not in --witness-limit.
    pub fn inline_size(&self, opt: &Options) -> Option<(usize, bool)> {
        use crate::pack::{facet_limit, CODE_LIMIT, FACET_STUB};
        let (bytes, mut room) = if opt.marked {
            (self.marked_len().ok()?, opt.witness_limit.min(facet_limit()).saturating_sub(FACET_STUB))
        } else {
            (self.linked().len(), opt.witness_limit.min(CODE_LIMIT))
        };
        if opt.marked && opt.fit > 0 { room = room.min(opt.fit); }
        Some((bytes, bytes.checked_add(opt.image).is_some_and(|n| n <= room)))
    }

    /// Size the widened program with the same jump narrowing as leave_room.
    /// Return-depth annotations move with the code without changing its size.
    pub fn marked_len(&self) -> Result<usize, String> {
        let mut program = Program::read(self)?;
        program.widen(&HashMap::new(), self);
        self.try_linked_as(&program)
    }

    /// Leave the room in a finished ordered frame. `sites` are the lines that a
    /// code with shared parts has, and come back as they are afterwards.
    pub fn leave_room(&mut self, sites: &str) -> Result<String, String> {
        let known = |line: &str| line.split_once(' ').and_then(|(pc, above)| Some((pc.parse().ok()?, above.parse().ok()?)));
        let known: HashMap<usize, usize> = sites.lines().map(known).collect::<Option<_>>().ok_or("a site that is no pair of numbers")?;
        let mut program = Program::read(self)?;
        program.widen(&known, self);
        let sites = self.replace(&program).map_err(|why| { let (depth::Unfit::Overflow(why) | depth::Unfit::Broken(why)) = why; format!("room after a REVERT: {why}") })?;
        // Whatever sequence a later layout keeps whole: its REVERT counts too.
        match cramped(&self.code) {
            Some(at) => Err(format!("no room after the REVERT at pc {at}")),
            None => Ok(sites),
        }
    }
}

/// Where each REVERT of a code is.
fn reverts(code: &[u8]) -> impl Iterator<Item = usize> + '_ {
    std::iter::successors(Some(0), |&at| Some(at + 1 + push_len(*code.get(at)?))).take_while(|&at| at < code.len()).filter(|&at| code[at] == 0xfd)
}

/// The first REVERT that a mark has no room after.
fn cramped(code: &[u8]) -> Option<usize> {
    reverts(code).find(|at| code.get(at + 1..at + 1 + ROOM) != Some(&[0; ROOM]))
}

/// A sequence that stays whole, with the room after each REVERT in it. Its
/// jumps are set once it has its place.
fn roomy(code: &[u8]) -> Vec<u8> {
    let mut out = code.to_vec();
    for at in reverts(code).collect::<Vec<_>>().into_iter().rev() {
        out.splice(at + 1..at + 1, [0; ROOM]);
    }
    out
}

impl Program {
    /// Put the room after each REVERT. `sites` says of places in the code that
    /// the program was read from how many words lie above a return address.
    fn widen(&mut self, sites: &HashMap<usize, usize>, built: &Structured) {
        let thin: HashSet<usize> = built.thin.iter().copied().collect();
        let mut at = 0;
        let mut steps = Vec::new();
        for mut step in std::mem::take(&mut self.steps) {
            step.above = sites.get(&at).copied();
            // A narrow push of a label has one byte less than `size` says.
            at += step.item.size() - usize::from(thin.contains(&(at + 1)));
            let ends = step.item == Item::Code(vec![0xfd]);
            let whole = step.item.whole();
            if let Item::Code(bytes) = &mut step.item {
                if whole { *bytes = roomy(bytes); }
            }
            steps.push(step);
            if ends { steps.extend(std::iter::repeat_n(Step::of(Item::Code(vec![0])), ROOM)); }
        }
        self.steps = steps;
        self.by = vec![0; self.steps.len()];
        self.index();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_revert_in_a_whole_sequence_has_room() {
        // Arrange: a REVERT, one that is the data of a PUSH, and one at the end.
        let code = [0x5f, 0x5f, 0xfd, 0x5b, 0x61, 0xfd, 0xfd, 0x50, 0x5f, 0x5f, 0xfd];

        // Act
        let wide = roomy(&code);

        // Assert
        assert_eq!(wide, [0x5f, 0x5f, 0xfd, 0, 0, 0, 0x5b, 0x61, 0xfd, 0xfd, 0x50, 0x5f, 0x5f, 0xfd, 0, 0, 0]);
        assert_eq!((cramped(&code), cramped(&wide), cramped(&wide[..16])), (Some(2), None, Some(13)));
        assert_eq!((cramped(&[]), cramped(&[0x7f, 0xfd])), (None, None));
    }

    #[test]
    fn only_the_known_sequence_with_a_revert_is_kept_whole() {
        // What a relocation covers is no list of instructions to `Program`.
        let (recover, kind) = closed_call(1, 4);
        let packs = crate::codegen::ops::pack_low(4);
        let with: Vec<&[u8]> = [&recover[..], &CALL_COPY, &COPY_WORDS, &ARRAY_SELECT, &packs].into_iter().filter(|code| reverts(code).next().is_some()).collect();
        assert_eq!(with, [&recover[..]]);
        let wide = roomy(&recover);
        assert_eq!(wide.len(), recover.len() + ROOM);
        assert_eq!(rom::jumps(kind), [(17, 23)]);
        let [(site, target)] = rom::jumps(RelocKind::Closed { wide: false, room: ROOM })[..] else { panic!("one jump") };
        assert_eq!((wide[site - 1], wide[target]), (0x61, 0x5b));
        assert!(Item::Code(wide).whole() && Item::Code(recover.to_vec()).whole() && !Item::Code([&[0x7f][..], &[0; 32]].concat()).whole());
    }
}

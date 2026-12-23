//! Whether the kernel's scan `EVM.copiesKnown` of `Proof/Machine.lean` takes
//! a code: each EXTCODECOPY that control can reach comes right after the PUSH
//! of a known account. Bytes of an inline table can look like one that does
//! not, since a 0x5b among them counts as a JUMPDEST. A layout that fails
//! here has no proof, so it is dropped before a proof is tried. Not trusted:
//! the kernel runs its own scan.

use crate::pack::instruction;

/// Where the code has an EXTCODECOPY that the kernel's scan refuses.
/// `known` are the accounts whose code the theorem assumes.
pub fn unknown_copy(code: &[u8], known: &[[u8; 20]]) -> Option<usize> {
    let (mut at, mut dead, mut pushed) = (0, false, false);
    while let Some(&op) = code.get(at) {
        if op == 0x3c && !dead && !pushed {
            return Some(at);
        }
        dead = !passes(op) || dead && op != 0x5b;
        let len = if (0x5f..=0x7f).contains(&op) { usize::from(op - 0x5f) } else { 0 };
        let data = &code[at + 1..code.len().min(at + 1 + len)];
        // The word names an account by its low 160 bits.
        let mut account = [0; 20];
        let low = &data[data.len().saturating_sub(20)..];
        account[20 - low.len()..].copy_from_slice(low);
        pushed = (0x5f..=0x7f).contains(&op) && known.contains(&account);
        at += 1 + len;
    }
    None
}

/// What to say of a code that `unknown_copy` refuses. `project/diag.rs` finds
/// its hint by the name of the scan, as in Lean's own error.
pub fn refusal(at: usize) -> String {
    format!("the bytes of an inline table read as an EXTCODECOPY of an unknown account at byte {at}, which copiesKnown refuses")
}

/// The stock opcodes after which a run goes on to the next instruction.
fn passes(op: u8) -> bool {
    instruction(op).is_some() && !matches!(op, 0x56 | 0xf3 | 0xfd)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_opcodes_are_those_of_the_kernel_scan() {
        let source = include_str!("../formal/Tarn/Proof/Machine.lean");
        let mask = source.split_once("def passes : Nat := 0x").unwrap().1.lines().next().unwrap();
        let mask = format!("{mask:0>64}");

        for op in 0..=255u8 {
            let digit = mask.as_bytes()[63 - usize::from(op) / 4] as char;
            let bit = digit.to_digit(16).unwrap() >> (op % 4) & 1;
            assert_eq!(passes(op), bit == 1, "opcode {op:#04x}");
        }
    }

    #[test]
    fn a_table_that_reads_as_a_copy_is_refused() {
        let stop = [0xfd];
        for (table, refused) in [
            (&[0x5b, 0x3c][..], Some(2)),
            (&[0x5b, 0x01, 0x80, 0x3c], Some(4)),
            (&[0x3c], None),                   // no JUMPDEST before it
            (&[0x5b, 0x00, 0x3c], None),       // STOP has no stock rule
            (&[0x5b, 0x56, 0x3c], None),       // nor does a jump go on
            (&[0x5b, 0x60, 0x3c, 0x01], None), // the data of a PUSH
            (&[0x60, 0x5b, 0x3c], None),       // no JUMPDEST in one
            (&[0x5b, 0x7f, 0x3c], None),       // a PUSH that is cut off
        ] {
            let code = [&stop, table].concat();

            assert_eq!(unknown_copy(&code, &[]), refused, "{table:02x?}");
        }
    }

    #[test]
    fn a_copy_of_a_pinned_account_is_taken() {
        let account = [0x11; 20];
        let copy = |push: u8, high: &[u8]| [&[push][..], high, &account, &[0x3c]].concat();

        assert_eq!(unknown_copy(&copy(0x73, &[]), &[account]), None);
        assert_eq!(unknown_copy(&copy(0x75, &[1, 2]), &[account]), None);
        // An address with a zero in front may take a shorter or a longer PUSH.
        let short = [&[0][..], &[0x11; 19]].concat().try_into().unwrap();
        let push = |op: u8, zeros: usize| [&[op][..], &vec![0; zeros], &[0x11; 19], &[0x3c]].concat();
        for (op, zeros) in [(0x72, 0), (0x73, 1), (0x7f, 13)] {
            assert_eq!(unknown_copy(&push(op, zeros), &[short]), None, "opcode {op:#04x}");
        }
        assert_eq!(unknown_copy(&copy(0x73, &[]), &[[0x12; 20]]), Some(21));
        assert_eq!(unknown_copy(&[&copy(0x73, &[])[..21], &[0x80, 0x3c]].concat(), &[account]), Some(22));
    }
}

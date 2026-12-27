//! Whether one build may stand for another by what each case costs. The price
//! that ranks the layouts does not say so: a sum can fall while one of its
//! cases rises, and a case outside of the workload is in no sum. A case that
//! was not measured fails here and is never taken for a zero.
use crate::costs::{Costs, Proof, Ran};

/// What a way that reverts may cost more, as for a stateful project.
const REVERT_SLACK: u64 = 16;

/// Why the build `after` may not replace `before`, or nothing where it may: it
/// has a proof, and every case was measured in both and costs no more. The size
/// and the deployment are in the record and not held to anything.
pub fn against(after: &Costs, before: &Costs) -> Vec<String> {
    let mut why = Vec::new();
    if after.proof != Proof::Checked {
        why.push("its bytes have no proof".to_owned());
    }
    if before.cases.is_empty() {
        why.push("no case says what a call cost before".into());
    }
    for name in after.cases.keys().filter(|&name| !before.cases.contains_key(name)) {
        why.push(format!("{name}: not a case before"));
    }
    for (name, old) in &before.cases {
        let Some(new) = after.cases.get(name) else {
            why.push(format!("{name}: no case any more"));
            continue;
        };
        if new.input != old.input {
            why.push(format!("{name}: another call than before"));
            continue;
        }
        let (from, to, slack) = match (&old.ran, &new.ran) {
            (Ran::Returned(from), Ran::Returned(to)) => (from, to, 0),
            (Ran::Reverted(from), Ran::Reverted(to)) => (from, to, REVERT_SLACK),
            (Ran::Unmeasured(e), _) => {
                why.push(format!("{name}: not measured before · {e}"));
                continue;
            }
            (_, Ran::Unmeasured(e)) => {
                why.push(format!("{name}: not measured · {e}"));
                continue;
            }
            _ => {
                why.push(format!("{name}: one returns and the other reverts"));
                continue;
            }
        };
        if *to > from.saturating_add(slack) {
            why.push(format!("{name}: {from} → {to} gas (+{})", to - from));
        }
    }
    why
}

mod tests {
    use super::*;
    use crate::budget::{self, load};
    use crate::costs::{Call, Plans, VERSION};
    use std::{fs, panic::catch_unwind};

    fn costs(cases: &[(&str, Ran)]) -> Costs {
        let call = |ran: &Ran| Call { input: "00".into(), weight: 1, ran: ran.clone() };
        Costs {
            plan: serde_json::Value::Null,
            cases: cases.iter().map(|(id, ran)| (format!("test/{id}"), call(ran))).collect(),
            bytes: 100,
            satellites: vec![],
            rom: None,
            deploy: Some(60_000),
            proof: Proof::Checked,
        }
    }

    #[test]
    fn a_lower_sum_does_not_pay_for_a_dearer_case() {
        use Ran::*;
        // Arrange
        let before = costs(&[("a", Returned(100)), ("b", Returned(100)), ("c", Reverted(50))]);
        let after = costs(&[("a", Returned(90)), ("b", Returned(105)), ("c", Reverted(66))]);
        let late = costs(&[("a", Returned(90)), ("b", Returned(100)), ("c", Reverted(67))]);
        let turned = costs(&[("a", Reverted(9)), ("b", Returned(100)), ("c", Returned(9))]);

        // Act and Assert
        assert_eq!(against(&before, &before), Vec::<String>::new());
        assert_eq!(against(&after, &before), ["test/b: 100 → 105 gas (+5)"]);
        assert_eq!(against(&late, &before), ["test/c: 50 → 67 gas (+17)"]);
        assert_eq!(against(&turned, &before).len(), 2);
        assert_eq!(against(&Costs { proof: Proof::Untried, ..before.clone() }, &before), ["its bytes have no proof"]);
    }

    #[test]
    fn a_case_without_a_measurement_fails_and_is_no_zero() {
        use Ran::*;
        // Arrange
        let full = costs(&[("a", Returned(100)), ("b", Returned(100))]);
        let halted = costs(&[("a", Returned(1)), ("b", Unmeasured("OutOfGas".into()))]);
        let missing = costs(&[("a", Returned(1))]);
        let mut other = full.clone();
        other.cases.get_mut("test/b").unwrap().input = "01".into();

        // Act and Assert
        assert_eq!(against(&halted, &full), ["test/b: not measured · OutOfGas"]);
        assert_eq!(against(&full, &halted), ["test/a: 1 → 100 gas (+99)", "test/b: not measured before · OutOfGas"]);
        assert_eq!(against(&missing, &full), ["test/b: no case any more"]);
        assert_eq!(against(&full, &missing), ["test/b: not a case before", "test/a: 1 → 100 gas (+99)"]);
        assert_eq!(against(&other, &full), ["test/b: another call than before"]);
        assert_eq!(against(&costs(&[]), &costs(&[])), ["no case says what a call cost before"]);
        // The budgets of `gas.json` are held to the same.
        let within = |costs: &Costs| {
            let plans = Plans { version: VERSION, taken: 0, uncalled: vec![], plans: vec![costs.clone()] };
            let budget = serde_json::from_str(r#"{ "bytes": 100, "gas": { "a": 100, "b": 100 } }"#).unwrap();
            catch_unwind(move || budget::check("x", &plans, budget)).is_ok()
        };
        assert_eq!([&full, &halted, &missing].map(within), [true, false, false]);
    }

    #[test]
    fn a_record_without_its_marker_is_proved() {
        // Arrange
        let temp = tempfile::tempdir().unwrap();
        let base = temp.path().join("x");
        let marked = Costs { proof: Proof::Marked, ..costs(&[("a", Ran::Returned(7))]) };
        let write = |version, taken| {
            let plans = Plans { version, taken, uncalled: vec![], plans: vec![marked.clone()] };
            fs::write(base.with_extension("costs.json"), serde_json::to_string(&plans).unwrap()).unwrap();
        };

        // Act
        let absent = load(&base);
        write(VERSION, 0);
        let proved = load(&base).unwrap().plans[0].proof;
        fs::write(base.with_extension("unverified"), "").unwrap();
        let unproved = load(&base).unwrap().plans[0].proof;
        write(VERSION, 1);
        let outside = load(&base);
        write(VERSION + 1, 0);
        let newer = load(&base);

        // Assert
        assert_eq!((proved, unproved), (Proof::Checked, Proof::Untried));
        assert!(absent.is_err() && outside.is_err() && newer.is_err());
    }
}

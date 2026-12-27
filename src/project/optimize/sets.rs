//! A set of frames that the manifest did not ask for, against the one it did.
//! Where it leaves the choice open, a build that has its proof also tries the
//! frames that are worth their calls (`frame_plan::priced`). Whatever fails
//! there loses that set alone, and `costs.json` says why. Only a bug in a
//! runtime or in the compiler's own check still ends the build.
use super::ranking::{files_to, Layout, Ranking};
use super::*;
use crate::project::costs::{self, Costs, Discarded, Plans, Proof};
use crate::project::reuse::Outcome;
use std::collections::VecDeque;

/// What the set of the manifest gave, with its proof.
pub(super) struct Held {
    /// Its files, as they were before `out/` got them.
    pub dir: tempfile::TempDir,
    /// The exports that its search was given. None where one has no answer, so
    /// the outcome is not kept.
    pub plans: Option<BTreeMap<String, Outcome>>,
}

impl Held {
    pub fn of(p: &Project, from: &Path, plans: Option<BTreeMap<String, Outcome>>) -> Result<Self> {
        let dir = p.stage()?;
        files_to(from, dir.path())?;
        Ok(Self { dir, plans })
    }
}

/// How many layouts of the other set are asked for a proof at most.
const PROOFS: usize = 4;

/// How a manifest has no other set tried.
const OFF: &str = "a list turns this off, as `frames = []` under [build]";

/// What `costs.json` says of an error.
fn reason(error: &str) -> String {
    let diag = no_proof(error).unwrap_or_else(|| classify_trial(error));
    // An error of no rule is its own text.
    let said = if diag.stage == "lean" { diag.detail } else { diag.to_string() };
    // The checker's state is for a trace alone.
    said.split("; state: ").next().unwrap_or_default().lines().take(4).collect::<Vec<_>>().join("\n")
}

/// The functions that discovery could make frames of, by what the reader met in
/// an export: those that another one applies. The methods of a table are applied
/// by its wrapper alone, and a private name is never a frame.
fn helpers(source: &str) -> BTreeSet<&str> {
    let lines = || source.lines().map(|line| line.split(' ').collect::<Vec<_>>());
    let wrappers: BTreeSet<_> = lines().filter(|l| l[1..] == ["wrapper"]).map(|l| l[0]).collect();
    lines()
        .filter(|l| l.len() == 4 && l[1] == "apply" && !wrappers.contains(l[0]))
        .map(|l| l[3])
        .filter(|name| *name != "-" && !name.starts_with("_private."))
        .collect()
}

/// How a set ended that was tried beside it.
enum Raced {
    /// There is no other set to try.
    None,
    Lost(String),
    Won(tempfile::TempDir, Vec<u8>),
}

/// The set that is being tried.
struct Rival {
    plan: ExportPlan,
    /// What its cheapest layout costs, and each of which a proof was asked. The
    /// last is the one that has it.
    costs: Vec<Costs>,
    /// The set before it that had no layout, and why.
    lost: Vec<Discarded>,
    /// Whether its proof was begun, for which its files took the place of the
    /// other's.
    proving: bool,
}

impl Project {
    /// Whether another set may be tried: the manifest names none and lets the
    /// build place calls, and there are calls to price by.
    pub(super) fn races(&self, fast: bool, prove: bool) -> bool {
        prove && !fast && !self.allow_oversize && self.build.auto_inline()
            && self.build.open_frames() && !self.selected().is_empty()
    }

    /// Try the other set, now that `out/` has a layout with a proof. Gives the
    /// bytes in `out/` where they are others, and the exports it was given
    /// where the outcome may be kept. `held` gets the files of the layout taken.
    pub(super) fn race(&self, runs: u64, held: &mut Held) -> Result<(Option<Vec<u8>>, Option<BTreeMap<String, Outcome>>)> {
        let start = std::time::Instant::now();
        self.plans.lock().unwrap().clear();
        let mut stats = Trials { strict: self.strict_trials, ..Default::default() };
        let mut rival = Rival { plan: ExportPlan { rival: true, ..self.plan(Form::Plain) }, costs: vec![], lost: vec![], proving: false };
        let file = |dir: &Path| dir.join(&self.name).with_extension("costs.json");
        let mut costs: Plans = serde_json::from_str(&fs::read_to_string(file(held.dir.path()))?)?;
        if let Some(why) = unseen(&costs) {
            println!("Other frames not tried · {why}");
            return Ok((None, held.plans.take()));
        }
        costs.plans[costs.taken].proof = Proof::Checked;
        let raced = match self.try_rival(runs, &costs.plans[costs.taken], &mut rival, &mut stats) {
            Ok(raced) => {
                if let Raced::Lost(why) = &raced {
                    eprintln!("Other frames not taken · {why}");
                }
                raced
            }
            Err(e) => {
                let error = told(e);
                lost(&mut stats, &error)?;
                Raced::Lost(reason(&error))
            }
        };
        if let Raced::None = raced {
            costs.plans[costs.taken].proof = Proof::Marked;
        } else {
            stats.report();
        }
        costs.plans.append(&mut rival.costs);
        costs.discarded.append(&mut rival.lost);
        let won = match raced {
            Raced::None => None,
            Raced::Lost(why) => {
                costs.plans[costs.taken].proof = Proof::Marked;
                costs.discarded.push(Discarded { plan: serde_json::to_value(&rival.plan)?, why });
                if rival.proving {
                    self.export(&self.plan(Form::Plain))?;
                    self.check_proof(false, Path::new("out"))?;
                }
                None
            }
            Raced::Won(stage, code) => {
                costs.taken = costs.plans.len() - 1;
                costs.plans[costs.taken].proof = Proof::Marked;
                println!("Took other frames · {} B in {:.1?}", code.len(), start.elapsed());
                held.dir = stage;
                Some(code)
            }
        };
        let text = serde_json::to_string_pretty(&costs)? + "\n";
        write_new(file(held.dir.path()), &text)?;
        match &won {
            Some(code) => {
                let stage = self.stage()?;
                files_to(held.dir.path(), stage.path())?;
                self.promote(stage.path(), code, true)?;
            }
            None => write_new(file(Path::new("out")), &text)?,
        }
        let mut plans = std::mem::take(&mut *self.plans.lock().unwrap());
        let whole = stats.unanswered() == 0 && plans.values().all(Option::is_some);
        if !whole {
            eprintln!("Other frames have no answer yet. The next build tries them again");
        }
        let known = held.plans.take().filter(|_| whole).map(|mut known| {
            known.extend(std::mem::take(&mut plans).into_iter().filter_map(|(plan, made)| Some((plan, made?))));
            known
        });
        Ok((won, known))
    }

    fn try_rival(&self, runs: u64, held: &Costs, rival: &mut Rival, stats: &mut Trials) -> Result<Raced> {
        let start = std::time::Instant::now();
        let key = self.plan_key()?;
        let plain = self.plan(Form::Plain);
        let list = |module: &str| -> Result<Vec<String>> {
            let names = fs::read_to_string(format!("{module}.frames"))?;
            Ok(names.lines().map(|name| name.trim_end_matches(".counted")).filter(|name| *name != "-").map(str::to_owned).collect())
        };
        let own = list(plain.module())?;
        // Spare the export that has nothing to find.
        if plain.set == FrameSet::Source {
            let source = fs::read_to_string(format!("{}.source", plain.module()))?;
            if helpers(&source).iter().all(|name| own.iter().any(|o| o == name)) {
                return Ok(Raced::None);
            }
        }
        let module = if plain.set == FrameSet::Discover {
            plain.module().to_owned()
        } else {
            rival.plan.set = FrameSet::Discover;
            self.trial_export(&rival.plan, &key)?
        };
        let found = list(&module)?;
        // Those of the source stay under any list.
        if plain.set == FrameSet::Source && found.iter().all(|name| own.contains(name)) {
            return Ok(Raced::None);
        }
        let (mut names, mut wider) = self.worth(&module, &found, runs, stats)?;
        if plain.set == FrameSet::Source {
            for names in [&mut names, &mut wider] {
                names.retain(|name| !own.contains(name));
            }
        }
        let known = |names: &[String]| match plain.set {
            FrameSet::Source => names.is_empty(),
            _ => names.len() == found.len(),
        };
        if known(&names) {
            return Ok(Raced::None);
        }
        let mut sets = VecDeque::from([names]);
        if wider != sets[0] && !known(&wider) {
            sets.push_back(wider);
        }
        let Ranking { layouts, report, tmp } = loop {
            let names = sets.pop_front().unwrap();
            rival.plan.set = FrameSet::of(Some(&names));
            let module = self.trial_export(&rival.plan, &key)?;
            if fs::read(format!("{module}.graph"))? == fs::read("Export.graph")? {
                return Ok(Raced::None);
            }
            println!("Trying other frames · {} · {OFF}", if names.is_empty() { "those of the source".into() } else { names.join(", ") });
            match self.compete_in(&rival.plan, &module, false, runs, stats, start) {
                Ok(ranking) => break ranking,
                Err(e) => {
                    let error = told(e);
                    if sets.is_empty() || !settled(&error) {
                        return Err(error.into());
                    }
                    let why = reason(&error);
                    eprintln!("Other frames have no layout · {why}");
                    rival.lost.push(Discarded { plan: serde_json::to_value(&rival.plan)?, why });
                }
            }
        };
        let record = Record::of(self, &Default::default())?;
        let (mut tried, mut why, mut refused) = (BTreeSet::new(), None, BTreeSet::new());
        for layout in &layouts {
            let costs = record.measure(layout)?;
            if let Some(dearer) = loses(&costs, held, runs) {
                if rival.costs.is_empty() {
                    rival.costs.push(costs);
                }
                why.get_or_insert(dearer);
                continue;
            }
            rival.costs.push(costs);
            // From here on its files take the place of the other's.
            rival.proving = true;
            let stage = self.stage()?;
            let mut proof = || -> Result<Option<Vec<u8>>> {
                if let Layout::Whole(_) = layout {
                    self.stage_plan(layout.plan())?;
                }
                let code = self.place(layout, stage.path())?;
                if !tried.insert(code.clone()) {
                    return Ok(None);
                }
                if let Layout::Split(bundle) = layout {
                    self.generate_partition(bundle, tmp.path())?;
                }
                self.check_proof(false, stage.path())?;
                Ok(Some(code))
            };
            match capacity::within(RIVAL_MB, &mut proof) {
                Ok(Some(code)) => {
                    self.announce(layout, &report, "out");
                    return Ok(Raced::Won(stage, code));
                }
                Ok(None) => drop(rival.costs.pop()),
                Err(e) => {
                    // Only a refusal is written down as one.
                    let error = told(stats.unproved(diag::placed(self, stage.path(), e))?);
                    rival.costs.last_mut().unwrap().proof = Proof::Refused;
                    why.get_or_insert(reason(&error));
                    // Where two layouts fail alike, so will the rest.
                    if no_proof(&error).is_some_and(|d| !refused.insert((d.stage, d.rule, d.node))) {
                        break;
                    }
                }
            }
            if tried.len() == PROOFS {
                break;
            }
        }
        Ok(Raced::Lost(why.unwrap_or_else(|| "the search left no layout".into())))
    }

    /// The frames of the export in `module` that are worth their calls, which
    /// one layout of it counts. Where it has none the loops are taken to have
    /// a fixed number of turns. And those with the ones that have a single
    /// caller: they save no bytes, but the stack may not do without them.
    fn worth(&self, module: &str, found: &[String], runs: u64, stats: &mut Trials) -> Result<(Vec<String>, Vec<String>)> {
        let input = format!("{module}.graph");
        let graph = crate::read_graph(&input);
        let cases = self.workload("Export")?;
        let tmp = tempfile::tempdir_in(".")?;
        let library = (!self.no_cache).then(|| cache::Key::library(self)).transpose()?;
        let count = |(i, flags): (usize, &&str)| -> Result<BTreeMap<usize, u64>> {
            let out = tmp.path().join(i.to_string());
            let spec = Spec::new(most(None)).and(&format!("--runs {runs} --turns {MODEL_TURNS} {flags}"));
            cache::layout(&Job::new(&input, &out, spec), library.as_ref())?;
            let path = out.join("code");
            let code = bytes(fs::read_to_string(path.with_extension("hex"))?.trim())?;
            Ok(profile::sample(&path, &code, &cases, INLINE_LIMIT)?.calls)
        };
        let mut calls = None;
        for job in DEV.iter().enumerate() {
            match count(job).map_err(told) {
                Ok(counted) => {
                    calls = Some(counted);
                    break;
                }
                Err(e) => drop(stats.skip("the count of calls", e)?),
            }
        }
        let names = spans::frames(module, &graph)?;
        if names.iter().all(|name| name == "-") {
            // Which body is which frame is not known.
            return Ok((found.to_vec(), found.to_vec()));
        }
        let names: Vec<_> = names.iter().map(String::as_str).collect();
        let weight = cases.iter().map(Case::weight).sum();
        let measured = calls.as_ref().map(|calls| (calls, weight));
        let worth = crate::frame_plan::priced(&graph, &names, measured, MODEL_TURNS, tarn::codegen::OSAKA_BYTE, runs);
        let sites = crate::frame_plan::sites(&graph);
        let alone = |name: &str| names.iter().position(|n| *n == name).is_some_and(|j| sites[j] <= 1);
        let of = |keep: &dyn Fn(&str) -> bool| found.iter().filter(|name| keep(name)).cloned().collect();
        Ok((of(&|name| worth.contains(&name)), of(&|name| worth.contains(&name) || alone(name))))
    }
}

/// Say that the other set is lost by `error`, which is no answer of it unless a
/// limit or a rule gave it. A strict build ends with any other.
fn lost(stats: &mut Trials, error: &str) -> Result<()> {
    stats.skip("other frames", error)?;
    if strict_candidates() && !settled(error) {
        return Err(error.into());
    }
    Ok(())
}

/// Why the other set may not be compared at all. A frame that no case runs looks
/// free, and what it costs a method that no case calls would not be seen.
fn unseen(held: &Plans) -> Option<String> {
    (!held.uncalled.is_empty()).then(|| format!("no case calls {}", held.uncalled.join(", ")))
}

/// Why `new` does not take the place of `held`: a case costs more, or gas
/// and deployment together do. At one total the less gas wins.
fn loses(new: &Costs, held: &Costs, runs: u64) -> Option<String> {
    let dearer = costs::dearer(new, held);
    if !dearer.is_empty() {
        return Some(dearer.join(", "));
    }
    let price = |c: &Costs| {
        let (gas, weight) = c.cases.values().fold((0u128, 0u128), |(gas, weight), call| {
            let used = match call.ran {
                costs::Ran::Returned(gas) | costs::Ran::Reverted(gas) => gas,
                costs::Ran::Unmeasured(_) => 0,
            };
            (gas + u128::from(used) * u128::from(call.weight), weight + u128::from(call.weight))
        });
        Some((split::objective(c.deploy?, gas, runs, weight), gas))
    };
    match (price(new), price(held)) {
        (Some(new), Some(old)) if new < old => None,
        (Some((_, new)), Some((_, old))) => Some(format!("no cheaper with its deployment: {old} → {new} gas")),
        _ => Some("it has no price of a deployment".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::project::costs::{Call, Ran};

    fn costs(deploy: Option<u64>, cases: &[(&str, u64, Ran)]) -> Costs {
        let case = |(name, weight, ran): &(&str, u64, Ran)| (name.to_string(), Call { input: String::new(), weight: *weight, ran: ran.clone() });
        Costs { plan: serde_json::Value::Null, cases: cases.iter().map(case).collect(), bytes: 0, satellites: vec![], rom: None, deploy, proof: Proof::Untried }
    }

    #[test]
    fn a_set_is_taken_only_where_no_case_and_no_total_is_dearer() {
        // Arrange: at 100 calls each gas of a call is worth 100 of deployment.
        use Ran::*;
        let held = costs(Some(10_000), &[("a", 1, Returned(500)), ("b", 0, Returned(70)), ("c", 0, Reverted(30))]);
        let new = |deploy, a, b, c| costs(deploy, &[("a", 1, Returned(a)), ("b", 0, Returned(b)), ("c", 0, Reverted(c))]);
        let why = |new: Costs| loses(&new, &held, 100).unwrap_or_default();

        // Act and Assert
        assert_eq!(why(new(Some(10_000), 499, 70, 46)), "");
        // At one total the less gas wins.
        assert_eq!(why(new(Some(10_100), 499, 70, 30)), "");
        assert_eq!(why(new(Some(9_999), 500, 70, 30)), "");
        // A case outside of the workload counts as much as one in it.
        assert_eq!(why(new(Some(10_000), 400, 71, 30)), "b: 70 → 71 gas (+1)");
        assert_eq!(why(new(Some(10_000), 400, 70, 47)), "c: 30 → 47 gas (+17)");
        assert!(why(new(Some(10_101), 499, 70, 30)).starts_with("no cheaper with its deployment"));
        assert!(why(new(Some(10_000), 500, 70, 30)).starts_with("no cheaper with its deployment"));
        assert_eq!(why(new(None, 400, 70, 30)), "it has no price of a deployment");
        assert!(why(costs(Some(1), &[("a", 1, Returned(1)), ("b", 0, Unmeasured("halted".into())), ("c", 0, Reverted(30))])).starts_with("b: not measured"));
    }

    #[test]
    fn a_method_that_no_case_calls_leaves_the_frames_as_they_are() {
        // Arrange
        let plans = |uncalled: &[&str]| Plans {
            version: 1, taken: 0, uncalled: uncalled.iter().map(|s| s.to_string()).collect(),
            plans: vec![costs(Some(1), &[("a", 1, Ran::Returned(1))])], discarded: vec![],
        };

        // Act and Assert
        assert_eq!(unseen(&plans(&[])), None);
        assert_eq!(unseen(&plans(&["pick", "rare"])).unwrap(), "no case calls pick, rare");
    }

    #[test]
    fn an_error_of_the_compiler_is_never_an_answer_of_the_other_set() {
        // Arrange: a refusal, a limit, a bug, a process that something stopped
        // and a runtime with a wrong answer.
        let said = |kind: &str| format!(r#"TARN_TRIAL_DIAG:{{"kind":"{kind}","stage":"Gen","rule":"run","detail":"why"}}"#);
        let bug = "error: (kernel) declaration type mismatch".to_owned();
        let errors = [refusal("layout", "none", "no"), over_memory(3500), bug, said("internal"), unfinished("ended by signal 9"), said("miscompile")];

        // Act: whether the build goes on, and whether the outcome may be kept.
        let after = |strict| errors.each_ref().map(|error| {
            let mut stats = Trials { strict, ..Default::default() };
            lost(&mut stats, error).ok().map(|()| stats.unanswered() == 0)
        });

        // Assert
        assert_eq!(after(false), [Some(true), Some(true), Some(false), Some(false), Some(false), None]);
        assert_eq!(after(true), [Some(true), Some(true), None, None, None, None]);
    }

    #[test]
    fn a_method_and_a_private_function_are_no_helpers() {
        // Arrange
        let source = "entry wrapper\nentry abi src/Main.lean:9 7 1 twice(uint256)(uint256)\nentry apply src/Main.lean:9 twice\n\
            twice site.apply src/Main.lean:9:4 twice\ntwice apply src/Main.lean:9 _private.Export.0.product\ntwice return src/Main.lean:9 -\n";

        // Act and Assert
        assert!(helpers(source).is_empty());
        assert_eq!(helpers(&format!("{source}twice apply src/Main.lean:10 Lib.step\n")), BTreeSet::from(["Lib.step"]));
    }

    #[test]
    fn a_list_leaves_no_choice_open() {
        for (build, races) in [
            ("", true),
            ("[build]\nframes = 'auto'", true),
            ("[build]\nsplit = 'auto'", true),
            ("[build]\nframes = []", false),
            ("[build]\nframes = ['f']", false),
            ("[build]\nsplit = 'auto'\nframes = ['f']", false),
            ("[build]\ninline = 'never'", false),
        ] {
            let case = "\n[[test]]\nname = 'a'\nargs = [1]\nreturns = [1]";
            let project: Project = toml::from_str(&format!("name = 'example'\n{build}{case}")).unwrap();
            assert_eq!(project.races(false, true), races, "{build}");
            assert!(!project.races(true, true) && !project.races(false, false), "{build}");
            let without: Project = toml::from_str(&format!("name = 'example'\n{build}")).unwrap();
            assert!(!without.races(false, true), "{build}");
        }
    }
}

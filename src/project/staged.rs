//! Temporary source checkpoints for large lifted entries. The generated
//! chain is reconstructed from its imports for proof-only builds and audit.
use super::*;
use super::parts::{code, plan, required, MADE, MOST};

pub(super) const STAGED: &str = "/- Staged source equation. -/\n";

pub(super) fn active(witness: &str) -> bool {
    fs::read_to_string(audit::module_path(&code(witness))).is_ok_and(|s| s.lines().nth(1) == Some(STAGED.trim_end()))
}

fn stage_count(witness: &str) -> usize {
    let text = fs::read_to_string(audit::module_path(&format!("{witness}.Entry"))).unwrap_or_default();
    let prefix = format!("import {witness}.Stage");
    text.lines().find_map(|l| l.strip_prefix(&prefix)?.parse::<usize>().ok())
        .filter(|&n| n <= MOST).unwrap_or(0)
}

fn continuations(witness: &str, entry: &str, count: usize) -> Vec<(String, String)> {
    let mut previous = "Main".to_owned();
    let mut modules = vec![];
    for i in 1..=count {
        let text = format!("{MADE} Do not edit. -/\nimport {previous}\nimport Tarn.Tx.Reader\n\ntx_continue {entry}\n");
        previous = format!("{witness}.Stage{i}");
        modules.push((previous.clone(), text));
    }
    modules.push((format!("{witness}.Entry"), format!("{MADE} Do not edit. -/\nimport {previous}\n")));
    modules
}

pub(super) fn prepare_source(log: &str, witness: &str, entry: &str) -> Result<Option<String>> {
    let Some(count) = plan(log, "Main", "source", Some(entry))? else { return Ok(None) };
    for (module, text) in continuations(witness, entry, count) {
        write_changed(&audit::module_path(&module).to_string_lossy(), &text)?;
    }
    let module = format!("{witness}.Entry");
    progress::lake_build(&[&format!("+{module}")])?;
    Ok(Some(module))
}

// A source module names its last batch directly. Do not infer proof
// membership from files left by an older, larger build.
fn turn_count(witness: &str) -> usize {
    let source = fs::read_to_string(audit::module_path(&format!("{witness}.Source"))).unwrap_or_default();
    let prefix = format!("import {witness}.Turns");
    source.lines().find_map(|line| line.strip_prefix(&prefix)?.parse::<usize>().ok())
        .filter(|&i| i < MOST).map_or(0, |i| i + 1)
}

fn turn_module(witness: &str, entry: &str, i: usize) -> (String, String) {
    let previous = if i == 0 { format!("{witness}.Actions") } else { format!("{witness}.Turns{}", i-1) };
    (format!("{witness}.Turns{i}"), format!("{MADE} Do not edit. -/\nimport {previous}\n\ntx_turns {entry}\n"))
}

// The action proof can be as large as the comparison of its loops
// with the trie. Serialize them in separate processes before Data.
// For a small entry both commands find the equation in Main.
pub(super) fn source(witness: &str, entry: &str) -> Vec<(String, String)> {
    if !active(witness) && !packed::built() { return vec![]; }
    let mut modules = if active(witness) { continuations(witness, entry, stage_count(witness)) } else { vec![] };
    let before = modules.last().map_or("Main", |(name, _)| name.as_str());
    let actions = format!("{}.Actions", witness);
    let header = format!("{MADE} Do not edit. -/\n");
    let first = format!("{header}import {before}\nimport Tarn.Tx.Reader\n\ntx_actions {}\n", entry);
    modules.push((actions, first));
    modules.extend((0..turn_count(witness)).map(|i| turn_module(witness, entry, i)));
    let previous = &modules.last().unwrap().0;
    modules.push((format!("{}.Source", witness), format!("{header}import {previous}\n\ntx_link {}\n", entry)));
    modules
}

pub(super) fn write(witness: &str, entry: &str) -> Result<()> {
    for (module, text) in source(witness, entry) {
        write_changed(&audit::module_path(&module).to_string_lossy(), &text)?;
    }
    Ok(())
}

// A bounded proof reports when it needs another module. Only a
// completed entry can satisfy the final tx_link and tx_segments.
pub(super) fn make(witness: &str, entry: &str) -> Result<()> {
    if !active(witness) && !packed::built() { return Ok(()); }
    write(witness, entry)?;
    let previous = turn_count(witness);
    for i in 0..MOST {
        let (module, text) = turn_module(witness, entry, i);
        write_changed(&audit::module_path(&module).to_string_lossy(), &text)?;
        let log = progress::lake_build(&[&format!("+{module}")])?;
        match required(&log, &module, "turns", Some(entry))? {
            0 => {}
            1 => continue,
            _ => return Err("invalid turn plan".into()),
        }
        let text = format!("{MADE} Do not edit. -/\nimport {module}\n\ntx_link {}\n", entry);
        write_changed(&audit::module_path(&format!("{}.Source", witness)).to_string_lossy(), &text)?;
        for j in i+1..previous {
            let path = audit::module_path(&format!("{}.Turns{j}", witness));
            if fs::read_to_string(&path).is_ok_and(|text| text.starts_with(MADE)) { fs::remove_file(path)?; }
        }
        return Ok(());
    }
    Err("source comparison exceeded the module limit".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn turn_batches_chain_from_actions() {
        let (first, text) = turn_module("Contract.Witness", "dispatch", 0);
        assert_eq!(first, "Contract.Witness.Turns0");
        assert!(text.ends_with("import Contract.Witness.Actions\n\ntx_turns dispatch\n"));
        let (_, text) = turn_module("Contract.Witness", "dispatch", 1);
        assert!(text.ends_with(&format!("import {first}\n\ntx_turns dispatch\n")));
    }

    #[test]
    fn source_stages_follow_the_plan_count() {
        assert!(source("Witness", "dispatch").is_empty());
        let chain = continuations("Contract.Witness", "dispatch", 2);
        assert_eq!(chain.len(), 3);
        assert!(chain[0].1.contains("import Main\n"));
        assert!(chain[1].1.contains("import Contract.Witness.Stage1\n"));
        assert!(chain[2].1.ends_with("import Contract.Witness.Stage2\n"));
    }
}

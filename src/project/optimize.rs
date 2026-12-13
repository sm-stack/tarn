use super::*;

const FAST: &str = "--beam 1 --moves 1 --swap 1 --again 0 --hot 0";
// A single move sometimes cannot even bring both operands to the top.
// Retry only a failed layout in development. Keep that result in the
// deployment competition as well, so optimizing cannot make it dearer.
const DEV: &[&str] = &[FAST, "--beam 2 --moves 5 --swap 6 --again 0 --hot 0"];
const SEARCH: &[&str] = &[
    // Also compete with the low-level compiler at its normal search width.
    "--hot 0",
    "--hot 1",
    "--hot 1 --pin 1",
    "--hot 1 --stride-bounds 1",
    "--hot 1 --lanes 1 --lazy-mod 1",
    "--hot 1 --align-turns 1 --fuse-count 1 --deep-operands 1",
];
const CASCADE: &str = "--hot 1 --cascade 1";

struct Candidate {
    path: PathBuf,
    code: Vec<u8>,
    gas: u64,
    price: u128,
    plan: String,
}

impl Candidate {
    fn read(path: PathBuf, runs: u64, plan: &str) -> Result<Self> {
        let code = bytes(fs::read_to_string(path.with_extension("hex"))?.trim())?;
        let model = fs::read_to_string(path.with_extension("gas"))?;
        let gas = model
            .lines()
            .next()
            .and_then(|s| s.strip_prefix("gas "))
            .ok_or("missing gas model")?
            .parse()?;
        // Structured::hot_cost includes nested turns. A straight-line
        // witness already accounts for every iteration in its gas.
        let price = if path.with_extension("plan").exists() {
            fs::read_to_string(path.with_extension("cost"))?.parse()?
        } else {
            crate::cost(gas, code.len(), runs)
        };
        Ok(Self {
            path,
            code,
            gas,
            price,
            plan: plan.into(),
        })
    }

    fn publish(&self, dir: &str, name: &str) -> Result<()> {
        fs::create_dir_all(dir)?;
        let dst = Path::new(dir).join(name);
        for ext in ["ir", "facts", "gas", "low", "rewrite", "plan", "wit"] {
            let from = self.path.with_extension(ext);
            let to = dst.with_extension(ext);
            if from.exists() {
                fs::copy(from, to)?;
            } else if to.exists() {
                fs::remove_file(to)?;
            }
        }
        fs::write(dst.with_extension("frames"), &self.plan)?;
        fs::write(dst.with_extension("hex"), evmrun::to_hex(&self.code))?;
        Ok(())
    }
}

fn consider(best: &mut Option<Candidate>, c: Candidate) {
    let size = c.code.len();
    if (1..=CODE_LIMIT).contains(&size)
        && best
            .as_ref()
            .is_none_or(|b| (c.price, size) < (b.price, b.code.len()))
    {
        *best = Some(c);
    }
}

// Compete across both frame plans before accepting a cascade. Equal prices
// preserve the existing layout, even if cascading would save a few bytes.
fn winner(base: Option<Candidate>, cascade: Option<Candidate>) -> Option<Candidate> {
    match (base, cascade) {
        (Some(b), Some(c)) if c.price < b.price => Some(c),
        (b, c) => b.or(c),
    }
}

impl Project {
    pub(super) fn build(&self, fast: bool, runs: u64, dir: &str) -> Result<Vec<u8>> {
        let start = std::time::Instant::now();
        self.export("")?;
        let mut forms = vec![("Export", String::new())];
        let names = fs::read_to_string("Export.frames")?;
        if !fast && !names.is_empty() {
            let plan = crate::frame_plan::plan(
                &crate::read_graph("Export.graph"),
                &names.split_whitespace().collect::<Vec<_>>(),
                4000,
                8,
            );
            if !plan.is_empty() {
                match self.export(&plan) {
                    Ok(module) => forms.push((module, plan)),
                    Err(e) => eprintln!("Skipping frame expansion: {e}"),
                }
            }
        }

        // Low-level compilation may exit on a layout failure. Run each
        // search independently and retain the complete winning proof input.
        let tmp = tempfile::tempdir_in(".")?;
        let mut best = None;
        let mut cascade = None;
        let mut failure = String::new();
        let mut failed_module = "Export";
        for (module, plan) in forms {
            // Permuting multiple wide loop states can dominate every
            // search. Use the backend's fixed source ordering in that case.
            let graph = crate::read_graph(&format!("{module}.graph"));
            let loops: Vec<_> = std::iter::once(&graph.graph)
                .chain(graph.bodies.iter().map(|b| &b.graph))
                .flat_map(|g| &g.loops)
                .filter(|lp| lp.count.is_some())
                .collect();
            let wide =
                loops.len() > 1 && loops.iter().any(|lp| lp.init.len() + lp.ainit.len() >= 5);
            let mut dev_built = false;
            for (i, flags) in DEV.iter().chain(SEARCH).chain([&CASCADE]).enumerate() {
                let dev = i < DEV.len();
                if (dev && dev_built) || (!dev && fast) {
                    continue;
                }
                let out = tmp.path().join(format!("{module}-{i}"));
                let mut cmd = Command::new(env::current_exe()?);
                cmd.arg("__candidate")
                    .arg(format!("{module}.graph"))
                    .arg(&out)
                    .args(["--runs", &runs.to_string(), "--turns", "8"])
                    .args(flags.split_whitespace());
                if wide {
                    cmd.args(["--shapes", "0"]);
                }
                if wide && !dev {
                    cmd.args(["--beam", "3", "--moves", "3", "--swap", "6", "--again", "0"]);
                } else if !dev && *flags != "--hot 0" {
                    cmd.args(["--beam", "6", "--moves", "4", "--swap", "6", "--again", "0"]);
                }
                // Straight-line searches may print all refusals to stdout
                // and exit successfully without emitting a runtime.
                let log = match run_command(&mut cmd) {
                    Ok(log) => log,
                    Err(e) => {
                        failed_module = module;
                        failure = e.to_string();
                        continue;
                    }
                };
                let mut emitted = false;
                for stem in ["code", "code-loop"] {
                    let path = out.join(stem);
                    if path.with_extension("hex").exists() {
                        emitted = true;
                        let candidate = Candidate::read(path, runs, &plan)?;
                        if candidate.code.len() > CODE_LIMIT {
                            failed_module = module;
                            failure =
                                format!("layout exceeds EIP-170 ({} bytes)", candidate.code.len());
                        }
                        dev_built |= dev && (1..=CODE_LIMIT).contains(&candidate.code.len());
                        if *flags == CASCADE {
                            consider(&mut cascade, candidate);
                        } else {
                            consider(&mut best, candidate);
                        }
                    }
                }
                if !emitted {
                    failed_module = module;
                    failure = String::from_utf8_lossy(&log).into_owned();
                }
            }
        }
        let cascade_path = cascade.as_ref().map(|c| c.path.clone());
        let best = winner(best, cascade).ok_or_else(|| {
            let reason = spans::diagnostic(failed_module, &self.entry, &failure);
            format!("no deployable layout (EIP-170 limit {CODE_LIMIT} B)\n{reason}")
        })?;
        if cascade_path.as_ref() == Some(&best.path) {
            println!("  Selected cascade (--cascade 1)");
        }
        let module = if best.plan.is_empty() {
            "Export"
        } else {
            "Planned"
        };
        let signatures = self.abi(module)?;
        best.publish(dir, &self.name)?;
        if dir == "out" {
            let sol = Path::new(dir).join(&self.name).with_extension("sol");
            if sol.exists() {
                fs::remove_file(sol)?;
            }
            self.artifacts(&best.code, &signatures)?;
            println!(
                "  .adder/out/{}.abi.json · .adder/out/{}.creation.hex",
                self.name, self.name
            );
        }
        spans::save(
            &Path::new(dir).join(&self.name),
            module,
            &self.entry,
            &best.code,
        )?;
        println!(
            "Built {} ({}, {:.2?})",
            self.name,
            if fast {
                "fast".into()
            } else {
                format!("{runs} runs")
            },
            start.elapsed()
        );
        println!(
            "  Runtime {} B · EIP-170 headroom {} B · modelled gas {} (one turn per loop)",
            best.code.len(),
            CODE_LIMIT - best.code.len(),
            best.gas
        );
        println!("  .adder/{dir}/{}.hex", self.name);
        Ok(best.code)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_regressions_and_enforces_eip170_before_comparing_prices() {
        let make = |size, gas, runs| Candidate {
            code: vec![0; size],
            gas,
            price: crate::cost(gas, size, runs),
            path: PathBuf::new(),
            plan: String::new(),
        };
        let mut best = None;
        consider(&mut best, make(CODE_LIMIT + 1, 1, 200));
        assert!(best.is_none());
        consider(&mut best, make(CODE_LIMIT, 100, 200));
        consider(&mut best, make(CODE_LIMIT - 1, 102, 200));
        assert_eq!(best.as_ref().unwrap().gas, 100);
        let mut cascade = None;
        consider(&mut cascade, make(CODE_LIMIT + 1, 1, 200));
        consider(&mut cascade, make(CODE_LIMIT - 2, 102, 200));
        let best = winner(best, cascade);
        assert_eq!(best.as_ref().unwrap().gas, 100);
        let mut cascade = None;
        consider(&mut cascade, make(CODE_LIMIT - 3, 102, 200));
        assert_eq!(winner(best, cascade).unwrap().gas, 102);
    }
}

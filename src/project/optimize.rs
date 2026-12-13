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
// Large structured kernels can spend most of the build trying the same
// loop order for each individual optimization. Group those trials when
// the project asks for a bounded search. Keep the plain layout in DEV.
const BOUNDED_SEARCH: &[&str] = &[
    "--hot 1 --align-turns 1 --fuse-count 1",
    "--hot 1 --pin 1 --stride-bounds 1 --lanes 1 --lazy-mod 1 --cascade 1",
];

fn searches(bounded: bool) -> impl Iterator<Item = &'static str> {
    let (variants, last) = if bounded {
        (BOUNDED_SEARCH, None)
    } else {
        (SEARCH, Some(CASCADE))
    };
    DEV.iter().chain(variants).copied().chain(last)
}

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

    // Keep a single objective throughout a competition. The model price
    // survives only for builds without a workload.
    fn measure(&mut self, cases: &[Case]) -> Result<()> {
        let mut total = 0u128;
        for case in cases {
            let out = case
                .measure(&self.code, "")
                .map_err(|e| format!("test '{}' failed in revm: {e}", case.name))?;
            total += u128::from(out.gas);
        }
        self.price = total;
        Ok(())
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

// Preserve the strict model improvement rule for cascade. With measurements
// every layout competes on execution gas, then runtime size.
fn winner(
    base: Option<Candidate>,
    cascade: Option<Candidate>,
    measured: bool,
) -> Option<Candidate> {
    match (base, cascade) {
        (Some(b), Some(c))
            if c.price < b.price
                || (measured && c.price == b.price && c.code.len() < b.code.len()) =>
        {
            Some(c)
        }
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
        let measured = !fast && !self.test.is_empty();
        let mut measured_count = 0;
        let mut rejected = None;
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
            // Each precompile emits a status and an output projection. Multiple
            // calls keep wide argument lists live through the layout search.
            let many_calls = std::iter::once(&graph.graph)
                .chain(graph.bodies.iter().map(|b| &b.graph))
                .any(|g| {
                    g.nodes
                        .iter()
                        .filter(|n| matches!(n, adder::graph::FNode::Pre(..)))
                        .count()
                        > 2
                });
            let mut dev_built = false;
            for (i, flags) in searches(self.bounded_layout).enumerate() {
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
                if self.bounded_layout {
                    // Keep wide joins deterministic and reserve room for deep
                    // operands in array loops, including during development.
                    cmd.args([
                        "--bounded-joins",
                        "1",
                        "--places",
                        "32",
                        "--deep-operands",
                        "1",
                    ]);
                }
                if wide || self.bounded_layout {
                    cmd.args(["--shapes", "0"]);
                }
                if (wide || many_calls || self.bounded_layout) && !dev {
                    cmd.args(["--beam", "3", "--moves", "3", "--swap", "6", "--again", "0"]);
                } else if !dev && flags != "--hot 0" {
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
                        let mut candidate = Candidate::read(path, runs, &plan)?;
                        if !(1..=CODE_LIMIT).contains(&candidate.code.len()) {
                            failed_module = module;
                            failure =
                                format!("invalid runtime size ({} bytes)", candidate.code.len());
                            continue;
                        }
                        if measured {
                            if let Err(e) = candidate.measure(&self.test) {
                                rejected = Some(e);
                                continue;
                            }
                            measured_count += 1;
                        }
                        dev_built |= dev;
                        if flags.ends_with("--cascade 1") {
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
        let best = winner(best, cascade, measured).ok_or_else(|| {
            if let Some(e) = rejected {
                return format!("no candidate passed the configured tests\n{e}");
            }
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
        if measured {
            println!(
                "  Measured revm gas {} total · {} tests · {measured_count} passing candidates",
                best.price,
                self.test.len()
            );
        }
        println!("  .adder/{dir}/{}.hex", self.name);
        Ok(best.code)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_layout_is_opt_in_and_keeps_the_development_candidates() {
        let manifest = "name = 'example'\nentry = 'entry'\n";
        let default: Project = toml::from_str(manifest).unwrap();
        assert!(!default.bounded_layout);
        assert!(searches(default.bounded_layout).eq(DEV
            .iter()
            .chain(SEARCH)
            .chain([&CASCADE])
            .copied()));
        let bounded: Project = toml::from_str(&format!("{manifest}bounded_layout = true")).unwrap();
        assert!(bounded.bounded_layout);
        assert!(searches(bounded.bounded_layout).eq(DEV.iter().chain(BOUNDED_SEARCH).copied()));
    }

    #[test]
    fn revm_beats_the_model_and_ties_favor_smaller_runtimes() {
        let cases = [toml::from_str::<Case>("name = 'stop'\nreturns = []").unwrap()];
        let measured = |code: &[u8], price| {
            let mut c = Candidate {
                code: code.to_vec(),
                gas: 0,
                price,
                path: PathBuf::new(),
                plan: String::new(),
            };
            c.measure(&cases)?;
            Ok::<_, Box<dyn std::error::Error>>(c)
        };
        let mut best = None;
        // PUSH0 POP STOP costs 4. STOP with unreachable data costs 0.
        let slow = measured(&[0x5f, 0x50, 0], 1).unwrap();
        assert_eq!(slow.price, 4);
        consider(&mut best, slow);
        consider(&mut best, measured(&[0; 4], 9999).unwrap());
        assert_eq!(best.as_ref().unwrap().price, 0);
        let cascade = measured(&[0], 9999).unwrap();
        assert_eq!(winner(best, Some(cascade), true).unwrap().code, [0]);
        assert!(measured(&[0x5f, 0x5f, 0xfd], 0).is_err());
    }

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
        let best = winner(best, cascade, false);
        assert_eq!(best.as_ref().unwrap().gas, 100);
        let mut cascade = None;
        consider(&mut cascade, make(CODE_LIMIT - 3, 102, 200));
        assert_eq!(winner(best, cascade, false).unwrap().gas, 102);
    }
}

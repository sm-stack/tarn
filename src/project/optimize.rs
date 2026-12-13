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
        let mut failure = String::new();
        for (module, plan) in forms {
            let mut dev_built = false;
            for (i, flags) in DEV.iter().chain(SEARCH).enumerate() {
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
                if !dev && *flags != "--hot 0" {
                    cmd.args(["--beam", "6", "--moves", "4", "--swap", "6", "--again", "0"]);
                }
                if let Err(e) = run_command(&mut cmd) {
                    failure = e.to_string();
                    continue;
                }
                for stem in ["code", "code-loop"] {
                    let path = out.join(stem);
                    if path.with_extension("hex").exists() {
                        let candidate = Candidate::read(path, runs, &plan)?;
                        dev_built |= dev && (1..=CODE_LIMIT).contains(&candidate.code.len());
                        consider(&mut best, candidate);
                    }
                }
            }
        }
        let best = best.ok_or_else(|| {
            format!("no deployable layout (EIP-170 limit {CODE_LIMIT} B)\n{failure}")
        })?;
        best.publish(dir, &self.name)?;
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
        consider(&mut best, make(CODE_LIMIT - 3, 102, 200));
        assert_eq!(best.unwrap().gas, 102);
    }
}

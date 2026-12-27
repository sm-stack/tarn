//! A build owns a bounded set of lazy, single-request-at-a-time Lean writers.
//! Only the proof text crosses back into the normal kernel verification path.
use super::*;
use serde_json::{json, Value};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdout, Stdio};
use std::sync::{Condvar, Mutex};

pub(super) struct Pool {
    binary: PathBuf,
    pub fingerprint: String,
    cap_kib: u64,
    slots: Mutex<Vec<Option<Worker>>>,
    ready: Condvar,
}

struct Worker {
    child: Child,
    output: BufReader<ChildStdout>,
}

impl Drop for Worker {
    fn drop(&mut self) {
        // A transport error may leave a live process with a partial request.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Worker {
    fn start(binary: &Path) -> Result<Self> {
        let mut child = Command::new(binary)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let output = BufReader::new(child.stdout.take().unwrap());
        Ok(Self { child, output })
    }

    fn exchange(&mut self, line: &[u8]) -> Result<Value> {
        self.child
            .stdin
            .as_mut()
            .ok_or("tarn-gen-worker input closed")?
            .write_all(line)?;
        let mut reply = String::new();
        if self.output.read_line(&mut reply)? == 0 {
            // It has ended, since it closes its output at no other time.
            return Err(ended("tarn-gen-worker", self.child.wait()?, "it closed its output"));
        }
        let reply: Value = serde_json::from_str(&reply)?;
        match reply["ok"].as_bool() {
            Some(true) => Ok(reply),
            Some(false) if reply["diag"].is_object() => Ok(reply),
            _ => Err("invalid tarn-gen-worker reply".into()),
        }
    }
}

impl Pool {
    pub fn discover(p: &Project) -> Result<Option<Self>> {
        Self::from_library(
            &p.formal(Path::new(".."))?,
            p.opt_jobs.min(p.jobs).min(2),
            &env::var("TARN_GEN_WORKER").unwrap_or_default(),
        )
    }

    fn from_library(formal: &Path, jobs: usize, enabled: &str) -> Result<Option<Self>> {
        let binary = formal.join(".lake/build/bin/tarn-gen-worker");
        if enabled == "0" || (!binary.is_file() && enabled != "1") {
            return Ok(None);
        }
        // Check Lake's transitive inputs concurrently on a warm build. Only
        // serialize C builds, so a debug client's hashing of the executable
        // cannot stall unrelated cache hits in other projects.
        if run_command(lake_command().current_dir(formal).args([
            "--no-build",
            "build",
            "tarn-gen-worker",
        ]))
        .is_err()
        {
            fs::create_dir_all(formal.join(".lake"))?;
            let lock = fs::File::options()
                .create(true)
                .truncate(false)
                .write(true)
                .open(formal.join(".lake/tarn-gen-worker.lock"))?;
            lock.lock()?;
            run_command(
                lake_command()
                    .current_dir(formal)
                    .args(["build", "tarn-gen-worker"]),
            )?;
        }
        let mut key = cache::Key::default();
        key.file(&binary)?;
        let cap_mib = env::var("TARN_GEN_WORKER_RSS_MB")
            .unwrap_or_else(|_| "1536".into())
            .parse::<u64>()?;
        Ok(Some(Self {
            binary,
            fingerprint: key.digest(),
            cap_kib: cap_mib.saturating_mul(1024),
            slots: Mutex::new((0..jobs).map(|_| None).collect()),
            ready: Condvar::new(),
        }))
    }

    fn send(&self, request: &Value) -> Result<()> {
        let mut line = serde_json::to_vec(request)?;
        line.push(b'\n');
        let mut slot = self
            .ready
            .wait_while(self.slots.lock().unwrap(), |s| s.is_empty())
            .unwrap()
            .pop()
            .unwrap();
        let start = std::time::Instant::now();
        let result = (|| {
            for attempt in 0..2 {
                if slot.is_none() {
                    slot = Some(Worker::start(&self.binary)?);
                }
                let worker = slot.as_mut().unwrap();
                let pid = worker.child.id();
                let reply = match capacity::watched(pid, || worker.exchange(&line)) {
                    Ok(reply) => reply,
                    Err(over) => {
                        slot = None;
                        return Err(over);
                    }
                };
                match reply {
                    Ok(reply) => {
                        // Retire on a failed sample too.
                        let rss = capacity::rss_kib(pid);
                        if env::var_os("TARN_BUILD_TRACE").is_some() {
                            eprintln!(
                                "tarn-gen-worker pid={} {:?} rss={rss:?} KiB",
                                pid,
                                start.elapsed()
                            );
                        }
                        if rss.is_none_or(|n| n > self.cap_kib) {
                            slot = None;
                        }
                        if reply["ok"] == true {
                            return Ok(());
                        }
                        return Err(format!("TARN_TRIAL_DIAG:{}", reply["diag"]).into());
                    }
                    Err(e) => {
                        slot = None;
                        if attempt == 1 {
                            return Err(e);
                        }
                        eprintln!("Restarting tarn-gen-worker after {e}");
                    }
                }
            }
            unreachable!()
        })();
        self.slots.lock().unwrap().push(slot);
        self.ready.notify_one();
        result
    }
}

pub(super) struct Request<'a> {
    pub module: &'a str,
    pub entry: &'a str,
    pub base: &'a str,
    pub bundle: Option<&'a split::Bundle>,
    pub limit: usize,
    pub mode: &'a str,
    pub split: bool,
    pub tree: bool,
    pub rom: Option<&'a Rom>,
}

impl Request<'_> {
    /// Generate the proof in `cwd`, of a kernel exported in `work`.
    pub fn generate(&self, pool: &Pool, work: &Path, cwd: &Path) -> Result<()> {
        self.request(pool, work, cwd).map_err(|e| self.located(work, cwd, e))
    }

    /// An error of the generator, with its places in the sources.
    fn located(&self, work: &Path, cwd: &Path, error: Box<dyn std::error::Error>) -> Box<dyn std::error::Error> {
        let module = work.join(self.module);
        spans::resolve(&module.to_string_lossy(), self.entry, Some(&cwd.join(self.base)), &optimize::told(error)).into()
    }

    fn request(&self, pool: &Pool, work: &Path, cwd: &Path) -> Result<()> {
        let request = json!({
            "cwd": cwd.canonicalize()?, "kernel": work.canonicalize()?.join(format!("{}.kernel.json",self.module)),
            "term": format!("{}.kernel",self.entry), "base": self.base, "module": self.module, "limit": self.limit,
            "links": self.bundle.map(split::Bundle::links).unwrap_or_default(),
            "mode": self.mode, "split": self.split, "tree": self.tree, "rom": self.rom.map(Rom::address)
        });
        pool.send(&request)
    }

    pub fn trial(&self, pool: Option<&Pool>, work: &Path, dir: &Path) -> Result<()> {
        if let Some(pool) = pool {
            return self.generate(pool, work, dir);
        }
        let check = dir.canonicalize()?.join("CheckLayout.lean");
        let cwd = serde_json::to_string(&dir.canonicalize()?)?;
        let links = self.bundle.map_or_else(|| "[]".into(), split::Bundle::lean);
        let Self {
            module,
            entry,
            base,
            limit,
            ..
        } = self;
        write_new(
            &check,
            format!(
                r#"import {module}
import Tarn.Gen.GenBundle
#eval do
  IO.Process.setCurrentDir {cwd}
  Tarn.Kernel.Gen.bundle {entry}.kernel "{entry}.kernel" "{base}" {links} {limit} "{module}"
"#
            ),
        )?;
        run_command(
            lake_command()
                .current_dir(work)
                .args(["env", "lean"])
                .arg(check),
        )
        .map(drop)
        .map_err(|e| self.located(work, dir, e))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use std::time::Instant;

    #[test]
    #[ignore = "requires the native generator"]
    fn reuse_and_retirement() -> Result<()> {
        let formal = Path::new(env!("CARGO_MANIFEST_DIR")).join("formal");
        let mut pool = Pool::from_library(&formal, 1, "1")?.unwrap();
        pool.cap_kib = u64::MAX;
        let refused = |pool: &Pool| {
            let error = pool.send(&json!({})).unwrap_err().to_string();
            assert!(error.starts_with("TARN_TRIAL_DIAG:"), "{error}");
        };
        let pid = |pool: &Pool| pool.slots.lock().unwrap()[0].as_ref().unwrap().child.id();
        refused(&pool);
        let first = pid(&pool);
        refused(&pool);
        assert_eq!(first, pid(&pool));
        {
            let mut slots = pool.slots.lock().unwrap();
            let child = &mut slots[0].as_mut().unwrap().child;
            child.kill()?;
            child.wait()?;
        }
        refused(&pool);
        assert_ne!(first, pid(&pool));
        pool.cap_kib = 0;
        refused(&pool);
        assert!(pool.slots.lock().unwrap()[0].is_none());
        Ok(())
    }

    // Run after building each fixture with TARN_GEN_WORKER=1. Both arms
    // consume the same exported kernel and witnesses, in fresh directories.
    #[test]
    #[ignore = "requires built benchmark and bundle projects"]
    fn trial_parity() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let formal = root.join("formal");
        let pools = [
            Pool::from_library(&formal, 1, "0")?,
            Pool::from_library(&formal, 1, "1")?,
        ];
        for path in [
            "benchmarks/curve-stableswap",
            "benchmarks/nitro-p384/test/layout",
            "benchmarks/nitro-p384/hinted",
            "tests/fixtures/control-arrays/bundle",
        ] {
            let dir = root.join(path);
            let p: Project = toml::from_str(&fs::read_to_string(dir.join("Tarn.toml"))?)?;
            let work = dir.join(".tarn");
            let base = work.join("out").join(&p.name);
            let manifest = work.join("out/bundle.json");
            let bundle = manifest
                .exists()
                .then(|| fs::read(manifest))
                .transpose()?
                .map(|s| serde_json::from_slice(&s))
                .transpose()?;
            let module = ExportPlan::load(&base)?.module();
            let source = fs::read_to_string(work.join(format!("{module}.source")))?;
            let request = Request {
                module,
                entry: spans::wrapper(&source).unwrap_or(&p.entry),
                base: base.to_str().unwrap(),
                bundle: bundle.as_ref(),
                limit: p.proof_limit(),
                mode: "bundle",
                split: true,
                tree: false,
                rom: None,
            };
            let mut times = [Vec::new(), Vec::new()];
            let mut reference = BTreeMap::new();
            for round in 0..6 {
                for (i, pool) in pools.iter().enumerate() {
                    let stage = tempfile::tempdir()?;
                    let start = Instant::now();
                    request.trial(pool.as_ref(), &work, stage.path())?;
                    if round > 0 {
                        times[i].push(start.elapsed());
                    }
                    let mut files = BTreeMap::new();
                    for file in fs::read_dir(stage.path())? {
                        let file = file?;
                        if file.file_name() != "CheckLayout.lean" {
                            files.insert(file.file_name(), fs::read(file.path())?);
                        }
                    }
                    assert!(files.contains_key(std::ffi::OsStr::new("Artifact.lean")));
                    if reference.is_empty() {
                        reference = files;
                    } else {
                        assert!(
                            reference == files,
                            "proof files differ for {path}, round {round}, arm {i}"
                        );
                    }
                }
            }
            let [eval, native] = times.map(|mut samples| {
                samples.sort();
                samples[2].as_secs_f64() * 1000.
            });
            println!(
                "{path}: #eval {eval:.3} ms, native {native:.3} ms, {:.2}x · {} identical files",
                eval / native,
                reference.len()
            );
        }
        Ok(())
    }
}

//! Independent layouts may overlap only after the graph's scout and heat
//! probe. Fold their trace, requested room and schedule updates in input order.
use super::{codegen::slots::Variant, schedules};
use std::{cell::RefCell, sync::mpsc};

#[derive(Default)]
struct Trace {
    lines: String,
    room: Option<String>,
}
thread_local! {
    static TRACE: RefCell<Option<Trace>> = const { RefCell::new(None) };
    static WAITING: RefCell<Vec<mpsc::Sender<()>>> = const { RefCell::new(Vec::new()) };
}

pub fn line(text: std::fmt::Arguments<'_>) {
    use std::fmt::Write;
    TRACE.with_borrow_mut(|log| match log {
        Some(trace) => writeln!(trace.lines, "{text}").unwrap(),
        None => println!("{text}"),
    });
}
pub fn room(text: String) {
    TRACE.with_borrow_mut(|log| match log {
        Some(trace) => trace.room = Some(text),
        None => {
            if let Some(path) = super::ROOM.get() {
                super::write(path, text);
            }
        }
    });
}

/// Only a feasible layout with heat already sampled releases ancestors.
pub fn ready() {
    release_from(0);
}

fn release_from(start: usize) {
    WAITING.with_borrow_mut(|list| {
        // A nested layout may already have released the entire stack.
        if start < list.len() {
            for tx in list.drain(start..) {
                let _ = tx.send(());
            }
        }
    });
}

/// A nested group may signal the same first feasible layout to its parent.
/// On unwind, disconnect every pending receiver before the scope joins.
struct Cancel(usize);
impl Drop for Cancel {
    fn drop(&mut self) {
        WAITING.with_borrow_mut(|list| list.truncate(self.0));
    }
}

pub fn alongside<A, T: Send, R: Send>(
    first: impl FnOnce() -> A,
    tasks: Vec<T>,
    work: impl Fn(T) -> R + Sync,
) -> (A, Vec<R>) {
    if tasks.is_empty() {
        return (first(), Vec::new());
    }
    std::thread::scope(|scope| {
        let work = &work;
        let group = Cancel(WAITING.with_borrow(Vec::len));
        let mut jobs = Vec::new();
        for task in tasks {
            let Some(worker) = Variant::reserve() else {
                jobs.push(Err(task));
                continue;
            };
            let snapshot = schedules::snapshot();
            let (tx, rx) = mpsc::channel();
            WAITING.with_borrow_mut(|list| list.push(tx));
            let handle = std::thread::Builder::new()
                .stack_size(8 << 20)
                .spawn_scoped(scope, move || {
                    rx.recv().ok()?;
                    snapshot.install();
                    TRACE.set(Some(Trace::default()));
                    let result = worker.run(|| work(task));
                    Some((result, TRACE.take().unwrap(), schedules::additions()))
                })
                .expect("start layout variant");
            jobs.push(Ok(handle));
        }
        let result = first();
        // On failure only this group's next layout may seed the profile.
        // The parent waits for ready() or the end of its own first task.
        release_from(group.0);
        let results = jobs
            .into_iter()
            .map(|job| {
                let handle = match job {
                    Err(task) => return work(task),
                    Ok(handle) => handle,
                };
                let ((answer, changes), trace, updates) = handle
                    .join()
                    .unwrap_or_else(|why| std::panic::resume_unwind(why))
                    .expect("variant released");
                changes.merge();
                for (key, value) in updates {
                    schedules::keep(key, value);
                }
                if let Some(text) = trace.room {
                    room(text);
                }
                if let Some(lines) = trace.lines.strip_suffix('\n') {
                    line(format_args!("{lines}"));
                }
                answer
            })
            .collect();
        (result, results)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn failed_inner_layout_keeps_the_outer_heat_probe_waiting() {
        // Represent the pending Simplify worker by its channel, so the
        // assertion is independent of available permits and OS scheduling.
        let (tx, simplify) = mpsc::channel();
        WAITING.with_borrow_mut(|list| list.push(tx));
        let (first, attempts) = alongside(|| None::<u8>, vec!["FirstUse"], |name| name);
        assert!(first.is_none());
        assert_eq!(attempts, ["FirstUse"]);
        assert_eq!(simplify.try_recv(), Err(mpsc::TryRecvError::Empty));

        // An explicit feasible signal releases both levels, even if the
        // inner group then finishes with a shorter list than it started with.
        alongside(ready, vec![()], |_| ());
        assert_eq!(simplify.try_recv(), Ok(()));
        assert!(WAITING.with_borrow(Vec::is_empty));
    }

    #[test]
    fn a_variant_that_panics_stops_the_others() {
        let panic = std::panic::catch_unwind(|| {
            alongside(|| panic!("first"), vec![1, 2], |_| panic!("later"))
        })
        .unwrap_err();
        assert_eq!(panic.downcast_ref::<&str>(), Some(&"first"));
        assert_eq!(alongside(|| 0, vec![1, 2], |x| x), (0, vec![1, 2]));
    }
}

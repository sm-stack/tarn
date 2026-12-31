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

pub fn ready() {
    for tx in WAITING.take() {
        let _ = tx.send(());
    }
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
        let _cancel = Cancel(WAITING.with_borrow(Vec::len));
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
        ready();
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
    fn a_variant_that_panics_stops_the_others() {
        let panic = std::panic::catch_unwind(|| {
            alongside(|| panic!("first"), vec![1, 2], |_| panic!("later"))
        })
        .unwrap_err();
        assert_eq!(panic.downcast_ref::<&str>(), Some(&"first"));
        assert_eq!(alongside(|| 0, vec![1, 2], |x| x), (0, vec![1, 2]));
    }
}

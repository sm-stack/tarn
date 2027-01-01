//! Persist a stretch only at an empty code prefix and outside trial limits.
//! Stack and memory break score ties lexicographically. Sorted ranks preserve
//! this order. Schedule dependencies use equality and ties use source order.
//! Witnesses and tail sites are copied into chunks and never used as offsets.
use super::{beam::Found, structured::arm_cache::Uses, *};
use crate::store::{self, Key};
use sha2::{Digest, Sha256};
use std::hash::{Hash, Hasher};

#[derive(Default)]
struct Question(Sha256);
impl Hasher for Question {
    fn write(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }
    fn finish(&self) -> u64 {
        unreachable!()
    }
}

fn ranks(mut items: Vec<u32>) -> Vec<u32> {
    items.sort_unstable();
    items.dedup();
    items
}
fn rank(ids: &[u32], v: u32) -> u32 {
    ids.binary_search(&v).expect("named by the stretch") as u32
}

pub(super) struct Canon {
    pub key: Key,
    ids: Vec<u32>,
    witnesses: Vec<u32>,
    sites: Vec<TailSite>,
    first: u32,
}

impl Canon {
    pub fn new(
        ops: &[Op],
        beam: &[State],
        need: &[u32],
        p: u32,
        opt: &Options,
        tidy: bool,
        ahead: &rustc_hash::FxHashMap<u32, u32>,
    ) -> Self {
        let mut ids = Vec::new();
        for op in ops {
            ids.extend(op.values());
            ids.extend(op.result);
            ids.extend(&op.more);
        }
        for s in beam {
            ids.extend(&s.stack);
            ids.extend(s.mem.iter().map(|m| m.0));
        }
        ids.push(p);
        ids.retain(|v| v & IMM == 0);
        let ids = ranks(ids);
        let witnesses = ranks(ops.iter().filter_map(|op| op.wit).collect());
        let mut sites = Vec::new();
        let mut functions = Vec::new();
        let mut nodes = Vec::new();
        for site in ops.iter().filter_map(|o| o.call) {
            if !sites.contains(&site) {
                sites.push(site);
            }
            match site {
                TailSite::Call(id) => functions.push(id),
                TailSite::Reloc {
                    kind: RelocKind::InputRun { node, .. },
                    ..
                } => nodes.push(node),
                _ => {}
            }
        }
        let functions = ranks(functions);
        nodes.sort_unstable();
        nodes.dedup();
        let val = |v: u32| if v & IMM == 0 { rank(&ids, v) } else { v };
        let mut h = Question::default();
        let options = Options {
            arm_forms: [0; ARMS],
            sweep_arms: 0,
            bare: false,
            sink: false,
            trim: false,
            ..*opt
        };
        (val(p), tidy, options, ops.len(), beam.len(), ids.len()).hash(&mut h);
        for &id in &ids {
            need.get(id as usize).hash(&mut h);
        }
        for op in ops {
            let call = op.call.map(|mut site| {
                match &mut site {
                    TailSite::Call(id) => *id = rank(&functions, *id),
                    TailSite::Reloc {
                        kind: RelocKind::InputRun { node, .. },
                        ..
                    } => *node = nodes.binary_search(node).expect("named node"),
                    _ => {}
                }
                site
            });
            op.req.len().hash(&mut h);
            for &v in &op.req {
                val(v).hash(&mut h);
            }
            (
                &op.imms,
                op.commutes,
                op.result.map(val),
                &op.tail,
                op.gas,
                op.wit.map(|w| rank(&witnesses, w)),
                &op.places,
                op.more.len(),
                op.traits,
                call,
            )
                .hash(&mut h);
            for &v in &op.more {
                val(v).hash(&mut h);
            }
        }
        let numbers = if opt.sweep {
            ranks(
                beam.iter()
                    .flat_map(|s| &s.stack)
                    .map(|v| ahead.get(v).copied().unwrap_or(0))
                    .collect(),
            )
        } else {
            vec![]
        };
        for s in beam {
            (s.stack.len(), s.cost, s.mem.len(), s.top, s.below).hash(&mut h);
            for &v in &s.stack {
                val(v).hash(&mut h);
                if opt.sweep {
                    rank(&numbers, ahead.get(&v).copied().unwrap_or(0)).hash(&mut h);
                }
            }
            for &(v, slot) in &s.mem {
                (val(v), slot).hash(&mut h);
            }
        }
        Self {
            key: h.0.finalize().into(),
            ids,
            witnesses,
            sites,
            first: need.len() as u32,
        }
    }

    fn encode(&self, (result, work, used): &Found) -> Option<Vec<u8>> {
        let mut b = Vec::new();
        b.extend_from_slice(&work.to_le_bytes());
        let (flags, swap) = used.parts();
        b.push(flags);
        macro_rules! word {
            ($x:expr) => {
                b.extend_from_slice(&u32::try_from($x).ok()?.to_le_bytes())
            };
        }
        word!(swap);
        let states = match result {
            Ok(s) => s,
            Err(error) => {
                // A diagnostic can print raw value ids. Never transport one
                // across graphs unless that list is empty.
                let msg = error.to_string();
                if msg.contains("missing [") && !msg.contains("missing []") {
                    return None;
                }
                word!(0u32);
                b.extend(serde_json::to_vec(error).ok()?);
                return Some(b);
            }
        };
        let id = |v: u32| -> Option<u32> {
            if v & IMM != 0 {
                Some(v)
            } else if v >= self.first {
                (1u32 << 30)
                    .checked_add(v - self.first)
                    .filter(|&x| x < IMM)
            } else {
                Some(self.ids.binary_search(&v).ok()? as u32)
            }
        };
        word!(states.len());
        for s in states {
            word!(s.cost);
            word!(s.top);
            word!(s.below);
            word!(s.stack.len());
            for &v in &s.stack {
                word!(id(v)?);
            }
            word!(s.mem.len());
            for &(v, slot) in &s.mem {
                word!(id(v)?);
                word!(slot);
            }
            let chunks = s.chunks();
            word!(chunks.len());
            for c in chunks {
                word!(c.moves);
                word!(match c.wit {
                    None => 0,
                    Some(w) => 1 + self.witnesses.binary_search(&w).ok()?,
                });
                word!(match c.call {
                    None => 0,
                    Some(site) => 1 + self.sites.iter().position(|&s| s == site)?,
                });
                word!(c.bytes.len());
                b.extend_from_slice(&c.bytes);
            }
        }
        Some(b)
    }

    fn decode(&self, mut b: &[u8]) -> Option<Found> {
        fn word(b: &mut &[u8]) -> Option<u32> {
            Some(u32::from_le_bytes(b.split_off(..4)?.try_into().ok()?))
        }
        let work = u64::from_le_bytes(b.split_off(..8)?.try_into().ok()?);
        let flags = *b.split_off_first()?;
        let used = Uses::from_parts(flags, word(&mut b)? as usize)?;
        let id = |v: u32| -> Option<u32> {
            if v & IMM != 0 {
                Some(v)
            } else if v >= 1 << 30 {
                self.first.checked_add(v - (1 << 30)).filter(|&x| x < IMM)
            } else {
                self.ids.get(v as usize).copied()
            }
        };
        let n = word(&mut b)?;
        if n == 0 {
            return Some((Err(serde_json::from_slice(b).ok()?), work, used));
        }
        let mut states = Vec::new();
        for _ in 0..n {
            let cost = word(&mut b)?;
            let top = word(&mut b)?.try_into().ok()?;
            let below = word(&mut b)?.try_into().ok()?;
            let mut stack = Vec::new();
            for _ in 0..word(&mut b)? {
                stack.push(id(word(&mut b)?)?);
            }
            let mut mem = Vec::new();
            for _ in 0..word(&mut b)? {
                mem.push((id(word(&mut b)?)?, word(&mut b)?.try_into().ok()?));
            }
            let mut code = None;
            for _ in 0..word(&mut b)? {
                let moves = word(&mut b)? as usize;
                let wit = match word(&mut b)? {
                    0 => None,
                    w => Some(*self.witnesses.get(w as usize - 1)?),
                };
                let call = match word(&mut b)? {
                    0 => None,
                    i => Some(*self.sites.get(i as usize - 1)?),
                };
                let len = word(&mut b)? as usize;
                let bytes = b.split_off(..len)?.to_vec();
                if moves > len {
                    return None;
                }
                code = Some(Rc::new(Chunk {
                    restored: 0,
                    moves,
                    wit,
                    call,
                    bytes,
                    prev: code,
                }));
            }
            states.push(State {
                cost,
                top,
                below,
                stack,
                mem,
                code,
            });
        }
        b.is_empty().then_some((Ok(states), work, used))
    }

    pub fn lookup(&self) -> Option<Found> {
        let data = store::store()?.lock().ok()?.get(&self.key)?;
        self.decode(&data)
    }
    pub fn save(&self, found: &Found) {
        if found.1 < 256 {
            return;
        }
        if let Some(data) = self.encode(found) {
            if let Some(mut s) = store::store().and_then(|s| s.lock().ok()) {
                s.put(self.key, data);
            }
        }
    }
    pub fn check(&self, hit: &Found, actual: &Found) {
        assert!(
            self.encode(hit) == self.encode(actual),
            "stretch cache mismatch {:02x?}",
            self.key
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ranks_and_not_ids_decide_a_stretch() {
        let run = |shift, pressure, sweep| {
            let v = |i: u32| shift + i * (1 + shift % 4);
            let ops: Vec<_> = (2..10)
                .map(|i| Op {
                    req: vec![v(i - 2), v(i - 1)],
                    imms: vec![],
                    commutes: true,
                    result: Some(v(i)),
                    tail: vec![1],
                    gas: 3,
                    wit: Some(i + shift),
                    places: vec![],
                    more: vec![],
                    traits: None,
                    call: None,
                })
                .collect();
            let mut need = vec![0; v(10) as usize];
            for id in ops.iter().flat_map(Op::values) {
                need[id as usize] += 1;
            }
            need[v(9) as usize] += 1;
            let beam = vec![State {
                stack: vec![v(0), v(1)],
                cost: 0,
                code: None,
                mem: vec![],
                top: 0,
                below: 0,
            }];
            let opt = Options {
                pressure,
                sweep,
                ..Default::default()
            };
            let key = Canon::new(&ops, &beam, &need, v(0), &opt, false, &Default::default());
            let ((answer, used), work) =
                worked(|| Uses::record(|| run_with(&ops, beam, &mut need, v(0), &opt, false)));
            assert!(answer.is_ok());
            let blob = key.encode(&(answer, work, used)).unwrap();
            (key, blob)
        };
        for (pressure, sweep) in [(false, false), (true, false), (false, true)] {
            let (base, blob) = run(0, pressure, sweep);
            for shift in [1, 6, 29, 123] {
                let (other, again) = run(shift, pressure, sweep);
                assert_eq!(base.key, other.key);
                assert_eq!(blob, again);
                other.check(
                    &other.decode(&blob).unwrap(),
                    &other.decode(&again).unwrap(),
                );
            }
        }
    }
}

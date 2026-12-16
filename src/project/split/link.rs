use super::*;

impl Graph {
    pub(super) fn link(&self, code: &[u8], p: &[usize]) -> Result<Bundle> {
        let mut satellites: Vec<Module> = (0..*p.iter().max().unwrap())
            .map(|_| Module::default())
            .collect();
        let mut main = Module::default();
        for bin in (0..=satellites.len()).rev() {
            let called: BTreeSet<_> = self
                .edges
                .iter()
                .filter(|e| p[e.from] == bin)
                .map(|e| e.to)
                .collect();
            let mut m = Module::default();
            let mut entries = BTreeMap::new();
            let mut fixups = vec![];
            let mut data = vec![];
            let remote: BTreeSet<_> = self
                .edges
                .iter()
                .filter(|e| p[e.to] == bin && p[e.from] != bin && !self.nodes[e.to].replicate)
                .map(|e| e.to)
                .collect();
            if bin != 0 {
                for &i in &remote {
                    m.code.extend([0x5f, 0x35]);
                    push(&mut m.code, self.nodes[i].id);
                    m.code.push(0x14);
                    push(&mut m.code, 0);
                    m.code.push(0x57);
                }
                m.code.extend([0x5f, 0x5f, 0xfd]);
                for (row, &i) in remote.iter().enumerate() {
                    let f = &self.nodes[i];
                    let target = m.code.len();
                    patch(&mut m.code, 10 * row + 7, target);
                    m.routes.push(Route {
                        id: f.id,
                        target,
                        stub: None,
                        callers: vec![],
                    });
                    m.code.push(0x5b);
                    if f.transform {
                        let lo = f.lo.unwrap();
                        m.code.extend([
                            0x64, 1, 0, 0, 0, 0, 0x60, 32, 0x35, 0x06, 0x80, 0x60, 32, 0x02, 0x80,
                            0x60, 64,
                        ]);
                        push(&mut m.code, lo);
                        m.code.push(0x37);
                        push(&mut m.code, lo);
                        m.code.extend([0x01, 0x90]);
                        push(&mut m.code, lo);
                        let resume = m.code.len() + 7;
                        assert_eq!(resume - target, ARRAY_ENTER);
                        push(&mut m.code, resume);
                        fixups.push((m.code.len() + 1, i));
                        push(&mut m.code, 0);
                        m.code
                            .extend([0x56, 0x5b, 0x90, 0x60, 32, 0x02, 0x90, 0xf3]);
                        continue;
                    }
                    if let Some(lo) = f.lo {
                        push(&mut m.code, lo);
                    }
                    let words = f.inputs - usize::from(f.lo.is_some());
                    for j in (1..=words).rev() {
                        push(&mut m.code, 32 * j);
                        m.code.push(0x35);
                    }
                    let resume = m.code.len() + 7;
                    push(&mut m.code, resume);
                    fixups.push((m.code.len() + 1, i));
                    push(&mut m.code, 0);
                    m.code.extend([0x56, 0x5b, 0x5f]);
                    for j in 0..f.outputs {
                        m.code.push(0x90);
                        push(&mut m.code, 32 * j);
                        m.code.push(0x52)
                    }
                    push(&mut m.code, 32 * f.outputs);
                    m.code.extend([0x5f, 0xf3]);
                    debug_assert_eq!(m.code.len() - target + 10, f.wrapper());
                }
            }
            for (i, f) in self.nodes.iter().enumerate() {
                let start = m.code.len();
                if p[i] == bin || (f.replicate && called.contains(&i)) {
                    entries.insert(i, start);
                    m.ranges.push((start, start + f.end - f.start, i));
                    m.functions.push(f.name.clone());
                    m.weight += f.work;
                    m.code.extend(&code[f.start..f.end]);
                    for &at in self
                        .jumps
                        .iter()
                        .filter(|&&x| (f.start..f.end).contains(&x))
                    {
                        let old = u16::from_be_bytes([code[at], code[at + 1]]) as usize;
                        let old = if f.relative { f.start + old } else { old };
                        if !(f.start..f.end).contains(&old) {
                            return Err("unsupported cross-frame jump".into());
                        }
                        patch(&mut m.code, start + (at - f.start), start + (old - f.start));
                    }
                    for e in self.edges.iter().filter(|e| e.from == i) {
                        m.sites.push((start + (e.pc - f.start), e.pc));
                        fixups.push((start + (e.pc - f.start) - 2, e.to))
                    }
                    for (at, buf) in &f.data {
                        data.push((start + (*at - f.start), buf));
                    }
                    if i > 0 {
                        let suffix = f.landing.map_or_else(String::new, |[lo, hi, n]| format!(" {lo} {hi} {n}"));
                        m.plan += &format!("FN {} {start} {} {}{suffix}\n", f.id, f.inputs, f.outputs);
                    }
                    m.plan += &f.plan;
                } else if called.contains(&i) {
                    let sat = &mut satellites[p[i] - 1];
                    if let Some(route) = sat.routes.iter_mut().find(|r| r.id == f.id) {
                        entries.insert(i, start);
                        let pc = stub(&mut m.code, f, &bytes(&sat.address)?)?;
                        if bin == 0 {
                            route.stub = Some(pc)
                        } else {
                            route.callers.push((bin - 1, pc))
                        }
                        debug_assert_eq!(m.code.len() - start, f.stub());
                        m.plan +=
                            &format!("FN {} {start} {} {}\nRET 0 :\n", f.id, f.inputs, f.outputs);
                    }
                }
            }
            for (at, i) in fixups {
                patch(&mut m.code, at, entries[&i]);
            }
            for (at, buf) in data {
                let pos = m.code.len();
                patch(&mut m.code, at, pos);
                m.code.extend(buf);
            }
            if m.code.len() > self.limit {
                return Err(
                    refusal("link", "size", format!("linked module {} B exceeds {} B", m.code.len(), self.limit)).into(),
                );
            }
            if bin == 0 {
                m.finish(&dependencies(&satellites))?;
                main = m
            } else {
                m.finish(&[])?;
                satellites[bin - 1] = m
            }
        }
        if satellites.is_empty() {
            return Err(refusal("link", "partition", "partition has no remote frames").into());
        }
        Ok(Bundle {
            monolithic_bytes: code.len(),
            warnings: vec![],
            main,
            satellites,
        })
    }
}

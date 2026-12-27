use super::*;

// The dispatcher reserves fixed-width slots before it knows the target.
// Its PCs are bounded by the module size check in Graph::link. IDs and
// region bases are also checked by stub for every cross-module edge.
pub(super) fn patch(code: &mut [u8], site: usize, v: usize) -> bool {
    let Ok(value) = u16::try_from(v) else { return false };
    let Some(dst) = code.get_mut(site..site.saturating_add(2)) else { return false };
    dst.copy_from_slice(&value.to_be_bytes());
    true
}

// Fixed by GenBundle.moduleLinks. Check at every scalar stub site.
pub(super) const SCRATCH: usize = 4096;

/// Instructions on their way to a module, or only counted. What a frame costs
/// a contract and what the linker writes there come from the same lines.
struct Listing<'a> {
    code: Option<&'a mut Vec<u8>>,
    pc: usize,
    /// The first value that no PUSH2 holds.
    over: Option<usize>,
}

impl<'a> Listing<'a> {
    fn to(code: &'a mut Vec<u8>) -> Self {
        Self { pc: code.len(), code: Some(code), over: None }
    }
    fn ops(&mut self, bytes: &[u8]) {
        self.pc += bytes.len();
        if let Some(code) = &mut self.code { code.extend(bytes) }
    }
    /// PUSH2, and where its value is.
    fn push(&mut self, v: usize) -> usize {
        let site = self.pc + 1;
        if v > usize::from(u16::MAX) { self.over.get_or_insert(v); }
        let [hi, lo] = (v as u16).to_be_bytes();
        self.ops(&[0x61, hi, lo]);
        site
    }
    /// STATICCALL with all the gas, and the revert where it fails.
    fn call(&mut self, addr: &[u8]) -> usize {
        self.ops(&[0x73]);
        self.ops(addr);
        self.ops(&[0x5f, 0x19]);
        let pc = self.pc;
        self.ops(&[0xfa]);
        self.push(pc + 8);
        self.ops(&[0x57, 0x5f, 0x5f, 0xfd, 0x5b]);
        pc
    }
}

fn length(list: impl FnOnce(&mut Listing)) -> usize {
    let mut l = Listing { code: None, pc: 0, over: None };
    list(&mut l);
    l.pc
}

/// A row of a satellite's dispatcher: where its target goes.
fn row(l: &mut Listing, id: usize) -> usize {
    l.ops(&[0x5f, 0x35]);
    l.push(id);
    l.ops(&[0x14]);
    let site = l.push(0);
    l.ops(&[0x57]);
    site
}

/// What a row jumps to: the arguments, the jump to the body and the return of
/// its results. Gives where the address of the body goes.
fn route(l: &mut Listing, f: &Frame) -> usize {
    l.ops(&[0x5b]);
    if f.transform {
        // Child clamps untrusted lengths to 32 bits and copies the payload to
        // region zero. It returns the transformed region without an ABI header.
        // `stub` refuses such a frame with no region, before anything is linked.
        let lo = f.lo.unwrap_or_default();
        l.ops(&[0x64, 1, 0, 0, 0, 0, 0x60, 32, 0x35, 0x06, 0x80, 0x60, 32, 0x02, 0x80, 0x60, 64]);
        l.push(lo);
        l.ops(&[0x37]);
        l.push(lo);
        l.ops(&[0x01, 0x90]);
        l.push(lo);
        l.push(l.pc + 7);
        let site = l.push(0);
        l.ops(&[0x56, 0x5b, 0x90, 0x60, 32, 0x02, 0x90, 0xf3]);
        return site;
    }
    if let Some(lo) = f.lo { l.push(lo); }
    for j in (1..=f.inputs.saturating_sub(usize::from(f.lo.is_some()))).rev() {
        l.push(32 * j);
        l.ops(&[0x35]);
    }
    l.push(l.pc + 7);
    let site = l.push(0);
    l.ops(&[0x56, 0x5b, 0x5f]);
    for j in 0..f.outputs {
        l.ops(&[0x90]);
        l.push(32 * j);
        l.ops(&[0x52]);
    }
    l.push(32 * f.outputs);
    l.ops(&[0x5f, 0xf3]);
    site
}

/// The call in place of a remote frame, and the PC of its STATICCALL.
fn remote(l: &mut Listing, f: &Frame, addr: &[u8]) -> usize {
    l.ops(&[0x5b]);
    if f.transform {
        l.ops(&[0x92]);
        l.push(f.id);
        l.ops(&[0x81, 0x52, 0x82, 0x60, 32, 0x82, 0x01, 0x52]);
        // d :: base :: count :: return. Pack the payload after the header.
        // Retain the byte length for the call's return buffer.
        l.ops(&[0x82, 0x60, 32, 0x02, 0x80, 0x83, 0x60, 64, 0x84, 0x01, 0x5e]);
        l.ops(&[0x82, 0x81, 0x60, 64, 0x01, 0x83]);
        let pc = l.call(addr);
        l.ops(&[0x50, 0x90, 0x91, 0x56]);
        return pc;
    }
    if f.lo.is_some() {
        // [return, words..., scratch] → [scratch, id, words..., return]
        // `stub` holds the width of what is written to 16, and not of what is counted.
        l.ops(&[0x8fu8.wrapping_add(f.inputs as u8)]);
        l.push(f.id);
        l.ops(&[0x90]);
        for i in 0..f.inputs {
            l.ops(&[0x90, 0x81]);
            l.push(32 * i);
            l.ops(&[0x01, 0x52]);
        }
        if f.slice_words > 0 {
            l.push(32 * f.slice_words);
            l.push(32 * f.inputs);
            l.ops(&[0x82]);
            l.push(32 * f.inputs);
            l.ops(&[0x01, 0x37]);
        }
        l.push(32 * f.outputs);
        l.ops(&[0x81]);
        l.push(32 * (f.inputs + f.slice_words));
        l.ops(&[0x83]);
        let pc = l.call(addr);
        for i in (0..f.outputs).rev() {
            l.ops(&[0x80]);
            l.push(32 * i);
            l.ops(&[0x01, 0x51, 0x91, 0x90]);
        }
        l.ops(&[0x50, 0x56]);
        return pc;
    }
    // A scalar caller keeps the return PC, route ID and store offset above
    // its inputs. The satellite pushes the target above the return PC.
    l.push(f.id);
    l.ops(&[0x90]);
    for i in 0..=f.inputs {
        l.ops(&[0x90]);
        l.push(SCRATCH + 32 * i);
        l.ops(&[0x52]);
    }
    for v in [32 * f.outputs, SCRATCH, 32 * (f.inputs + 1), SCRATCH] { l.push(v); }
    let pc = l.call(addr);
    for i in (0..f.outputs).rev() {
        l.push(SCRATCH + 32 * i);
        l.ops(&[0x51, 0x90]);
    }
    l.ops(&[0x56]);
    pc
}

impl Frame {
    /// What a satellite adds around the body of a frame that others call.
    pub(super) fn wrapper(&self) -> usize {
        length(|l| { row(l, self.id); route(l, self); })
    }
    /// What a contract has in place of the body.
    pub(super) fn stub(&self) -> usize {
        length(|l| { remote(l, self, &[0; 20]); })
    }
}

/// The dispatcher of a satellite for `frames`: for each the start of its route
/// and where the address of its body goes. `Graph::link` bounds the module, so
/// each of these PCs fits.
pub(super) fn dispatcher(code: &mut Vec<u8>, frames: &[&Frame]) -> Vec<(usize, usize)> {
    let mut l = Listing::to(code);
    let rows: Vec<_> = frames.iter().map(|f| row(&mut l, f.id)).collect();
    l.ops(&[0x5f, 0x5f, 0xfd]);
    let routes: Vec<_> = frames.iter().map(|f| (l.pc, route(&mut l, f))).collect();
    for (site, (target, _)) in rows.into_iter().zip(&routes) { patch(code, site, *target); }
    routes
}

pub(super) fn stub(code: &mut Vec<u8>, f: &Frame, addr: &[u8]) -> Result<usize> {
    if addr.len() != 20 { return Err("stub needs a 20-byte address".into()); }
    if f.transform && f.lo.is_none() { return Err(format!("frame {} takes an array and has no region", f.id).into()); }
    if f.lo.is_some_and(|lo| lo > u16::MAX as usize) {
        return Err(refusal("split", "stub", "split region base exceeds PUSH2").into());
    }
    if f.lo.is_some() && (!(1..=16).contains(&f.inputs) || f.outputs > 16) {
        return Err("invalid split array frame width".into());
    }
    if f.inputs > 1021 || f.outputs > 1023 || f.slice_words > (u16::MAX as usize / 32).saturating_sub(f.inputs) {
        return Err(refusal("split", "stub", "split frame width exceeds stack or PUSH2 limit").into());
    }
    if f.landing.is_some() { return Err(refusal("split", "stub", "hash landing requires a local frame").into()); }
    if f.lo.is_none() {
        tarn::verify_ir::split_scratch(f.caller_end, SCRATCH)?;
    }
    let mut l = Listing::to(code);
    let pc = remote(&mut l, f, addr);
    if let Some(v) = l.over { return Err(refusal("split", "stub", format!("{v} in the stub of frame {} exceeds PUSH2", f.id)).into()); }
    Ok(pc)
}

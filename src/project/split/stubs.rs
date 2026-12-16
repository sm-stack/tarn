use super::*;

// The dispatcher reserves fixed-width slots before it knows the target.
// Its PCs are bounded by the module size check in Graph::link. IDs and
// region bases are also checked by stub for every cross-module edge.
pub(super) fn push(code: &mut Vec<u8>, v: usize) -> bool {
    let site = code.len() + 1;
    code.extend([0x61, 0, 0]);
    patch(code, site, v)
}

pub(super) fn patch(code: &mut [u8], site: usize, v: usize) -> bool {
    let Ok(value) = u16::try_from(v) else { return false };
    let Some(dst) = code.get_mut(site..site.saturating_add(2)) else { return false };
    dst.copy_from_slice(&value.to_be_bytes());
    true
}

fn push2(code: &mut Vec<u8>, v: usize) -> Result<()> {
    if !push(code, v) { return Err(refusal("split", "stub", format!("stub offset {v} exceeds PUSH2")).into()); }
    Ok(())
}

// Fixed by GenBundle.moduleLinks. Check at every scalar stub site.
pub(super) const SCRATCH: usize = 4096;
// Child clamps untrusted lengths to 32 bits and copies the payload to
// region zero. It returns the transformed region without an ABI header.
pub(super) const ARRAY_ENTER: usize = 37;
pub(super) const ARRAY_STUB: usize = 66;

pub(super) fn array_stub(code: &mut Vec<u8>, id: usize, addr: &[u8]) -> Result<usize> {
    if addr.len() != 20 { return Err("array stub needs a 20-byte address".into()); }
    let start = code.len();
    code.extend([0x5b, 0x92]);
    push2(code, id)?;
    code.extend([0x81, 0x52, 0x82, 0x60, 32, 0x82, 0x01, 0x52]);
    // d :: base :: count :: return. Pack the payload after the header.
    // Retain the byte length for the call's return buffer.
    code.extend([0x82, 0x60, 32, 0x02, 0x80, 0x83, 0x60, 64, 0x84, 0x01, 0x5e]);
    code.extend([0x82, 0x81, 0x60, 64, 0x01, 0x83, 0x73]);
    code.extend(addr);
    code.extend([0x5f, 0x19]);
    let pc = code.len();
    code.push(0xfa);
    push2(code, pc + 8)?;
    code.extend([0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x50, 0x90, 0x91, 0x56]);
    if code.len() - start != ARRAY_STUB { return Err("invalid array stub length".into()); }
    Ok(pc)
}

pub(super) fn stub(code: &mut Vec<u8>, f: &Frame, addr: &[u8]) -> Result<usize> {
    if addr.len() != 20 { return Err("stub needs a 20-byte address".into()); }
    if f.lo.is_some_and(|lo| lo > u16::MAX as usize) {
        return Err(refusal("split", "stub", "split region base exceeds PUSH2").into());
    }
    if f.lo.is_some() && (!(1..=16).contains(&f.inputs) || f.outputs > 16) {
        return Err("invalid split array frame width".into());
    }
    // A scalar caller keeps the return PC, route ID and store offset above
    // its inputs. The satellite pushes the target above the return PC.
    if f.inputs > 1021 || f.outputs > 1023 || f.slice_words > (u16::MAX as usize / 32).saturating_sub(f.inputs) {
        return Err(refusal("split", "stub", "split frame width exceeds stack or PUSH2 limit").into());
    }
    if f.landing.is_some() { return Err(refusal("split", "stub", "hash landing requires a local frame").into()); }
    if f.lo.is_none() {
        adder::verify_ir::split_scratch(f.caller_end, SCRATCH)?;
    }
    if f.transform {
        return array_stub(code, f.id, addr);
    }
    code.push(0x5b);
    if f.lo.is_some() {
        // [return, words..., scratch] → [scratch, id, words..., return]
        code.push(0x8f + f.inputs as u8);
        push2(code, f.id)?;
        code.push(0x90);
        for i in 0..f.inputs {
            code.extend([0x90, 0x81]);
            push2(code, 32 * i)?;
            code.extend([0x01, 0x52]);
        }
        if f.slice_words > 0 {
            push2(code, 32 * f.slice_words)?;
            push2(code, 32 * f.inputs)?;
            code.push(0x82);
            push2(code, 32 * f.inputs)?;
            code.extend([0x01, 0x37]);
        }
        push2(code, 32 * f.outputs)?;
        code.push(0x81);
        push2(code, 32 * (f.inputs + f.slice_words))?;
        code.extend([0x83, 0x73]);
        code.extend(addr);
        code.extend([0x5f, 0x19]);
        let pc = code.len();
        code.push(0xfa);
        push2(code, pc + 8)?;
        code.extend([0x57, 0x5f, 0x5f, 0xfd, 0x5b]);
        for i in (0..f.outputs).rev() {
            code.push(0x80);
            push2(code, 32 * i)?;
            code.extend([0x01, 0x51, 0x91, 0x90]);
        }
        code.extend([0x50, 0x56]);
        return Ok(pc);
    }
    push2(code, f.id)?;
    code.push(0x90);
    for i in 0..=f.inputs {
        code.push(0x90);
        push2(code, SCRATCH + 32 * i)?;
        code.push(0x52);
    }
    for v in [32 * f.outputs, SCRATCH, 32 * (f.inputs + 1), SCRATCH] {
        push2(code, v)?
    }
    code.push(0x73);
    code.extend(addr);
    code.extend([0x5f, 0x19]);
    let pc = code.len();
    code.push(0xfa);
    push2(code, pc + 8)?;
    code.extend([0x57, 0x5f, 0x5f, 0xfd, 0x5b]);
    for i in (0..f.outputs).rev() {
        push2(code, SCRATCH + 32 * i)?;
        code.extend([0x51, 0x90])
    }
    code.push(0x56);
    Ok(pc)
}

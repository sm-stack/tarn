use super::*;

pub(super) fn push(code: &mut Vec<u8>, v: usize) {
    code.push(0x61);
    code.extend(u16::try_from(v).expect("PUSH2 offset").to_be_bytes());
}
pub(super) fn patch(code: &mut [u8], site: usize, v: usize) {
    code[site..site + 2].copy_from_slice(&u16::try_from(v).expect("PUSH2 offset").to_be_bytes());
}
// Fixed by GenBundle.moduleLinks. Check at every scalar stub site.
pub(super) const SCRATCH: usize = 4096;
// Child clamps untrusted lengths to 32 bits and copies the payload to
// region zero. It returns the transformed region without an ABI header.
pub(super) const ARRAY_ENTER: usize = 37;
pub(super) const ARRAY_STUB: usize = 66;

pub(super) fn array_stub(code: &mut Vec<u8>, id: usize, addr: &[u8]) -> usize {
    let start = code.len();
    code.extend([0x5b, 0x92]);
    push(code, id);
    code.extend([0x81, 0x52, 0x82, 0x60, 32, 0x82, 0x01, 0x52]);
    // d :: base :: count :: return. Pack the payload after the header.
    // Retain the byte length for the call's return buffer.
    code.extend([0x82, 0x60, 32, 0x02, 0x80, 0x83, 0x60, 64, 0x84, 0x01, 0x5e]);
    assert_eq!(code.len(), start + 24);
    code.extend([0x82, 0x81, 0x60, 64, 0x01, 0x83, 0x73]);
    code.extend(addr);
    code.extend([0x5f, 0x19]);
    let pc = code.len();
    code.push(0xfa);
    push(code, pc + 8);
    code.extend([0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x50, 0x90, 0x91, 0x56]);
    assert_eq!(code.len() - start, ARRAY_STUB);
    pc
}

pub(super) fn stub(code: &mut Vec<u8>, f: &Frame, addr: &[u8]) -> Result<usize> {
    if f.landing.is_some() { return Err("hash landing requires a local frame".into()); }
    if f.lo.is_none() {
        adder::verify_ir::split_scratch(f.caller_end, SCRATCH)?;
    }
    if f.transform {
        return Ok(array_stub(code, f.id, addr));
    }
    code.push(0x5b);
    if f.lo.is_some() {
        // [return, words..., scratch] → [scratch, id, words..., return]
        code.push(0x8f + f.inputs as u8);
        push(code, f.id);
        code.push(0x90);
        for i in 0..f.inputs {
            code.extend([0x90, 0x81]);
            push(code, 32 * i);
            code.extend([0x01, 0x52]);
        }
        if f.slice_words > 0 {
            push(code, 32 * f.slice_words);
            push(code, 32 * f.inputs);
            code.push(0x82);
            push(code, 32 * f.inputs);
            code.extend([0x01, 0x37]);
        }
        push(code, 32 * f.outputs);
        code.push(0x81);
        push(code, 32 * (f.inputs + f.slice_words));
        code.extend([0x83, 0x73]);
        code.extend(addr);
        code.extend([0x5f, 0x19]);
        let pc = code.len();
        code.push(0xfa);
        push(code, pc + 8);
        code.extend([0x57, 0x5f, 0x5f, 0xfd, 0x5b]);
        for i in (0..f.outputs).rev() {
            code.push(0x80);
            push(code, 32 * i);
            code.extend([0x01, 0x51, 0x91, 0x90]);
        }
        code.extend([0x50, 0x56]);
        return Ok(pc);
    }
    push(code, f.id);
    code.push(0x90);
    for i in 0..=f.inputs {
        code.push(0x90);
        push(code, SCRATCH + 32 * i);
        code.push(0x52);
    }
    for v in [32 * f.outputs, SCRATCH, 32 * (f.inputs + 1), SCRATCH] {
        push(code, v)
    }
    code.push(0x73);
    code.extend(addr);
    code.extend([0x5f, 0x19]);
    let pc = code.len();
    code.push(0xfa);
    push(code, pc + 8);
    code.extend([0x57, 0x5f, 0x5f, 0xfd, 0x5b]);
    for i in (0..f.outputs).rev() {
        push(code, SCRATCH + 32 * i);
        code.extend([0x51, 0x90])
    }
    code.push(0x56);
    Ok(pc)
}

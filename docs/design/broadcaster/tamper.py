"""Check that audit rejects specific instruction changes at the expected offsets."""
from pathlib import Path
from subprocess import run

code = bytearray.fromhex(Path('.adder/out/broadcaster.hex').read_text())
pc = 0
targets = {}
while pc < len(code):
    op = code[pc]
    if op in (0x20, 0x35, 0x57):
        targets.setdefault(op, pc)
    pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
for op in (0x20, 0x35, 0x57):
    pos = targets[op]
    modified = code.copy()
    modified[pos] ^= 1
    path = Path('.adder') / f'changed-{op:02x}.hex'
    path.write_text(modified.hex())
    check = run(['../../../target/release/adder', 'audit', '-j', '4', str(path)],
                capture_output=True, text=True)
    log = check.stdout + check.stderr
    if not check.returncode or f'runtime mismatch at byte {pos} ' not in log:
        raise RuntimeError(log)
    print(f'Rejected mutation at {pos} (opcode 0x{op:02x})')

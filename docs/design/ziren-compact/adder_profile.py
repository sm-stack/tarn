"""Link the fixed f-2c profile into the OPSuccinct compiler."""

import hashlib
import itertools
import json
import os
import re
from pathlib import Path

from reference import kh

if not __debug__:
    raise ValueError("the compiler needs assertions")
base = Path(os.environ["BASELINE"])
work = Path(os.environ["ADDER_MODULES"])
hashes = {
    row.split()[0]: row.split()[2]
    for row in Path(os.environ["APPROVED"]).read_text().splitlines()
}
modules = {
    (319, 892): "absorb",
    (892, 909): "start",
    (1933, 2453): "seed",
    (0, 319): "binding",
    (909, 1933): "fractions",
    (3983, 13517): "rounds",
    (2453, 3983): "mle",
}
challenges = [9, 10, 4]
complements = [13, 12] + list(range(14, 33))


def runtime(name):
    code = bytes.fromhex((work / name / f".adder/out/{name}.hex").read_text().strip())
    assert 0 < len(code) <= 24576 and hashlib.sha256(code).hexdigest() == hashes[name]
    return code


def auxiliary(name):
    address = os.environ[name.upper()].lower()
    assert re.fullmatch("0x[0-9a-f]{40}", address)
    return {"address": address, "codehash": "0x" + kh(runtime(name)).hex()}


paths = auxiliary("paths")
openings = auxiliary("openings")
comp = auxiliary("complements")
powers = auxiliary("powers")
basis = auxiliary("basis")
lambdas = auxiliary("lambdas")
matrix = auxiliary("matrix")
folds = auxiliary("folds")


def row_fold(offset, length, count, point, n, initial, rows, lam, dst):
    width = 4 if initial else 1 << n
    stride = 56 if initial else 16 * width
    assert width in (4, 8, 16) and length == count * stride and count >= 5
    begin = 32 + 128 * width
    code = [
        "{ let buf:=mload(0x40) let tmp:=add(buf,4096) let weights:=add(tmp,160)",
        f"mstore(buf,{width})",
    ]

    def checked(rec):
        code.append(
            f"if iszero(eq(extcodehash({rec['address']}),{rec['codehash']})) {{revert(0,0)}}"
        )

    def call(rec, src, size, target, out):
        code.append(
            f"if iszero(staticcall(gas(),{rec['address']},{src},{size},{target},{out})) {{revert(0,0)}}"
        )
        code.append(f"if iszero(eq(returndatasize(),{out})) {{revert(0,0)}}")

    if initial:
        assert rows == [3, 4] and n == 1
        checked(lambdas)
        code.append(f"mstore(add(tmp,64),mload({point}))")
        for i in range(4):
            code.append(f"mcopy(tmp,{lam + 64 * i},{64 if i < 3 else 32})")
            if i == 3:
                code.append("mstore(add(tmp,32),0)")
            call(lambdas, "tmp", 96, f"add(buf,{32 + 128 * i})", 128)
    else:
        checked(basis)
        checked(matrix)
        code.append(f"mcopy(add(tmp,32),{point},96)")
        code.append(f"mstore(tmp,mload({point + 96}))" if n == 4 else "mstore(tmp,1)")
        code.append(f"mstore(add(tmp,128),{int(n == 4)})")
        call(basis, "tmp", 160, "weights", 256)
        if n == 4:
            code.append("mstore(add(tmp,128),0)")
            call(basis, "tmp", 160, "add(weights,256)", 256)
        code.append(f"for {{let i:=0}} lt(i,{width * 32}) {{i:=add(i,64)}} {{")
        call(matrix, "add(weights,i)", 64, "add(add(buf,32),mul(i,4))", 256)
        code.append("}")
    checked(folds)
    code.append(f"for {{let i:=0}} lt(i,{count}) {{i:=add(i,5)}} {{ let j:=i")
    if count % 5:
        code.append(f"if gt(j,{count - 5}) {{j:={count - 5}}}")
    if initial:
        # Lambda seven is identically zero. The unused trailing eight bytes
        # never affect a dot product, even for the last opening.
        code.append(
            f"for {{let k:=0}} lt(k,5) {{k:=add(k,1)}} {{calldatacopy(add(add(buf,{begin}),mul(k,64)),add({offset},mul(add(j,k),56)),56) mstore(add(add(buf,{begin + 56}),mul(k,64)),0)}}"
        )
    else:
        code.append(
            f"calldatacopy(add(buf,{begin}),add({offset},mul(j,{stride})),{5 * stride})"
        )
    call(folds, "buf", begin + 5 * 16 * width, f"add({dst},mul(j,32))", 160)
    code.append("} }")
    return "\n".join(code)


def domain_powers(log, count, src, dst):
    assert log in (17, 19, 21, 23, 24) and count >= 7
    # The last full batch may overlap the previous one. Both calls see
    # the same immutable indices and produce the same overlapping powers.
    code = f"""{{ let buffer:=mload(0x40)
        if iszero(eq(extcodehash({powers["address"]}),{powers["codehash"]})) {{revert(0,0)}}
        mstore(buffer,{log})"""
    for i in range(0, count, 7):
        at = 32 * min(i, count - 7)
        code += f"""
        mcopy(add(buffer,32),{src + at},224)
        if iszero(staticcall(gas(),{powers["address"]},buffer,256,{dst + at},224)) {{revert(0,0)}}
        if iszero(eq(returndatasize(),224)) {{revert(0,0)}}"""
    return code + "}"


def adder(c, lo, hi):
    name = modules[lo, hi]
    project = name
    runtime_bytes = runtime(project)
    creation = ((work / project) / f".adder/out/{project}.creation.hex").read_text().strip()
    read, write, _ = c.register_access(lo, hi)
    live = {
        "rounds": challenges + complements,
        "mle": [16, 17],
        "absorb": [0],
        "start": [1, 2, 3, 5, 6, 7, 8],
        "seed": [4] + list(range(9, 16)),
    }
    assert set(write) == set(live.get(name, []))
    if name == "mle":
        assert read == [4] + list(range(9, 16))
    if name == "rounds":
        assert read == [4] + list(range(9, 18))
    return [
        {
            "start": lo,
            "end": hi,
            "name": name,
            "source": ((work / project) / "src/Main.lean").read_text(),
            "runtime_bytes": len(runtime_bytes),
            "runtime": runtime_bytes.hex(),
            "bytecode": creation,
            "code_hash": "0x" + kh(runtime_bytes).hex(),
            "read_registers": read,
            "write_registers": write,
            "optimizer": "Adder",
            "optimizer_runs": 200,
        }
    ]


def boundaries(bounds):
    assert bounds[0][0] == 0 and bounds[-1][1] == 35058
    bounds = [
        (k["start"], k["end"])
        for k in json.loads((base / "native.json").read_text())["kernels"]
    ]
    points = sorted(
        {
            v
            for b in bounds + list(modules)
            for v in b
            if not any(a < v < z for a, z in modules)
        }
    )
    return list(itertools.pairwise(points))


def splice(src, a, b, new):
    x = src.index(a)
    y = src.index(b, x)
    return src[:x] + new + src[y:]


def replace(src, a, b):
    assert src.count(a) == 1, a
    return src.replace(a, b)


# One STATICCALL for each complete batch. The address is fixed at build
# time and checked against the certified hash before using the results.
def batch(leaf_count, f0, fs, h0, hs, width, height, idx, root):
    group = [
        (24, 24, 45),
        (24, 32, 45),
        (23, 128, 29),
        (21, 256, 21),
        (19, 256, 17),
        (17, 256, 14),
    ].index((height, width, leaf_count))
    size = 32 + width + 32 * height
    return f"""{{
       let buf:=mload(0x40)
       mstore(buf,{group})
       mstore(add(buf,32),{root})
       for {{let q:=0}} lt(q,{leaf_count}) {{q:=add(q,1)}} {{
         let at:=add(add(buf,64),mul(q,{size}))
         mstore(at,mload(add({idx},mul(q,32))))
         calldatacopy(add(at,32),add({f0},mul(q,{fs})),{width})
         calldatacopy(add(at,{32 + width}),add({h0},mul(q,{hs})),{32 * height})
       }}
       if iszero(eq(extcodehash({paths["address"]}),{paths["codehash"]})) {{revert(0,0)}}
       if iszero(staticcall(gas(),{paths["address"]},buf,{64 + leaf_count * size},0,32)) {{revert(0,0)}}
       if iszero(and(eq(returndatasize(),32),eq(mload(0),1))) {{revert(0,0)}}
    }}"""


def final_check(bases, values, coeffs, count, n):
    assert count == 14 and n == 32
    return f"""{{ let buf:=mload(0x40)
        mcopy(buf,{bases},448)
        mcopy(add(buf,448),{values},448)
        mcopy(add(buf,896),{coeffs},1024)
        if iszero(eq(extcodehash({openings["address"]}),{openings["codehash"]})) {{revert(0,0)}}
        if iszero(staticcall(gas(),{openings["address"]},buf,1920,0,32)) {{revert(0,0)}}
        if iszero(and(eq(returndatasize(),32),eq(mload(0),1))) {{revert(0,0)}}
    }}"""


def entry_patch(entry, c, kernels):
    reg = 32 * c.registers
    assert c.packet - 64 == reg + 288
    slot = next(i for i, k in enumerate(kernels) if k["name"] == "rounds")
    frac = next(i for i, k in enumerate(kernels) if k["name"] == "fractions")
    mle = next(i for i, k in enumerate(kernels) if k["name"] == "mle")
    seed = next(i for i, k in enumerate(kernels) if k["name"] == "seed")
    absorb = next(i for i, k in enumerate(kernels) if k["name"] == "absorb")
    start = next(i for i, k in enumerate(kernels) if k["name"] == "start")
    binding_size = ((102 + 4 * c.meta["field_count"] + 31) // 32) * 32
    inputs = "\n".join(
        f"mstore(add(buf,{32 * i}),mload(add(state,{32 * v})))"
        for i, v in enumerate(
            [16, 17, 4, c.registers, c.registers + 2] + list(range(9, 16))
        )
    )
    outputs = "\n".join(
        f"returndatacopy(add(state,{32 * v}),{32 * i},32)"
        for i, v in enumerate(challenges + [c.registers, c.registers + 2])
    )
    for group in range(3):
        at = c.packet + 38 + 4 * (8327 + 28 * group)
        outputs += f"""
                    if iszero(staticcall(gas(),{comp["address"]},add(state,{at}),112,0,0)) {{revert(0,0)}}
                    if iszero(eq(returndatasize(),224)) {{revert(0,0)}}
        """
        for j, v in enumerate(complements[7 * group : 7 * group + 7]):
            outputs += f"returndatacopy(add(state,{32 * v}),{32 * j},32)\n"
    special = f"""
                switch i
                case 0 {{
                    if iszero(staticcall(gas(),kernel,add(state,{c.packet - 64}),{binding_size},0,32)) {{ revert(0,0) }}
                    if iszero(and(eq(returndatasize(),32),eq(mload(0),1))) {{ revert(0,0) }}
                }}
                case {absorb} {{
                    let buf:=mload(0x40)
                    mcopy(buf,add(state,{c.packet + 38}),924)
                    mcopy(add(buf,924),add(state,{c.packet + 206662}),32)
                    mstore(add(buf,956),mload(add(state,{c.packet + 44418})))
                    if iszero(staticcall(gas(),kernel,buf,960,0,0)) {{revert(0,0)}}
                    if iszero(eq(returndatasize(),64)) {{revert(0,0)}}
                    returndatacopy(state,0,32)
                    returndatacopy(add(state,{reg}),32,32)
                }}
                case {start} {{
                    if iszero(staticcall(gas(),kernel,add(state,{reg}),32,0,0)) {{revert(0,0)}}
                    if iszero(eq(returndatasize(),288)) {{revert(0,0)}}
                    returndatacopy(add(state,32),0,96)
                    returndatacopy(add(state,160),96,128)
                    returndatacopy(add(state,{reg}),224,32)
                    returndatacopy(add(state,{reg + 64}),256,32)
                }}
                case {frac} {{
                    if iszero(staticcall(gas(),kernel,add(state,{c.packet + 38 + 4 * 231}),8192,0,32)) {{revert(0,0)}}
                    if iszero(and(eq(returndatasize(),32),eq(mload(0),1))) {{revert(0,0)}}
                }}
                case {mle} {{
                    let buf:=mload(0x40)
                    mstore(buf,mload(add(state,128)))
                    mcopy(add(buf,32),add(state,288),224)
                    for {{let plane:=0}} lt(plane,2) {{plane:=add(plane,1)}} {{
                        mcopy(add(buf,256),add(add(state,{c.packet + 38 + 4 * 231}),mul(plane,4096)),4096)
                        if iszero(staticcall(gas(),kernel,buf,4352,add(state,add(512,mul(plane,32))),32)) {{revert(0,0)}}
                        if iszero(eq(returndatasize(),32)) {{revert(0,0)}}
                    }}
                }}
                case {seed} {{
                    let buf:=mload(0x40)
                    mstore(buf,mload(add(state,{reg})))
                    mcopy(add(buf,32),add(state,{c.packet + 962}),8192)
                    if iszero(staticcall(gas(),kernel,buf,8224,0,0)) {{revert(0,0)}}
                    if iszero(eq(returndatasize(),320)) {{revert(0,0)}}
                    returndatacopy(add(state,128),0,32)
                    returndatacopy(add(state,288),32,32)
                    returndatacopy(add(state,320),64,32)
                    returndatacopy(add(state,352),96,32)
                    returndatacopy(add(state,384),128,32)
                    returndatacopy(add(state,416),160,32)
                    returndatacopy(add(state,448),192,32)
                    returndatacopy(add(state,480),224,32)
                    returndatacopy(add(state,{reg}),256,32)
                    returndatacopy(add(state,{reg + 64}),288,32)
                }}
                case {slot} {{
                    if mload(add(state,{reg + 32})) {{revert(0,0)}}
                    let buf:=mload(0x40)
                    {inputs}
                    mcopy(add(buf,384),add(state,{c.packet + 9154}),{25872})
                    if iszero(staticcall(gas(),kernel,buf,{384 + 25872 + (-25872) % 32},0,0)) {{revert(0,0)}}
                    if iszero(eq(returndatasize(),160)) {{revert(0,0)}}
                    {outputs}
                }}
"""
    needle = "let ok := staticcall(gas(),kernel,state,mload(context),0,0)"
    entry = replace(entry, needle, special + " default { " + needle)
    end = f"returndatacopy(add(state,{reg}),0,288)"
    entry = replace(entry, end, end + " }")
    # Rebuild the dense driver without redundant Adder frame destinations.
    for i in [0, absorb, start, frac, seed, mle, slot]:
        entry = splice(
            entry,
            f"case {i} {{\n            if iszero(eq(returned,",
            f"case {i + 1} {{\n            if iszero(eq(returned,",
            "",
        )
    # Binding checks the entire decoded field region before any arithmetic.
    entry = replace(entry, "if(wire[5]!=0x03) Wire.validateFields(wire,38,20992);", "")
    entry = replace(entry, "Wire.validateMemoryFields(context,33862,20992);", "")
    pins = ""
    checks = ""
    contracts = [
        ("binding", "modules[0]", kernels[0]["code_hash"]),
        ("seed", f"modules[{seed}]", kernels[seed]["code_hash"]),
        ("absorb", f"modules[{absorb}]", kernels[absorb]["code_hash"]),
        ("start", f"modules[{start}]", kernels[start]["code_hash"]),
        ("mle", f"modules[{mle}]", kernels[mle]["code_hash"]),
        ("rounds", f"modules[{slot}]", kernels[slot]["code_hash"]),
        ("fractions", f"modules[{frac}]", kernels[frac]["code_hash"]),
    ]
    for name, rec in [
        ("openings", openings),
        ("complements", comp),
        ("paths", paths),
        ("powers", powers),
        ("basis", basis),
        ("matrix", matrix),
        ("lambdas", lambdas),
        ("folds", folds),
    ]:
        contracts.append(
            (name, f"address(uint160(0x00{rec['address'][2:]}))", rec["codehash"])
        )
    for name, addr, expected in contracts:
        pins += f"bytes32 public immutable {name}Hash;\n"
        checks += f"{name}Hash={addr}.codehash; require({name}Hash=={expected});\n"
    entry = replace(
        entry,
        " constructor(address[] memory modules",
        pins + " constructor(address[] memory modules",
    )
    return replace(
        entry,
        "tail=CompiledWhirVerifier(whir);",
        checks + "tail=CompiledWhirVerifier(whir);",
    )

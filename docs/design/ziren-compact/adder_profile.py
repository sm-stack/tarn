"""Link the fixed f-2c profile into the OPSuccinct compiler."""

import hashlib
import itertools
import os
import re
from pathlib import Path

from reference import kh

if not __debug__:
    raise ValueError("the compiler needs assertions")
work = Path(os.environ["ADDER_MODULES"])
hashes = {
    row.split()[0]: row.split()[2]
    for row in Path(os.environ["APPROVED"]).read_text().splitlines()
}
modules = {
    (0, 319): "binding",
    (319, 892): "absorb",
    (892, 909): "start",
    (909, 1933): "fractions",
    (1933, 2453): "seed",
    (2453, 3983): "mle",
    (3983, 13517): "rounds",
    (13517, 13540): "link",
    (13540, 14763): "bus",
    (14763, 15131): "endpoints",
    (15131, 15714): "chipset",
    (15714, 17233): "combine",
    (17233, 18607): "gates",
    (18607, 22173): "constraints",
    (22173, 22956): "residual",
    (22956, 23127): "select",
    (23127, 23612): "quartic",
    (23612, 24203): "jagged",
    (24203, 27380): "inner",
    (27380, 28679): "reduction",
    (28679, 33026): "walk",
    (33026, 35032): "terminal",
    (35032, 35058): "closing",
}
challenges = [9, 10, 4]
complements = [13, 12] + list(range(14, 33))


def runtime(name):
    code = bytes.fromhex((work / name / f".adder/out/{name}.hex").read_text().strip())
    assert 0 < len(code) <= 24576 and hashlib.sha256(code).hexdigest() == hashes[name]
    return code


def aggregate_artifact():
    creation = (
        (work / "aggregate/.adder/out/aggregate.creation.hex").read_text().strip()
    )
    return {
        "bytecode": {"object": creation},
        "deployedBytecode": {"object": runtime("aggregate").hex()},
    }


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
mix = auxiliary("mix")
diffuse = auxiliary("diffuse")
cubes = auxiliary("cubes")
partial = auxiliary("partial")
diagonal = auxiliary("diagonal")
arithmetic = auxiliary("arithmetic")
convolution = auxiliary("convolution")
enable = auxiliary("enable")
join = auxiliary("join")
series = auxiliary("series")
tensor = auxiliary("tensor")
unpack = auxiliary("unpack")
whir = {
    name: auxiliary(name)
    for name in [
        "batch",
        "step",
        "witness",
        "claim",
        "expand",
        "final",
        "sample",
        "challenge",
        "grind",
        "indices",
        "pairs",
        "affine",
        "mono",
        "fast",
    ]
}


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
    creation = (
        ((work / project) / f".adder/out/{project}.creation.hex").read_text().strip()
    )
    read, write, _ = c.register_access(lo, hi)
    live = {
        "walk": [0, 615],
        "terminal": [21],
        "link": [11],
        "constraints": [405, 428],
        "residual": [11],
        "select": [1],
        "chipset": [1, 2, 3],
        "jagged": list(range(10)),
        "reduction": [9] + list(range(590, 615)),
        "rounds": challenges + complements,
        "mle": [16, 17],
        "absorb": [0],
        "start": [1, 2, 3, 5, 6, 7, 8],
        "seed": [4] + list(range(9, 16)),
    }
    if name == "gates":
        direct, rows = gate_slots(c)
        live[name] = direct + list(itertools.chain.from_iterable(rows))
    if name == "bus":
        live[name] = bus_tables(c)[0]
    if name == "combine":
        assert read == [2, 3]
        live[name] = list(range(5, 11)) + list(range(33, 402))
    if name == "inner":
        assert read == list(range(10))
        live[name] = tensor_order(c) + [9]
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
    assert all(a[1] == b[0] for a, b in itertools.pairwise(modules))
    assert next(iter(modules))[0] == 0 and next(reversed(modules))[1] == 35058
    return list(modules)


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


def permutation_case(c, slot):
    """Frame the 311 Poseidon2 residuals in their Horner order."""
    ops = c.ops
    constants = [170394880] + [ops[21554 + 2 * i][3] - 0x80000000 for i in range(310)]
    nonzero = [
        x
        for i, x in enumerate(constants)
        if i < 256 and i % 32 < 16 or 256 <= i < 296 and i % 2 == 0
    ]
    assert len(nonzero) == 148 and all(nonzero) and sum(map(bool, constants)) == 148
    packed = [
        sum(x << (32 * j) for j, x in enumerate(nonzero[i : i + 8]))
        for i in range(0, 148, 8)
    ]
    src = (work / "constraints/src/Constants.lean").read_text()
    assert packed == [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", src)]
    errors = [o for o in ops[18607:20932] if o[0] == 5]
    assert [e[1] for e in errors] == [405] + [ops[20934 + 2 * i][2] for i in range(310)]
    # The internal rounds run between external rounds four and five,
    # but the AIR aggregates all external residuals first.
    ends = [12900, 12964, 13028, 13348, 13156, 13220, 13284, 13488]
    targets = [13552 + 64 * i for i in range(8)]
    order = [v + 4 * k for pair in zip(targets, ends) for v in pair for k in range(16)]
    order.extend(
        x
        for i in range(20)
        for x in (14064 + 4 * i, 13412 + 4 * i if i < 19 else 13092)
    )
    order.extend(range(13096, 13156, 4))
    assert [e[2] - 0x20000000 for e in errors] == order
    k = [
        o[3] - 0x80000000 for o in ops[18607:20932] if o[0] == 4 and o[3] >= 0x80000000
    ]
    assert len(k) == 148
    diag = [1] + [o[3] - 0x80000000 for o in ops[19923:19970] if o[0] == 23][1:]
    assert len(diag) == 15

    def field(i):
        return c.packet + 38 + 4 * i

    lines = [
        f"""case {slot} {{
        function invoke(addr,src,n,dst,m) {{
            if iszero(staticcall(gas(),addr,src,n,dst,m)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),m)) {{revert(0,0)}}
        }}
        function layer(src,dst,expected,buf) {{
            for {{let i:=0}} lt(i,4) {{i:=add(i,1)}} {{
                invoke({mix["address"]},add(src,mul(i,64)),64,add(add(buf,32),mul(i,128)),128)
            }}
            for {{let j:=0}} lt(j,4) {{j:=add(j,1)}} {{
                mstore(buf,add(j,mul(4,iszero(iszero(expected)))))
                if expected {{mcopy(add(buf,544),add(expected,mul(j,64)),64)}}
                invoke({diffuse["address"]},buf,608,add(dst,mul(j,128)),128)
            }}
        }}
        function decode(src,dst) {{
            invoke({unpack["address"]},src,128,dst,256)
            invoke({unpack["address"]},add(src,128),128,add(dst,256),256)
        }}
        let frame:=mload(0x40)
        mstore(frame,mload(add(state,32)))
        let out:=add(frame,32)
        let buf:=add(frame,9984)
        let input:=add(buf,608)
        let rc:=add(input,512)
        let tmp:=add(rc,1024)"""
    ]
    for rec in [mix, diffuse, cubes, partial, diagonal, unpack]:
        lines.append(
            f"if iszero(eq(extcodehash({rec['address']}),{rec['codehash']})) {{revert(0,0)}}"
        )
    for i in range(32):
        v = sum(x << (64 * j) for j, x in enumerate(k[4 * i : 4 * i + 4]))
        lines.append(f"mstore(add(rc,{32 * i}),{v})")
    for i, (src, target, end) in enumerate(
        zip([12836, 12900, 12964, 13028, 13092, 13156, 13220, 13284], targets, ends)
    ):
        if i == 0:
            lines.append(f"layer(add(state,{field(src)}),input,0,buf)")
        else:
            lines.append(f"decode(add(state,{field(src)}),input)")
        lines.append(f"""for {{let j:=0}} lt(j,4) {{j:=add(j,1)}} {{
            mstore(buf,mload(add(add(rc,{128 * i}),mul(j,32))))
            mcopy(add(buf,32),add(input,mul(j,128)),128)
            mcopy(add(buf,160),add(add(state,{field(target)}),mul(j,64)),64)
            invoke({cubes["address"]},buf,224,add(add(out,{1024 * i}),mul(j,128)),128)
        }}
        layer(add(state,{field(target)}),add(out,{512 + 1024 * i}),add(state,{field(end)}),buf)""")
    lines.append(f"decode(add(state,{field(13348)}),add(buf,96))")
    # The nineteen intermediate S-box inputs are consecutive openings.
    # Decode each batch once, leaving the final five unused words alone.
    lines.append(f"""let intermediate:=add(tmp,480)
        decode(add(state,{field(13412)}),intermediate)
        invoke({unpack["address"]},add(state,{field(13476)}),128,add(intermediate,512),256)""")
    for i, v in enumerate(k[128:]):
        lines.append(f"mstore(add(rc,{32 * i}),{v})")
    lines.append(f"""for {{let i:=0}} lt(i,20) {{i:=add(i,1)}} {{
        let last:=eq(i,19)
        mstore(buf,mload(add(rc,mul(i,32))))
        mcopy(add(buf,64),add(add(state,{field(14064)}),mul(i,16)),16)
        let next:=add(add(state,{field(13412)}),mul(i,16))
        if last {{next:=add(state,{field(13092)})}}
        mcopy(add(buf,80),next,16)
        let dst:=add(add(out,8192),mul(i,64))
        invoke({partial["address"]},buf,608,dst,96)
        mstore(add(tmp,32),mload(add(dst,64)))
        mstore(add(tmp,64),last)
        mstore(add(buf,96),mload(add(intermediate,mul(i,32))))
        let dest:=add(buf,128)
        if last {{dest:=add(out,9472)}}""")
    for offset in (0, 7):
        word = sum(v << (32 * j) for j, v in enumerate(diag[offset : offset + 8]))
        lines.append(f"""mstore(tmp,{word})
          mcopy(add(tmp,96),add(buf,{128 + 32 * offset}),256)
          mcopy(add(tmp,352),add(state,{field(13096 + offset * 4)}),128)
          invoke({diagonal["address"]},tmp,480,add(input,{32 * offset}),256)""")
    lines.append("""mcopy(dest,input,480)
      }
      invoke(kernel,frame,9984,buf,64)
      mstore(add(state,12960),mload(buf))
      mstore(add(state,13696),mload(add(buf,32)))
    }""")
    return re.sub(r"\bi\b", "roundIndex", "\n".join(lines))


def gate_slots(c):
    # The last chip and the WHIR point share several complements.
    direct = [4, 11, 19, 12, 28, 424, 31]
    complements = [
        [416, 417],
        [414, 415],
        [412, 413],
        [410, 411],
        [408, 409],
        [406, 407],
        [425, 426],
        [403, 404],
        [32, 402],
        [420],
        [29],
        [22],
        [26],
        [24],
        [421],
        [20],
        [418],
        [17],
        [16],
        [15],
        [14],
    ]
    assert (
        sorted(direct + list(itertools.chain.from_iterable(complements)))
        == c.register_access(17233, 18607)[1]
    )
    return direct, complements


def gates_case(c, slot):
    def field(i):
        return c.packet + 38 + 4 * i

    direct, complements = gate_slots(c)
    lines = [
        f"""case {slot} {{
        let buf:=mload(0x40)
        let tmp:=add(buf,6272)
        mstore(buf,mload(add(state,96)))
        mstore(add(buf,96),mload(add(state,128)))
        mstore(tmp,mload(add(state,32)))"""
    ]
    for rec in [arithmetic, convolution, comp]:
        lines.append(
            f"if iszero(eq(extcodehash({rec['address']}),{rec['codehash']})) {{revert(0,0)}}"
        )
    lines.append(f"""mcopy(add(tmp,32),add(state,{field(11540 + 12)}),640)
        mcopy(add(tmp,672),add(state,{field(11700)}),192)
        if iszero(staticcall(gas(),{arithmetic["address"]},tmp,864,add(buf,32),32)) {{revert(0,0)}}
        if iszero(eq(returndatasize(),32)) {{revert(0,0)}}
        mstore(add(tmp,320),0)
        for {{let j:=0}} lt(j,4) {{j:=add(j,1)}} {{
            mcopy(add(tmp,32),add(add(state,{field(11870)}),mul(j,160)),96)
            mcopy(add(tmp,128),add(add(state,{field(12018)}),mul(j,192)),192)
            if iszero(staticcall(gas(),{convolution["address"]},tmp,352,add(tmp,320),32)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),32)) {{revert(0,0)}}
        }}
        mstore(add(buf,64),mload(add(tmp,320)))
        mcopy(add(buf,128),add(state,{field(8327)}),336)
        mcopy(add(buf,464),add(state,{field(11100)}),352)
        mstore(add(buf,816),mload(add(state,64)))
        mcopy(add(buf,848),add(state,160),192)
        mcopy(add(buf,1040),add(state,1056),2592)""")
    pos = 3632
    for index, count in [
        (11700, 12),
        (11540, 40),
        (12018, 48),
        (11858, 40),
        (12368, 1),
        (12320, 12),
        (12498, 8),
        (12482, 4),
    ]:
        lines.append(f"mcopy(add(buf,{pos}),add(state,{field(index)}),{count * 16})")
        pos += count * 16
    assert pos == 6272
    lines.append("""if iszero(staticcall(gas(),kernel,buf,6272,0,0)) {revert(0,0)}
        if iszero(eq(returndatasize(),224)) {revert(0,0)}""")
    for j, r in enumerate(direct):
        lines.append(f"returndatacopy(add(state,{r * 32}),{32 * j},32)")
    for j in range(3):
        lines.append(f"""if iszero(staticcall(gas(),{comp["address"]},add(buf,{464 + 112 * j}),112,0,0)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),224)) {{revert(0,0)}}""")
        for k, row in enumerate(complements[7 * j : 7 * j + 7]):
            for r in row:
                lines.append(f"returndatacopy(add(state,{r * 32}),{32 * k},32)")
    lines.append("}")
    return "\n".join(lines)


def bus_tables(c):
    """Recover the transition masks and the operands of the two LogUp planes."""
    zero = 0x80000000
    first = 0x20000000 + 8835
    reg = {}
    for pc in range(13540, 14763):
        if pc in c.dead_ops:
            continue
        op, d, a, b = c.ops[pc]
        a, b = reg.get(a, a), reg.get(b, b)
        if op == 4 and (a == zero or b == zero):
            reg[d] = b if a == zero else a
        elif op == 4 and (a == (5, zero, b) or b == (5, zero, a)):
            reg[d] = zero
        else:
            assert op in (4, 5, 6)
            reg[d] = (op, a, b)

    def index(v):
        i, r = divmod(v - first, 4)
        assert r == 0 and 0 <= i < 565
        return i

    def mask_at(t):
        op, l, r = t
        assert op == 6
        if r == (5, zero + 1, (4, 1, 5)):
            l, r = r, l
        assert l == (5, zero + 1, (4, 1, 5)), str(l)[:120]
        mask = 0
        for i in reversed(range(21)):
            x = 0x20000000 + 8327 + i * 4
            s = [13, 12, *range(14, 33)][i]
            if r[0] == 4:
                assert r[2] == x
                r = r[1]
            else:
                mask |= 1 << i
                s = x
            op, a, b = r
            assert op == 6 and s in (a, b)
            r = b if a == s else a
        assert r == (4, 4, 11)
        return mask

    masks = {}

    def selector(t):
        if isinstance(t, int):
            return index(t)
        op, l, r = t
        if op == 5:
            assert l == zero
            if isinstance(r, int):
                return index(r) + (1 << 23)
            i = index(r[2]) - 3
            a = first + 4 * i
            assert r == (4, (4, (4, a, a + 4), a + 8), a + 12)
            return i + (2 << 23)
        assert op == 4
        if r[0] == 6:
            l, r = r, l
        mask = mask_at(l)
        group = masks.setdefault(mask, len(masks))
        assert r[:2] == (4, (4, 1, 5))
        t = r[2]
        wide = t[2][1] == 8
        if wide:
            for k in [8, 7, 3]:
                assert t[0] == 4 and t[2][:2] == (6, k)
                t = t[1]
        assert t[0] == 4 and t[1][:2] == (6, 2) and t[2][:2] == (6, 6)
        x, y = t[1][2], t[2][2]
        if wide:
            for i, k in enumerate([3, 7, 8], 1):
                t = (4, t, (6, k, y + 4 * i))
            assert t == r[2]
        return index(x) + (index(y) << 10) + (group << 20) + ((3 + wide) << 23)

    slots = c.register_access(13540, 14763)[1]
    entries = [selector(reg[slot]) for slot in slots]
    assert len(entries) == 107 and len(masks) == 7 and max(masks) < 65536
    return (
        slots,
        list(masks),
        [
            sum(v << (26 * j) for j, v in enumerate(entries[i : i + 8]))
            for i in range(0, len(entries), 8)
        ],
    )


def bus_case(c, slot):
    slots, masks, words = bus_tables(c)
    source = (work / "bus/src/Selectors.lean").read_text()
    assert words == [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", source)]
    lines = [
        f"""case {slot} {{
        let buf:=mload(0x40)
        mstore(buf,mload(add(state,32)))
        mstore(add(buf,32),mload(add(state,160)))
        mcopy(add(buf,64),add(state,{c.packet + 38 + 4 * 8327}),336)
        if iszero(eq(extcodehash({enable["address"]}),{enable["codehash"]})) {{revert(0,0)}}
        let masks:={sum(v << (16 * i) for i, v in enumerate(masks))}
        for {{let j:=0}} lt(j,7) {{j:=add(j,1)}} {{
            mstore(add(buf,416),and(shr(mul(j,16),masks),65535))
            if iszero(staticcall(gas(),{enable["address"]},buf,448,add(add(buf,448),mul(j,32)),32)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),32)) {{revert(0,0)}}
        }}
        mcopy(add(buf,320),add(buf,448),224)
        mcopy(add(buf,32),state,288)
        mcopy(add(buf,544),add(state,{c.packet + 38 + 4 * 8835}),9040)
        let out:=add(buf,9600)
        for {{let j:=0}} lt(j,54) {{j:=add(j,1)}} {{
            mstore(buf,j)
            if iszero(staticcall(gas(),kernel,buf,9600,add(out,mul(j,64)),64)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),64)) {{revert(0,0)}}
        }}"""
    ]
    for _, group in itertools.groupby(enumerate(slots), lambda pair: pair[1] - pair[0]):
        run = list(group)
        i, r = run[0]
        lines.append(f"mcopy(add(state,{32 * r}),add(out,{32 * i}),{32 * len(run)})")
    lines.append("}")
    return "\n".join(lines)


def walk_tables(ops):
    # Derive monomials from the approved program, never from a proof.
    # Each has one live weight and 50 distinct coordinates, negated
    # literals representing the complement. Addition is a running sum.
    regs, rows = {}, []

    def atom(ref):
        if ref >= 0x20000000:
            index, rest = divmod(ref - 0x20000000 - 20392, 4)
            assert rest == 0 and 0 <= index < 50
            return 1 << index, 0, None
        return regs.get(ref, (0, 0, ref))

    for op, dst, a, b in ops[28679:33026]:
        if op == 5:
            assert a == 0x80000001 and b >= 0x20000000
            regs[dst] = 0, atom(b)[0], None
        elif op == 6:
            x, y, r = atom(a)
            u, v, s = atom(b)
            assert not (x | y) & (u | v) and (r is None or s is None)
            regs[dst] = x | u, y | v, s if r is None else r
        elif op == 4 and b == 0x80000000:
            regs[dst] = atom(a)
        else:
            assert op == 4 and dst == 0
            if not rows:
                rows.append(atom(a))
            else:
                assert a == 0
            rows.append(atom(b))
            regs[0] = None
    assert len(rows) == len({r for x, y, r in rows}) == 567
    groups = [{} for _ in range(4)]
    products = []
    for positive, negative, slot in rows:
        assert 0 <= slot < 590
        assert positive | negative == (1 << 50) - 1
        assert not positive & (0x1E00001 | (0x1E00001 << 25))
        packed = slot
        for j, group in enumerate(groups):
            start = 1 + 5 * j
            pair = (positive >> start & 31) + ((positive >> (start + 25) & 31) << 5)
            packed |= group.setdefault(pair, len(group)) << (10 + 8 * j)
        products.append(packed)
    assert [len(g) for g in groups] == [49, 171, 133, 79]
    buckets = [[] for _ in groups[0]]
    for x in products:
        buckets[x >> 10 & 255].append((x & 1023) + ((x >> 18) << 10))
    rows = list(itertools.chain.from_iterable(buckets))
    return [list(g) for g in groups], [len(b) for b in buckets] + [
        sum(x << (34 * j) for j, x in enumerate(rows[i : i + 7]))
        for i in range(0, len(rows), 7)
    ]


def walk_case(c, slot):
    groups, words = walk_tables(c.ops)
    source = (work / "walk/src/Monomials.lean").read_text()
    assert words == [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", source)]
    start = c.packet + 38 + 4 * 20392
    lines = [
        f"""case {slot} {{
        function plane(tmp, point, dst) {{
            mstore(tmp,1)
            mcopy(add(tmp,32),add(point,96),64)
            mstore(add(tmp,96),0)
            mstore(add(tmp,128),0)
            let scales:=add(tmp,160)
            if iszero(staticcall(gas(),{basis["address"]},tmp,160,scales,128)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),256)) {{revert(0,0)}}
            mcopy(add(tmp,32),point,96)
            for {{let j:=0}} lt(j,4) {{j:=add(j,1)}} {{
                mstore(tmp,mload(add(scales,mul(j,32))))
                if iszero(staticcall(gas(),{basis["address"]},tmp,160,add(dst,mul(j,256)),256)) {{revert(0,0)}}
                if iszero(eq(returndatasize(),256)) {{revert(0,0)}}
            }}
        }}
        let buf:=mload(0x40)
        let coords:=add(buf,33376)
        let tmp:=add(coords,1600)
        let tables:=add(tmp,320)
        let selectors:=add(tables,2080)
        mcopy(buf,state,18880)
        mcopy(add(buf,33216),add(state,{start}),16)
        mcopy(add(buf,33232),add(state,{start + 336}),80)
        mcopy(add(buf,33312),add(state,{start + 736}),64)"""
    ]
    for rec in [unpack, basis, join]:
        lines.append(
            f"if iszero(eq(extcodehash({rec['address']}),{rec['codehash']})) {{revert(0,0)}}"
        )
    # Only positions 1..20 and 26..45 need the full register layout.
    lines.append(f"""for {{let j:=0}} lt(j,6) {{j:=add(j,1)}} {{
        if iszero(staticcall(gas(),{unpack["address"]},add(add(state,{start}),mul(j,128)),128,add(coords,mul(j,256)),256)) {{revert(0,0)}}
        if iszero(eq(returndatasize(),256)) {{revert(0,0)}}
    }}""")
    at = 18880
    for j, group in enumerate(groups):
        offset = 32 * (1 + 5 * j)
        lines.append(f"""plane(tmp,add(coords,{offset}),add(tables,32))
            plane(tmp,add(coords,{800 + offset}),add(tables,1056))""")
        batches = (len(group) + 7) // 8
        for k in range(batches):
            selector = sum(
                x << (10 * i) for i, x in enumerate(group[8 * k : 8 * k + 8])
            )
            lines.append(f"mstore(add(selectors,{32 * k}),{selector})")
        lines.append(f"""for {{let k:=0}} lt(k,{batches}) {{k:=add(k,1)}} {{
            mstore(tables,mload(add(selectors,mul(k,32))))
            if iszero(staticcall(gas(),{join["address"]},tables,2080,add(add(buf,{at}),mul(k,256)),256)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),256)) {{revert(0,0)}}
        }}""")
        at += 256 * batches
    assert at == 33216
    lines.append("""if iszero(staticcall(gas(),kernel,buf,33376,0,0)) {revert(0,0)}
        if iszero(eq(returndatasize(),64)) {revert(0,0)}
        returndatacopy(state,0,32)
        returndatacopy(add(state,19680),32,32) }""")
    return "\n".join(lines)


def tensor_order(c):
    # Last butterfly writes the high products, then the low differences.
    high = c.ops[25224:25736]
    low = c.ops[25736:26248]
    assert len(low) == len(high) == 512
    for (_, dst, x, y), (_, other, a, b) in zip(high, low):
        assert x == 9 and y == a == other and b == dst
    return [op[1] for op in low + high][:567]


def dot_case(c, slot):
    order = tensor_order(c)
    terms = [o for o in c.ops[26248:27380] if o[0] == 6]
    assert [o[2] for o in terms] == order[:163] + order[164:566]
    # Split the ten variables into 4 low, 3 middle and 3 high bits.
    # Only 36 high/middle combinations can occur in the first 568 rows.
    lines = [
        f"""case {slot} {{
        let buf:=mload(0x40)
        let tmp:=add(buf,27264)
        let low:=add(tmp,320)
        let high:=add(low,512)
        let mid:=add(high,256)
        if iszero(eq(extcodehash({basis["address"]}),{basis["codehash"]})) {{revert(0,0)}}
        if iszero(eq(extcodehash({tensor["address"]}),{tensor["codehash"]})) {{revert(0,0)}}
        mstore(tmp,mload(add(state,96)))
        mcopy(add(tmp,32),state,96)
        mstore(add(tmp,128),1)"""
    ]

    def eight(rec, length, dest):
        lines.append(f"""
            if iszero(staticcall(gas(),{rec["address"]},tmp,{length},{dest},256)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),256)) {{revert(0,0)}}""")

    eight(basis, 160, "low")
    lines.append("mstore(add(tmp,128),0)")
    eight(basis, 160, "add(low,256)")
    lines.append("mstore(tmp,1) mcopy(add(tmp,32),add(state,224),96)")
    eight(basis, 160, "high")
    lines.append("""mcopy(add(tmp,32),add(state,128),96)
        for {let j:=0} lt(j,5) {j:=add(j,1)} {
            mstore(tmp,mload(add(high,mul(j,32))))""")
    eight(basis, 160, "add(mid,mul(j,256))")
    lines.append("""}
        for {let j:=0} lt(j,71) {j:=add(j,1)} {
            mstore(tmp,mload(add(mid,mul(shr(1,j),32))))
            mcopy(add(tmp,32),add(low,mul(and(j,1),256)),256)""")
    eight(tensor, 288, "add(buf,mul(j,256))")
    lines.append("}")
    # Preserve live weights for the final PCS identities. Merge adjacent
    # register runs. The dot product omits indices 163, 566 and 567.
    for _, group in itertools.groupby(enumerate(order), lambda x: x[1] - x[0]):
        run = list(group)
        i, dst = run[0]
        lines.append(f"mcopy(add(state,{32 * dst}),add(buf,{32 * i}),{32 * len(run)})")
    for j in [163, 566, 567]:
        lines.append(f"mstore(add(buf,{18176 + 16 * j}),0)")
    operands = [(i + int(i >= 163), op[3] - 0x20000000) for i, op in enumerate(terms)]
    for _, group in itertools.groupby(operands, lambda x: x[1] - 4 * x[0]):
        run = list(group)
        i, index = run[0]
        assert 0 <= index <= c.meta["field_count"] - 4 * len(run)
        lines.append(
            f"mcopy(add(buf,{18176 + 16 * i}),add(state,{c.packet + 38 + 4 * index}),{16 * len(run)})"
        )
    lines.append("""if iszero(staticcall(gas(),kernel,buf,27264,add(state,288),32)) {revert(0,0)}
        if iszero(eq(returndatasize(),32)) {revert(0,0)} }""")
    return "\n".join(lines)


def transcript_cases(c, slots):
    reg = 32 * c.registers
    fields = c.packet + 38
    cases = []

    def begin(name):
        cases.append(f"""case {slots[name]} {{
            if mload(add(state,{reg + 32})) {{revert(0,0)}}
            let buf:=mload(0x40)
            mstore(buf,mload(add(state,{reg})))""")

    def copy(at, index, size):
        cases.append(f"mcopy(add(buf,{at}),add(state,{fields + 4 * index}),{size})")

    def invoke(size, words):
        cases.append(f"""
            if iszero(staticcall(gas(),kernel,buf,{size},0,0)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),{32 * words + 64})) {{revert(0,0)}}
            returndatacopy(add(state,{reg}),{32 * words},32)
            returndatacopy(add(state,{reg + 64}),{32 * words + 32},32)""")

    cases.append(f"""case {slots["link"]} {{
        let buf:=mload(0x40)
        mstore(buf,mload(add(state,128)))""")
    copy(32, 8327, 336)
    copy(368, 8747, 352)
    cases.append("""if iszero(staticcall(gas(),kernel,buf,736,add(state,352),32)) {revert(0,0)}
        if iszero(eq(returndatasize(),32)) {revert(0,0)} }""")
    cases.append(f"""case {slots["endpoints"]} {{
        let buf:=mload(0x40)
        mcopy(buf,state,4800)
        let tmp:=add(buf,5456)
        if iszero(eq(extcodehash({unpack["address"]}),{unpack["codehash"]})) {{revert(0,0)}}
        if iszero(eq(extcodehash({basis["address"]}),{basis["codehash"]})) {{revert(0,0)}}""")
    copy(4800, 8299, 112)
    cases.append(f"""
        if iszero(staticcall(gas(),{unpack["address"]},add(buf,4800),128,add(tmp,160),256)) {{revert(0,0)}}
        if iszero(eq(returndatasize(),256)) {{revert(0,0)}}
        mstore(tmp,1)
        mstore(add(tmp,128),0)
        for {{let j:=0}} lt(j,2) {{j:=add(j,1)}} {{
            mcopy(add(tmp,32),add(add(tmp,160),mul(j,96)),96)
            if iszero(staticcall(gas(),{basis["address"]},tmp,160,add(add(buf,4944),mul(j,256)),256)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),256)) {{revert(0,0)}}
        }}
        for {{let j:=0}} lt(j,2) {{j:=add(j,1)}} {{
            mstore(add(buf,4912),j)
            if iszero(staticcall(gas(),kernel,buf,5456,0,32)) {{revert(0,0)}}
            if iszero(and(eq(returndatasize(),32),eq(mload(0),1))) {{revert(0,0)}}
        }}
    }}""")

    for name, first, count in [("chipset", 15131, 3), ("jagged", 23612, 10)]:
        begin(name)
        # Materialize the exact observed bytes from the immutable packet.
        assert c.ops[first] == [10, 0, 0x80000007]
        cases.append("mstore(add(buf,32),shl(224,0x07000000))")
        pc, at = first + 1, 36
        for length in [40, 12, 40, 48, 12, 1, 4, 8, 49, 327, 10, 1, 8, 5]:
            assert c.ops[pc] == [10, 0, 0x80000000 + length]
            index = c.ops[pc + 1][2] - 0x20000000
            assert 0 <= index <= c.meta["field_count"] - 4 * length
            assert all(
                c.ops[pc + 1 + j] == [11, 0, 0x20000000 + index + 4 * j]
                for j in range(length)
            )
            header = int.from_bytes(length.to_bytes(4, "little"), "big")
            cases.append(f"mstore(add(buf,{at}),shl(224,{header}))")
            copy(at + 4, index, 16 * length)
            at += 4 + 16 * length
            pc += 1 + length
        assert at == 9132 and pc == first + 580
        if name == "jagged":
            assert c.ops[pc] == [8, 0, 0x10000000 + 3834, 0]
            copy(9152, c.meta["field_count"] + 8 * 3834, 32)
            cases.append("mstore(add(buf,9184),mload(state))")
        invoke(9152 if count == 3 else 9216, count)
        cases.append(
            f"returndatacopy(add(state,{32 if count == 3 else 0}),0,{32 * count}) }}"
        )

    # Generate t^1 through t^376 and preserve powers needed by the AIR.
    cases.append(f"""case {slots["combine"]} {{
        let buf:=mload(0x40)
        let tmp:=add(buf,21152)
        mstore(tmp,mload(add(state,64)))
        mstore(add(tmp,32),1)
        if iszero(eq(extcodehash({series["address"]}),{series["codehash"]})) {{revert(0,0)}}
        for {{let j:=0}} lt(j,12032) {{j:=add(j,256)}} {{
            let out:=add(add(buf,64),j)
            if iszero(staticcall(gas(),{series["address"]},tmp,64,out,256)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),256)) {{revert(0,0)}}
            mstore(add(tmp,32),mload(add(out,224)))
        }}
        mstore(buf,mload(add(state,96)))
        mcopy(add(state,160),add(buf,96),192)
        mcopy(add(state,1056),add(buf,288),11808)""")
    copy(32, 11096, 16)
    copy(12096, 8835, 9040)
    cases.append("""if iszero(staticcall(gas(),kernel,buf,21152,0,32)) {revert(0,0)}
        if iszero(and(eq(returndatasize(),32),eq(mload(0),1))) {revert(0,0)} }""")

    cases.append(permutation_case(c, slots["constraints"]))
    cases.append(f"""case {slots["residual"]} {{
        let buf:=mload(0x40)""")
    sources = [
        11,
        3,
        4,
        405,
        428,
        19,
        28,
        424,
        31,
        402,
        404,
        426,
        407,
        409,
        411,
        413,
        415,
        417,
    ]
    for i, src in enumerate(sources):
        cases.append(f"mstore(add(buf,{32 * i}),mload(add(state,{32 * src})))")
    cases.append("mstore(add(buf,576),0) mstore(add(buf,608),0)")
    for i in range(9):
        copy(624 + 16 * i, 11132 - 4 * i, 16)
    cases.append("""mstore(add(buf,768),mload(add(state,64)))
        mcopy(add(buf,800),add(state,160),192)
        mcopy(add(buf,992),add(state,1056),11808)""")
    copy(12800, 12836, 16 * 327)
    copy(18032, 12640, 16 * 49)
    cases.append("""if iszero(staticcall(gas(),kernel,buf,18816,add(state,352),32)) {revert(0,0)}
        if iszero(eq(returndatasize(),32)) {revert(0,0)} }""")

    cases.append(f"""case {slots["select"]} {{
        let buf:=mload(0x40)
        mcopy(buf,add(state,32),128)
        mstore(add(buf,128),mload(add(state,352)))""")
    copy(160, 223, 32)
    copy(192, 14294, 16)
    copy(208, 14254, 160)
    copy(368, 14440, 80)
    copy(448, 14408, 128)
    cases.append("""if iszero(staticcall(gas(),kernel,buf,576,add(state,32),32)) {revert(0,0)}
        if iszero(eq(returndatasize(),32)) {revert(0,0)} }""")

    begin("quartic")
    cases.append("mstore(add(buf,32),mload(add(state,32)))")
    copy(64, 11096, 1776)
    invoke(1856, 0)
    cases.append("}")

    begin("reduction")
    cases.append("mstore(add(buf,32),mload(add(state,288)))")
    copy(64, 14712, 1536)
    copy(1600, 20388, 2416)
    invoke(4032, 2)
    cases.append(f"""
        returndatacopy(add(state,{32 * 613}),0,64)
        if iszero(eq(extcodehash({unpack["address"]}),{unpack["codehash"]})) {{revert(0,0)}}""")
    for i in range(3):
        cases.append(f"""
            if iszero(staticcall(gas(),{unpack["address"]},add(buf,{1216 + 128 * i}),128,0,0)) {{revert(0,0)}}
            if iszero(eq(returndatasize(),256)) {{revert(0,0)}}""")
        if i == 0:
            cases.append("returndatacopy(add(state,288),0,32)")
        skip = int(i == 0)
        cases.append(
            f"returndatacopy(add(state,{32 * (589 + 8 * i + skip)}),{32 * skip},{32 * (8 - skip)})"
        )
    cases.append("}")
    cases.append(f"""case {slots["terminal"]} {{
        let buf:=mload(0x40)
        mstore(buf,0)""")
    copy(32, 11100, 352)
    copy(384, 15000, 384)
    copy(768, 20392, 800)
    cases.append(f"""if iszero(staticcall(gas(),kernel,buf,1568,add(state,672),32)) {{revert(0,0)}}
        if iszero(eq(returndatasize(),32)) {{revert(0,0)}} }}
    case {slots["closing"]} {{
        let buf:=mload(0x40)
        mstore(buf,mload(state))
        mstore(add(buf,32),mload(add(state,672)))
        mcopy(add(buf,64),add(state,{613 * 32}),64)
        mcopy(add(buf,128),add(state,{610 * 32}),96)""")
    copy(224, 15096, 16)
    copy(240, 20359, 112)
    copy(352, 20388, 16)
    cases.append("""if iszero(staticcall(gas(),kernel,buf,368,0,32)) {revert(0,0)}
        if iszero(and(eq(returndatasize(),32),eq(mload(0),1))) {revert(0,0)} }""")
    return "\n".join(cases)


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
    slots = {k["name"]: i for i, k in enumerate(kernels)}
    special += transcript_cases(c, slots) + "\n" + dot_case(c, slots["inner"])
    special += "\n" + bus_case(c, slots["bus"])
    special += "\n" + walk_case(c, slots["walk"])
    special += "\n" + gates_case(c, slots["gates"])
    assert list(slots) == list(modules.values())
    entry = splice(
        entry,
        "let ok := staticcall(gas(),kernel,state,mload(context),0,0)",
        f"returndatacopy(add(state,{reg}),0,288)",
        special + " default { invalidFrame(i) }",
    )
    entry = replace(entry, f"returndatacopy(add(state,{reg}),0,288)", "")
    # Binding checks the entire decoded field region before any arithmetic.
    entry = replace(entry, "if(wire[5]!=0x03) Wire.validateFields(wire,38,20992);", "")
    entry = replace(entry, "Wire.validateMemoryFields(context,33862,20992);", "")
    pins = ""
    checks = ""
    contracts = [
        (name, f"modules[{slots[name]}]", kernels[slots[name]]["code_hash"])
        for name in modules.values()
    ]
    for name, rec in [
        *whir.items(),
        ("mix", mix),
        ("diffuse", diffuse),
        ("cubes", cubes),
        ("partial", partial),
        ("diagonal", diagonal),
        ("arithmetic", arithmetic),
        ("convolution", convolution),
        ("enable", enable),
        ("join", join),
        ("series", series),
        ("tensor", tensor),
        ("unpack", unpack),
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
    contracts.append(("aggregate", "closing", c.closing_module_hash))
    entry = replace(
        entry,
        " CompiledWhirVerifier private immutable tail;",
        " CompiledWhirVerifier private immutable tail; bytes32 public immutable tailHash;",
    )
    checks += "tailHash=whir.codehash;"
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

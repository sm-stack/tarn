"""Frame the authenticated WHIR tail. All packet offsets are compile-time constants."""

from reference import kh

from adder_profile import (
    basis,
    batch,
    domain_powers,
    final_check,
    row_fold,
    series,
    unpack,
    whir,
)


def selector(signature):
    return "0x" + kh(signature.encode())[:4].hex()


def aot_whir_source(c, helpers_source, t, cfg, roots, stripes, point, p, closing_hash):
    base = 100
    fields = base + c.packet + 38
    hashes = fields + 4 * c.meta["field_count"]
    rounds = cfg["rounds"]
    assert t == 256 and cfg["n"] == 21 and cfg["batchPow"] == cfg["finalPow"] == 27
    assert [r["fold"] for r in rounds] == [1, 3, 4, 4, 4]
    assert [r["queries"] for r in rounds] == [45, 29, 21, 17, 14]
    assert point == [9, *range(590, 610)]
    assert stripes == [3, 4]

    def field(ref):
        assert c.field_kind(ref) in ("E", "F")
        return fields + 4 * (ref & 0xFFFFFFF)

    def digest(ref):
        assert ref >> 28 == 1
        return hashes + 32 * (ref & 0xFFFFFFF)

    def contiguous(refs, stride=16):
        start = field(refs[0])
        assert [field(ref) for ref in refs] == list(
            range(start, start + stride * len(refs), stride)
        )
        return start

    free = t + 320

    def reserve(n):
        nonlocal free
        at = free
        free += 32 * n
        return at

    random = reserve(16)
    initial_claim = reserve(1)
    lam = reserve(9)
    idx = reserve(45)
    folded_rows = reserve(45)
    poly = reserve(32)
    result = reserve(14)
    initial = reserve(21)
    layouts = []
    rem = 21
    for rc in rounds:
        rem -= rc["fold"]
        q = rc["queries"]
        layouts.append(
            (rem, reserve(q), reserve(q + 2), [reserve(rem) for _ in range(rc["ood"])])
        )
    assert rem == 5
    buf = free
    calls = {**whir, "basis": basis, "series": series, "unpack": unpack}
    out = []
    emit = out.append

    def invoke(name, src, size, dst, n):
        emit(f"invoke({calls[name]['address']},{src},{size},{dst},{n})")

    emit(f"""
    function invoke(target,src,size,dst,n) {{
      if iszero(staticcall(gas(),target,src,size,dst,n)) {{revert(0,0)}}
      if iszero(eq(returndatasize(),n)) {{revert(0,0)}}
    }}
    mstore(64,memoryguard({free}))
    if iszero(eq(shr(224,calldataload(0)),{selector("verifyContext(bytes,address)")})) {{revert(0,0)}}
    if iszero(eq(calldataload(4),64)) {{revert(0,0)}}
    if iszero(eq(calldataload(68),{c.packet + c.wire_bytes})) {{revert(0,0)}}
    if lt(calldatasize(),{base + c.packet + c.wire_bytes}) {{revert(0,0)}}
    let closing:=calldataload(36)
    if or(shr(160,closing),iszero(eq(extcodehash(closing),{closing_hash}))) {{revert(0,0)}}
    calldatacopy({t},{base + 32 * c.registers},96)
    if or(mload({t + 32}),gt(mload({t + 64}),8)) {{revert(0,0)}}
    """)
    for rec in calls.values():
        emit(
            f"if iszero(eq(extcodehash({rec['address']}),{rec['codehash']})) {{revert(0,0)}}"
        )
    # Digest and unread count occupy the first two words at t. Observations
    # always reset the count. Read t+64 only immediately after a draw.
    first = contiguous([v for row in p["batch"] for v in row])
    assert field(p["batchPow"]) == first + 112
    emit(f"mstore({buf},mload({t})) calldatacopy({buf + 32},{first},116)")
    invoke("grind", buf, 160, t, 64)
    invoke("challenge", t, 64, t, 96)
    emit(f"mstore({buf},mload({t + 64}))")
    invoke("batch", buf, 160, initial_claim, 32)
    emit(f"mstore({lam},1) mstore({buf + 32},1)")
    invoke("series", buf, 64, lam + 32, 256)
    emit(f"let claim:=mload({initial_claim})")
    invoke("challenge", t, 64, t, 96)

    def observe(at, n, witness=None):
        emit(
            f"mstore({t + 32},{n}) calldatacopy({t + 64},{at},{n if witness is None else 16})"
        )
        if witness is not None:
            emit(f"calldatacopy({t + 80},{field(witness)},4)")
        invoke("witness", t, 96, t, 64)

    def queries(log, q, last):
        # Retain the partially used block for the subsequent batch draw.
        skip = 1
        for i in [0, *range(7, q, 8)]:
            take = min(q - i, 8 - skip)
            emit(f"mstore({t + 32},{log})")
            invoke("indices", t, 64, buf, 288)
            emit(f"mcopy({idx + 32 * i},{buf + 32 + 32 * skip},{32 * take})")
            if i + take < q:
                emit(f"mstore({t},mload({buf}))")
            elif not last:
                emit(f"mstore({t + 32},{8 - skip - take})")
                invoke("challenge", t, 64, t, 96)
            skip = 0

    def paths(leaves, width, root, log):
        starts = []
        for leaf in leaves:
            raw = [v for row in leaf["values"] for v in row]
            path = leaf["path"]
            assert len(raw) * 4 == width and len(path) == log
            assert path == list(range(path[0], path[0] + log))
            starts.append((contiguous(raw, 4), digest(path[0])))
        f, h = starts[0]
        fs, hs = starts[1][0] - f, starts[1][1] - h
        assert all(pair == (f + i * fs, h + i * hs) for i, pair in enumerate(starts))
        emit(
            batch(
                len(leaves),
                f,
                fs,
                h,
                hs,
                width,
                log,
                idx,
                f"calldataload({digest(root)})",
            )
        )

    folded = 0
    pow_refs = iter(p["foldPow"])
    log = cfg["n"] - 1 + cfg["startingRate"]
    for r, rc in enumerate(rounds):
        last = r == 4
        rem, bases, coeffs, points = layouts[r]
        q = rc["queries"]
        start = folded
        polys = p["finalPolys"] if last else p["roundPolys"][r]
        assert len(polys) == rc["fold"] and rc["foldPow"] == [27] * len(polys)
        for triple in polys:
            assert len(triple) == 3
            emit(f"""mstore({buf + 32},mload({t}))
                calldatacopy({buf + 64},{contiguous(triple)},48)
                calldatacopy({buf + 112},{field(next(pow_refs))},4)""")
            invoke("grind", buf + 32, 96, t, 64)
            invoke("challenge", t, 64, t, 96)
            emit(f"mstore({buf},mload({t + 64})) mstore({buf + 32},claim)")
            invoke("step", buf, 128, buf, 64)
            emit(
                f"claim:=mload({buf}) mstore({random + 32 * folded},mload({buf + 32}))"
            )
            folded += 1
        if last:
            assert len(p["finalPoly"]) == 32 and q == cfg["finalQueries"]
            at = contiguous(p["finalPoly"])
            emit(
                f"mstore({buf},mload({t})) calldatacopy({buf + 32},{at},512) calldatacopy({buf + 544},{field(p['finalPow'])},4)"
            )
            invoke("final", buf, 576, t, 32)
            for i in range(4):
                invoke("expand", buf + 32 + 128 * i, 128, poly + 256 * i, 256)

        else:
            assert len(points) == 2 and rc["queryPow"] == 27
            observe(digest(p["roots"][r]), 32)
            ood = contiguous(p["roundOod"][r])
            for j, dst in enumerate(points):
                emit(
                    f"for {{let at:={dst}}} lt(at,{dst + 128 * (rem // 4)}) {{at:=add(at,128)}} {{"
                )
                invoke("fast", t, 64, buf, 224)
                emit(
                    f"switch mload({buf + 192}) case 1 {{ mcopy({t},{buf},192) }} default {{"
                )
                invoke("sample", t, 64, t, 192)
                emit("}")
                emit(f"mcopy(at,{t + 64},128) }}")
                assert rem % 4 <= 1
                if rem % 4:
                    invoke("challenge", t, 64, t, 96)
                    emit(f"mstore({dst + 32 * (rem - 1)},mload({t + 64}))")
                observe(ood + 16 * j, 20 if j else 16, next(pow_refs) if j else None)
        queries(log, q, last)
        emit(domain_powers(log, q, idx, bases))
        leaves = p["openings"][r]
        if r == 0:
            assert len(leaves) == 2 * q
            for j in range(2):
                paths(leaves[j::2], 8 * stripes[j], roots[j], log)
        else:
            assert len(leaves) == q
            paths(leaves, 16 << rc["fold"], p["roots"][r - 1], log)
        raw = [v for leaf in leaves for row in leaf["values"] for v in row]
        emit(
            row_fold(
                contiguous(raw, 4),
                4 * len(raw),
                q,
                random + 32 * start,
                rc["fold"],
                r == 0,
                stripes,
                lam,
                folded_rows,
            )
        )
        if last:
            emit(final_check(bases, folded_rows, poly, q, 32))
            break
        n = q + 2
        emit(f"mstore({buf},mload({t + 64})) mstore({buf + 32},1)")
        for i in range(0, n, 8):
            invoke("series", buf, 64, buf + 64, 256)
            emit(
                f"mcopy({coeffs + 32 * i},{buf + 64},{32 * min(8, n - i)}) mstore({buf + 32},mload({buf + 288}))"
            )
        emit(f"calldatacopy({buf},{ood},32)")
        invoke("unpack", buf, 128, buf + 64, 256)
        emit(f"""mstore({buf},claim) mstore({buf + 32},{n})
            mcopy({buf + 128},{folded_rows},{32 * q}) mcopy({buf + 64 + 32 * n},{coeffs},{32 * n})""")
        invoke("claim", buf, 64 + 64 * n, buf, 32)
        emit(f"claim:=mload({buf})")
        log = rem - rounds[r + 1]["fold"] + rc["rate"]
    assert next(pow_refs, None) is None
    emit(
        f"calldatacopy({initial},{base + 9 * 32},32) calldatacopy({initial + 32},{base + 590 * 32},640)"
    )
    emit(f"mstore({result},claim)")
    # The nine affine requests share randomness and the same polynomial.
    emit(
        f"mcopy({buf + 64},{random},512) calldatacopy({buf + 1504},{contiguous(p['finalPoly'])},512)"
    )
    emit(f"mstore({buf + 2016},1) mstore({buf + 2144},0)")
    requests = [(21, initial, 1)]
    for rem, _, coeffs, points in layouts[:-1]:
        requests.extend(
            (rem, at, f"mload({coeffs + 32 * j})") for j, at in enumerate(points)
        )
    for i, (rem, at, scale) in enumerate(requests):
        emit(f"""mstore({buf},{rem - 5}) mstore({buf + 32},{scale})
            mcopy({buf + 1248 - 32 * rem},{at},{32 * rem})
            mcopy({buf + 2048},{buf + 1088},96)""")
        invoke("basis", buf + 2016, 160, buf + 1248, 256)
        invoke("affine", buf, 2016, result + 32 * (i + 1), 32)
    emit(f"mcopy({buf + 1088},{poly},1024)")
    for r, (rem, bases, coeffs, _) in enumerate(layouts[:-1]):
        q = rounds[r]["queries"]
        k = rem - 5
        emit(f"mstore({buf},{r}) mstore({buf + 32},{q})")
        emit(f"for {{let i:=0}} lt(i,{k // 2 * 64}) {{i:=add(i,64)}} {{")
        invoke(
            "pairs",
            f"add({random + 32 * (16 - k)},i)",
            64,
            f"add({buf + 64},mul(i,2))",
            128,
        )
        emit("}")
        if k % 2:
            assert k == 15
            emit(f"mstore({buf + 6400},mload({random + 480})) mstore({buf + 6432},0)")
            invoke("pairs", buf + 6400, 64, buf + 960, 128)
        emit(
            f"mcopy({buf + 2112},{bases},{32 * q}) mcopy({buf + 2112 + 32 * q},{coeffs + 64},{32 * q})"
        )
        invoke("mono", buf, 2112 + 64 * q, result + 32 * (10 + r), 32)
    emit(f"invoke(closing,{result},448,0,32)")
    emit("if iszero(eq(mload(0),1)) {revert(0,0)} return(0,32)")
    body = "\n".join(out)
    return f"""object "CompiledWhirVerifier" {{
      code {{ datacopy(0,dataoffset("Runtime"),datasize("Runtime")) return(0,datasize("Runtime")) }}
      object "Runtime" {{ code {{
      {body}
      }} }}
    }}"""

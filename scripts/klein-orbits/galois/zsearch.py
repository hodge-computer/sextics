from pathlib import Path
import itertools, subprocess, os, sys, tempfile
from flint import fq_default_ctx
from cosets import perm, G, scale, image
from grading import entry, I, W

assert __debug__


def offsets(tau, g, n):
    """Record each coordinate as a constant times a power of a free field unit."""
    m = 5**n - 1
    bases = []
    coords = [None] * 13
    for i in range(13):
        if coords[i] is not None:
            continue
        j = i
        length = 0
        v = 0
        while True:
            v = v * 5 + g[j]
            length += 1
            j = tau[j]
            if j == i:
                break
        assert n % length == 0
        base = len(bases)
        bases.append((i, length))
        p = m // (5**length - 1)
        k = v * p
        for t in range(length):
            coords[j] = (base, p * 5**t, k % (126 * m))
            k = 5 * k - m * g[j]
            j = tau[j]
        assert j == i and (k - coords[i][2]) % (126 * m) == 0
    return bases, coords


def build(s, sw):
    assert s in [1, 2]
    n = 3 if sw == 0 else 6
    m = 5**n - 1
    K = fq_default_ctx(5, n, "u")
    t = K.gen()
    dic = {t**i: i for i in range(m)}
    assert len(dic) == m
    dic[K.zero()] = m
    add = [dic[t**i + 1] for i in range(m)]
    assert add[m // 2] == m
    tau = perm(list(range(13)), s, sw)
    # Rescaling p by d changes the twist by d^5 / tau(d).
    T = {scale(d, perm(d, s, sw), 5, -1) for d in G}
    H = {d for d in G if not any(scale(d, perm(d, s, sw), 5, -1))}
    assert T <= G and len(H) * len(T) == len(G)
    bases, _ = offsets(tau, image(0, 0), n)
    sizes = [5**l - 1 for i, l in bases]
    # The kernel H translates the exponents of the free units.
    active = H
    for r, (i, l) in enumerate(bases):
        assert all(d[i] * sizes[r] % 126 == 0 for d in active)
        sizes[r] //= len({d[i] for d in active})
        active = {d for d in active if d[i] == 0}
    assert len(active) == 1
    S = G.copy()
    reps = []
    for u, v in itertools.product([0, 63] + list(range(126)), repeat=2):
        g = image(u, v)
        if g in S:
            S -= {scale(g, t) for t in T}
            reps.append((u, v))
        if not S:
            break
    assert not S and len(reps) == len(H)
    print(
        "Rotation",
        s,
        "swap",
        sw,
        "twists",
        len(reps),
        "loop",
        sizes,
        "bases",
        bases,
        flush=True,
    )
    pure = [entry(mo, 3) for mo in [(0, 0, 1, 1, 2, 2), (3, 3, 4, 4, 5, 5)]]
    rows = []
    for w in W:
        rows.append(
            [entry(tuple(sorted(w + (0, 3))), i) for i in I]
            + [entry(tuple(sorted(w + (i, i + 3))), 3) for i in I]
        )
    constants = []

    def col_text(uv):
        g = image(*uv)
        _, coords = offsets(tau, g, n)

        def frac(ch):
            return sum(co * coords[j][2] for j, co in enumerate(ch[:13]))

        def offs(cell):
            return {frac(ch) % 126 for ch in cell}

        tx = []

        def poly(cell, off):
            out = []
            for ch, scale in cell.items():
                assert (frac(ch) - off) % 126 == 0
                k = ((frac(ch) - off) // 126 + dic[K(scale)]) % m
                a = [0] * len(bases)
                for e, (i, w, l) in zip(ch, coords):
                    a[i] += e * w
                terms = [f"{w % m}*x{j}" for j, w in enumerate(a) if w % m] + [
                    f"c[{len(tx)}]"
                ]
                tx.append(k)
                out.append("(" + "+".join(terms) + ")%M")
            acc = "M"
            for row in out:
                acc = row if acc == "M" else f"ffsum({acc},{row})"
            return acc

        check = []
        for eq in pure:
            assert len(offs(eq)) == 1
            check.append(poly(eq, next(iter(offs(eq)))))
        # Remove fractional root powers by scaling the rows and columns.
        ro = [None] * 12
        co = [None] * 6
        co[0] = 0
        for q in range(3):
            for i, row in enumerate(rows):
                for j, cell in enumerate(row):
                    if cell:
                        (b,) = offs(cell)
                        if co[j] is not None:
                            ro[i] = (b - co[j]) % 126
                        if ro[i] is not None:
                            co[j] = (b - ro[i]) % 126
        mat = [
            [poly(cell, ro[i] + co[j]) for j, cell in enumerate(row)]
            for i, row in enumerate(rows)
        ]
        constants.append(tx)
        return check, mat

    first, mat = col_text(reps[0])
    for uv in reps[1:]:
        assert col_text(uv) == (first, mat)

    def brace(lst):
        return "{" + ",".join(map(str, lst)) + "}"

    src = f"""
constexpr int M={m};
constexpr int N={len(reps)};
const unsigned short zech[M]={brace(add)};
const int coeff[N][{len(constants[0])}]={brace(map(brace, constants))};
const int reps[N][2]={brace(map(brace, reps))};
"""
    src += Path(__file__).with_name("zrank.cpp").read_text()
    src += "\nint main(){\nfor(int u=0;u<N;u++){\nconst int* c=coeff[u];long long good=0,hit=0;\n"
    for i, v in enumerate(sizes):
        src += f"for(int x{i}=0;x{i}<{v};x{i}++)\n"
    src += "{\n" + "".join(f"if ({s}!=M) continue;\n" for s in first)
    src += "good++;\nint P[12][6]={\n" + ",\n".join(brace(r) for r in mat) + "};\n"
    src += "if(!rankok(P)) continue;\nhit++;"
    src += (
        'printf("candidate %d %d'
        + " %d" * len(sizes)
        + '\\n",reps[u][0],reps[u][1],'
        + ",".join("x" + str(i) for i in range(len(sizes)))
        + ");\n"
    )
    src += '}\nprintf("twist %d %d pure %lld hits %lld\\n",reps[u][0],reps[u][1],good,hit);fflush(stdout);}}\n'
    return src


def replay(s, sw):
    src = build(s, sw)
    name = f"z{s}{sw}.txt"
    with tempfile.TemporaryDirectory() as root:
        source = Path(root) / "check.cpp"
        source.write_text(src)
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                "check.cpp",
                "-o",
                "check",
            ],
            check=True,
            cwd=root,
        )
        out = subprocess.check_output([str(Path(root) / "check")], text=True)
    assert out == Path(__file__).with_name(name).read_text().split("\n", 1)[1]
    print(f"{name} reproduced", flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        replay(*map(int, sys.argv[1:]))
    else:
        for s, sw in itertools.product((1, 2), (0, 1)):
            replay(s, sw)

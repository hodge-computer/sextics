"""Order-seven corrected Pfaffian reduction modulo five and ramified-lift test."""

from collections import Counter
from itertools import combinations_with_replacement as multisets, product
from pathlib import Path
from tempfile import TemporaryDirectory
import os, subprocess
from standard import terms, F, I, weight, compulsory, ij
from flint import nmod_mat, nmod_mpoly_ctx

assert __debug__


def include(twist=1):
    labels = [f"{l}{i}{n}" for l in "ABCDE" for i in I for n in I]

    def prod(name):
        return f"P[{labels.index(name)}]"

    def expr(m, idx):
        out = []
        for s, mats in terms[m]:
            e = next((int(x[1]) for x in mats if x[0] == "E"), 3)
            if e == idx:
                odd = sum(x[0] == "E" or x[2] == "2" for x in mats)
                assert odd % 2 == sum(i >= 3 for i in m) % 2
                factor = twist ** (odd // 2)
                out.append(
                    ("+" if s > 0 else "-")
                    + str(factor)
                    + "*"
                    + "*".join(map(prod, mats))
                )
        return "0" + "".join(out)

    mat = []
    for w in multisets(range(6), 4):
        if not compulsory(w) or weight(w):
            continue
        vals = [expr(tuple(sorted(w + (0, 3))), i) for i in I] + [
            expr(tuple(sorted(w + (i, i + 3))), 3) for i in I
        ]
        mat.append(vals)
    assert len(mat) == 12
    pure = [expr(w, 3) for w in [(0, 0, 1, 1, 2, 2), (3, 3, 4, 4, 5, 5)]]
    return (
        "int pure0="
        + pure[0]
        + ";\nint pure1="
        + pure[1]
        + ";\nif(r(pure0)||r(pure1))continue;npure++;\nint mat[12][6]={\n"
        + ",\n".join("{" + ",".join(k) + "}" for k in mat)
        + "};\n"
    )


def enumerate_F5(twist=1):
    assert twist in (1, 2)
    with TemporaryDirectory() as d:
        root = Path(d)
        (root / "rank.inc").write_text(include(twist))
        (root / "filter.cpp").write_bytes(
            Path(__file__).with_name("filter.cpp").read_bytes()
        )
        exe = root / "check"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                f"-DTWIST={twist}",
                "filter.cpp",
                "-o",
                str(exe),
            ],
            cwd=root,
            check=True,
            timeout=60,
        )
        proc = subprocess.run(
            [str(exe)], capture_output=True, text=True, check=True, timeout=90
        )
        assert proc.stderr.strip() == (
            "pure 2664448 rank 20" if twist == 1 else "pure 2664448 rank 0"
        )
        print("Exhausted", 4**13, "tuples modulo five.", proc.stderr.strip())
        table = [tuple(map(int, line.split())) for line in proc.stdout.splitlines()]
        assert len(table) == len(set(table)) == (20 if twist == 1 else 0)
        return table


def inv(u):
    return pow(u, -1, 5)


def mat(j, z):
    vals = [1 + ((j >> 2 * i) & 3) for i in range(12)]
    a, c, f, h = [vals[i : i + 3] for i in range(0, 12, 3)]
    A = a[0] * a[1] * a[2]
    C = c[0] * c[1] * c[2]
    b, d, e, g = [[0] * 3 for _ in range(4)]
    for i in I:
        m, k = (i + 1) % 3, (i + 2) % 3
        b[i] = -a[i] * a[m] * inv(c[k] * h[i]) % 5
        d[m] = -c[k] * c[m] * inv(a[i] * f[i]) % 5
        e[k] = c[k] * h[i] * inv(f[i]) * C * inv(z) % 5
        g[k] = a[m] * f[m] * inv(h[i]) * A * inv(z) % 5
    out = {}
    for i in I:
        u = inv(z) if i == 0 else 1
        for l, scale, left, right in [
            ("A", u, a[i], b[i]),
            ("B", 1, c[i], d[i]),
            ("C", inv(u * c[(i + 1) % 3]), e[i], f[i]),
            ("D", inv(u * a[i]), g[i], h[i]),
            ("E", inv(u), 1, 1),
        ]:
            for k, factor in enumerate((1, left, right)):
                out[f"{l}{i}{k}"] = scale * factor % 5
    return out


def col(m, P):
    N = [-F.get(m, 0)] + [0] * 3
    for s, pair in terms[m]:
        k = 0
        for n in pair:
            if n[0] == "E":
                k = int(n[1]) + 1
            s *= P[n]
        N[k] += s
    return [x % 5 for x in N]


R = nmod_mpoly_ctx.get(("x", "y", "z"), 5)
Y = R.gens()


def Fpf(m, P):
    return sum(s * P[p[0]] * P[p[1]] * P[p[2]] for s, p in terms[m])


Yq = [ij(i, i + 3) for i in I]
Rs = [mon for mon in multisets(range(6), 4) if weight(mon) == 0]


def monprod(q, r):
    return tuple(sorted(q + r))


def check(j, z, rl):
    P = mat(j, z)
    assert all(col(m, P) == [0, 0, 0, 0] for m in terms if compulsory(m))
    M = []
    for mon in multisets(range(6), 4):
        if weight(mon) != 0 or not compulsory(mon):
            continue
        B = [col(tuple(sorted(mon + (i, i + 3))), P) for i in I]
        assert B[0][1:] == B[1][1:] == B[2][1:]
        M.append(B[0][1:] + [r[0] for r in B])
    assert nmod_mat([m[:3] for m in M], 5).rank() == rl == 3
    row, rank = nmod_mat(M, 5).rref()
    assert rank in (3, 4)
    for i in I:
        for k in I:
            P[f"E{i}{k}"] = -P[f"E{i}{k}"] * int(row[i, k + 3]) % 5
    H = R.from_dict(
        {
            tuple(m.count(i) for i in I): Fpf(m, P) % 5
            for m in terms
            if all(m.count(i) == m.count(i + 3) for i in I)
        }
    )
    if rank == 4:
        q = sum(Y[k] * int(row[3, k + 3]) for k in I)
        assert q and H % q
        return None
    c = Fpf((0, 0, 0, 3, 3, 3), P) % 5
    assert c and H == c * sum(Y) ** 3
    return P, c


def lift(P, c):
    skip = {"A10", "A20", "B00", "B10", "B20", "E00", "E10", "E20"}
    Q3 = Counter(tuple(sorted(x + y + z)) for x, y, z in product(Yq, repeat=3))
    U = [Fpf(m, P) - c * Q3[m] - F.get(m, 0) for m in sorted(terms)]
    assert all(x % 5 == 0 for x in U)
    J = []
    for m in sorted(terms):
        v = Counter()
        for s, w in terms[m]:
            for i in I:
                v[w[i]] += s * P[w[(i + 1) % 3]] * P[w[(i + 2) % 3]]
        J.append(
            [v[x] % 5 for x in P if x not in skip]
            + [sum(monprod(q, r) == m for q in Yq) for r in Rs]
        )
    V = [x // 5 % 5 for x in U]
    WC = [
        [int(monprod(y + z, x) == m) for x, y, z in multisets(Yq[1:], 3)]
        for m in sorted(terms)
    ]
    assert len(J) == 66 and len(J[0]) == 55
    assert nmod_mat(J, 5).rank() == 55
    assert nmod_mat([w + [v] for w, v in zip(J, V)], 5).rank() == 56
    assert nmod_mat([u + v for u, v in zip(J, WC)], 5).rank() == 59
    M, k = nmod_mat([u + v + [w] for u, v, w in zip(J, WC, V)], 5).rref()
    assert k == 59
    coeff = [int(M[i, 59]) for i in range(55, 59)]
    assert coeff in ([4, 2, 0, 1], [1, 3, 0, 4])
    assert coeff[0] and coeff[3] and not coeff[2]
    print("c", c, "Jacobian rank 55, rank with four cube columns 59. Residual", coeff)
    return J, WC, V


if __name__ == "__main__":
    survivors = []
    for j, z, rl in enumerate_F5():
        result = check(j, z, rl)
        if result:
            P, c = result
            print("Code", j, z, "correction", c, "times Q^3")
            survivors.append((j, z, c))
            lift(P, c)
    assert survivors == [(5593770, 3, 3), (11184810, 3, 2)]
    print(
        "No characteristic-zero lift with these integral normalized coefficients reducing into F5."
    )

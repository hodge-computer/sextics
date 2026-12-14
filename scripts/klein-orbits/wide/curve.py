"""Normal tangent ranks for the period-three whole curves, including arbitrary embedded motions.
Pass the directory containing verify.py. Use C++17 for the finite-field elimination.
"""

import os
from pathlib import Path
import subprocess
import tempfile
from collections import defaultdict
from itertools import combinations, combinations_with_replacement as ms
from height import (
    check,
    logs,
    one,
    zero,
    new_cases,
    entries,
    F,
    partitions,
    I,
    base,
    weight,
    nz,
    mult,
    mul,
    constraint,
)
from standard import terms
from verify import t

assert __debug__ and len(logs) == 15624 and t**7812 == -1


def test(case, shear, exe):
    vals, P, q = check(2, 0, (0, 63), case, export=True)
    z, h, m = q
    assert z == 1 and h != 0 and m != 0
    a = h**5 / m
    b = h * m**4
    assert (
        constraint(a, b) != 0 and (a**125, b**125) == (a, b) and (a**5, b**5) != (a, b)
    )
    M = {
        ij: {m: s * P[n + str(i)] for i, m in enumerate(base[n]) if P[n + str(i)] != 0}
        for ij, (s, n) in entries.items()
    }

    def pf(inds):
        d = defaultdict(lambda: zero)
        for s, pairs in partitions(inds):
            t = {(): s * one}
            for ij in pairs:
                t = mul(t, M[ij])
            for m, v in t.items():
                d[m] += v
        return nz(d)

    J = [pf(i) for i in combinations(range(6), 4)]
    Q = {(i, i + 3): q[i] for i in I}
    H = pf(tuple(range(6)))
    for m, v in F.items():
        H[m] = H.get(m, zero) - one * v
    H = nz(H)
    G = dict(H)
    R = {}
    while G:
        m = min(G)
        assert 0 in m and 3 in m, m
        r = list(m)
        r.remove(0)
        r.remove(3)
        r = tuple(r)
        v = G[m] / q[0]
        R[r] = v
        for k, u in Q.items():
            z = mult(r, k)
            G[z] = G.get(z, zero) - v * u
        G = nz(G)
    assert mul(Q, R) == H
    assert all(weight(k) == 0 for k in R)

    assert len(R) == 17
    for i, j in combinations(range(5), 2):
        D = defaultdict(lambda: zero, M[i, j])
        for mon, v in M[i, 5].items():
            D[mon] += shear * (j + 1) * v
        for mon, v in M[j, 5].items():
            D[mon] -= shear * (i + 1) * v
        M[i, j] = nz(D)
    P5 = [
        {m: v * (-1) ** i for m, v in pf(tuple(j for j in range(5) if j != i)).items()}
        for i in range(5)
    ]

    def checkeq(items):
        D = defaultdict(lambda: zero)
        for g, h in items:
            for m, v in mul(g, h).items():
                D[m] += v
        return nz(D)

    assert checkeq([(g, M[i, 5]) for i, g in enumerate(P5)]) == pf(tuple(range(6)))

    def mlist(d):
        return list(ms(range(6), d))

    D6 = {m: i for i, m in enumerate(mlist(6))}
    B = [
        [
            {} if i == j else M[i, j] if i < j else {m: -v for m, v in M[j, i].items()}
            for j in range(5)
        ]
        for i in range(5)
    ]
    assert all(not checkeq(list(zip(row, P5))) for row in B)

    def col(i, g, u):
        return [(462 * i + D6[mult(m, u)], logs[v] + 1) for m, v in g.items()]

    def group(columns):
        return (
            str(len(columns))
            + "\n"
            + "\n".join(
                str(len(c)) + " " + " ".join(f"{i} {v}" for i, v in c) for c in columns
            )
            + "\n"
        )

    I6 = [
        col(i, g, u)
        for i in range(6)
        for d, gs in [(4, [Q]), (2, P5)]
        for g in gs
        for u in mlist(d)
    ]
    U = [
        sum((col(j, B[j][i], u) for j in range(5)), []) + col(5, M[i, 5], u)
        for i in range(5)
        for u in mlist(4)
    ]
    V = [col(5, R, u) for u in mlist(2)]
    Targets = [col(5, {m: one}, ()) for m in mlist(6)]
    Inv = [col(5, {m: one}, ()) for m in terms]
    zech = [logs.get(t**i + 1, -1) + 1 for i in range(15624)]
    D4 = {m: i for i, m in enumerate(mlist(4))}

    def col4(i, g, u):
        return [(126 * i + D4[mult(m, u)], logs[v] + 1) for m, v in g.items()]

    I4 = [
        col4(i, g, u)
        for i in range(5)
        for d, gs in [(2, [Q]), (0, P5)]
        for g in gs
        for u in mlist(d)
    ]
    D = []
    for e in combinations(range(5), 2):
        v = []
        for i in range(5):
            for s, pairs in partitions(tuple(j for j in range(5) if j != i)):
                if e in pairs:
                    k = next(pair for pair in pairs if pair != e)
                    v.append((i, {m: s * (-1) ** i * t for m, t in M[k].items()}))
        for x in mlist(2):
            D.append(sum([col4(i, g, x) for i, g in v], []))

    def ranks(*groups):
        data = " ".join(map(str, zech)) + "\n" + "".join(group(cols) for cols in groups)
        result = subprocess.run(
            [str(exe)],
            input=data,
            text=True,
            capture_output=True,
            check=True,
            timeout=45,
        )
        assert not result.stderr
        return [int(e) for e in result.stdout.split()]

    D6_ambient = [[(i, v) for i, v in c if i < 5 * 462] for c in U]
    r4 = ranks(I4, D)
    r6 = ranks(I6, D6_ambient)
    rX = ranks(I6, U, V, Inv, Targets)
    assert (
        r4 == [130, 305] and r6 == [1326, 1651] and rX == [1326, 1821, 1841, 1850, 1892]
    ), (r4, r6, rX)
    print(
        case,
        "shear",
        shear,
        "degree 4",
        r4,
        "ambient relations",
        r6,
        "sextic constraints",
        rX,
        flush=True,
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp) / "eliminate"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                str(Path(__file__).with_name("zech.cpp")),
                "-o",
                str(exe),
            ],
            check=True,
        )
        for case in new_cases:
            for shift in (0, 1):
                test(case, shift, exe)

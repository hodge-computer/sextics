"""Full tangent test for the new order-three points. No symmetry restriction on the deformations."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "galois"))
from verify import check, logs, L, one, zero, F
from standard import base, entries, terms, weight, pf, ij
from itertools import combinations_with_replacement as ms, product, combinations
from collections import defaultdict


def times(f, g):
    r = defaultdict(L.zero)
    for a, x in f.items():
        for b, y in g.items():
            r[tuple(sorted(a + b))] += x * y
    return {a: x for a, x in r.items() if x != 0}


def basis(d):
    return list(ms(range(6), d))


def rank(cols):
    piv = {}
    for v in cols:
        d = {m: c for m, c in v.items() if c != 0}
        while d:
            k = min(d)
            c = d[k]
            if k not in piv:
                piv[k] = {m: j / c for m, j in d.items()}
                break
            for m, k0 in piv[k].items():
                z = d.get(m, zero) - c * k0
                if z != 0:
                    d[m] = z
                else:
                    d.pop(m, None)
    return len(piv)


def data(par):
    vals, P, qq = check(2, 0, (0, 63), par, True)
    q = {(i, i + 3): v for i, v in enumerate(qq)}
    assert q[0, 3] == one
    pfaff = defaultdict(L.zero)
    dp = {u: defaultdict(L.zero) for u in base}
    M = {u: {m: P[u + str(i)] for i, m in enumerate(ms0)} for u, ms0 in base.items()}
    for e, sgn in pf.items():
        for i, u in enumerate(e):
            v, w = e[(i + 1) % 3], e[(i + 2) % 3]
            for m, c in times(M[v], M[w]).items():
                dp[u][m] += sgn * c
        for m, c in times(times(M[e[0]], M[e[1]]), M[e[2]]).items():
            pfaff[m] += sgn * c
    diff = {m: F.get(m, 0) * one - pfaff[m] for m in basis(6)}
    r = {}
    # Divide in descending multiplicity of (0,3).
    for m in sorted(basis(4), key=lambda m: -m.count(0)):
        k = tuple(sorted(m + (0, 3)))
        v = diff[k]
        if v != 0:
            r[m] = v
            for a, c in q.items():
                diff[tuple(sorted(m + a))] -= v * c
    assert all(v == 0 for v in diff.values())
    return M, dp, q, r


def timesbasis(f, u):
    return {tuple(sorted(m + u)): c for m, c in f.items() if c != 0}


def gauges(M, D, q, r):
    # Coordinates are the fifteen directed entries in base, then q and R.
    def entry(i, j):
        if i == j:
            return {}
        s, name = entries[ij(i, j)]
        return {m: s * (1 if i < j else -1) * a for m, a in M[name].items()}

    G = []
    for a, b in product(range(6), repeat=2):
        if a == b == 5:
            continue
        # Congruence generator E_ab (or E_aa - E_55 if diagonal).
        generators = [(a, b, 1)] + ([(5, 5, -1)] if a == b else [])
        col = defaultdict(L.zero)
        for (i, j), (sg, k) in entries.items():
            for u, v, eps in generators:
                for x, y in ([(u, j)] if i == v else []) + ([(i, u)] if j == v else []):
                    for m, w in entry(x, y).items():
                        col[k, m] += eps * sg * w
        G.append(col)
    # M -> M + qK, R -> R - (Pf(M+qK)-Pf(M))/q.
    for k in M:
        G.append(
            {
                **{(k, m): v for m, v in q.items()},
                **{("R", m): -v for m, v in D[k].items()},
            }
        )
    G.append(
        {**{("q", m): v for m, v in q.items()}, **{("R", m): -v for m, v in r.items()}}
    )
    assert len(G) == 51 and rank(G) == 51
    for col in G:
        out = defaultdict(L.zero)
        for (k, m), v in col.items():
            pol = r if k == "q" else q if k == "R" else D[k]
            for u, w in pol.items():
                out[tuple(sorted(m + u))] += v * w
        assert all(v == 0 for v in out.values())
    print("51 independent exact symmetries span the kernel")


def tangent(par):
    M, D, q, r = data(par)
    names = sorted(D)
    print(
        "F=Pf+qR verified",
        par,
        "q logs",
        [logs[x] for x in q.values()],
        "quartic terms",
        len(r),
    )
    ranks = []
    J = [timesbasis(D[k], u) for k in names for u in basis(2)]
    A = [timesbasis(r, u) for u in basis(2)]
    B = [timesbasis(q, u) for u in basis(4)]
    for j in range(7):

        def wt(X):
            assert len({weight(m) for m in X}) == 1
            return weight(next(iter(X)))

        sub = [[v for v in H if wt(v) == j] for H in [J, A, B]]
        C, U, V = sub
        ranks.append([rank(C), rank(C + V), rank(C + V + U)])
        print("block", j, "dim", [len(c) for c in sub], "ranks", *ranks[-1])
    assert ranks == [[40, 55, 57]] + [[40, 56, 59]] * 6
    assert rank(J + B + A) == 411
    gauges(M, D, q, r)
    print("totals", list(map(sum, zip(*ranks))))


if __name__ == "__main__":
    for p in [[2, 2, 35, 51, 0], [10, 10, 51, 7, 0], [50, 50, 7, 35, 0]]:
        tangent(p)

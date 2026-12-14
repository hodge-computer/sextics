"""Check all three new residue matrices and their quadric sections.
Pass the directory containing verify.py as the first argument.
"""

from pathlib import Path
import subprocess
import sys
from collections import defaultdict
from itertools import combinations

assert __debug__ and len(sys.argv) == 2
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from verify import check, logs, L, one, zero, new_cases
from standard import entries, weight, F, partitions, I, base
from quadric import constraint

assert [int(x) for x in L.modulus().coeffs()] == [2, 0, 1, 4, 1, 0, 1]


def mult(a, b):
    return tuple(sorted(a + b))


def nz(dic):
    return {k: v for k, v in dic.items() if v != 0}


def mul(p, q):
    out = defaultdict(lambda: zero)
    for a, u in p.items():
        for b, v in q.items():
            out[mult(a, b)] += u * v
    return nz(out)


def array(g):
    arr = []
    for m, v in g.items():
        term = "(" + str(v) + ")"
        for i in m:
            term += "*" + "abcdef"[i]
        arr.append(term)
    return "+".join(arr)


def singular(code):
    p = subprocess.run(
        ["Singular", "-q", "--no-shell", "--no-rc"],
        input=code,
        text=True,
        capture_output=True,
        timeout=60,
        check=True,
    )
    assert not p.stderr and "?" not in p.stdout, p.stderr
    return p.stdout.strip().splitlines()


def test(case):
    vals, P, q = check(2, 0, (0, 63), case, export=True)
    z, h, m = q
    assert z == 1 and h != 0 and m != 0
    a = h**5 / m
    b = h * m**4
    assert (
        constraint(a, b) != 0 and (a**125, b**125) == (a, b) and (a**5, b**5) != (a, b)
    )
    print(
        "quadric logs",
        [logs[u] for u in q],
        "orbit-coordinate logs",
        logs[a],
        logs[b],
        "smooth",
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
    ring = "ring R=(5,u),(a,b,c,d,e,f),dp; minpoly=u^6+u^4+4*u^3+u^2+2;"
    JJ = "ideal J=" + ",".join(map(array, J)) + ";"
    code = (
        ring + JJ + "ideal G=std(J);print(dim(G));print(vdim(G));print(hilb(G,2));quit;"
    )
    res = singular(code)
    assert res == ["0", "896", "1,6,21,56,111,162,182,162,111,56,21,6,1,0"], res
    print("Pfaffian quotient dimension, length and Hilbert numerator", res)
    # The coordinate hyperplane and the sheared one in that order.
    # Use the built-in finite field and verify the chosen generator is
    # a root of the same irreducible polynomial as the Python generator.
    ring = "ring R=(5^6,u),(a,b,c,d,e,f),dp;print(u^6+u^4+4*u^3+u^2+2);"
    for shift in (0, 1):
        if shift:
            for i, j in combinations(range(5), 2):
                D = defaultdict(lambda: zero, M[i, j])
                for mon, v in M[i, 5].items():
                    D[mon] += (j + 1) * v
                for mon, v in M[j, 5].items():
                    D[mon] -= (i + 1) * v
                M[i, j] = nz(D)
        code = (
            ring
            + "ideal C="
            + ",".join(array(pf(ii)) for ii in combinations(range(5), 4))
            + ","
            + array(Q)
            + """;
ideal G=std(C);
print(dim(G));print(hilb(G,2));
matrix L=jacob(C);
ideal T=minor(L,4,G);
print(dim(std(T+C)));
quit;
"""
        )
        result = singular(code)
        print(
            "Shear",
            shift,
            "field residual, dimension, Hilbert numerator, singular cone dimension",
            result,
            flush=True,
        )
        assert result == ["0", "2", "1,4,9,16,20,16,9,4,1,0", str(1 - shift)], result
    return a, b


if __name__ == "__main__":
    pairs = [test(case) for case in new_cases]
    assert len(pairs) == 3 and all(
        (x**5, y**5) == pairs[(i + 1) % 3] for i, (x, y) in enumerate(pairs)
    )

"""Exclude rank two on the six pure rows over every extension of F5."""

from standard import base
from rank import (
    cols,
    P,
    one,
    I,
    terms,
    lift,
    R,
    Q,
    X,
    mul,
    sumc,
    Character,
    Counter,
    combinations,
    nmod_mpoly_ctx,
    subprocess,
)
from flint import fmpz_mod_poly_ctx, fq_default_ctx, nmod_poly
import re
from itertools import product


def cubic_terms():
    out = []
    for m, T in terms.items():
        if not all(m.count(i) == m.count(i + 3) for i in I):
            continue
        for sign, s in T:
            if any(n[0] == "E" and n[2] != "0" for n in s):
                continue
            ch = one
            E = []
            ind = [m.count(i) for i in I]
            for n in s:
                ch *= P[n][0]
                sign *= P[n][1]
                if n[0] == "E":
                    E.append(int(n[1]))
                    ind[next(i for i in I if base[n[:2]][int(n[2])] == (i, i + 3))] -= 1
                    ch /= cols[int(n[1])]
            assert all(i >= 0 for i in ind)
            y = tuple(i for i in I for _ in range(ind[i]))
            for j in y:
                ch /= cols[3 + j]
            out.append((ch, sign, E, y))
    start = out[0][0]
    return [(next(iter(lift({ch / start: 1}))), sign, E, y) for ch, sign, E, y in out]


def readlog(f):
    H = [l.split("=")[1].strip() for l in f if l.startswith("H[")]

    def get(t):
        p = nmod_poly([0], 5)
        for a, b in re.findall(r"([-+]?\d*)(s\d*)?", t):
            if a or b:
                d = 0 if not b else int(b[1:] or "1")
                p[d] = int(a + "1" if a in ("", "+", "-") else a)
        return p

    return [get(H[0])] + [-get(t[1:]) for t in H[1:]]


def rref(M):
    R = [v[:] for v in M]
    i = 0
    V = []
    for j in range(len(M[0])):
        k = next((k for k in range(i, len(M)) if R[k][j] != 0), None)
        if k is None:
            continue
        R[i], R[k] = R[k], R[i]
        R[i] = [x / R[i][j] for x in R[i]]
        for k in range(len(R)):
            if k != i:
                R[k] = [x - y * R[k][j] for x, y in zip(R[k], R[i])]
        V.append(j)
        i += 1
    return V, R


def check(K, p):
    def ev(t):
        y = K(1)
        for a, b in zip(p, t):
            if b:
                y *= a ** int(b)
        return y

    def pol(e):
        return sum((k * ev(t) for t, k in e.items()), K(0))

    R0 = [[pol(e) for e in v] for v in R[:-1]]
    assert len(rref([R0[i] for i in (0, 3, 5, 9, 10, 11)])[0]) == 2
    assert all(pol(e) == 0 for e in R[-1])
    piv, R1 = rref(R0)
    if piv[:3] != [0, 1, 2]:
        return "rank"
    assert len(piv) == 4
    E = [[-x for x in row[3:]] for row in R1[:3]]
    q = R1[3][3:]
    H = {}
    for t, s, e, y in cubic_terms():
        for l in product(I, repeat=len(e)):
            m = tuple(sorted(y + l))
            w = ev(t) * s
            for i, j in zip(e, l):
                w *= E[i][j]
            H[m] = H.get(m, K(0)) + w
    assert all(x != 0 for x in q)
    B = [[K(int(i == j)) for j in range(2)] for i in range(2)]
    a = next(i for i in I if q[i] != 0)
    j, k = [i for i in I if i != a]
    B.insert(a, [-q[j] / q[a], -q[k] / q[a]])
    red = [K(0)] * 4
    for m, w in H.items():
        for z in product((0, 1), repeat=3):
            u = w
            for i, j in zip(m, z):
                u *= B[i][j]
            red[sum(z)] += u
    assert all(x != 0 for x in red)
    return "cubic"


def det3(v, w, y, j, k, l):
    return sumc(
        *[
            (s, mul(v[a], mul(w[b], y[c])))
            for s, a, b, c in [
                (1, j, k, l),
                (1, k, l, j),
                (1, l, j, k),
                (-1, k, j, l),
                (-1, j, l, k),
                (-1, l, k, j),
            ]
        ]
    )


def sub(e):
    c = Counter()
    for (a, b, d, A, B, C, f, g, h), k in e.items():
        c[Character((b, A, -a + d + B, f, g, h))] += k
    return {t: k % 5 for t, k in c.items() if k % 5}


T = nmod_mpoly_ctx.get(("b", "x", "y", "f", "g", "h"), 5)


def poly(e):
    mn = tuple(min(t[i] for t in e) for i in range(6))
    return T.from_dict(
        {tuple(int(x - y) for x, y in zip(t, mn)): int(a) for t, a in e.items()}
    )


def reduction():
    # The six pure rows must have rank two. Force the three binomials.
    a, b, c, x, y, z, f, g, h = [
        Character(int(j == i) for i in range(9)) for j in range(9)
    ]
    u = Character([0] * 9)
    assert X[9][1] == {u: 1, a * y: 4} and X[10][3] == {u: 1, c / y: 4}
    assert sumc((1, X[5][2]), (-1, X[11][2])) == {u: 4, u / (a * c * z): 1}
    flat = [[sub(e) for e in row] for row in X]
    assert all(not any(flat[i]) for i in (0, 3, 9, 10))
    assert flat[5] == flat[11]
    main = [flat[i] for i in (1, 2, 4, 6, 7, 8)]
    E = (
        [sub(e) for e in Q[-1]]
        + flat[5][1:]
        + [
            det3(*r, *c)
            for r in combinations(main, 3)
            for c in combinations(range(4), 3)
        ]
    )
    text = (
        "ring R=5,(b,x,y,f,g,h,s),dp;ideal J=s*b*x*y*f*g*h-1,"
        + ",".join(str(poly(e)) for e in E if e)
        + ";option(redSB);ideal G=std(J);vdim(G);ring W=5,(b,x,y,f,g,h,s),lp;ideal H=fglm(R,G);H;quit;"
    )
    proc = subprocess.run(
        ["Singular", "-q", "--no-rc", "--no-shell"],
        input=text,
        text=True,
        capture_output=True,
        check=True,
        timeout=80,
    )
    assert not proc.stderr and proc.stdout.startswith("141\n"), (
        proc.stderr[:100],
        proc.stdout[:100],
    )
    print("Dimension of the finite algebra: 141")
    return readlog(proc.stdout.splitlines())


if __name__ == "__main__":
    assert __debug__ and len(cubic_terms()) == 51
    L = reduction()
    assert len(L) == 7 and L[0].degree() == 141
    stats = Counter()
    for f, n in L[0].factor()[1]:
        assert n == 1
        K = fq_default_ctx(modulus=fmpz_mod_poly_ctx(5)([int(i) for i in f.coeffs()]))
        h, g, r, y, x, b = [K([int(i) for i in (p % f).coeffs()]) for p in L[1:]]
        assert h * g * r * y * x * b * K.gen() == 1
        params = [1 / y, b, y, x, y, K(1), r, g, h, -K(1), K(1), K(1), -K(1)]
        reason = check(K, params)
        stats[f.degree(), reason] += 1
        print("Orbit length", f.degree(), "rejected by", reason)
    assert stats == {
        (3, "rank"): 1,
        (3, "cubic"): 1,
        (12, "cubic"): 1,
        (41, "cubic"): 3,
    }

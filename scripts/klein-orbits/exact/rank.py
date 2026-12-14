"""Universal rank restrictions over the algebraic closure of F5."""

from collections import Counter
from flint import fmpz_mat, nmod_mpoly_ctx
from itertools import combinations
import subprocess
from standard import I, compulsory, multisets, terms, weight

assert __debug__

n = 13


class Character(tuple):
    def __mul__(self, other):
        return Character(x + y for x, y in zip(self, other))

    def __truediv__(self, other):
        return Character(x - y for x, y in zip(self, other))

    def __pow__(self, exp):
        return Character(x * exp for x in self)


one = Character([0] * n)
gens = [Character(int(i == k) for i in range(n)) for k in range(n)]
a, c, f, h = [gens[k : k + 3] for k in (0, 3, 6, 9)]
z = gens[12]
A, C = a[0] * a[1] * a[2], c[0] * c[1] * c[2]
b, d, e, g = [[None] * 3 for _ in range(4)]
for i in I:
    j, k = (i + 1) % 3, (i + 2) % 3
    b[i] = a[i] * a[j] / (c[k] * h[i])
    d[j] = c[k] * c[j] / (a[i] * f[i])
    e[k] = c[k] * h[i] * C / (z * f[i])
    g[k] = a[j] * f[j] * A / (z * h[i])
P = {}
for i in I:
    u = one / z if i == 0 else one
    for l, scale, left, right in [
        ("A", u, a[i], b[i]),
        ("B", one, c[i], d[i]),
        ("C", one / (u * c[(i + 1) % 3]), e[i], f[i]),
        ("D", one / (u * a[i]), g[i], h[i]),
        ("E", one / u, one, one),
    ]:
        for k, factor in enumerate((one, left, right)):
            P[f"{l}{i}{k}"] = (scale * factor, -1 if k == 2 and l in "AB" else 1)


def entry(m, idx):
    terms_here = Counter()
    for sign, mats in terms[m]:
        E = next((int(x[1]) for x in mats if x[0] == "E"), 3)
        if E != idx:
            continue
        char = one
        for x in mats:
            char = char * P[x][0]
            sign *= P[x][1]
        terms_here[char] += sign
    return {x: v % 5 for x, v in terms_here.items() if v % 5}


W = [w for w in multisets(range(6), 4) if compulsory(w) and not weight(w)]
M = [
    [entry(tuple(sorted(w + (0, 3))), k) for k in I]
    + [entry(tuple(sorted(w + (j, j + 3))), 3) for j in I]
    for w in W
]
pure = [entry(m, 3) for m in [(0, 0, 1, 1, 2, 2), (3, 3, 4, 4, 5, 5)]]


def first(i, j):
    return next(iter(M[i][j]))


cols = [None] * 6
cols[0] = one
cols[2] = first(0, 2) / first(0, 0)
cols[1] = first(3, 1) / first(3, 2) * cols[2]
for j, i, k in [(3, 0, 0), (4, 5, 1), (5, 3, 2)]:
    cols[j] = first(i, j) / first(i, k) * cols[k]
rows = [
    first(i, j) / cols[j] for i, j in enumerate([0, 0, 1, 2, 2, 1, 2, 0, 1, 0, 2, 1])
]
N = [
    [{t / rows[i] / cols[j]: p for t, p in r.items()} for j, r in enumerate(row)]
    for i, row in enumerate(M)
]
K = [[{t / next(iter(r)): p for t, p in r.items()} for r in pure]]


def fr(T):
    return [t for row in T for e in row for t in e]


def sumc(*args):
    c = Counter()
    for s, p in args:
        for x, a in p.items():
            c[x] += s * a
    return {t: int(a) % 5 for t, a in c.items() if int(a) % 5}


def mul(a, b):
    c = Counter()
    for v, m in a.items():
        for w, n in b.items():
            c[v * w] += m * n
    return {t: int(a) % 5 for t, a in c.items() if int(a) % 5}


coeff = [
    [-1, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0],
    [-3, -3, -2, 1, 1, 1, -2, -1, -1, 1, 1, 2, 1],
    [2, 1, 0, -1, -1, -1, 2, 2, 0, 0, 0, -2, 0],
    [-3, -2, -2, 0, 1, 1, -2, -1, 0, 1, 0, 2, 1],
    [1, 1, 0, 0, -1, -1, 1, 1, 1, -1, 1, -1, 0],
    [-1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 0],
    [2, 1, 3, 0, -1, 0, 1, 0, 1, 0, -1, -1, -1],
    [0, -1, -2, 2, 2, 1, 0, 0, -1, 0, 1, 0, -1],
    [1, 3, 2, -1, 0, 0, 0, 1, 1, -1, -1, 0, -1],
    [-3, -3, -3, 2, 2, 2, -1, -1, -1, 1, 1, 1, 0],
    [1, 2, 2, -1, -2, -2, 0, 1, 1, -1, 0, -1, 0],
    [2, 2, 1, -2, -2, -1, 1, 1, 0, 0, -1, -1, 0],
    [-1, -2, -1, 0, 1, 0, 0, -1, 0, 0, 0, 1, 0],
]
Cmat = fmpz_mat(coeff)
assert abs(Cmat.det()) == 378
inv = Cmat.inv()


def lift(e):
    p = Counter()
    for t, v in e.items():
        coord = (fmpz_mat([t]) * inv).tolist()[0]
        b = Character(int(u) for u in coord)
        assert list(b) == coord
        p[b] += int(v)
    return {k: v % 5 for k, v in p.items() if v % 5}


R = [[lift(e) for e in row] for row in N + K]


def char(*ix):
    return Character(i in ix for i in range(13))


assert R[0][:3] == [{char(): 1}, {}, {char(): 1}]
assert R[3][:3] == [{}, {char(): 1}, {char(): 1}]
assert R[5][:3] == [{char(9): 1}, {char(): 1}, {}]
assert R[9][:3] == [{char(): 1}, {}, {char(10): 1}]
assert R[10][:3] == [{}, {char(11): 1}, {char(): 1}]
assert R[11][:3] == [{char(12): 1}, {char(): 1}, {}]
assert [i for i, w in enumerate(W) if w[0] // 3 == w[-1] // 3] == [0, 3, 5, 9, 10, 11]


def drop(e):
    c = Counter()
    for t, a in e.items():
        c[Character(t[:9])] += a * (-1 if (t[9] + t[12]) % 2 else 1)
    return {t: x % 5 for t, x in c.items() if x % 5}


Q = [[drop(e) for e in row] for row in R]


def resid(Q):
    nB = [
        [
            sumc((1, row[j]), (-1, mul(row[0], Q[0][j])), (-1, mul(row[1], Q[3][j])))
            for j in (3, 4, 5)
        ]
        for row in Q[:-1]
    ]
    L = [sumc((1, row[0]), (1, row[1]), (-1, row[2])) for row in Q[:-1]]
    return [[a] + b for a, b in zip(L, nB)]


X = resid(Q)
pure_rows = [5, 9, 10, 11]
assert all(not X[i][0] for i in pure_rows)
T = nmod_mpoly_ctx.get(tuple("abcxyzfgh"), 5)


def pol(e):
    mn = tuple(min(t[i] for t in e) for i in range(9))
    return T.from_dict(
        {tuple(int(x - y) for x, y in zip(t, mn)): int(a) for t, a in e.items()}
    )


def unit(eq):
    L = [str(pol(e)) for e in eq if e]
    code = (
        "ring R=5,(a,b,c,x,y,z,f,g,h,v),dp;ideal J=v*a*b*c*x*y*z*f*g*h-1,"
        + ",".join(L)
        + "; option(redSB);ideal G=std(J);G; quit;"
    )
    proc = subprocess.run(
        ["Singular", "-q", "--no-rc", "--no-shell"],
        input=code,
        text=True,
        capture_output=True,
        check=True,
        timeout=30,
    )
    assert not proc.stderr and proc.stdout.strip() == "G[1]=1", (
        proc.stderr[:80],
        proc.stdout[:80],
    )
    print(len(L), "nonzero equations plus saturation give the unit ideal")


def minors2(R, cols):
    return [
        sumc((1, mul(v[i], w[j])), (-1, mul(v[j], w[i])))
        for i, j in combinations(cols, 2)
        for v, w in combinations(R, 2)
    ]


if __name__ == "__main__":
    print("rank D at most two")
    unit(Q[-1] + [r[0] for r in X] + minors2(X, [1, 2, 3]))
    print("rank D_pure at most two and rank [D B] at most three")
    unit(Q[-1] + [e for i in pure_rows for e in X[i]] + minors2(X, range(4)))

"""Check the apolar kernel and both families of pencils for fourth-conic."""
from collections import defaultdict
from functools import reduce
from itertools import combinations_with_replacement
from math import factorial, prod
from pathlib import Path

import sympy as s
import yaml

from polynomials import exact_polynomial

if not __debug__:
    raise RuntimeError("Run without -O")

record = Path(__file__).resolve().parents[1] / "data/fourth-conic/instance.rec"
data = yaml.safe_load(record.read_text())
assert data["id"] == "fourth-conic" and data["q"] == 1
Z = s.symbols("X0:3 Y0:3")
F, A = [s.Poly(exact_polynomial(data[k], Z), *Z, domain=s.ZZ) for k in ("F", "A")]
assert (F.as_expr() - sum(z**6 for z in Z)).as_poly(*Z, modulus=5).is_zero
assert A.as_expr() == Z[0]**3 * Z[3]**3


def multifac(m):
    return prod(factorial(d) for d in m)


def add(m, n):
    return tuple(i+j for i, j in zip(m, n))


triples = [tuple(m.count(i) for i in range(6))
           for m in combinations_with_replacement(range(6), 3)]
values = {m: w * multifac(m) for m, w in F.terms()}
C = s.Matrix([[values.get(add(m, n), 0) for m in triples] for n in triples])
k = triples.index((0, 0, 0, 1, 1, 1))
assert C.row(k).is_zero_matrix
assert C.minor_submatrix(k, k).det(method="domain-ge") % 101 == 54
print("Apolar cubic kernel, principal minor 54 modulo 101")


def multiply(g, h):
    # Only X exponents (13,6,6) and permutations will be requested.
    # Y exponents above 6 cannot contribute to the central coefficient.
    out = defaultdict(int)
    for m, u in g.items():
        for n, v in h.items():
            e = add(m, n)
            if max(e[3:]) <= 6 and sum(t // 7 for t in e[:3]) <= 1:
                out[e] += u * v
    return {e: w % 7 for e, w in out.items() if w % 7}


def terms(g):
    return {m: int(w) % 7 for m, w in g.terms() if w % 7}


a, b, c, z = s.symbols("a b c z")
I = range(3)


def matrix(g, offset):
    # Entry ij is [X_i^7 (prod Z)^6] Z_{j+offset} g (aY0+bY1+cY2)^6.
    def entry(i, j):
        goal = tuple(6 + 7*(l == i) - (l == j) for l in I)
        value = 0
        for m, u in g.items():
            if m[:3] != goal:
                continue
            e = tuple(6 - m[l] - (l == j) for l in range(3, 6))
            assert sum(e) == 6
            if min(e) >= 0:
                value += (u * factorial(6) // multifac(e) % 7) * prod(
                    t**d for t, d in zip((a, b, c), e))
        return s.Poly(value, a, b, c, modulus=7)

    return [[entry(i, j + offset) for j in I] for i in I]


def minor(R, i, j):
    return R[i-1][j-1]*R[i-2][j-2] - R[i-1][j-2]*R[i-2][j-1]


def at(P, x, y, w):
    return s.Poly(sum(int(v) * x**i * y**j * w**k
                      for (i, j, k), v in P.terms()), z, modulus=7)


for flip in (False, True):
    print("Pencils in", "X" if flip else "Y")
    f = {m[3:] + m[:3] if flip else m: w for m, w in terms(F).items()}
    # The target X0^3 Y0^3 is unchanged by this exchange.
    h = {(0,)*6: 1}
    for _ in range(5):
        h = multiply(h, f)
    M = matrix(multiply(h, f), 0)
    B = matrix(multiply(h, terms(A)), 3)
    assert all(sum(v*s.Poly(r, a, b, c, modulus=7) for v, r in zip(row, (a, b, c))).is_zero for row in B)

    D = sum(M[0][j]*minor(M, 0, j) for j in I)
    P = at(D, z, 1, 0)
    U = -at(D.diff(c), z, 1, 0)
    V = P.diff()
    assert P.degree() == 18 and P.LC() % 7 == (5 if flip else 1)
    R = s.Poly(0, z, modulus=7)
    for (i, j, k), v in D.terms():
        if j == 0:
            R = (R + int(v)*(U**i).rem(P)*(V**k).rem(P)).rem(P)
    assert P.gcd(V).is_one and P.gcd(R).is_one
    print("det M(1,0,0) =", P.LC() % 7, "and the two tangent gcds are 1 modulo 7")

    for x, y in [(z, 1), (1, 0)]:
        T = [[at(v, x, y, 2*(x+y)) for v in row] for row in B]
        assert reduce(s.gcd, [minor(T, i, j) for i in I for j in I]).is_one
    print("B(a,b,2(a+b)) has rank two on the entire geometric line modulo 7")

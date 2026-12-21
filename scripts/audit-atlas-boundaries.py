#!/usr/bin/env python3
"""Reproduce algebraic checks for six atlas targets. Use --write to update checks.json."""
import argparse
import json
import subprocess
import sys
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

import sympy as s
import yaml
from sympy.polys.matrices import DomainMatrix

from polynomials import exact_polynomial
from reflection_k3_counts import verify as verify_counts

if not __debug__:
    raise RuntimeError("Run without -O")
ROOT = Path(__file__).resolve().parents[1]
data = ROOT / "data"
Z = s.symbols("X0:3 Y0:3")
X, Y = Z[:3], Z[3:]
x, y, z, a, b, c = Z
I = range(3)
fermat = sum(t**6 for t in Z)
standard = x**3*a**3
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
write = parser.parse_args().write


def record(name):
    d = yaml.safe_load((data/name/"instance.rec").read_text())
    assert d["id"] == name and d["q"] == 1
    return tuple(s.expand(exact_polynomial(d[k], Z)) for k in ("F", "A"))


def rank(rows, p=None):
    if not rows:
        return 0
    if not p:
        return DomainMatrix.from_Matrix(s.Matrix(rows)).rank()
    return DomainMatrix.from_list(rows, s.GF(p)).rank()


def row_rank(polys, variables, p=None):
    terms = [s.Poly(f, *variables).as_dict() for f in polys]
    cols = sorted(set().union(*terms))
    return rank([[r.get(k, 0) for k in cols] for r in terms], p)


def symmetrizer(F):
    """Dimension of the space of C such that C Hess(F) is symmetric."""
    H = [[s.Poly(F.diff(u, v), *Z).as_dict() for v in Z] for u in Z]
    rows = []
    for i, j in combinations(range(6), 2):
        eq = {}
        for k in range(6):
            for e, t in H[k][j].items():
                eq.setdefault(e, [0]*36)[6*i+k] += t
            for e, t in H[k][i].items():
                eq.setdefault(e, [0]*36)[6*j+k] -= t
        rows.extend(eq.values())
    return 36-rank(rows)


def audit(name, F, A, mixed, dim, **extras):
    F, A = map(s.expand, (F, A))
    assert record(name) == (F, A)
    for i, v in enumerate((F, A)):
        assert all(sum(e) == 6 and sum(e[3:]) % 2 == i for e in s.Poly(v, *Z).monoms())
    J = [u*F.diff(v) for u in Z for v in Z]
    assert row_rank(J, Z) == 36 and row_rank(J+[A], Z) == 37
    assert symmetrizer(F) == dim
    ranks = []
    for offset in (3, 0):
        rows = {}
        for e, t in s.Poly(F, *Z).terms():
            m = e[offset:offset+3]
            if sum(m) == 2:
                u = e[:3] if offset else e[3:]
                rows.setdefault(m, {})[u] = t
        cols = sorted(set().union(*rows.values()))
        ranks.append(rank([[r.get(k, 0) for k in cols] for r in rows.values()]))
    assert ranks == mixed, (name, ranks)
    result = dict(id=name, degreeSixJacobianRanks=[36, 37], hessianSymmetrizerDimension=dim,
                  quadraticRanksYX=ranks, **extras)
    path = data/name/"checks.json"
    if write:
        path.write_text(json.dumps(result, indent=2)+"\n")
    assert json.loads(path.read_text()) == result
    print(name, "verified", flush=True)


def hodge(test):
    h = [0]*3
    for e in product(range(5), repeat=6):
        if sum(e[3:]) % 2 and sum(e) % 6 == 0 and test(e):
            h[sum(e)//6-1] += 1
    return h


def four_conics():
    C = x*y*z*(x+y+z)
    Q = a*b+b*c+c*a
    P = y*y*z*z*a*a + 2*z*z*x*x*b*b + 3*x*x*y*y*c*c
    R = sum(X[i]**2*Y[i]**4 + (X[i-1]*X[i-2]+X[i]**2)*Y[i-1]**2*Y[i-2]**2 for i in I)
    subprocess.run([sys.executable, "scripts/verify-fourth-conic.py"], cwd=ROOT, check=True)
    audit("fourth-conic", fermat+5*(P+R+C*Q), standard, [4, 6], 1,
          cubicPrincipalMinorMod101=54, pencilPrime=7, pencilDeterminantsYX=[1, 5])


def klein():
    F, Q3 = record("klein-conjugate-invariant")
    Q = x*a+y*b+z*c
    assert s.expand(Q**3-Q3) == 0

    def quartic(U):
        return sum(U[i]**3*U[(i+1) % 3] for i in I)

    A = Q*(quartic(X)-quartic(Y))
    H = sum(U[i]**5*U[i-1] for U in (X, Y) for i in I) - 5*((x*y*z)**2+(a*b*c)**2)
    B = s.Poly((F-H)/5, *Z, domain=s.ZZ)
    assert all(sum(e[3:]) in (2, 4) for e in B.monoms())
    T = {(0,)*6: 1}
    for factor in (s.Poly(A, *Z), B)*2:
        R = {}
        for u, d in T.items():
            for v, w in factor.terms():
                k = tuple(i+j for i, j in zip(u, v))
                if max(k) < 5:
                    R[k] = (R.get(k, 0)+d*w) % 5
        T = R
    assert T == {(4,)*6: 2}
    audit("klein-exchange-fixed", F, A, [6, 6], 1, socleCoefficientMod5=2)


def hesse():
    M = (x*y*z)**2
    base, _ = record("cycle-three")
    F = fermat + sum(X[i]**3*X[i-2]*Y[i]*Y[i-2]/2 for i in I) + M
    assert s.expand(F-M-base) == 0
    A = sum(X[i]*Y[i]*(X[i-1]*X[i-2])**2 for i in I)
    weights = (2, 1, 0, 3, 2, 1)

    def character(e):
        return (all((e[i]+e[i+3]) % 2 == 0 for i in I)
                and sum(i*j for i, j in zip(e, weights)) % 3 == 1
                and e == min(e, e[1:3]+e[:1]+e[4:]+e[3:4], e[2:3]+e[:2]+e[5:]+e[3:5]))

    assert hodge(character) == [6, 26, 6]
    diag = [e for e in product(range(6), repeat=6) if e[2] == 0 and
            all((3*e[i]+e[(i+1) % 3]+e[i+3]+e[3+(i+1) % 3]) % 6 == 0 for i in I)]
    assert len(diag) == 72 and sum(sum(e[:3]) % 3 == 0 for e in diag) == 24
    u = s.symbols("u0:3")
    r, v = s.symbols("r b")
    coords = (*u, r, v)
    d = [1, 2, 3]
    H = sum(2*u[i]**3*(r**3+d[i]**6*v**3) +
            d[i]*d[i-2]*u[i]**2*u[i-2]*v*r**2 for i in I) + 2*s.prod(u)*r**3
    G = [H.diff(i) for i in coords]
    W = [g*m*n for g in G[:3] for m in u for n in (v, r)]
    W += [g*m for g in G[3:] for m in (v*v, v*r, r*r)]
    assert row_rank(W, coords, 11) == 22
    assert row_rank(W+[s.prod(u)*v*r**3], coords, 11) == 23
    for i, j in product(u, (r, v)):
        eq = [g.subs({i: 1, j: 1}) for g in G]
        assert list(s.groebner(eq, *(k for k in coords if k not in (i, j)),
                               order="grevlex", modulus=11)) == [1]
    audit("cycle-hesse", F, A, [3, 0], 1, diagonalOrders=[72, 24],
          residueHodgeNumbers=[6, 26, 6], surfaceRanksMod11=[22, 23])


def powers():
    L, M = x+2*y+3*z, a+3*b
    F = fermat + s.Rational(5, 7**7)*((L+M)**6+(L-M)**6)
    for d in (3, 4, 6):
        assert row_rank([i**d for i in (*Z, L+M, L-M)], Z) == 8
    assert s.polys.numberfields.galois_group(x**6+1+(2*x+3)**6, x)[0].order() == 720
    g = (z-3*y)**6 + y**6 + x**6
    shifted = s.Poly(g.subs(y, y+243*z/730), z)
    assert shifted.nth(1) == 0 and shifted.nth(3) != 0
    assert hodge(lambda e: e[5] == 0) == [88, 154, 6]
    audit("short-power-five", F, standard, [1, 1], 2, catalecticantRank=8,
          restrictionGaloisOrder=720, residueHodgeNumbers=[88, 154, 6])


def swap():
    f = x**6-x**5*y+2*x**3*y**3+y**6 + z**2*(-x**3*y+x**2*y**2+2*x*y**3+y**4)
    f += z**4*(x*y-y*y)+z**6
    U, V = [tuple(i+sign*j for i, j in zip(X, Y)) for sign in (1, -1)]
    F = sum(f.xreplace(dict(zip(X, W))) for W in (U, V))/2
    A = (s.prod(U)**2-s.prod(V)**2)/4
    J = [i*f.diff(j) for i in X for j in X]
    assert row_rank(J, X) == 9 and row_rank(J+[(x*y*z)**2], X) == 10
    for p, var in product((3, 5), X):
        g = f.subs(var, 1)
        coords = [i for i in X if i != var]
        assert list(s.groebner([g]+[g.diff(i) for i in coords], *coords, modulus=p)) == [1]
    P = s.Poly(f, *X)
    coeff = [[int(P.nth(i, 6-k-i, k)) for i in range(7-k)] for k in (0, 2, 4)]
    audit("reflection-k3-swap", F, A, [6, 6], 2, ternaryJacobianRanks=[9, 10],
          frobenius=verify_counts(coeff))


def check_decks(F):
    decks = (2, 4, 5)
    target = (3, 0, 0, 3, 0, 0)
    indices = range(6)
    monomials = s.Poly(F, *Z).monoms()
    mixed = [e for e in monomials if max(e) < 6]
    partials = {}
    neighbors = [set() for _ in indices]
    for i, j in combinations_with_replacement(indices, 2):
        support = {tuple(n - (k == i) - (k == j) for k, n in enumerate(e))
                   for e in monomials if e[i] and e[j] > int(i == j)}
        if support:
            partials[i, j] = support
            neighbors[i].add(j)
            neighbors[j].add(i)
    assert len(partials) == 15
    for ij, support in partials.items():
        assert support.difference(*(other for kl, other in partials.items() if kl != ij))
    assert neighbors[3] == set(indices)
    for mask in product(range(2), repeat=6):
        axes = {i for i in indices if mask[i]}
        rank = len(set().union(*(neighbors[i] for i in axes)))
        assert (rank == 3) == (len(axes) == 1 and axes.issubset(decks))

    def weight(w, e):
        return sum(a * b for a, b in zip(w, e)) % 6

    def junior(w):
        # A singleton eigenline misses F. The normal weight at all other
        # fixed strata is zero because the pure powers are sixth powers.
        return any(sum((i - a) % 6 for i in w) < 6 for a in set(w) if w.count(a) > 1)

    group = {(0, *a) for a in product(indices, repeat=5)
             if all(weight((0, *a), e) == 0 for e in mixed)}
    assert group == {(0, 0, 2*i, t, (t+2*j) % 6, (t+2*k) % 6)
                     for t in (0, 3) for i, j, k in product(range(3), repeat=3)}
    identity = (0,)*6
    kernel = {w for w in group if (weight(w, target) + sum(w)) % 6 == 0}
    juniors = {w for w in group - {identity} if junior(w)}
    assert len(kernel) == 18 and len(juniors) == 10 and not kernel & juniors
    for chi in product(range(3), repeat=3):
        served = any(sum(w[i]*n for i, n in zip(decks, chi)) % 6 == 0
                     for w in juniors if not w[3])
        assert served == (chi not in {(1, 1, 1), (2, 2, 2)})
    for residue, expected in ((1, [0, 26, 50, 6, 0]), (2, [0, 6, 50, 26, 0])):
        result = [0] * 5
        for e in product(range(5), repeat=6):
            if sum(e) % 6 == 0 and sum(e[3:]) % 2 and all((e[i]+1) % 3 == residue for i in decks):
                result[sum(e)//6] += 1
        assert result == expected


def decks():
    F = fermat + s.Rational(5, 7)*(x*z**3*a**2+x*y**3*a**2+y**2*a*b**3+x**2*a*c**3+x*y*a**4)
    check_decks(F)
    audit("triple-deck-k3", F, standard, [1, 3], 1, groupOrder=54, kernelOrder=18,
          residueHodgeNumbers=[26, 50, 6])


if __name__ == "__main__":
    klein()
    hesse()
    decks()
    powers()
    four_conics()
    swap()

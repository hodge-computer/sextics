"""Stronger lower bounds when the denominator is an eigenvector.

See lower.tex. This script uses the joint test proved with the
fixed-support result in criterion.tex. Run with python-flint 0.9.0
and assertions. Optional argument as in lower.py.
"""

from itertools import combinations_with_replacement, product
from math import comb

from flint import nmod_mat

from lower import (A, S, add, basis, char, characters, coordinates, gradient,
                   hessian, ideal_rows, p, plus, prolong, units)


def quartic(x):
    return sum(a**3*x[(i+1) % 3] for i, a in enumerate(x))


def grad(x):
    return [3*a**2*x[(i+1) % 3]+x[i-1]**3 for i, a in enumerate(x)]


X, Y = S.gens()[:3], S.gens()[3:]
Q = sum(x*y for x, y in zip(X, Y))
targets = [A, Q*(quartic(X)+quartic(Y)), sum(a*b for a, b in zip(grad(X), grad(Y)))]
assert A == Q**3
ranks = []
for w in characters:
    M = ideal_rows(14, w, gradient+targets)
    assert M.rank() == M.ncols()
    ranks.append(M.ncols())
assert sum(ranks) == comb(19, 5) == 11628
print("Degree 14 ranks for the joint test:", ranks, flush=True)


# A field is a list of (component, monomial, coefficient).
def monomials(degree, weight, parity):
    for i, e in enumerate(units):
        for b in ((0, 1) if parity is None else (parity,)):
            for m in basis(degree)[add(char(e), (weight, b))]:
                yield i, m


def special_fields():
    """Split the 27-dimensional case by rotation and block exchange."""
    root = next(x for x in range(2, p) if pow(x, 3, p) == 1)
    tags = list(product(range(3), range(2)))
    # Remove the 3 radial directions symmetrically. For each cyclic
    # translate of X0*Y0, set the sum of the X0 and Y0 diagonal
    # coefficients to zero. This removes exactly the three symmetric
    # Fourier sums of the orbit of X0^2*Y0 times the X0 derivative.
    for i, m in monomials(3, 0, 1):
        if i:
            continue
        for a, b in tags:
            if not b and m == (2, 0, 0, 1, 0, 0):
                continue
            field = []
            for r, s in tags:
                perm = [3*((l//3+s) % 2)+(l+r) % 3 for l in range(6)]
                image = tuple(m[perm.index(t)] for t in range(6))
                field.append((perm[0], image, (-1)**(s*b)*pow(root, r*a, p) % p))
            yield field, (a, b)


def fields(degree, weight, parity):
    if (degree, weight, parity) == (3, 0, 1):
        yield from special_fields()
    else:
        for i, m in monomials(degree, weight, parity):
            if i == 5 and m[5]:
                continue
            b = char(m)[1] ^ int(i >= 3)
            yield [(i, m, 1)], (0, b if parity is None else 0)


def check(degree, weight, parity):
    vectors, tags = zip(*fields(degree, weight, parity))
    n = len(vectors)
    # Check that the fields and the radial fields form a basis.
    index = {m: i for i, m in enumerate(monomials(degree, weight, parity))}
    radial = []
    for b in ((0, 1) if parity is None else (parity,)):
        for m in basis(degree-1)[weight, b]:
            radial.append([(i, plus(m, e), 1) for i, e in enumerate(units)])
    B = nmod_mat(n+len(radial), len(index), p)
    for i, vec in enumerate(list(vectors)+radial):
        for j, m, value in vec:
            B[i, index[j, m]] = value
    assert B.rank() == B.ncols() == B.nrows()

    group = sorted(set(tags))
    modulus = 1+max(a for a, b in tags)
    positions = [tags[:i].count(v) for i, v in enumerate(tags)]
    cur, table = {}, {}
    d = 2*degree+4
    rows = 0
    for w in group:
        pairs = [(i, j) for i, j in combinations_with_replacement(range(n), 2)
                 if ((tags[i][0]+tags[j][0]) % modulus, tags[i][1]^tags[j][1]) == w]
        zchar = (2*weight % 7, w[1] if parity is None else 0)
        ix = {m: j for j, m in enumerate(basis(d)[zchar])}
        J = ideal_rows(d, zchar, gradient)
        K, dim = J.nullspace()
        expected = {8: {(0, 0): 75, (0, 1): 60, (2, 0): 68, (2, 1): 68},
                    10: {(0, 0): 102, (2, 0): 110}}
        assert dim == expected[d][zchar]
        H = nmod_mat(len(pairs), len(ix), p)
        for t, (i, j) in enumerate(pairs):
            for a, x, r in vectors[i]:
                for b, y, s in vectors[j]:
                    e = plus(x, y)
                    for m, v in hessian[a][b]:
                        H[t, ix[plus(m, e)]] += (1+(i != j))*r*s*v
        Q, k = (H*K).transpose().nullspace()
        cur[w] = k
        rows += len(pairs)-k
        for t, (i, j) in enumerate(pairs):
            vals = coordinates(Q, t, k)
            table[i, tags[j], positions[j]] = vals
            table[j, tags[i], positions[i]] = vals

    low = {w: tags.count(w) for w in group}
    bounds = [n, sum(cur.values())]
    for d in (2, 3):
        fold = 300 if modulus == 3 else 500
        new, table = prolong(d, low, cur, table, tags, group, fold)
        low, cur = cur, new
        bounds.append(sum(cur.values()))
        if not bounds[-1]:
            break
    print(f"Denominator degree {degree+5}, weight {weight}, parity {parity}: "
          f"{rows} independent quadrics, bounds {bounds}", flush=True)
    assert bounds[-1] == 0


for weight in (0, 1):
    check(2, weight, None)
for weight, parity in ((0, 0), (1, 0), (1, 1), (0, 1)):
    check(3, weight, parity)

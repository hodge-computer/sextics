"""Lower bound on the denominator degree for F_5, q=1 and Q^3.

See lower.tex for the argument. All linear algebra is exact modulo 109.
Requires python-flint 0.9.0 with assertions enabled. The optional argument
is the path to the protected instance.rec.
"""

import sys
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb

from flint import fmpz_mpoly_ctx, nmod_mat

from klein_record import read_record

if not __debug__:
    raise SystemExit("Enable assertions.")

p = 109
S = fmpz_mpoly_ctx.get(("X0", "X1", "X2", "Y0", "Y1", "Y2"))
F, A = read_record(S, S.gens(), sys.argv[1] if len(sys.argv) > 1 else None)
gradient = [F.derivative(i) for i in range(6)]
characters = list(product(range(7), range(2)))


def char(m):
    return (sum(i*j for i, j in zip((1, 4, 2, -1, -4, -2), m)) % 7,
            sum(m[3:]) % 2)


def add(a, b):
    return ((a[0]+b[0]) % 7, (a[1]+b[1]) % 2)


def sub(a, b):
    return ((a[0]-b[0]) % 7, (a[1]-b[1]) % 2)


def plus(a, b):
    return tuple(i+j for i, j in zip(a, b))


@cache
def basis(d):
    out = {w: [] for w in characters}
    for t in combinations_with_replacement(range(6), d):
        m = tuple(t.count(i) for i in range(6))
        out[char(m)].append(m)
    return out


def terms(f):
    return [(m, int(c) % p) for m, c in f.to_dict().items() if c % p]


def ideal_rows(d, w, forms):
    ix = {m: j for j, m in enumerate(basis(d)[w])}
    rows = []
    for f in forms:
        g = terms(f)
        v = char(g[0][0])
        assert all(char(m) == v for m, c in g)
        for a in basis(d-int(f.total_degree()))[sub(w, v)]:
            rows.append([(ix[plus(m, a)], c) for m, c in g])
    M = nmod_mat(len(rows), len(ix), p)
    for i, row in enumerate(rows):
        for j, c in row:
            M[i, j] = c
    return M


# For W_i = sum_j m_ij z_j use 35 coefficients, omitting m_55.
# A Hessian entry is multiplied by z_j z_l and by 2 off the diagonal
# of the quadratic form in the 35 coefficients.
units = [tuple(int(i == j) for j in range(6)) for i in range(6)]
variables = [(i, j) for i in range(6) for j in range(6) if (i, j) != (5, 5)]
weights = [sub(char(units[j]), char(units[i])) for i, j in variables]
n = len(variables)
positions = [weights[:i].count(w) for i, w in enumerate(weights)]
hessian = [[terms(g.derivative(i)) for i in range(6)] for g in gradient]


def coordinates(K, row, dim):
    return [(j, int(K[row, j])) for j in range(dim) if K[row, j]]


def quadrics():
    """Return dimensions and multiplication from degree one to degree two."""
    table = {}
    dims = {}
    count = 0
    for w in characters:
        pairs = [(i, j) for i, j in combinations_with_replacement(range(n), 2)
                 if add(weights[i], weights[j]) == w]
        ix = {m: j for j, m in enumerate(basis(6)[w])}
        H = nmod_mat(len(pairs), len(ix), p)
        for t, (i, j) in enumerate(pairs):
            a, b = variables[i]
            c, d = variables[j]
            e = plus(units[b], units[d])
            for m, v in hessian[a][c]:
                H[t, ix[plus(m, e)]] = (1+(i != j))*v
        J = ideal_rows(6, w, gradient)
        annihilator, r = J.nullspace()
        assert r == J.ncols()-J.nrows()
        count += r
        # The first r columns of annihilator span ker J. The rest are zero.
        equations = (H*annihilator).transpose()
        K, k = equations.nullspace()
        dims[w] = k
        for t, (i, j) in enumerate(pairs):
            coeff = coordinates(K, t, k)
            table[i, weights[j], positions[j]] = coeff
            table[j, weights[i], positions[i]] = coeff
    assert count == 426
    return dims, table


def prolong(d, low, cur, table, weights=weights, group=characters, fold=100):
    """Quotient the span of x_i times degree d by commutation relations.

    For speed, some steps sum rows cyclically into a shorter matrix.
    This may retain extra dimensions, which are harmless as
    the computed spaces still surject onto the true quotient.
    """
    n = len(weights)
    modulus = 1+max(c[0] for c in group)

    def diff(u, v):
        return ((u[0]-v[0]) % modulus, (u[1]-v[1]) % 2)

    dims, out = {}, {}
    for w in group:
        starts, cols = [], 0
        for v in weights:
            starts.append(cols)
            cols += cur[diff(w, v)]
        rows = sum(low[diff(diff(w, weights[i]), weights[j])]
                   for i, j in combinations(range(n), 2))
        height = rows if d == 2 and fold == 100 else min(rows, cols+fold)
        M = nmod_mat(height, cols, p)
        t = 0
        for i, j in combinations(range(n), 2):
            u = diff(diff(w, weights[i]), weights[j])
            for r in range(low[u]):
                for s, c in table[j, u, r]:
                    M[t % height, starts[i]+s] += c
                for s, c in table[i, u, r]:
                    M[t % height, starts[j]+s] -= c
                t += 1
        assert t == rows
        K, k = M.nullspace()
        dims[w] = k
        for i, v in enumerate(weights):
            u = diff(w, v)
            for r in range(cur[u]):
                out[i, u, r] = coordinates(K, starts[i]+r, k)
    return dims, out


if __name__ == "__main__":
    # Full rank in degree 15 of the ideal generated by the partials and A.
    ranks = []
    for w in characters:
        M = ideal_rows(15, w, gradient+[A])
        assert M.nrows() == 1430 and M.rank() == M.ncols()
        ranks.append(M.ncols())
    assert sum(ranks) == comb(20, 5) == 15504
    print("Degree 15 ranks for (partials, A):", ranks)

    low = {w: weights.count(w) for w in characters}
    cur, table = quadrics()
    bounds = [1, n, sum(cur.values())]
    for d in range(2, 7):
        new, table = prolong(d, low, cur, table)
        low, cur = cur, new
        bounds.append(sum(cur.values()))
        print(f"Degree {d+1} upper bounds by character:", list(cur.values()))
    assert bounds == [1, 35, 276, 415, 225, 36, 1, 0]
    print("Upper bounds through degree seven:", bounds)

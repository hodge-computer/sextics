"""Degree seven for a denominator of either block sign. See lower.tex.

Uses the single numerator Q^3. Requires python-flint 0.9.0 and assertions.
The optional input path is handled by lower.py. All ranks except one
integer rank check use the same prime as lower.py.
"""

from functools import cache
from itertools import combinations, combinations_with_replacement as multisets

from flint import fmpz_mat, nmod_mat

from lower import (S, add, basis, char, coordinates, gradient, hessian, p, plus,
                   prolong, sub, terms, units)


# On Y=0 use W_X quadratic in X modulo a multiple of (X0,X1,X2).
def plane_monomials(d):
    return [tuple(t.count(i) for i in range(3)) for t in multisets(range(3), d)]


def fields(d):
    return [(i, m) for i in range(3) for m in plane_monomials(d)]


variables = [(i, m) for i, m in fields(2) if i != 2 or not m[2]]
weights = [(sum(u*v for u, v in zip(m, (1, 4, 2)))-(1, 4, 2)[i]) % 7
           for i, m in variables]
assert len(variables) == 15 and weights.count(0) == 3


def plane_terms(g):
    return [(m[:3], c) for m, c in terms(g) if not any(m[3:])]


def plane_relations():
    """Lift W through the first deformation equation, then test the next."""
    forms = [g.subs(dict(Y0=0, Y1=0, Y2=0)) for g in gradient[:3]]
    directions = [forms[i]*S.from_dict({m+(0, 0, 0): 1}) for i, m in variables]
    derivs = [[plane_terms(g.derivative(i)) for i in range(3)] for g in directions]
    # Row vectors are indexed by coefficient monomials, columns by
    # components and X monomials of the field W or its first lift.
    prev = {(i,): i for i in range(15)}
    lift = nmod_mat(15, 15, p)
    for i in range(15):
        lift[i, i] = 1
    components = variables
    for r, count in ((2, 15), (3, 10)):
        mon = {m: i for i, m in enumerate(multisets(range(15), r))}
        index = {m: i for i, m in enumerate(plane_monomials(6+r))}
        # Target is minus the previous field applied to D(X,0).
        target = nmod_mat(len(mon), len(index), p)
        for a, j in prev.items():
            for col, (i, z) in enumerate(components):
                v = int(lift[j, col])
                if not v:
                    continue
                for b, data in enumerate(derivs):
                    row = mon[tuple(sorted(a+(b,)))]
                    for m, c in data[i]:
                        target[row, index[plus(z, m)]] -= v*c
        components = fields(r+1)
        jac = nmod_mat(len(components), len(index), p)
        for row, (i, z) in enumerate(components):
            for m, c in plane_terms(forms[i]):
                jac[row, index[plus(z, m)]] = c
        rref, rank = jac.rref()
        assert rank == jac.nrows() == len(index)-count
        pivots = {next(j for j in range(len(index)) if rref[i, j]) for i in range(rank)}
        # Complete the Jacobian rows by coordinate vectors. This fixes a
        # lift into the gradient ideal, valid over the localization at p.
        change = nmod_mat(len(index), len(index), p)
        for i in range(rank):
            for j in range(len(index)):
                change[i, j] = jac[i, j]
        for i, j in enumerate(sorted(set(range(len(index)))-pivots)):
            change[rank+i, j] = 1
        reduced = target*change.inv()
        lift = nmod_mat(len(mon), rank, p)
        for i in range(len(mon)):
            for j in range(rank):
                lift[i, j] = reduced[i, j]
        for j in range(rank, len(index)):
            row = [(a, int(reduced[i, j])) for a, i in mon.items() if reduced[i, j]]
            assert len({sum(weights[b] for b in m) % 7 for m, c in row}) == 1
            yield row
        prev = mon


@cache
def monomials(d, omit_zero=False):
    out = [[] for _ in range(7)]
    pool = [i for i in range(15) if not omit_zero or weights[i]]
    for m in multisets(pool, d):
        out[sum(weights[i] for i in m) % 7].append(m)
    return out


def multiples(relations, degree, weight, omit_zero=False):
    columns = {m: i for i, m in enumerate(monomials(degree, omit_zero)[weight])}
    rows = []
    for rel in relations:
        m = rel[0][0]
        b = (weight-sum(weights[i] for i in m)) % 7
        rows.extend((rel, z) for z in monomials(degree-len(m), omit_zero)[b])
    matrix = nmod_mat(len(rows), len(columns), p)
    for i, (rel, z) in enumerate(rows):
        for m, c in rel:
            matrix[i, columns[tuple(sorted(m+z))]] = c
    return matrix, columns


def check_plane():
    relations = list(plane_relations())
    assert len(relations) == 25
    matrix, columns = multiples(relations, 6, 0)
    assert (matrix.nrows(), matrix.ncols()) == (7529, 5538)
    kernel, k = matrix.nullspace()
    assert k == 71
    del matrix
    zero = [i for i, v in enumerate(weights) if v == 0]
    # In weight zero, multiply the degree-six quotient by the three
    # weight-zero variables. Include only the commutations on degree five.
    rows = [(i, j, m) for i, j in combinations(range(3), 2) for m in monomials(5)[0]]
    comm = nmod_mat(len(rows), 3*k, p)
    for r, (i, j, m) in enumerate(rows):
        a = columns[tuple(sorted((zero[i],)+m))]
        b = columns[tuple(sorted((zero[j],)+m))]
        for l in range(k):
            comm[r, k*i+l] = kernel[b, l]
            comm[r, k*j+l] = -kernel[a, l]
    assert comm.nrows() == 4986 and comm.rank() == 213
    print("Plane ranks in weight zero: 5467, 213.", flush=True)
    # Now those three variables vanish at every common zero.
    rest = [[(m, c) for m, c in rel if all(weights[i] for i in m)] for rel in relations]
    for weight in range(7):
        matrix, _ = multiples([rel for rel in rest if rel], 5, weight, omit_zero=True)
        assert matrix.rank() == matrix.ncols() == 624
    print("After the three eliminations all seven degree-five ranks are 624.", flush=True)


# The two remaining tests use the Hessian in six variables.
def monomials_y(d, yd):
    return [m for ms in basis(d).values() for m in ms if sum(m[3:]) == yd]


def character(i, m):
    return sub(char(m), char(units[i]))


def projected():
    # First use bidegree (6,2). Drop the scalar matrices in the
    # bilinear Y component. The proof checks these are invisible.
    fields = [[(i, m)] for i in range(3, 6) for m in monomials_y(2, 1)
              if i != 5 or not m[5]]
    dest = monomials_y(8, 2)
    src = [(i, m) for i in range(6) for m in monomials_y(3, 2-int(i >= 3))]
    return fields, dest, src


def remaining():
    # Retain X components quadratic in Y and the three scalars.
    fields = [[(i, m)] for i in range(3) for m in monomials_y(2, 2)]
    fields += [[(i, plus(units[j], units[i])) for i in range(3, 6)] for j in range(3)]
    dest = [m for (w, sign), ms in basis(8).items() if not sign for m in ms]
    src = [(i, m) for i in range(6) for w in range(7) for m in basis(3)[w, int(i >= 3)]]
    return fields, dest, src


def hessian_test(data, jacobian_rank, expected):
    vectors, dest, src = data
    group = [(w, 0) for w in range(7)]
    labels = [character(*f[0]) for f in vectors]
    assert all(character(i, m) == w for f, w in zip(vectors, labels) for i, m in f)
    pos = [labels[:i].count(w) for i, w in enumerate(labels)]
    table, cur = {}, {}
    full = 0
    for w in group:
        pairs = [(i, j) for i, j in multisets(range(len(vectors)), 2)
                 if add(labels[i], labels[j]) == w]
        ix = {m: i for i, m in enumerate(m for m in dest if char(m) == w)}
        rows = [(i, m) for i, m in src if character(i, m) == w]
        J = fmpz_mat(len(rows), len(ix))
        for row, (i, m) in enumerate(rows):
            for e, c in gradient[i].to_dict().items():
                a = ix.get(plus(e, m))
                if a is not None:
                    J[row, a] = c
        H = nmod_mat(len(pairs), len(ix), p)
        for row, (i, j) in enumerate(pairs):
            for r, x in vectors[i]:
                for s, y in vectors[j]:
                    z = plus(x, y)
                    for e, v in hessian[r][s]:
                        a = ix.get(plus(e, z))
                        if a is not None:
                            H[row, a] += (1+int(i != j))*v
        K, dim = nmod_mat(J.tolist(), p).nullspace()
        assert J.rank() == J.ncols()-dim
        full += J.ncols()-dim
        T, cur[w] = (H*K).transpose().nullspace()
        for row, (i, j) in enumerate(pairs):
            coeff = coordinates(T, row, cur[w])
            table[i, labels[j], pos[j]] = coeff
            table[j, labels[i], pos[i]] = coeff
    assert full == jacobian_rank
    low = {w: labels.count(w) for w in group}
    bounds = [len(vectors), sum(cur.values())]
    for d in range(2, len(expected)):
        new, table = prolong(d, low, cur, table, labels, group, 1200)
        low, cur = cur, new
        bounds.append(sum(cur.values()))
    assert bounds == expected and bounds[-1] == 0
    print("Jacobian rank", full, "and degree bounds", bounds, flush=True)


if __name__ == "__main__":
    check_plane()
    hessian_test(projected(), 99, [24, 231, 944, 564, 27, 0])
    hessian_test(remaining(), 168, [21, 81, 94, 9, 0])

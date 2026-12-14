"""Test all diagonal Laurent gradings on the 13-variable pure and rank equations."""

from collections import Counter
from flint import fmpz_mat
from good import I, compulsory, multisets, terms, weight

assert __debug__

n = 13 + 12 + 6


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


rels = []
for m in [(0, 0, 1, 1, 2, 2), (3, 3, 4, 4, 5, 5)]:
    chars = list(entry(m, 3))
    rels += [t / chars[0] for t in chars[1:]]
print("pure", len(rels), fmpz_mat(rels).rank())
direct = rels.copy()
W = [w for w in multisets(range(6), 4) if compulsory(w) and not weight(w)]
for i, w in enumerate(W):
    U = [entry(tuple(sorted(w + (0, 3))), k) for k in I] + [
        entry(tuple(sorted(w + (j, j + 3))), 3) for j in I
    ]
    for k, chars in enumerate(U):
        if not chars:
            continue
        direct += [t / next(iter(chars)) for t in chars if t != next(iter(chars))]
        rels += [t / (gens[13 + i] * gens[25 + k]) for t in chars]
print("all entries individually homogeneous", len(direct), fmpz_mat(direct).rank())
M = fmpz_mat(rels)
print("row + column scaling", len(rels), M.rank())
sub = fmpz_mat([r[13:] for r in rels])
print("rank from last 18 columns", sub.rank())
S = M.snf()
print("Smith", [int(S[i, i]) for i in range(n)])
print("Smith direct", [int(fmpz_mat(direct).snf()[i, i]) for i in range(13)])


def image(u, v):
    x = [u, 25 * u, -5 * u]
    y = [v, 25 * v, -5 * v]
    a, c, f, h = [[] for _ in range(4)]
    for i in I:
        j, k = (i + 1) % 3, (i + 2) % 3
        a.append(2 * y[j] - x[j] - x[k])
        c.append(2 * x[j] - y[j] - y[k])
        f.append(x[i] + y[j] - 2 * x[k])
        h.append(x[i] + y[k] - 2 * y[j])
    return tuple(r % 126 for r in a + c + f + h + [-2 * sum(x + y)])


for v in [image(1, 0), image(0, 1)]:
    assert all(sum(x * y for x, y in zip(row, v)) % 126 == 0 for row in direct)

assert len({image(u, v) for u in range(126) for v in range(126)}) == 378
assert M.rank() == 30 and sub.rank() == 17
assert [int(S[i, i]) for i in range(n)] == [1] * 28 + [3, 126, 0]
D = fmpz_mat(direct).snf()
assert [int(D[i, i]) for i in range(13)] == [1] * 11 + [3, 126]
print("diagonal images", 378)
sign = image(0, 63)
assert sign == (0,) * 6 + (63,) * 6 + (0,)
one_orbit = {image(u, v) for u in range(126) for v in range(126)}
fourth_powers = {tuple(4 * x % 126 for x in row) for row in one_orbit}
assert len(fourth_powers) == 189 and sign not in fourth_powers
assert (
    fourth_powers
    | {tuple((i + j) % 126 for i, j in zip(row, sign)) for row in fourth_powers}
) == one_orbit
print("fourth powers", len(fourth_powers), "other coset represented by sign")

H = fmpz_mat([r[:13] for r in direct]).hnf()
basis = fmpz_mat([row for row in H.tolist() if any(row)])
assert abs(basis.det()) == 378
pure_matrix = fmpz_mat([r[:13] for r in direct[:8]])
coords = pure_matrix * basis.inv()
Q = fmpz_mat([[int(x) for x in row] for row in coords.tolist()])
assert Q * basis == pure_matrix
S = Q.snf()
assert [int(S[i, i]) for i in range(8)] == [1] * 7 + [2]
print("pure Smith factors in invariant lattice", [int(S[i, i]) for i in range(8)])

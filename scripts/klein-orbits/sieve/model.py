"""Build Laurent coefficient tables by expanding all 15 signed perfect matchings."""

from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement as multisets, product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
RECORD = HERE.parents[2] / "data" / "klein-conjugate-invariant" / "instance.rec"
raw = RECORD.read_bytes()
assert (
    sha256(raw).hexdigest()
    == "0a742b1f67d1d97d84f73d5d14e598d3e0f0f7c3c409789011216c78b65771c3"
)
source = next(s[3:] for s in raw.decode().splitlines() if s.startswith("F: "))
F = {}
for term in re.findall(r"[+-]?\s*[^+-]+", source):
    coeff = -1 if "-" in term else 1
    indices = []
    for atom in term.strip("+- ").replace("**", "^").split("*"):
        if atom.isdecimal():
            coeff *= int(atom)
        else:
            a, b, n = re.fullmatch(r"([XY])([012])(?:\^([1-6]))?", atom).groups()
            indices.extend([int(b) + (3 if a == "Y" else 0)] * int(n or 1))
    m = tuple(sorted(indices))
    assert len(m) == 6 and m not in F
    F[m] = coeff
wt = (2, 8, 4, 5, 13, 3)


def weight(m):
    return sum(wt[i] for i in m) % 7


assert len(F) == 32 and all(weight(m) == 0 for m in F)


def partitions(m):
    """All signed perfect matchings, with the Pfaffian expansion sign."""
    if not m:
        yield 1, ()
        return
    for j in range(1, len(m)):
        for s, rest in partitions(m[1:j] + m[j + 1 :]):
            yield s * (-1) ** (j + 1), ((m[0], m[j]),) + rest


pairs = list(partitions(tuple(range(6))))
assert len(pairs) == 15
quadrics = list(multisets(range(6), 2))
rows = (2, 8, 4, 12, 6, 10)


def ij(i, j):
    return tuple(sorted((i, j)))


entries = {}
I = range(3)
base = {}
for i in I:
    j, k = (i + 1) % 3, (i + 2) % 3
    for a, b, L, m1, m2 in [
        (j, k, "A", ij(j, k), ij(3 + j, 3 + j)),
        (j + 3, k + 3, "B", ij(3 + j, 3 + k), ij(j, j)),
        (i, 3 + j, "C", ij(k, k), ij(3 + i, 3 + k)),
        (i, 3 + k, "D", ij(3 + j, 3 + j), ij(j, k)),
        (i, 3 + i, "E", ij(0, 3), ij(1, 4)),
    ]:
        name = L + str(i)
        possibilities = {m for m in quadrics if weight(m) == (rows[a] + rows[b]) % 7}
        assert {m1, m2} <= possibilities and len(possibilities) == 3
        base[name] = (m1, m2, (possibilities - {m1, m2}).pop())
        entries[ij(a, b)] = (1 if a < b else -1, name)


def name(a):
    return a[0] + a[1] + str(a[2])


terms = {}
pf = {}
for s, matching in pairs:
    names = []
    for e in matching:
        sign, n = entries[e]
        s *= sign
        names.append(n)
    pf[tuple(sorted(names))] = s
    for which in product(range(3), repeat=3):
        m = tuple(sorted(sum((base[n][w] for n, w in zip(names, which)), ())))
        terms.setdefault(m, []).append(
            (s, tuple(sorted((n + str(w) for n, w in zip(names, which)))))
        )
assert len(terms) == 66


def compulsory(m):
    return all(not (i in m and i + 3 in m) for i in I)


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


# Every remaining compulsory coefficient is already forced by the substitution.
pure_rows = [(0, 0, 1, 1, 2, 2), (3, 3, 4, 4, 5, 5)]
assert len(W) == 12
for m in terms:
    if compulsory(m) and m not in pure_rows:
        assert all(not entry(m, i) for i in I)
        assert entry(m, 3) == ({one: 1} if F.get(m, 0) % 5 else {})
assert all(c % 5 == 0 or c == 1 and compulsory(m) for m, c in F.items())
# The D coefficients in any given row are independent of the matched-pair index.
for w in W:
    for i in I:
        assert all(
            entry(tuple(sorted(w + (j, 3 + j))), i)
            == entry(tuple(sorted(w + (0, 3))), i)
            for j in I
        )

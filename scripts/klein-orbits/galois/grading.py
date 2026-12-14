"""Construct Laurent expressions for two residual equations and the rank table."""

from collections import Counter
from pathlib import Path
import sys

# Share the signed matching expansion with the independent rank and divisibility checks.
sys.path.append(str(Path(__file__).resolve().parents[1] / "reference"))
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

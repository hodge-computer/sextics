"""Check the three integer grids against the divided-difference determinant.

Run directly for a few exact spot checks or pass --full for an identity
check on a unisolvent grid (several minutes). Independent of the site build.
"""
from base64 import b64decode
from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product
import json
from math import comb
from pathlib import Path
import sys


def monomials(weight):
    return [(weight-i-2*j, i, j) for j in range(weight//2 + 1)
            for i in range(weight-2*j + 1)]


def add(*powers):
    return tuple(map(sum, zip(*powers)))


def divided(m, j):
    """Terms X^a Y^b of the j-th divided difference of the monomial m."""
    for k in range(m[j]):
        yield (0,) * j + (m[j]-1-k,) + m[j+1:], m[:j] + (k,) + (0,) * (2-j)


W = [monomials(i) for i in range(7)]


def border():
    block = defaultdict(int)
    for perm in permutations(range(3)):
        sign = (-1)**sum(i > j for k, i in enumerate(perm) for j in perm[k+1:])
        for terms in product(*W[4:7]):
            for choices in product(*(divided(m, j) for m, j in zip(terms, perm))):
                x, y = (add(*p) for p in zip(*choices))
                if x in W[6]:
                    block[W[6].index(x), W[5].index(y), terms] += sign
    return [(i, j, *terms, s) for (i, j, terms), s in block.items() if s]


BLOCK = border()


def determinant(c):
    m = [[0] * 19 for _ in range(19)]
    for i, j, a, b, d, sign in BLOCK:
        m[i][j] += sign * c[4][a] * c[5][b] * c[6][d]
    for n, offset in ((6, 12), (5, 16)):
        for k in range(4, n+1):
            for a in W[n-k]:
                for b in W[k]:
                    idx = W[n].index(add(a, b))
                    i, j = (idx, offset) if n == 6 else (offset, idx)
                    m[i][j] = c[k][b]
                offset += 1
    # Fraction-free elimination.
    previous, sign = 1, 1
    for k in range(18):
        if not m[k][k]:
            pivot = next((i for i in range(k+1, 19) if m[i][k]), None)
            if pivot is None:
                return 0
            m[k], m[pivot] = m[pivot], m[k]
            sign *= -1
        row = m[k]
        for r in m[k+1:]:
            for j in range(k+1, 19):
                r[j] = (r[j]*row[k] - r[k]*row[j]) // previous
        previous = row[k]
    return sign*m[-1][-1]


def psi(z, B, E, L, scale):
    """B,E,L are integer numerators over scale, with L the x²z² coefficient."""
    C = scale * 5 // 7
    g = [defaultdict(int) for _ in range(7)]
    for h, coeff, k in [(6, scale, 0), (0, scale, 0), (0, scale, 3), (1, C, 1),
                        (1, C, 2), (2, L, 2), (4, B, 1), (0, B, 1), (2, E, 1)]:
        for j in range(k+1):
            for i in range(k-j+1):
                g[h+i+2*j][h, i, j] += coeff*comb(k, j)*comb(k-j, i)*z**(k-j-i)
    g0 = g[0][0, 0, 0]
    # The i-th input here is 2^(2i-1) g0^i times the guide's c_i.
    for n in range(1, 7):
        for m in W[n]:
            g[n][m] *= (4*g0)**(n-1)
        for i in range(max(1, n-3), min(n, 4)):
            for a in W[i]:
                for b in W[n-i]:
                    g[n][add(a, b)] -= g[i][a]*g[n-i][b]
    return Fraction(determinant(g), 2**323 * scale**92 * g0**88)


def value(row, x):
    total = 0
    for a in reversed(row):
        total = x*total + a
    return total


def check(full):
    path = Path(__file__).resolve().parents[1] / 'slices/divisors/triple-deck-k3.json'
    nodes = json.loads(path.read_text())['nodes']
    parts = [part for op, *args in nodes if op == 'grid' for part in args[1]]
    assert [(p, m) for p, m, _ in parts] == [(1, [1]), (2, [1]), (2, [0, -56**2*25, -56**2*196])]
    def coefficient(token):
        if token == '0':
            return 0
        raw = b64decode(token, validate=True)
        return int.from_bytes(raw, 'big') - (1 << (8 * len(raw)) if raw[0] >= 128 else 0)

    tables = [[[coefficient(t) for t in row.split()] for row in rows] for _, _, rows in parts]
    assert all(len(row) <= 121 for table in tables for row in table)
    assert all(len(table) <= bound for table, bound in zip(tables, [31, 78, 77]))
    ratios = [None, None]

    def compare(n, actual, expected):
        if ratios[n] is None:
            ratios[n] = actual / expected
            assert ratios[n]
        assert actual == expected * ratios[n], (n, z, k)

    for z in range(1, 158 if full else 3):
        a, b, c = [[value(row, z) for row in table] for table in tables]
        for k in range(3, 34 if full else 5):
            compare(0, psi(z, 0, 0, 7*k, 7), value(a, k))
        for k in range(3, 96 if full else 5):
            scale = 196*(k*k-4)
            B = Fraction(100, scale)
            for s in (1, -1):
                compare(1, psi(z, 100, s*k*100, -25*(k*k-4), scale),
                        value(b, B) + s*k*B*392*value(c, B))
    print('Exact determinant checks passed.')


if __name__ == '__main__':
    check('--full' in sys.argv)

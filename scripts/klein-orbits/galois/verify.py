from itertools import product
from flint import fq_default_ctx
from zsearch import perm, offsets, image
from pathlib import Path
from cosets import G
from collections import Counter
from standard import terms, weight, compulsory, F, I
from grading import W

assert __debug__
L = fq_default_ctx(5, 6, "u")
t = L.gen()
one = L.one()
zero = L.zero()
assert (t**126) ** 3 + 3 * t**126 + 3 == 0
assert all(t ** (15624 // p) != one for p in [2, 3, 7, 31])
logs = {t**i: i for i in range(15624)}


def key(vals):
    base = [logs[u] for u in vals]
    return min(tuple((a + 124 * b) % 15624 for a, b in zip(base, g)) for g in G)


old = key([L(3)] * 6 + [L(2)] * 6 + [L(3)])
new_cases = [[2, 2, 35, 51, 0], [10, 10, 51, 7, 0], [50, 50, 7, 35, 0]]


def check(s, sw, uv, x, export=False):
    n = 3 + sw * 3
    g = image(*uv)
    tau = perm(list(range(13)), s, sw)
    bases, coords = offsets(tau, g, n)
    factor = 15624 // (5**n - 1)
    exp = [(p * x[i] * 126 + k) * factor for i, p, k in coords]
    assert all(u % 126 == 0 for u in exp)
    vals = [t ** (u // 126) for u in exp]
    for i in range(13):
        assert vals[i] ** 5 == t ** (124 * g[i]) * vals[tau[i]]
    a, c, f, h = [vals[i : i + 3] for i in range(0, 12, 3)]
    z = vals[-1]
    A = a[0] * a[1] * a[2]
    C = c[0] * c[1] * c[2]
    b, d, e, g = [[None] * 3 for _ in range(4)]
    for i in I:
        j, k = (i + 1) % 3, (i + 2) % 3
        b[i] = -a[i] * a[j] / (c[k] * h[i])
        d[j] = -c[k] * c[j] / (a[i] * f[i])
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
            for k, v in enumerate([one, left, right]):
                P[f"{l}{i}{k}"] = scale * v

    def table(m):
        out = [-F.get(m, 0) * one, zero, zero, zero]
        for sign, trio in terms[m]:
            v = sign * one
            k = 0
            for name in trio:
                v *= P[name]
                if name[0] == "E":
                    k = int(name[1]) + 1
            out[k] += v
        return out

    assert all(all(h == 0 for h in table(m)) for m in terms if compulsory(m))
    rows = []
    for w in W:
        d = [table(tuple(sorted(w + (i, i + 3)))) for i in I]
        assert d[0][1:] == d[1][1:] == d[2][1:]
        rows.append(d[0][1:] + [r[0] for r in d])
    r = 0
    for j in range(6):
        i = next((i for i in range(r, 12) if rows[i][j] != 0), None)
        if i is None:
            assert j >= 3
            continue
        rows[i], rows[r] = rows[r], rows[i]
        rows[r] = [u / rows[r][j] for u in rows[r]]
        for k in range(12):
            if k != r:
                rows[k] = [u - rows[k][j] * v for u, v in zip(rows[k], rows[r])]
        r += 1
    assert r in [3, 4]
    for i, j in product(I, repeat=2):
        P[f"E{i}{j}"] *= -rows[i][3 + j]

    def hpoly(y):
        v = zero
        for m in terms:
            if all(m.count(i) == m.count(i + 3) for i in I):
                k = sum(table(m))
                for i in I:
                    k *= y[i] ** m.count(i)
                v += k
        return v

    if r == 4:
        q = rows[3][3:]
        k = next(i for i in I if q[i] != 0)
        qs = [i for i in I if i != k]
        for b in range(4):
            y = [one] * 3
            y[qs[0]] = one * b
            y[k] = -(b * q[qs[0]] + q[qs[1]]) / q[k]
            assert sum(v * w for v, w in zip(q, y)) == 0
            if hpoly(y) != 0:
                return "not divisible"
        if export:
            return vals, P, q

        return key(vals)
    # The rank-three outcomes are exactly the previous stable orbit.
    assert key(vals) == old
    return old


if __name__ == "__main__":
    orbit = []
    for x in new_cases:
        v, p, q = check(2, 0, (0, 63), x, True)
        orbit.append(key(v))
        print(
            "new",
            x,
            "tuple logs",
            [logs[h] for h in v],
            "quadric logs",
            [logs[h] for h in q],
        )
    assert len(set(orbit)) == 3 and old not in orbit
    for i, row in enumerate(orbit):
        assert key([t ** (5 * h) for h in row]) == orbit[(i + 1) % 3]
    for s, sw in product((1, 2), (0, 1)):
        f = Path(__file__).with_name(f"z{s}{sw}.txt")
        counts = Counter()
        pure = 0
        for raw in f.read_text().splitlines():
            if raw.startswith("twist"):
                pure += int(raw.split()[4])
            if raw.startswith("candidate"):
                u, v, *x = map(int, raw.split()[1:])
                counts[check(s, sw, (u, v), x)] += 1
        expected = Counter({old: 1, "not divisible": 18 if s == 1 else 87})
        if s == 2:
            expected.update(orbit)
        assert counts == expected
        print(
            f.name,
            "pure",
            pure,
            "rank",
            sum(counts.values()),
            "not divisible",
            counts["not divisible"],
            "old",
            counts[old],
            "new",
            sum(counts[r] for r in orbit),
        )

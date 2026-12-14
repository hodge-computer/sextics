"""Check each passing diagonal orbit by recovering a tuple and reducing the last cubic."""

from generate import T, basis, fmpz_mat, sys
from flint import fq_default_ctx
from itertools import product
from standard import terms, weight, compulsory, F, I
from grading import W

K = fq_default_ctx(5, 36, "a")
zero, one = K.zero(), K.one()
gen = K.gen() ** ((5**36 - 1) // 3024)
assert all(gen ** (3024 // p) != 1 for p in (2, 3, 7))
# our F25 generator is 2+t, t^2=2
gen = next(
    gen**j
    for j in range(24)
    if (gen ** (j * 126) - 2) ** 2 == 2
    and all((gen**j) ** (3024 // p) != 1 for p in (2, 3, 7))
)
PWR = [gen**j for j in range(3024)]


def convert(code):
    H = T.transpose() * fmpz_mat(13, 1, [ord(c) - 65 for c in code])
    HH = basis.inv() * H * 126
    e = [int(j) % 3024 for j in HH.entries()]
    assert all(
        (a - b) % 3024 == 0
        for a, b in zip((basis * fmpz_mat(13, 1, e)).entries(), (H * 126).entries())
    )
    return e


def get(code):
    e = convert(code)
    vals = [PWR[i] for i in e]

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
            if j < 3:
                return "rank D deficient"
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
                return "fails cubic"
        return "divides"
    return "rank3"


if __name__ == "__main__":
    from collections import Counter

    rows = [line.split() for line in open(sys.argv[1])]
    assert len(rows) == 523 and len({code for tag, code in rows}) == 523
    hits = {code for tag, code in rows if tag == "hit"}

    def conjugate(code):
        return "".join(chr(65 + ((ord(c) - 65) * 5) % 24) for c in code)

    assert len(hits) == 512 and {conjugate(c) for c in hits} == hits
    C = Counter()
    for tag, code in rows:
        assert (tag == "old") == (conjugate(code) == code)
        C[tag, get(code)] += 1
    print("Full table candidates", C)
    assert C == {
        ("hit", "fails cubic"): 512,
        ("old", "rank D deficient"): 1,
        ("old", "rank3"): 1,
        ("old", "fails cubic"): 9,
    }
    print("All 256 two-cycles fail the cubic test.")

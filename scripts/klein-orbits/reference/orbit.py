"""Leading obstruction on the full orbit of the two prime-field solutions."""

from collections import Counter
from itertools import product
from flint import nmod_mat, fq_default_ctx
from good import terms, F, check, lift

assert __debug__
K = fq_default_ctx(5, 6, "a")
root = K.gen() ** 124
assert 5**6 - 1 == 126 * 124
assert root**126 == 1 and all(root ** (126 // p) != 1 for p in (2, 3, 7))
powers = [root**i for i in range(126)]


def exponents(mon):
    ans = []
    for j in (0, 3):
        ans.append(sum(mon.count(i + j) * a for i, a in enumerate((1, 25, -5))) % 126)
    return tuple(ans)


def test(j):
    J, WC, V = lift(*check(j, 3, 3))
    rows = sorted(terms)
    N = len(rows)
    M, r = nmod_mat(
        [
            u + v + [int(i == k) for k in range(N)]
            for i, (u, v) in enumerate(zip(J, WC))
        ],
        5,
    ).rref()
    assert r == N
    H = nmod_mat([[int(M[i, k + 59]) for k in range(N)] for i in range(55, N)], 5)
    assert H.rank() == 11
    assert (H * nmod_mat(J, 5)).rank() == 0
    assert H * nmod_mat(WC, 5) == nmod_mat(
        [[int(i == k) for k in range(4)] for i in range(11)], 5
    )
    V0 = (H * nmod_mat(N, 1, V, 5)).entries()
    assert not any(V0[4:])
    vect = []
    for m, coeff in F.items():
        a, b = exponents(m)
        if coeff % 5:
            assert (a, b) == (0, 0)
            continue
        vect.append(
            (
                a,
                b,
                [
                    (i, int(H[i, rows.index(m)]) * (coeff // 5) % 5)
                    for i in range(11)
                    if H[i, rows.index(m)]
                ],
            )
        )
    counts, passed = Counter(), []
    for u, v in product(range(126), repeat=2):
        W = [K(int(x)) for x in V0]
        for a, b, col in vect:
            delta = 1 - powers[(a * u + b * v) % 126]
            if delta != 0:
                for i, coef in col:
                    W[i] += delta * coef
        if any(e != 0 for e in W[4:]):
            counts["outside"] += 1
            continue
        a, b, c, d = W[:4]
        if b * b != 3 * a * c or c * c != 3 * b * d or b * c != 9 * a * d:
            counts["noncube"] += 1
        else:
            counts["zero" if a == d == 0 else "cube"] += 1
            passed.append((u, v))
    print("code", j, "of", 126**2, dict(counts), "passing", passed[:30])
    return counts, passed


if __name__ == "__main__":
    for j in [5593770, 11184810]:
        counts, passed = test(j)
        assert counts == {"noncube": 1764, "outside": 14112} and not passed

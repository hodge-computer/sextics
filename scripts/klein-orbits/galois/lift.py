from verify import check, one, zero, t, L, new_cases, product, terms, F, weight, I
from itertools import combinations_with_replacement as mset
from flint import nmod_poly

Q = [(i, i + 3) for i in I]
R = [m for m in mset(range(6), 4) if weight(m) == 0]


def prod(*args):
    return tuple(sorted(sum(args, ())))


M = sorted(terms)


def pf(P, m):
    return sum(s * P[i] * P[j] * P[k] for s, (i, j, k) in terms[m])


def rem(P, q):
    S = {m: pf(P, m) - one * F.get(m, 0) for m in M}
    assert q[0] == 1
    r = {}
    for w in sorted(R, key=lambda w: -w.count(0)):
        r[w] = S[prod(Q[0], w)]
        for i in I:
            S[prod(Q[i], w)] -= q[i] * r[w]
    assert all(v == zero for v in S.values())
    return r


def residue(P, q, r):
    assert [int(x) for x in L.modulus().coeffs()] == [2, 0, 1, 4, 1, 0, 1]
    phi = nmod_poly([2, 0, 1, 4, 1, 0, 1], 25)
    lift = lambda v: nmod_poly(v.to_list(), 25)
    P0 = {k: lift(x) for k, x in P.items()}
    out = {m: pf(P0, m) - int(F.get(m, 0)) for m in M}
    for i, w in product(I, R):
        out[prod(Q[i], w)] -= lift(q[i]) * lift(r[w])
    vec = []
    for m in M:
        c = (out[m] % phi).coeffs()
        assert all(int(b) % 5 == 0 for b in c)
        vec.append(L([int(b) // 5 for b in c] or [0]))
    return vec


def jac(P, q, r):
    skip = {"A10", "A20", "B00", "B10", "B20", "E00", "E10", "E20"}
    J = []
    for m in M:
        v = {k: zero for k in P}
        for s, tup in terms[m]:
            for i in I:
                v[tup[i]] += s * P[tup[(i + 1) % 3]] * P[tup[(i + 2) % 3]]
        J.append(
            [v[k] for k in P if k not in skip]
            + [sum((q[i] for i in I if prod(Q[i], w) == m), zero) for w in R]
            + [sum((r[w] for w in R if prod(Q[i], w) == m), zero) for i in (1, 2)]
        )
    assert len(J) == 66 and len(J[0]) == 57
    return J


def cokernel(J):
    n = len(J)
    m = len(J[0])
    B = [row + [one if i == k else zero for k in range(n)] for i, row in enumerate(J)]
    r = 0
    for j in range(m):
        i = next((i for i in range(r, n) if B[i][j] != 0), None)
        if i is None:
            continue
        B[i], B[r] = B[r], B[i]
        u = one / B[r][j]
        B[r] = [x * u for x in B[r]]
        for k in range(r + 1, n):
            if B[k][j] != 0:
                B[k] = [x - y * B[k][j] for x, y in zip(B[k], B[r])]
        r += 1
    assert all(x == 0 for row in B[r:] for x in row[:m])
    return [row[m:] for row in B[r:]]


def tests(x):
    v, P, q = check(2, 0, (0, 63), x, True)
    rr = rem(P, q)
    J = jac(P, q, rr)
    V = residue(P, q, rr)
    C = cokernel(J)
    print("x", x, "Jac rank", 66 - len(C), "Coker", len(C), flush=True)
    assert len(C) == 9
    exps = []
    for j, m in enumerate(M):
        k = F.get(m, 0)
        if not k:
            continue
        a, b = (
            sum(m.count(i + d) * s for i, s in enumerate((1, 25, -5))) % 126
            for d in (0, 3)
        )
        if k % 5:
            assert (a, b) == (0, 0)
            continue

        exps.append((a, b, j, k // 5, min(m) < 3 <= max(m)))
    powers = [t ** (124 * i) for i in range(126)]
    # Project V_5 and the negative of the mixed pencil direction to two
    # linearly independent functionals annihilating the tangent image.
    projected = []
    for row in [C[0], C[7]]:
        assert all(sum((a * b for a, b in zip(row, col)), zero) == 0 for col in zip(*J))
        base = sum(x * v for x, v in zip(row, V))
        weights = [
            (a, b, row[j] * s, mixed) for a, b, j, s, mixed in exps if row[j] != 0
        ]
        weights = [
            (a, b, [z * (one - w) for w in powers], mixed, z)
            for a, b, z, mixed in weights
        ]
        data = []
        for u, v in product(range(126), repeat=2):
            X = base + sum(
                (vals[(a * u + b * v) % 126] for a, b, vals, m, z in weights), zero
            )
            Y = sum(
                (vals[(a * u + b * v) % 126] - z for a, b, vals, m, z in weights if m),
                zero,
            )
            data.append((X, Y))
        projected.append(data)
    assert len(projected[0]) == len(projected[1]) == 15876
    assert all(a != 0 and a * d - b * c != 0 for (a, b), (c, d) in zip(*projected))
    print(
        "No lift at five or for any parameter of positive valuation in all 15,876 diagonal scalings."
    )


if __name__ == "__main__":
    for x in new_cases:
        tests(x)

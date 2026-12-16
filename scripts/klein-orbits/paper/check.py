"""Arithmetic for the diagonal orbit. Run with assertions and python-flint 0.9.0.

Polynomials in the six coordinates are dictionaries keyed by sorted strings.
Coefficients are polynomials modulo 25 until reduce5 maps them to the field.
"""

from itertools import combinations, combinations_with_replacement, product
from flint import fmpz_mod_poly_ctx, fq_default_ctx, nmod_poly

if not __debug__:
    raise SystemExit("Enable assertions.")

modulus = [3, 0, 3, 0, 0, 0, 1]
K = fq_default_ctx(modulus=fmpz_mod_poly_ctx(5)(modulus), var="w")
w = K.gen()
zero, one = K.zero(), K.one()
zeta = -(w + 2) ** 124
for x, n, primes in [(w, 248, (2, 31)), (zeta, 126, (2, 3, 7))]:
    assert x**n == 1 and all(x ** (n // p) != 1 for p in primes)

# Compute the identity and its constant discrepancy over the unramified ring mod 25.
phi = nmod_poly(modulus, 25)
W = nmod_poly([0, 1], 25)
unit = W**0
V = "012345"


def mon(*parts):
    return "".join(sorted("".join(parts)))


def basis(d):
    return ["".join(m) for m in combinations_with_replacement(V, d)]


def add(f, g, factor=1):
    for m, a in g.items():
        c = f.get(m, 0) + factor * a
        if c == 0:
            f.pop(m, None)
        else:
            f[m] = c


def shift(f, m):
    return {mon(n, m): a for n, a in f.items()}


def reduce5(f):
    g = {m: K(list(map(int, (a % phi).coeffs()))) for m, a in f.items()}
    return {m: c for m, c in g.items() if c != 0}


# Each row is one upper triangular entry. Pairs of digits denote monomials.
table = {
    "01": {"01": 0, "24": 3, "33": 20},
    "02": {"02": 124, "13": 15, "55": 224},
    "03": {"14": 59, "25": 233},
    "04": {"04": 1, "22": 148, "35": 84},
    "05": {"05": 129, "12": 172, "44": 244},
    "12": {"05": 75, "12": 0, "44": 4},
    "13": {"02": 84, "13": 1, "55": 148},
    "14": {"14": 5, "25": 57},
    "15": {"00": 228, "15": 25, "34": 116},
    "23": {"11": 244, "23": 129, "45": 172},
    "24": {"01": 116, "24": 25, "33": 228},
    "25": {"14": 69, "25": 7},
    "34": {"00": 20, "15": 3, "34": 0},
    "35": {"04": 15, "22": 224, "35": 124},
    "45": {"11": 4, "23": 75, "45": 0},
}
M = {ij: {m: pow(W, e, phi) for m, e in row.items()} for ij, row in table.items()}
Q = {"03": unit, "14": pow(W, 8, phi), "25": pow(W, 208, phi)}


def pf(indices):
    if not indices:
        return {"": unit}
    f = {}
    for j in range(1, len(indices)):
        h = pf(indices[1:j] + indices[j + 1:])
        for m, a in M[indices[0] + indices[j]].items():
            add(f, shift(h, m), (-1) ** (j + 1) * a)
    return {m: a % phi for m, a in f.items() if a % phi != 0}


# F_t = Fbar - 5*B + t*P. All three forms have integer coefficients.
Fbar, B, P = {}, {}, {}
for X, Y in [("012", "345"), ("345", "012")]:
    B[mon(X, X)] = 1
    for i in range(3):
        a, b, c = X[i:] + X[:i]
        x, y, z = Y[i:] + Y[:i]
        Fbar[mon(a * 5, c)] = 1
        add(P, {mon(a * 4, z * 2): 1, mon(a * 3, c, x, y): 4,
                mon(a * 2, b * 2, x, z): -2, mon(a * 2, b, c, y * 2): -4})

D = pf(V)
add(D, Fbar, -unit)
R = {}
for m in sorted(basis(4), key=lambda m: -m.count("0")):
    a = D.get(mon(m, "03"), 0)
    if a != 0:
        R[m] = -a % phi
        add(D, shift(Q, m), R[m])
D = {m: a % phi for m, a in D.items() if a % phi != 0}
assert all(int(c) % 5 == 0 for a in D.values() for c in a.coeffs())
delta = {m: K([int(c) // 5 for c in a.coeffs()]) for m, a in D.items()}
q, r = reduce5(Q), reduce5(R)
assert len(r) == 17
h, l = q["14"], q["25"]
a, b = h**5 / l, h * l**4
s = (1 - a) / (b - 1)
assert (a, b, a + s**5 * (1 + s)) == (w**80, w**96, w**88)
assert len({a ** (5**i) for i in range(3)}) == 3
assert len({one, a, b}) == 3 and a**3 != 1
print("Pfaffian identity, smooth threefold and quadric invariants verified.")


def normal(f, rows):
    g = f.copy()
    for m, row in rows.items():
        if m in g:
            add(g, row, -g[m])
    return g


def echelon(forms):
    rows = {}
    for f in forms:
        g = normal(f, rows)
        if not g:
            continue
        m = min(g)
        g = {n: c / g[m] for n, c in g.items()}
        for row in rows.values():
            if m in row:
                add(row, g, -row[m])
        rows[m] = g
    return rows


def multiples(forms, d):
    return [shift(f, m) for f in forms for m in basis(d)]


def weight(m):
    return sum((1, 4, 2, -1, -4, -2)[int(i)] for i in m) % 7


def check_frobenius():
    """Relabel the rows after substituting (L^2 X, -L^2 Y), as in Section 8."""
    perm = dict(zip(V, "120453"))

    def relabel(f):
        return {mon(*(perm[i] for i in m)): (-1)**sum(i >= "3" for i in m) * x
                for m, x in f.items()}

    q5 = {m: x**5 for m, x in q.items()}
    assert relabel(q) == {m: -w**208 * x for m, x in q5.items()}
    shifts = {"14": w**233, "25": w**57, "03": w**7}
    for (i, j), row in M.items():
        a, b = perm[i], perm[j]
        target = mon(a, b)
        diff = {m: x**5 for m, x in reduce5(M[target]).items()}
        add(diff, relabel(reduce5(row)), -1 if a < b else 1)
        add(diff, q5, -shifts.get(target, zero))
        assert not diff
        for m, e in table[i+j].items():
            assert weight(m) == weight(i+j)
            assert e % 2 == sum(v >= "3" for v in m) % 2


check_frobenius()
cof = [reduce5(pf("".join(I))) for I in combinations(V, 4)]
quartics = echelon(cof + multiples([q], 2))
assert len(quartics) == 36
assert quartics["0000"]["0112"] == w**86
assert quartics["0000"]["1113"] == w**191
print("36 independent quartics and both stabilizer coefficients verified.")

cols = multiples(cof + [r], 2) + multiples([q], 4)
assert all(len(set(map(weight, f))) == 1 for f in cols)
blocks = [echelon(f for f in cols if weight(next(iter(f))) == i) for i in range(7)]
ranks = [len(A) for A in blocks]
print("Differential ranks", ranks)
assert ranks == [57] + [59] * 6
E = blocks[0]
free = [m for m in basis(6) if weight(m) == 0 and m not in E]
assert free == ["222244", "222334", "222555", "223333", "223445",
                "233345", "235555", "244455", "334455"]
assert all(weight(m) == 0 for m in set(delta) | set(B) | set(P))


def translate(f, u, v):
    exps = (u, 25 * u, -5 * u, v, 25 * v, -5 * v)
    return {m: c * zeta ** (sum(exps[int(i)] for i in m) % 126) for m, c in f.items()}


def project(f):
    g = normal(f, E)
    return g.get("222244", zero), g.get("222555", zero)


acc = one
for u, v in product(range(3), range(63)):
    d = delta.copy()
    add(d, translate(B, u, v))
    x, y = project(d)
    z, t = project(translate(P, u, v))
    acc *= x * t - y * z
assert acc == w**145
print("Product of 189 projected determinants =", acc, "= w^145.")


def check_smooth_member():
    """Verify the separate smooth-member assertion, using Singular 4.4.1."""
    import subprocess

    # Work with w = u^63 in Singular's built-in field. The degree-six relation
    # below identifies this copy of the field with the one used above.
    def polynomial(f):
        terms = []
        for m, a in f.items():
            coeff = "+".join(f"{int(c)}*u^{63*i}" for i, c in enumerate(a.to_list()) if c)
            terms.append(f"({coeff})*" + "*".join("abcdef"[int(i)] for i in m))
        return "+".join(terms)

    # Evaluate the five principal four-row Pfaffians of the restriction.
    H = {}
    for i, j in combinations("01234", 2):
        row = reduce5(M[i + j])
        add(row, reduce5(M[i + "5"]), int(j) + 1)
        add(row, reduce5(M[j + "5"]), -int(i) - 1)
        H[i + j] = row
    equations = [polynomial(q)]
    for a, b, c, d in combinations("01234", 4):
        f = {}
        for x, y, sign in [(a + b, c + d, 1), (a + c, b + d, -1), (a + d, b + c, 1)]:
            for m, coeff in H[x].items():
                add(f, shift(H[y], m), sign * coeff)
        equations.append(polynomial(f))

    code = f"""
ring S=(5^6,u),(a,b,c,d,e,f),dp;
print(u^378+3*u^126+3);
ideal C={','.join(equations)};
ideal G=std(C);
ideal J=minor(jacob(C),4,G);
print(hilb(std(C+J),2));
quit;
"""
    res = subprocess.run(["Singular", "-q", "--no-shell", "--no-rc"], input=code,
                         text=True, capture_output=True, check=True)
    assert res.stdout.split() == ["0", "1,6,20,50,100,166,241,320,400,480,410,286,160,60,11,0"], res
    print("Smooth member verified by the Jacobian ideal.")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smooth", action="store_true", help="also run the Singular check")
    if parser.parse_args().smooth:
        check_smooth_member()

"""Check all independent linear isometries of the two reduced ternary blocks."""

import os
from itertools import combinations_with_replacement, product
from pathlib import Path
import subprocess
import tempfile

from flint import fmpz_poly, nmod_poly

from check import (B as B0, Fbar, phi, unit, K, one, zero, w, zeta, delta, basis, P, add, shift,
                   echelon, normal, blocks, weight)

# Zech logarithms indexed from 0, -1 represents zero.
gen = w * zeta
n = 15624
log = {gen**i: i for i in range(n)}
assert len(log) == n and zero not in log
log[zero] = -1
I = tuple(tuple(one * (i == j) for j in range(3)) for i in range(3))
L = I[2:] + I[:2]


def transpose(A):
    return tuple(zip(*A))


def mm(A, B):
    columns = transpose(B)
    return tuple(tuple(sum((x * y for x, y in zip(a, b)), zero)
                       for b in columns) for a in A)


def inverse(A):
    # A^{[5]t} L A = L
    F = tuple(tuple(x**5 for x in row) for row in transpose(A))
    return mm(transpose(L), mm(F, L))


def diagonal(u):
    return tuple(tuple(x * zeta**(u * e) for x in row)
                 for row, e in zip(I, (1, 25, -5)))


xi = zeta**18
h = [xi**i - xi**(-i) for i in (1, 2, 4)]
h = tuple(x / sum(h) for x in h)
J = tuple(h[i:] + h[:i] for i in range(3))
T, D = diagonal(1), diagonal(18)
assert all(mm(inverse(A), A) == I for A in (L, T, J))


def closure(generators):
    group = [I]
    seen = {I}
    for A in group:
        for B in generators:
            R = mm(A, B)
            if R not in seen:
                seen.add(R)
                group.append(R)
    return group


small = closure([L, D, diagonal(21)])
large = closure([L, D, diagonal(21), J])
assert len(small) == 126 and len(large) == 1008

# A row scale in mu_42 determines the other two by the isometry equations.
stride = n // 42
scales = [tuple(gen**((-i * stride * e) % n) for e in (1, 25, -5))
          for i in range(42)]
assert set(scales) == {tuple(A[i][i] for i in range(3)) for A in small if A[0][0] != 0}


# Canonical representative under the 126 left monomials. For each cyclic
# row shift, minimize the first nonzero entry under the 42 possible scalars.
def key(A):
    return tuple(log[x] for row in A for x in row)


def canonical(A):
    def normalize(i):
        B = A[i:] + A[:i]
        j = next(log[x] for x in B[0] if x != 0)
        return tuple(tuple(x * f for x in row)
                     for row, f in zip(B, scales[j // stride]))
    return min(map(normalize, range(3)), key=key)


def all_cosets():
    reps = [canonical(I)]
    seen = set(reps)
    for A in reps:
        for B in (L, T, J):
            R = canonical(mm(A, B))
            if R not in seen:
                reps.append(R)
                seen.add(R)
    assert len(reps) == 18000 and len(reps) * len(small) == 2268000
    return reps


def double_cosets(reps):
    lifts = sorted(set(map(canonical, large)), key=key)
    assert len(lifts) == 8
    todo = set(reps)
    result = []
    for A in reps:
        if A not in todo:
            continue
        orbit = {canonical(mm(mm(g, A), diagonal(18 * j)))
                 for g, j in product(lifts, range(7))}
        assert orbit <= todo
        todo -= orbit
        result.append(A)
    assert not todo
    return result


def ternary(d):
    return ["".join(m) for m in combinations_with_replacement("012", d)]


def dual(m):
    return m.translate(str.maketrans("012", "345"))


def substitute(f, A, identity=one):
    result = {}
    for m, c in f.items():
        terms = {"": identity * c}
        for i in m:
            h = {}
            for j, a in enumerate(A[int(i)]):
                if a != 0:
                    add(h, shift(terms, str(j)), a)
            terms = h
        add(result, terms)
    return result


def check_involution():
    """Check the characteristic-zero identities in Z[x]/Phi_7(x)."""
    x = fmpz_poly([0, 1])
    modulus = fmpz_poly([1] * 7)
    row = [x**i - x**(7-i) for i in (1, 2, 4)]
    assert sum(row)**2 % modulus == -7
    assert sum(row[i]*row[i-1] for i in range(3)) % modulus == 0
    matrix = [row[i:] + row[:i] for i in range(3)]
    klein = {"0001": 1, "1112": 1, "0222": 1}
    result = substitute(klein, matrix, x**0)
    for m in ternary(4):
        assert result.get(m, x*0) % modulus == 49 * klein.get(m, 0)


# P_42 is the sum of six quartics times the corresponding Y monomials.
quads, quarts = ternary(2), ternary(4)
quartic = [{m[:4]: c for m, c in P.items() if m[3] < "3" and m[4:] == dual(j)}
           for j in quads]
assert sum(map(len, quartic)) == 12
pure = [{m: one} for m in basis(6) if m[-1] < "3" or m[0] >= "3"]
space = {m: r for rows in blocks for m, r in rows.items()}
big = echelon(list(space.values()) + pure)
assert len(big) == 449 and normal(delta, big) == {"222555": 3 * w**5 + w**3 + 3 * w}
tests = ["234445", "222334"]
assert [weight(m) for m in tests] == [1, 0]
assert all(m not in big for m in tests)
perms = [mm(diagonal(18 * i), R) for i in range(7) for R in (I, L, transpose(L))]
c = zeta**21


def write_input(out, left, right):
    """Serialize field addition, two test forms, monomial actions and block tensors."""
    def encode(values):
        print(*(log[x] for x in values), file=out)
    encode(one + gen**j for j in range(n))
    encode(c**(2 * k) for k in range(3))
    for t in tests:
        for side in (0, 1):
            def entry(i, j):
                m = j + dual(i) if side else i + dual(j)
                return normal({m: one}, big).get(t, zero)
            encode(entry(i, j) for i in quarts for j in quads)
    for R in perms:
        idx, scale = [], []
        for basis_d in (quads, quarts):
            for m in basis_d:
                (j, a), = substitute({m: one}, R).items()
                idx.append(basis_d.index(j))
                scale.append(a)
        assert sorted(idx[:6]) == list(range(6)) and sorted(idx[6:]) == list(range(15))
        print(*idx, file=out)
        encode(scale)
    print(len(left), len(right), file=out)
    tensors = [([{j: one} for j in quads], quads), (quartic, quarts)]
    for A in left + right:
        for forms, base in tensors:
            rows = [substitute(p, A) for p in forms]
            encode(f.get(m, zero) for f in rows for m in base)


def transformed_mixed(A, B):
    f = {}
    for side, (C, D0) in enumerate([(A, B), (B, A)]):
        for j, H in zip(quads, quartic):
            t = substitute(H, C)
            q = substitute({j: one}, D0)
            for (m, a), (l, b) in product(t.items(), q.items()):
                key0 = l + dual(m) if side else m + dual(l)
                f[key0] = f.get(key0, zero) + a * b
    return {m: a for m, a in f.items() if a != 0}


def direct_test(left, right, i, j, r, k):
    """Expand both sextics directly, using the power-basis lifts modulo 25."""
    A = left[i]
    B = mm(right[j], perms[r])
    B = tuple(tuple(c**k * a for a in row) for row in B)
    G = tuple(row + (zero,) * 3 for row in A) + tuple((zero,) * 3 + row for row in B)
    p = substitute(P, G)
    assert p == transformed_mixed(A, B)
    v = normal(p, big)
    assert all(s not in v for s in tests)
    H = tuple(tuple(nmod_poly(x.to_list(), 25) for x in row) for row in G)
    out = {m: unit * a for m, a in Fbar.items()}
    intact = Fbar.copy()
    add(intact, B0, -5)
    add(out, substitute(intact, H, unit), -1)
    out = {m: f % phi for m, f in out.items()}
    assert all(int(b) % 5 == 0 for f in out.values() for b in f.coeffs())
    d = delta.copy()
    add(d, {m: K([int(c) // 5 for c in a.coeffs()]) for m, a in out.items() if a != 0})
    assert len(echelon([normal(d, space), normal(p, space)])) == 2, (i, j, r, k)
    return set(v) <= {"222555"}


def main():
    check_involution()
    reps = all_cosets()
    left = double_cosets(reps)
    right = list(map(inverse, reps))
    assert len(left) == 324
    print("Coset counts", len(left), len(right), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "mixed"
        source = Path(__file__).with_name("mixed.cpp")
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        str(source), "-o", str(binary)], check=True)
        with tempfile.TemporaryFile(mode="w+") as data:
            write_input(data, left, right)
            data.seek(0)
            res = subprocess.run([str(binary)], stdin=data, stdout=subprocess.PIPE,
                                 text=True, check=True)
    *records, count = res.stdout.splitlines()
    assert count == "count 23910" and len(records) == len(set(records)) == 32
    assert len(left) * len(right) * len(perms) * 3 == 367416000
    print("367416000 pairs, 23910 first zeros, 32 simultaneous zeros.", flush=True)
    exceptional = sum(direct_test(left, right, *map(int, s.split())) for s in records)
    assert exceptional == 30
    print("30 dependent modulo the enlarged space. All 32 independent modulo im D.")


if __name__ == "__main__":
    main()

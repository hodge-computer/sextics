"""Enumerate the matching and verify the two sample prime classes.

Uses only Python's standard library. Run with assertions enabled.
"""

from itertools import product
from math import comb, factorial

if not __debug__:
    raise SystemExit("Enable assertions.")


def tuples(degree, parity, cap):
    return {a for a in product(range(cap+1), repeat=4)
            if sum(a) == degree and (a[2]+a[3]) % 2 == parity}


def opposite(pair, other):
    assert pair[0] != pair[1]
    return tuple(sorted(other, reverse=pair[0] < pair[1]))


def match(a):
    return opposite(a[:2], a[2:]) + opposite(a[2:], a[:2])


def reduce_at_fermat(indices, p):
    # Apply the normalized relation to one power at a time.
    coefficient = -1
    inv = pow(8, -1, p)
    out = []
    for d in indices:
        while d >= 7:
            coefficient = coefficient*(d-7)*inv % p
            if not coefficient:
                return None
            d -= 8
        out.append(d)
    return tuple(out)


low, high = tuples(8, 1, 6), tuples(16, 1, 6)
directions = tuples(8, 0, 8)
assert len(directions) == 85 and len(low) == len(high) == 72
assert {tuple(6-i for i in a) for a in low} == high
edges = {(a, b) for a in low for b in high if all(i <= j for i, j in zip(a, b))}
assert len(edges) == 2128
central = {a for a in low if max(a) <= 3}
assert len(central) == 16 and {match(a) for a in central} == central
for a in low:
    adjacent = {tuple(6-i for i in v) for u, v in edges if u == a}
    assert match(a) in adjacent and match(match(a)) == a
    assert adjacent & central and (a not in central or central <= adjacent)
print("Verified the matching and the 16 central vertices on 2128 edges.")

for prime in (17, 41, 23, 31):
    sign = 1 if prime % 8 == 1 else -1
    observed = set()
    for a, e in product(low | high, directions):
        value = reduce_at_fermat((i+prime*j for i, j in zip(a, e)), prime)
        shift = tuple(i+sign*j for i, j in zip(a, e))
        survives = all(0 <= i <= 6 for i in shift)
        assert value == (shift if survives else None)
        if value is not None:
            observed.add((a, value) if sign == 1 else (value, a))
    assert observed == edges
    print(f"p = {prime}, checked all 144 x 85 reductions and the full edge set.")


def derivative_numerator(q, k):
    """Coefficients at x^i y^(q-i) of P_(q,k) from the pole recurrence."""
    row = [1]
    for j in range(q):
        new = [0]*(j+2)
        for i, coefficient in enumerate(row):
            angle = k+2*i-j
            new[i+1] += (angle-2*j-1)*coefficient
            new[i] -= (angle+2*j+1)*coefficient
        row = new
    return row


for q in range(1, 21):
    # Check the cancellation and the leading coefficient by expansion
    # at fixed xy = 1 and x + y going to infinity.
    for k in range(q+1):
        P = derivative_numerator(q, k)
        R = P[:q-k+1]
        assert P == R+[0]*k and R == R[::-1]
        assert [0]*k+R == derivative_numerator(q, -k)
        assert R[0] == (-1)**q * factorial(q)*comb(q+k, q)
    # Check (s L - q)V = -N + s^q L^q N/q! in units of 1/q!.
    out = [factorial(q)]+[0]*q
    for j in range(q):
        out[j] -= (q-j)*factorial(q-1-j)
        out[j+1] += factorial(q-1-j)
    assert out == [0]*q+[1]
print("Checked the angular factorization and the truncation through pole parameter 20.")

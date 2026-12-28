#!/usr/bin/env python3
"""Check the three slope sums (§11.13) and derivative orders (§6.1) with SymPy."""

from collections import Counter
from itertools import product

import sympy as sp


def check_slopes():
    R, S, Z, L, M, alpha, gamma, s, lam = sp.symbols("R S Z L M alpha gamma s lam")
    delta = gamma - alpha*s**2
    p = delta*(R + s*S) + Z*s*(M - s*L)
    r = s*(M - s*L)/delta
    u = (gamma*L - alpha*s*M)/delta
    terms = alpha*R**2 + gamma*S**2 + Z*(L*R + M*S)
    correction = (alpha*s + gamma/s)*R*S + Z**2*r*u
    assert sp.cancel(p/delta * (alpha*R + gamma*S/s + Z*u) - terms - correction) == 0

    def angular(f):
        return 2*R*f.diff(R) - 2*S*f.diff(S)

    cubic = sp.Poly(p, s)
    root_product = -cubic.TC()/cubic.LC()
    root_sum = -cubic.nth(2)/cubic.LC()
    # Evaluate the logarithmic derivative only after differentiating in s.
    value = (p.diff(s)/p).subs({s: lam, gamma: alpha*lam**2})
    assert sp.cancel(angular(root_product)/root_product - 4) == 0
    assert sp.cancel(Z*(M - lam*L)*angular(value) + 4*alpha*(R - lam*S)) == 0
    assert sp.cancel(Z*R*S*angular(root_sum) + 4*Z*R**2 + 2*Z**2*L*R/alpha) == 0

    # Compare the weighted cubic with the one in triple-deck-k3.
    x, y, w, a, q, v, C, d = sp.symbols("x y p a q r C d")
    h = q*v/w**2
    instance = (1 - d**2)*(q**3 + d*v**3) + C*a*d*(x**2 - d*y**2)
    weighted = p.subs({R: q**6, S: w**6, Z: q*a, alpha: 1, gamma: h**6,
                       L: C*(q*y)**2, M: C*h**3*(q*x)**2, s: h**3*d})
    assert sp.cancel(weighted - h**6*q**3*instance) == 0


def check_orders():
    powers = (6, 6, 6, 4, 4)

    def monomials(offset, character):
        for e in product(*(range(d + offset) for d in powers)):
            weight = 2*sum(e[:3]) + 3*sum(e[3:])
            if weight % 12 == 0 and (2*e[2] + e[3] - e[4]) % 4 == character:
                yield e, weight // 12

    directions = [e for e, q in monomials(1, 0) if q == 1]
    frame = dict(monomials(-1, 2))
    assert len(directions) == 33 and Counter(frame.values()) == {1: 24, 2: 24}

    # Find shortest sums modulo the diagonal powers, allowing unreduced intermediates.
    distance = {(3, 0, 3, 0, 0): 0}
    for n in range(1, 4):
        frontier = [e for e, order in distance.items() if order == n - 1]
        for e, f in product(frontier, directions):
            target = tuple((i + j) % d for i, j, d in zip(e, f, powers))
            distance.setdefault(target, n)
    for e, q in frame.items():
        assert distance[e] == q - 1 + (e[0] < 3) + (e[2] < 3)
    assert Counter(distance[e] for e in frame) == {0: 1, 1: 15, 2: 30, 3: 2}


if __name__ == "__main__":
    check_slopes()
    check_orders()
    print("Verified the factorization, three slope sums, instance cubic and 48 derivative orders.")

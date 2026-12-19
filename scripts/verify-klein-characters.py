#!/usr/bin/env python3
"""Check the C7 x C2 Jacobian characters of an invariant sextic.

All arithmetic is integral.  The equivariant Koszul Hilbert series is

    product_i (1 - t^5 z^(-w_i) u^(p_i)) / (1 - t z^(w_i) u^(p_i)),

in Z[z,u]/(z^7-1,u^2-1), with w=(1,2,4,0,0,0), p=(0,0,0,1,1,1).
It applies whenever the six partial derivatives form a regular sequence,
in particular for every smooth invariant sextic in characteristic zero.

An independent check enumerates the monomial Jacobian basis at the smooth
characteristic-five split Klein member, whose Jacobian ideal is (Z_i^5).
The residue volume has C7 weight zero and odd Y parity, so odd numerator
classes in degrees 6, 12 and 18 give the tau-invariant Hodge summands.
"""

from itertools import product


WEIGHTS = (1, 2, 4, 0, 0, 0)
PARITIES = (0, 0, 0, 1, 1, 1)
SOCLE = 24
MAX_DEGREE = 30


def zero_series():
    return [[[0] * 7 for _ in range(2)] for _ in range(MAX_DEGREE + 1)]


def polynomial_series():
    """Characters of the polynomial ring, with unbounded exponents."""
    series = zero_series()
    series[0][0][0] = 1
    for weight, parity in zip(WEIGHTS, PARITIES):
        for degree in range(1, MAX_DEGREE + 1):
            for p in range(2):
                for w in range(7):
                    series[degree][p][w] += series[degree - 1][p ^ parity][
                        (w - weight) % 7
                    ]
    return series


def koszul_series():
    """Subtract the degree-five partials with their contragredient weights."""
    series = polynomial_series()
    for weight, parity in zip(WEIGHTS, PARITIES):
        for degree in range(MAX_DEGREE, 4, -1):
            for p in range(2):
                for w in range(7):
                    series[degree][p][w] -= series[degree - 5][p ^ parity][
                        (w + weight) % 7
                    ]
    return series


def monomial_series():
    """Count a basis independently in the characteristic-five specialization."""
    series = zero_series()
    for exponents in product(range(5), repeat=6):
        degree = sum(exponents)
        parity = sum(a * p for a, p in zip(exponents, PARITIES)) % 2
        weight = sum(a * w for a, w in zip(exponents, WEIGHTS)) % 7
        series[degree][parity][weight] += 1
    return series


def check_higgs():
    """Check Higgs ranks at the characteristic-five split Klein member.

    Its Jacobian ring has basis 0 <= a_i < 5. The pairing is coefficient
    extraction at the socle monomial (4,...,4). For each invariant degree-12
    monomial s, the two-step form B_s(a,b) is 1 exactly when a+b+s=(4,...,4).
    Thus every B_s is a partial permutation matrix. The equations
    P^t B_s = B_s P equate two entries of P or force an entry to zero;
    union-find computes their solution space over any field.
    """
    bases = {}
    for a in product(range(5), repeat=6):
        key = (sum(a), sum(a[3:]) % 2, sum(x * w for x, w in zip(a, WEIGHTS)) % 7)
        bases.setdefault(key, []).append(a)
    tangent = bases[6, 0, 0]
    degree12 = bases[12, 0, 0]

    def multiply(a, b):
        c = tuple(x + y for x, y in zip(a, b))
        return c if max(c) < 5 else None

    products = {c for a in tangent for b in tangent if (c := multiply(a, b)) is not None}
    assert products == set(degree12)
    for weight in range(1, 7):
        top = bases[6, 1, weight]
        middle = bases[12, 1, weight]
        image = {c for t in tangent for a in top if (c := multiply(t, a)) is not None}
        assert image == set(middle)
        assert all(any(multiply(t, m) for t in tangent) for m in middle)

    top = [a for weight in range(1, 7) for a in bases[6, 1, weight]]
    n = len(top)
    index = {a: i for i, a in enumerate(top)}
    zero = n * n
    parent = list(range(zero + 1))
    size = [1] * (zero + 1)

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def union(i, j):
        i, j = find(i), find(j)
        if i != j:
            if size[i] < size[j]:
                i, j = j, i
            parent[j] = i
            size[i] += size[j]

    for s in degree12:
        partner = [index.get(tuple(4 - x - y for x, y in zip(a, s))) for a in top]
        for i in range(n):
            for j in range(i + 1, n):
                left = partner[i] * n + j if partner[i] is not None else zero
                right = partner[j] * n + i if partner[j] is not None else zero
                union(left, right)

    assert n == 189
    assert len({find(i) for i in range(zero + 1)}) - 1 == 3
    assert all(find(i * n + j) == find(zero) for i in range(n) for j in range(n) if i != j)
    diagonal = {}
    for i, a in enumerate(top):
        weight = sum(x * w for x, w in zip(a, WEIGHTS)) % 7
        diagonal.setdefault(min(weight, 7 - weight), set()).add(find(i * n + i))
    assert all(len(component) == 1 for component in diagonal.values())
    assert len(set.union(*diagonal.values())) == 3
    assert find(zero) not in set.union(*diagonal.values())
    print("Higgs: tangent dimension 38; products span 111 invariant degree-12 directions.")
    print("All six characters: first-step rank 123; common second-step kernel zero.")
    print("Two-step self-adjoint space on all 189 top directions has dimension 3:")
    print("exactly the scalar matrices on the pairs {1,6}, {2,5}, {3,4}.")


def check_sections():
    """Check the auxiliary pencil and surface primitive character counts."""
    specifications = (
        ("Pencil invariant summand", (1, 1, 1, 1, 1), (5, 5, 5, 5, 5),
         (0, 0, 0, 1, 1), (1, 7, 13, 19),
         ((0, 1, 1, 0, 1, 0, 0), (17, 19, 19, 19, 19, 19, 19),
          (17, 19, 19, 19, 19, 19, 19), (0, 0, 0, 1, 0, 1, 1))),
        ("Weighted surface", (1, 1, 1, 2), (5, 5, 5, 2),
         (0, 0, 0, 0), (1, 7, 13),
         ((0, 1, 1, 0, 1, 0, 0), (6, 5, 5, 5, 5, 5, 5), (0, 0, 0, 1, 0, 1, 1))),
    )
    for label, degrees, bounds, parities, hodge_degrees, expected in specifications:
        # At the split characteristic-five member, the Jacobian ideals are
        # (X_i^5,Y_j^5) and (X_i^5,t^2), respectively. The pencil volume is
        # tau-even, so its invariant cohomology uses even numerator parity.
        rows = {d: [0] * 7 for d in hodge_degrees}
        for a in product(*(range(bound) for bound in bounds)):
            d = sum(x * e for x, e in zip(a, degrees))
            if d in rows and sum(x * p for x, p in zip(a, parities)) % 2 == 0:
                rows[d][sum(x * w for x, w in zip(a, WEIGHTS)) % 7] += 1
        assert tuple(tuple(rows[d]) for d in hodge_degrees) == expected
        pair = tuple(row[3] + row[4] for row in expected)
        full = tuple(sum(row[1:]) for row in expected)
        print(f"{label}: complex pair {pair}; full nontrivial rational sector {full}.")


def check_surface_sections():
    """Count motions minus two-forms on equivariant (6,e1,e2) surfaces.

    This is the expected Noether--Lefschetz dimension under transversality,
    not a proof of period-derivative rank or an exclusion of excess loci.
    """
    polynomial = polynomial_series()

    def quotient(degree, weight, parity, relations):
        total = 0
        for mask in range(1 << len(relations)):
            d, w, p, sign = degree, weight, parity, 1
            for i, (e, r, a) in enumerate(relations):
                if mask >> i & 1:
                    d, w, p, sign = d - e, w - r, p ^ a, -sign
            if d >= 0:
                total += sign * polynomial[d][p][w % 7]
        return total

    free_pair, free_rational, rational = [], [], []
    pair_exceptions = []
    for e1 in range(1, 6):
        for e2 in range(e1, 6):
            for r1, a1, r2, a2 in product(range(7), range(2), range(7), range(2)):
                if not polynomial[e1][a1][r1] or not polynomial[e2][a2][r2]:
                    continue
                if (e1, r1, a1) == (e2, r2, a2) and polynomial[e1][a1][r1] < 2:
                    continue
                relations = ((6, 0, 0), (e1, r1, a1), (e2, r2, a2))
                n1 = quotient(e1, r1, a1, relations)
                n2 = quotient(e2, r2, a2, relations)
                if min(n1, n2) < 0:
                    # These characters cannot give a regular sequence.
                    continue
                # Residue by F*h1*h2 shifts the numerator character by
                # -(r1+r2), and tau parity by 1+a1+a2.
                forms = [quotient(e1 + e2, r1 + r2 + k, 1 ^ a1 ^ a2, relations)
                         for k in range(1, 7)]
                pair_surplus = n1 + n2 - forms[2] - forms[3]
                rational_surplus = n1 + n2 - sum(forms)
                rational.append(rational_surplus)
                if min(n1, n2) > 0:
                    free_pair.append(pair_surplus)
                    free_rational.append(rational_surplus)
                if pair_surplus >= 2:
                    pair_exceptions.append((e1, r1, a1, n1, pair_surplus))
    assert max(free_pair) == 1
    assert max(free_rational) == max(rational) == -1
    assert len(pair_exceptions) == 8
    assert all(e1 == 1 and r1 in (1, 2) and a1 == n1 == 0 and surplus == 2
               for e1, r1, a1, n1, surplus in pair_exceptions)
    print("Surface sections, 1 <= e1 <= e2 <= 5: expected rational surplus <= -1.")
    print("For the real pair: surplus <= 1 if both equations move; the eight")
    print("surplus-2 cases freeze the first equation as X0 or X1.")


def main():
    series = koszul_series()
    assert series == monomial_series()
    assert all(n >= 0 for degree in series for parity in degree for n in parity)
    assert sum(n for degree in series for parity in degree for n in parity) == 5**6
    assert sum(series[SOCLE][0]) == series[SOCLE][0][0] == 1
    assert sum(series[SOCLE][1]) == 0
    assert all(n == 0 for degree in series[SOCLE + 1 :] for p in degree for n in p)
    for d in range(SOCLE + 1):
        for p in range(2):
            for w in range(7):
                assert series[d][p][w] == series[SOCLE - d][p][-w % 7]

    expected = {
        6: (19, 37, 37, 26, 37, 26, 26),
        12: (128, 123, 123, 123, 123, 123, 123),
        18: (19, 26, 26, 37, 26, 37, 37),
    }
    for d, row in expected.items():
        assert tuple(series[d][1]) == row
        print(f"R_{d}, odd numerators, weights 0..6: {row}")
    assert polynomial_series()[6][0][0] == 50
    assert series[6][0][0] == 38
    assert series[12][0][0] == 111
    invariant = tuple(series[d][1][0] for d in (6, 12, 18))
    nontrivial = tuple(sum(series[d][1][1:]) for d in (6, 12, 18))
    assert invariant == (19, 128, 19)
    assert nontrivial == (189, 738, 189)
    for w in (1, 2, 3):
        pair = tuple(series[d][1][w] + series[d][1][-w % 7] for d in (6, 12, 18))
        assert pair == (63, 246, 63)
    assert {a * 3 % 7 for a in range(1, 7)} == set(range(1, 7))
    print(f"Invariant rational sector (h31,h22,h13): {invariant}")
    print(f"Nontrivial rational C7-isotypic sector: {nontrivial}")
    print("Complex-conjugate pairs: (63,246,63); one nontrivial Q Galois orbit.")
    print("Koszul/monomial agreement, total dimension and socle duality passed.")
    check_higgs()
    check_sections()
    check_surface_sections()


if __name__ == "__main__":
    main()

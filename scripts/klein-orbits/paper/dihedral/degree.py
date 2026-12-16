"""Exact checks for Sections 6 and 7 of factored.tex.

The two bundle maps are checked over F_109. The positive first moment in
the degree estimate is computed over Q, with no floating point arithmetic.
Use python-flint 0.9.0 with assertions enabled.
"""

from itertools import combinations, combinations_with_replacement
from math import factorial, prod

from flint import fmpq, fmpq_poly, fmpz_mpoly_ctx, fmpz_poly, nmod_mat


def multiply(a, b):
    """Multiply coefficient lists, retaining their homogeneous lengths."""
    out = [0] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            out[j + k] += x * y
    return out


def check_splittings():
    prime = 109
    point = [[1, 1, 0, 1], [1, 0, 0, -1], [2, -1, 2, 1], [0, 1, 1, 0]]
    assert nmod_mat(point, prime).rank() == 4
    quadrics = [(i, j) for i, j in combinations_with_replacement(range(4), 2)
                if i // 2 == j // 2]
    lifts = [[1, 1, 0]] + [[0, 0, 0]] * 4 + [[1, 0, 0]]
    columns = []
    for (i, j), w in zip(quadrics, lifts, strict=True):
        c = multiply(point[i], point[j])
        left, right = c[:5], [0, 0, 0] + c[5:]
        for r, value in enumerate(w):
            left[r + 2] -= value
            right[r] += value
        assert [x + y for x, y in zip(left + [0, 0], [0, 0] + right)] == c
        columns.append((left, right))

    def on_sections(twist):
        matrix = nmod_mat(2 * (twist + 5), 6 * (twist + 1), prime)
        for j, column in enumerate(columns):
            for i, row in enumerate(column):
                for k, value in enumerate(row):
                    for r in range(twist + 1):
                        matrix[i * (twist + 5) + k + r, j * (twist + 1) + r] = value
        return matrix

    assert on_sections(1).rank() == 12
    kernel, dim = on_sections(2).nullspace()
    assert dim == 4
    cubics = list(combinations_with_replacement(range(4), 3))
    values = [multiply(multiply(point[i], point[j]), point[k]) for i, j, k in cubics]
    # The 16 columns of J are products of four kernel vectors by four variables.
    jac = [[[0] * 3 for _ in cubics] for _ in range(16)]
    for e, col in enumerate(jac):
        d, var = divmod(e, 4)
        for j, quad in enumerate(quadrics):
            row = cubics.index(tuple(sorted(quad + (var,))))
            for r in range(3):
                col[row][r] += int(kernel[3 * j + r, d])

    def pairing(k, col):
        terms = [multiply(p[k:], entry) for p, entry in zip(values, col)]
        return [sum(coeffs) % prime for coeffs in zip(*terms)]

    def dual_rank(r):
        # Twist r has 8-r additional rows from H^1(O(r-9)). Only r=7
        # is needed in the proof. Check r=6 as a second test.
        matrix = nmod_mat(16 * (r + 3), 20 * (r + 1) + 8 - r, prime)
        for e, col in enumerate(jac):
            assert not any(pairing(0, col))
            offset = e * (r + 3)
            for j, entry in enumerate(col):
                for b, value in enumerate(entry):
                    for a in range(r + 1):
                        matrix[offset + b + a, j * (r + 1) + a] = value
            for k in range(1, 9 - r):
                row = pairing(k, col)
                assert not any(row[2:])
                for a, value in enumerate(row[:2]):
                    matrix[offset + a, 20 * (r + 1) + k - 1] = value
        return matrix.rank()

    assert (dual_rank(6), dual_rank(7)) == (142, 160)
    print("On the line, ranks 12 and 160 mod 109. Twist-six cross-check 142.")


def vandermonde(entries):
    return prod(x - y for x, y in combinations(entries, 2))


def leading_coefficient():
    ring = fmpz_mpoly_ctx.get(tuple("abcdefg"))
    a, *z = ring.gens()
    gaps = [z[i] + z[i + 1] for i in (0, 2, 4)]
    lam = [sum(gaps[j:]) for j in range(3)]
    gamma = [lam[j] - z[2 * j] for j in range(3)] + [ring.constant(0)]
    polynomial = vandermonde([a + lam[0]] + lam) * vandermonde(gamma)
    assert len(polynomial) == 2236 and polynomial.total_degree() == 12
    terms = [(tuple(map(int, ex)), int(c) * prod(factorial(int(k)) for k in ex))
             for ex, c in polynomial.to_dict().items()]
    maxima = tuple(map(int, polynomial.degrees())) + (0,)  # Include K.
    rho = [2, 3, 3, 4, 4, 5, 5, 2, 1, 1, 1, 1, 1]
    sigma = [92, 224, 181, 313, 270, 402, 359, -80, -126, -126, -298, -341, -341]
    powers = [m + 19 for m in maxima] + [1] * 5
    assert powers == [22, 23, 26, 25, 26, 23, 22, 19, 1, 1, 1, 1, 1]
    factors = [fmpz_poly([r, s]) ** k for r, s, k in zip(rho, sigma, powers)]
    pos, neg = prod(factors[:7]), prod(factors[7:])
    degree = pos.degree() + neg.degree() - (13 + 12 + 18)
    assert (pos.degree(), neg.degree(), degree) == (167, 24, 148)

    def reversed_value(s):
        """Evaluate s^148 C(1/s) by replacing the first eight weights w by w-u."""
        weights = [r * s + c for r, c in zip(rho, sigma)]
        tables = [[fmpz_poly([w, -1]) ** (m - i) for i in range(m + 1)]
                  for m, w in zip(maxima, weights)]
        # The eighth input K has exponent zero in both Vandermondes.
        num = sum(c * prod(table[j] for table, j in zip(tables, ex))
                  for ex, c in terms)
        den = prod(fmpz_poly([w, -1]) ** (m + 1) for m, w in zip(maxima, weights))
        assert num.degree() == sum(maxima) - 12
        # Store den(0)^(i+1) times the coefficient of u^i in num/den.
        scaled = []
        for i in range(19):
            scaled.append(num[i] * den[0] ** i -
                          sum(den[j] * scaled[-j] * den[0] ** (j - 1)
                              for j in range(1, i + 1)))
        excess = prod(w ** (18 * m) for w, m in zip(weights, maxima))
        value, remainder = divmod(scaled[-1] * factorial(18), excess)
        assert not remainder
        return value

    # Newton interpolation on consecutive integers with one redundant evaluation.
    start = 400
    values = [reversed_value(s) for s in range(start, start + degree + 2)]
    answer, basis = fmpz_poly([]), fmpz_poly([1])
    for i in range(degree + 1):
        assert values[0] % factorial(i) == 0
        answer += basis * (values[0] // factorial(i))
        basis *= fmpz_poly([-start - i, 1])
        values = [b - a for a, b in zip(values, values[1:])]
    assert values == [0] and answer.degree() == degree
    numerator = fmpz_poly(answer.coeffs()[::-1])
    assert numerator.degree() == degree
    pos, neg, numerator = map(fmpq_poly, (pos, neg, numerator))
    gcd, inverse, _ = neg.xgcd(pos)
    assert gcd == 1
    u = (inverse * numerator) % pos
    v = (numerator - u * neg) // pos
    assert numerator == pos * v + u * neg and v.degree() < neg.degree()
    moment = (u[0] * pos[1] - u[1] * pos[0]) / pos[0] ** 2
    return fmpq(2 ** 44, 43 * 4 * factorial(18) * 12 ** 2) * moment


if __name__ == "__main__":
    check_splittings()
    estimate = leading_coefficient()
    assert 594614829828 < 100 * estimate < 594614829830
    weight = int(estimate) // 4 * 4
    assert weight == 5946148296
    cubic = weight + 16 + 2 * 6 * 864
    assert cubic == 5946158680 and 3 * cubic == 17838476040
    print("Exact estimate between 5946148298.28 and 5946148298.30.")
    print("Upper bounds for W and the two denominator degrees:", weight, cubic, 3 * cubic)

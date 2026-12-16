"""Evaluate the constant-term formula in Section 9 on exact controls.

Run with assertions and python-flint 0.9.0. The 'solve' routine uses
monomial columns of a supplied support. It raises ValueError if the
matrix system is inconsistent. 'solve_strict' uses Part III, Section 7.
The controls do not compute the large
denominator or expand the protected witness.
"""

import sys
from itertools import combinations_with_replacement
from math import prod

from flint import fmpq_mat, fmpq_mpoly_ctx

from klein_record import read_record

if not __debug__:
    raise SystemExit("Enable assertions.")

S = fmpq_mpoly_ctx.get(("X0", "X1", "X2", "Y0", "Y1", "Y2"))
variables = S.gens()


def monomial(exponents):
    return S.from_dict({exponents: 1})


def homogeneous(f, d):
    return all(sum(m) == d for m in f.to_dict())


def apply_matrix(F, D, N, B):
    return (sum(-D*g*F.derivative(i) + F*(D*g.derivative(i)-g*D.derivative(i))
                for i, g in enumerate(N)) - F*F*B)


def coefficient_column(cols, b):
    rows = sorted(set(b).union(*(set(col) for col in cols)))
    M = fmpq_mat([[col.get(m, 0) for col in cols] for m in rows])
    T = M.transpose()
    L, y = T*M, T*fmpq_mat([[b.get(m, 0)] for m in rows])

    # Remove the zero root from the characteristic polynomial of L.
    # On im(L) its remaining factor annihilates L and has nonzero constant.
    coeff = L.charpoly().coeffs()
    k = next(i for i, z in enumerate(coeff) if z)
    assert k == len(cols)-M.rank()
    out = fmpq_mat(len(cols), 1)
    for c in reversed(coeff[k+1:]):
        out = L*out + c*y
    out = (-1/coeff[k])*out
    return out, k


def strict_values(F, D, N):
    first = sum(g*F.derivative(i) for i, g in enumerate(N))
    second = sum(D*g.derivative(i)-g*D.derivative(i) for i, g in enumerate(N))
    return first, second


def solve_strict(F, A, D, support=None):
    """Use the two polynomial equations of factored.tex, with B=0.

    A support is a sequence of six sets of monomial exponents. The
    default uses all columns and is practical only for small degrees.
    """
    assert F and homogeneous(F, 6) and homogeneous(A, 6)
    assert D and D.gcd(F) == 1 and homogeneous(D, D.total_degree())
    d = int(D.total_degree())
    if support is None:
        basis = {tuple(t.count(i) for i in range(6))
                 for t in combinations_with_replacement(range(6), d+1)}
        support = [basis]*6
    assert len(support) == 6

    def row_coefficients(pair):
        return {(j, m): c for j, h in enumerate(pair) for m, c in h.to_dict().items()}

    cols, labels = [], []
    for i, indices in enumerate(support):
        for m in sorted(indices):
            assert sum(m) == d+1
            entry = [S.constant(0)]*6
            entry[i] = monomial(m)
            cols.append(row_coefficients(strict_values(F, D, entry)))
            labels.append((i, m))
    target = A*D, S.constant(0)
    out, k = coefficient_column(cols, row_coefficients(target))
    N = [S.constant(0)]*6
    for r, (i, m) in enumerate(labels):
        N[i] += monomial(m)*out[r, 0]
    if strict_values(F, D, N) != target:
        raise ValueError("Inconsistent strict support")
    assert apply_matrix(F, D, N, S.constant(0)) == -A*D**2
    unit = "column" if len(cols) == 1 else "columns"
    count = sum(map(len, N))
    term = "term" if count == 1 else "terms"
    print(f"Strict identity, {len(cols)} {unit}, kernel dimension {k}, "
          f"{count} numerator {term}, zero quotient.")
    return N



def solve(F, A, D, support):
    """Solve for the N_i and B with specified monomial supports over Q."""
    assert F and homogeneous(F, 6) and homogeneous(A, 6)
    assert D and D.gcd(F) == 1 and homogeneous(D, D.total_degree())
    d = int(D.total_degree())
    rhs = -D*D*A
    cols, labels = [], []
    assert len(support) == 7
    for i, indices in enumerate(support):
        for m in sorted(indices):
            assert sum(m) == (d+1 if i < 6 else 2*d-6)
            entry = [S.constant(0)]*7
            entry[i] = monomial(m)
            cols.append(apply_matrix(F, D, entry[:6], entry[6]).to_dict())
            labels.append((i, m))
    b = rhs.to_dict()
    out, k = coefficient_column(cols, b)
    solution = [S.constant(0)]*7
    for r, (i, m) in enumerate(labels):
        solution[i] += monomial(m)*out[r, 0]
    N, B = solution[:6], solution[6]
    if apply_matrix(F, D, N, B) != rhs:
        raise ValueError("Inconsistent support")
    print(f"Exact identity, {len(cols)} columns, kernel dimension {k}, "
          f"{sum(map(len, N))} numerator terms, {len(B)} quotient terms.")
    return N, B


if __name__ == "__main__":
    F, A = read_record(S, variables, sys.argv[1] if len(sys.argv) > 1 else None)
    X, Y = variables[:3], variables[3:]
    one = S.constant(1)
    linear = [set(m for g in variables for m in g.to_dict())]*6+[set()]
    print("Protected F_5 with the test numerator Y_1 times the X_0 derivative of F_5.")
    solve(F, Y[1]*F.derivative(0), one, linear)
    solve_strict(F, Y[1]*F.derivative(0), one)
    try:
        solve(F, A, one, linear)
    except ValueError as e:
        print(f"Protected F_5 and Q^3 with D=1 only. {e}.")
    else:
        raise AssertionError("Unexpected constant denominator")

    def pure(x):
        return sum(g**5*x[i-1] for i, g in enumerate(x))-5*prod(x)**2

    H = pure(X)
    split = H+pure(Y)
    assert S.from_dict({m: c for m, c in F.to_dict().items()
                        if sum(m[:3]) in (0, 6)}) == split
    print("Split member F_0 with the protected numerator Q^3, D=6H(X).")
    D = 6*H
    # The known particular field is Q^3 E_X / (6H(X)). Include radial
    # directions and multiples of F_0 to allow a nontrivial quotient.
    support = [set((v*A).to_dict()) | set((v*split).to_dict()) for v in variables]
    support.append(set(D.to_dict()))
    N, B = solve(split, A, D, support)
    solve_strict(split, A, D, support[:6])
    assert apply_matrix(split, D, [A*v for v in X]+[S.constant(0)]*3,
                        S.constant(0)) == -A*D**2

    # Appendix C on the split member. Here 6H(X) = -6H(Y) modulo F_0.
    # Its resultant along (1,1,0,0,0,0) is the sixth power of 6H(Y).
    # H*N has degree at most four along this direction, so no monic
    # remainder step is needed. Euler normalization switches the triples.
    h = 6*pure(Y)
    delta, bezout = h**6, -h**5
    assert D*bezout+split*6*h**5 == delta
    M = [bezout*A*v for v in X]+[S.constant(0)]*3
    L, rem = divmod(sum(g*split.derivative(i) for i, g in enumerate(M))-delta*A, split)
    assert not rem
    strict = [g-L*v/6 for g, v in zip(M, variables)]
    assert strict == [S.constant(0)]*3+[h**5*A*v for v in Y]
    assert sum(g*split.derivative(i) for i, g in enumerate(strict)) == delta*A
    assert sum(delta*g.derivative(i)-g*delta.derivative(i)
               for i, g in enumerate(strict)) == 0
    print("Strict conversion on F_0 verified, including both rational identities.")

    # Tests with the same F as the protected record and a known
    # nonzero quotient forced by omitting a monomial of a strict solution.
    print("Protected F_5 with test numerator -Y_2 times its X_0 derivative.")
    D = 5*X[0]**4*Y[2]
    # Add F e_0 to -D Y_2 e_0, cancelling the term 5 X_0^4 Y_2^2.
    test_A = -Y[2]*F.derivative(0)
    support = [set((F-D*Y[2]).to_dict())]+[set() for _ in range(5)]
    support.append(set(D.derivative(0).to_dict()))
    N, B = solve(F, test_A, D, support)
    assert B == -D.derivative(0)
    # A nonconstant denominator with a strict field also tests the
    # second block of the linear system and its cancellation of poles.
    solve_strict(F, test_A, D, [set((D*Y[2]).to_dict())]+[set() for _ in range(5)])
    print("Controls only. The protected tuple has not been expanded.")

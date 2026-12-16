"""Exact checks for the nonconstructive proof in algebraic.tex, Section 5.

No search for a denominator. Uses python-flint 0.9.0 and assertions.
"""

from itertools import product
from math import prod

from flint import fmpz_mat, fmpz_mpoly_ctx, nmod_mat

from forms import basis, columns, u, v, x, y


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j*entry*determinant([r[:j]+r[j+1:] for r in rows[1:]])
               for j, entry in enumerate(rows[0]) if entry)


def matrix(a, b, c, h, k):
    return [[a, 0, b, h], [0, a, -k, c], [-c, h, -a, 0], [-k, -b, 0, -a]]


def octic(a, b, c, h, k):
    return -a*a+b*c+h*k


def trace_test():
    Y = fmpz_mpoly_ctx.get(tuple("abchk")).gens()
    M = matrix(*Y)
    for i, row in enumerate(M):
        for j, col in enumerate(zip(*M)):
            assert sum(a*b for a, b in zip(row, col)) == -int(i == j)*octic(*Y)

    generators = [fmpz_mat(matrix(*(int(i == j) for i in range(5)))) for j in range(5)]
    for indices in product(range(5), repeat=5):
        M = prod((generators[i] for i in indices), start=generators[0]**2)
        inv = sum(j < i for k, i in enumerate(indices) for j in indices[k+1:])
        assert sum(M[i, i] for i in range(4)) == (-1)**inv*int(len(set(indices)) == 5)
    print("Checked the scalar square and all 3125 trace identities over the integers.")


def reductions():
    """The four reductions proving dominance over Q. No row reduction is required."""
    # The congruences used in reduce_term include v^5 = v*c - y*a.
    a, b, c, h = y**3*v, u**4, y**4+v**4, x**2
    assert v**5 == v*c-y*a

    def reduce_term(m):
        i, j, l, r = m
        sign = 1
        while j >= 4:
            sign, j, r = -sign, j-4, r+4
        if i >= 2 or l >= 4 or r >= 5 or (j >= 3 and r):
            return 0*x
        return sign*x**i*y**j*u**l*v**r

    def reduce_form(f):
        return sum(coeff*reduce_term(m) for m, coeff in f.to_dict().items())

    assert all(not reduce_form(g) for g in (a, b, c, h))
    k = u**2*v**4+y**2*u*v**3+x*y*u**3*v
    residues = [x*y*u**2*v**4, y**2*u**2*v**4, y**2*u**3*v**3, x*y*u**3*v**3]
    assert [reduce_form(k*m) for m in (x*y, y**2, u**2, v**2)] == residues
    octics = basis(8, 0)
    assert all(not (r := reduce_form(m)) or r in residues or -r in residues for m in octics)
    # Each generator in g has the same degree and sign as its exterior symbol.
    weights = [(4, 1), (4, 0), (4, 0), (6, 0), (2, 0)]

    def count(d, p):
        return len(basis(8-d, p)) if d <= 8 else 0

    cycles = sum(count(*w) for w in weights) - len(octics)
    pairs = sum(count(d+e, p ^ q) for j, (d, p) in enumerate(weights)
                for e, q in weights[:j])
    assert len(octics) == 85 and (cycles, pairs) == (19, 18)
    print("Four monomial reductions cover all 85 even octics. Cycles 19, boundary generators 18.")



def ranks():
    """Independent rank check at a second sample, including the combined map."""
    Y = [x**3*v, x**4+y**4+u**4+v**4, y**4-u**4+2*v**4,
         x*y+u*v, x**2*u**4+u*v**5]
    a, b, c, h, k = Y
    f = octic(*Y)
    assert h.gcd(b) == 1
    params = [(4, 1, -2*a), (4, 0, c), (4, 0, b), (2, 0, k), (6, 0, h)]
    P = columns(8, 0, [g*m for d, p, g in params for m in basis(d, p)])
    gradients = [[g.derivative(j) for j in range(4)] for g in Y]
    cof = [(-1)**i*determinant(gradients[:i]+gradients[i+1:]) for i in range(5)]
    R = columns(16, 1, [s*m for s, (d, p, _) in zip(cof, params) for m in basis(d, p)])
    J = columns(16, 1, [f.derivative(i)*m for i in range(4) for m in basis(9, int(i < 2))])
    assert (P.nrows(), P.ncols(), J.nrows(), J.ncols()) == (85, 104, 480, 440)
    block = fmpz_mat([row+[0]*440 for row in P.tolist()]
                    + [left+right for left, right in zip(R.tolist(), J.tolist())])
    assert block.nrows() == 565 and block.ncols() == 544
    for prime in (109, 127):
        vals = [nmod_mat(B, prime).rank() for B in (P, J, block)]
        assert vals == [85, 408, 494]
        # Independently restrict to the kernel, then work modulo J.
        K, dim = nmod_mat(P, prime).nullspace()
        Q, codim = nmod_mat(J, prime).transpose().nullspace()
        assert dim == 19 and codim == 72
        assert (Q.transpose()*nmod_mat(R, prime)*K).rank() == 1
        print(f"Modulo {prime}, ranks 85, 408, 494. Determinant on the kernel modulo J has rank 1.")


def deformation():
    # A general polynomial test of the deformation condition after imposing Uh+Vb=1.
    a, b, c, h, k, U, V, s = fmpz_mpoly_ctx.get(tuple("abchkUVs")).gens()
    Y = a, b, c, h, k
    Y_s = s*a, b, c+(s*s-1)*a*a*V, h, k+(s*s-1)*a*a*U
    assert octic(*Y_s)-octic(*Y) == (s*s-1)*a*a*(U*h+V*b-1)

    # Test the five-direction derivative and contraction, including mixed
    # derivatives with the time coordinate, on a sparse polynomial family.
    X, Y, Z, W, t, s = fmpz_mpoly_ctx.get(tuple("XYZWts")).gens()
    a, h, b = X+t*Y, Y+t*Z, 1-W*(Y+t*Z)
    c = Z*W+t
    k = X*Z+Y*W-t*W*W
    # Use Uh+Vb=1 with U=W,V=1. The five-direction identity also
    # holds when the original form depends on time.
    vec = [s*a, b, c+(s*s-1)*a*a, h, k+(s*s-1)*a*a*W]
    jac = [[g.derivative(i) for g in vec] for i in range(6)]
    det = determinant(jac[:5])
    fields = [determinant(jac[:j]+[jac[5]]+jac[j+1:5]) for j in range(5)]
    assert det and not det.subs({5: 0})
    assert det.derivative(5) == sum(m.derivative(i) for i, m in enumerate(fields))
    f = octic(*vec)
    assert not f.derivative(5)
    assert not sum(m*f.derivative(i) for i, m in enumerate(fields))
    print("Checked the deformation and polynomial controls for the two differential identities.")


if __name__ == "__main__":
    trace_test()
    reductions()
    ranks()
    deformation()

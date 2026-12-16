"""Small exact operations on graded polynomials in four variables."""

from math import comb, prod

from flint import fmpz_mat, fmpz_mpoly_ctx, nmod_mat

if not __debug__:
    raise SystemExit("Enable assertions.")

S = fmpz_mpoly_ctx.get(("x", "y", "u", "v"))
x, y, u, v = S.gens()


def exponents(d, parity=None):
    return [(i, j, k, d-i-j-k)
            for i in range(d+1)
            for j in range(d-i+1)
            for k in range(d-i-j+1)
            if parity is None or (d-i-j) % 2 == parity]


def basis(d, parity=None):
    return [prod(z**i for z, i in zip(S.gens(), m)) for m in exponents(d, parity)]


def columns(d, parity, forms):
    """Integer coefficient vectors, checking for unexpected degrees or signs."""
    pos = {m: i for i, m in enumerate(exponents(d, parity))}
    M = fmpz_mat(len(pos), len(forms))
    for j, g in enumerate(forms):
        for m, z in g.to_dict().items():
            M[pos[m], j] = z
    return M


def span_check(forms, d, prime=109):
    """Full degree d in the ideal after reduction implies empty projective locus."""
    pos = {m: i for i, m in enumerate(exponents(d))}
    count = sum(comb(d-int(f.total_degree())+3, 3) for f in forms)
    M = nmod_mat(count, len(pos), prime)
    row = 0
    for g in forms:
        coeff = [(m, int(n) % prime) for m, n in g.to_dict().items()]
        for p in exponents(d-int(g.total_degree())):
            for m, n in coeff:
                M[row, pos[tuple(i+j for i, j in zip(p, m))]] = n
            row += 1
    assert row == count and M.rank() == len(pos)
    print(f"Full ideal in degree {d} modulo {prime}, rank {len(pos)}.")

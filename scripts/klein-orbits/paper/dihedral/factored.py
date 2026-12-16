"""Check the curve, grid pairing and degree bound in factored.tex.

Requires python-flint 0.9.0 and assertions. The field used for rank
lower bounds is F_109. All polynomial degree counts use Python integers.
"""

from functools import cache
from itertools import combinations, product
from math import comb, prod

from flint import nmod_mat

from forms import basis, columns, exponents, span_check, u, v, x, y

prime = 109
X = x, y, u, v
q = sum(z*z for z in X)


def at_point(g):
    """Evaluate at (1,0,1,0)."""
    return sum(n for (i, j, k, l), n in g.to_dict().items() if not j and not l)


def sample(n, sign, k):
    return sum((((i+1)**2+k*i+k*k) % 17-8)*z for i, z in enumerate(basis(n, sign)))


def minors(forms):
    jac = [[f.derivative(i) for i in range(4)] for f in forms]
    out = []
    for cols in combinations(range(4), len(forms)):
        rows = [[row[j] for j in cols] for row in jac]
        a, b, *others = rows
        if others:
            c = others[0]
            out.append(sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3)))
        else:
            out.append(a[0]*b[1]-a[1]*b[0])
    return out


# The eight functional constraints in Section 2.
h0, b0, c0 = x*y+u*v, x*u*u, y*y*u
J = [h0*m for m in basis(2, 1)] + [b0*u, b0*v, c0*x, c0*y]
assert columns(4, 1, J).rank() == 8
indices = [(3, 0, 1, 0), (0, 3, 0, 1), (0, 1, 3, 0), (1, 0, 0, 3)]
assert all(all(not g[m] for m in indices) for g in J)

# A separate rational example attaining the ranks simultaneously.
h = sample(2, 0, 1)
h -= at_point(h)*x*x
a, b, c, k = sample(2, 0, 2), sample(3, 0, 3), sample(3, 1, 4), sample(4, 0, 5)
b -= at_point(b+c)*x**3
d = b+c
f = q*a*a + b*b - c*c + h*k
assert not at_point(d) and not at_point(h)
params = [(4, 0, h), (2, 0, 2*q*a), (3, 0, 2*b), (3, 1, -2*c), (2, 0, k)]
images = [g*m for n, par, g in params for m in basis(n, par)]
mat = columns(6, 0, images)
assert mat.rank() == 44 and columns(6, 0, images[:-6]).rank() == 40
ker, dim = mat.nullspace()
assert dim == 7
for j in range(dim):
    L = sum(ker[45+i, j]*m for i, m in enumerate(basis(2, 0)))
    if at_point(L):
        break
else:
    raise AssertionError("No vertical direction moving h at the point")
assert not sum(ker[i, j]*m for i, m in enumerate(images))
L = L/L.content()
ideal = [(2, 0, h), (4, 0, q*a), (3, 0, b), (3, 1, c)]
socle = [g*m for n, par, g in ideal for m in basis(8-n, 1-par)]
trace, dim = columns(8, 1, socle).transpose().nullspace()
assert dim == 1
pair = columns(8, 1, [L*m for m in basis(6, 1)]).transpose()*trace
assert pair.rank() == 1
print("Differential ranks 40 and 44, vertical motion and nonzero trace over Q.")

# Impose the two linear evaluations on the tangent space.
constraints = [[0]*51 for _ in range(2)]
for j, m in enumerate(basis(2, 0)):
    constraints[0][45+j] = int(at_point(m))
for j, m in enumerate(basis(3, 0)+basis(3, 1)):
    constraints[1][25+j] = int(at_point(m))
assert type(mat)(mat.tolist()+constraints).rank()-2 == 43
print("Fixed-point rank 43 over Q.")

# Cone checks for the regular sequence and the two transverse intersections.
span_check([h, q*a, b, c], 9)
span_check([h, d]+minors([h, d]), 9)
span_check([h, d, q]+minors([h, d, q]), 10)
span_check([f.derivative(i) for i in range(4)], 17)
span_check([f, q]+minors([f, q]), 18)
print("Verified both branch conditions and the smooth curve.")


# Compute the top functional by two independent methods. The first keeps
# just the degree-18 monomials with all exponents even, then divides by
# relations from rotations and the Fermat equation in the x variables.
rho = (1, 2, 4, 8)
fermat = sum(r*r*z**6 for r, z in zip(rho, X))


def doubled(m):
    return tuple(2*i for i in m)


def even_basis(n):
    return [prod(z**e for z, e in zip(X, doubled(m))) for m in exponents(n)]


relations = [fermat*g for g in even_basis(6)]
for i, j in combinations(range(4), 2):
    rotation = X[i]*fermat.derivative(j)-X[j]*fermat.derivative(i)
    relations.extend(X[i]*X[j]*rotation*g for g in even_basis(5))
pairs = [doubled(m) for m in exponents(9)]
pos = {m: i for i, m in enumerate(pairs)}
mat = nmod_mat(len(relations), len(pairs), prime)
for i, g in enumerate(relations):
    for e, z in g.to_dict().items():
        mat[i, pos[e]] = int(z)
ker, dim = mat.nullspace()
assert len(relations) == 420 and len(pairs) == 220 and dim == 1

# For the second method evaluate on the grid in the Y variables.
grid = {}
for point in product((-1, 0, 1), repeat=4):
    if any(point):
        value = sum(z*pow(r, -1, prime) for z, r in zip(point, rho)) % prime
        grid[point] = (-2)**point.count(0)*pow(value, -1, prime) % prime


def eval_grid(m):
    powers = tuple(k//2 for k in m)
    factor = prod(pow(r, k, prime) for r, k in zip(rho, powers))
    total = sum(w*prod(z**k for z, k in zip(point, powers))
                for point, w in grid.items())
    return total*pow(factor, -1, prime) % prime


ell = {m: eval_grid(m) for m in pairs}
grid_col = nmod_mat([[ell[m]] for m in pairs], prime)
assert grid_col.rank() == 1 and (mat*grid_col).rank() == 0
print("Rotation equations have rank 219 of 220, and the grid spans their kernel.")


@cache
def add(i, j):
    return tuple(k+l for k, l in zip(i, j))


def parity(m):
    return tuple(i % 2 for i in m)


# Independently solve the equations P^t H = H P. The twenty directions
# with all exponents even give four diagonal blocks. For i != j solve
# H_i P_ij = (P_ji)^t H_j in the two off-diagonal blocks at once.
all_odd = exponents(6, 1)
signs = sorted({parity(m) for m in all_odd})
blocks = {s: [m for m in all_odd if parity(m) == s and max(m[:2]) != 5]
          for s in signs}
assert len(blocks) == 4 and all(len(B) == 9 for B in blocks.values())


def entries(i, j, direction):
    return [[ell.get(add(add(m, n), direction), 0) for n in blocks[j]]
            for m in blocks[i]]


for i in signs:
    for j in signs:
        if i > j:
            continue
        rows = []
        for m in exponents(3):
            U = entries(i, i, doubled(m))
            V = entries(j, j, doubled(m))
            for r, s in product(range(9), repeat=2):
                if i == j and r >= s:
                    continue
                offset = 0 if i == j else 81
                row = [0]*(81+offset)
                for l in range(9):
                    row[9*l+s] += U[r][l]
                    row[offset+9*l+r] -= V[l][s]
                rows.append(row)
        assert nmod_mat(rows, prime).rank() == (80 if i == j else 162)
        if i != j:
            assert any(any(any(row) for row in entries(i, j, m))
                       for m in exponents(6, 0))
print("Higgs equations leave four scalar blocks, all connected by other directions.")

# Convolutions and degree estimates.
for n in range(10):
    a0 = b0 = 0
    for i in range(n+1):
        for j in range(n-i+1):
            l = n-i-j
            term = comb(i+22, 22)*comb(j+4, 4)*comb(l+14, 14)
            a0 += term
            b0 += (i+l)*term
    assert a0 == comb(n+42, 42) and 43*b0 == 38*n*a0
M = comb(22, 4)*2**18
m = 76*M//5
assert M == 1917583360 and m == 29147267072
assert 3*(4*m+12*M+10396) == 418800237012
print("Checked the degree arithmetic for the factored model.")

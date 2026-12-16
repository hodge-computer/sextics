"""Independent exact checks for the moving curve and the Fermat calculation.

Run with assertions enabled and python-flint 0.9.0. No data files are used.
The script uses u,v for y_0,y_1 of the paper. Degree-25 smoothness takes
about 150 MiB of working memory.
"""

from itertools import combinations
from math import comb

from forms import basis, columns, exponents, span_check, u, v, x, y


# An explicit point with the same h and a as in the proof.
h = x*y + u*v
a = x**3*v
b = x**4 + y**4 - u**4 + 2*v**4
c = x**4 + 3*y**4 + 2*u**4 + 4*v**4
k = sum(((i*i+3*i+5) % 13 - 6)*m for i, m in enumerate(basis(6, 0)))
f = -a*a + b*c + h*k
params = [(4, 1, -2*a), (4, 0, c), (4, 0, b), (6, 0, h), (2, 0, k)]
spans = [basis(d, p) for d, p, _ in params]
assert [len(B) for B in spans] == [16, 19, 19, 44, 6]
images = [g*m for B, (_, _, g) in zip(spans, params) for m in B]
jac = columns(8, 0, images)
fixed = columns(8, 0, images[:-6])
assert fixed.rank() == 81 and jac.rank() == jac.nrows() == 85
print("Differential ranks over Q with h fixed and free are 81 and 85.")

# Find an actual motion with dh=L nonzero modulo the equation h.
kernel, n = jac.nullspace()
assert n == 19
for j in range(n):
    L = sum(kernel[98+i, j]*q for i, q in enumerate(basis(2, 0)))
    if columns(2, 0, [h, L]).rank() == 2:
        break
else:
    raise AssertionError("No vertical motion")
assert sum(kernel[i, j]*g for i, g in enumerate(images)) == 0
L = L / L.content()
print("A vertical motion has dh proportional to", L)

# Evaluate at p_*=(1,0,1,0). The reduced presentation parameters impose
# no x*y in the three quartics, and b,h must vanish at the point.
def at_point(g):
    return sum(n for (i, j, k, l), n in g.to_dict().items() if not j and not l)


assert not at_point(h) and not at_point(b) and at_point(L)
reduced = []
for i, B in enumerate(spans):
    if i in (0, 1, 2):
        B = [m for m in B if (m % (x*y))]
    if i in (1, 4):
        pivot = next(m for m in B if at_point(m))
        B = [m-at_point(m)*pivot for m in B if m != pivot]
    reduced.append(B)
assert [len(B) for B in reduced] == [12, 12, 13, 44, 5]
images_pt = [g*m for B, (_, _, g) in zip(reduced, params) for m in B]
assert columns(8, 0, images_pt).rank() == 84
bound = 2**11*comb(23, 11)*comb(47, 4)
assert bound == 493902627778560
assert 3*(32*bound+21978) == 47414652266807694
print("Fixed-point rank 84 in the reduced presentation, degree arithmetic checked.")

# Test the trace directly, without evaluating a residue integral.
ideal = [(h, 2, 0), (a, 4, 1), (b, 4, 0), (c, 4, 0)]
socle = [g*m for g, d, p in ideal for m in basis(10-d, 1-p)]
trace, dim = columns(10, 1, socle).transpose().nullspace()
assert dim == 1
pair = columns(10, 1, [L*m for m in basis(8, 1)]).transpose()*trace
hit = next(i for i in range(pair.nrows()) if pair[i, 0])
print("An odd direction with nonzero trace is", basis(8, 1)[hit])

# Check the separate four-coefficient functional used in the paper.
indices = [(3, 0, 1, 0), (0, 3, 0, 1), (0, 1, 3, 0), (1, 0, 0, 3)]


def functional(g):
    return sum(g[m] for m in indices)


assert all(functional(g) == 0 for g in [a] + [h*m for m in basis(2, 1)])
assert [[functional(i*j) for i in [x*x, y*y, u*u, v*v]]
        for j in [x*u, y*v, y*u, x*v]] == [
            [int(i == j) for i in range(4)] for j in range(4)]

# No projective common zero of h,a,b,c. Smooth curve. Smooth branch.
span_check([h, a, b, c], 11)
minors = [h.derivative(i)*b.derivative(j)-b.derivative(i)*h.derivative(j)
          for i, j in combinations(range(4), 2)]
span_check([h, b] + minors, 11)
span_check([f.derivative(i) for i in range(4)], 25)
print("Verified regularity, curve smoothness and octic smoothness.")

# Higgs matrices have at most one nonzero in each row and column.
vertices = [m for m in exponents(8, 1) if max(m) <= 6]
adj = {m: [p for p in vertices if all(i+j <= 6 for i, j in zip(m, p))]
       for m in vertices}
assert len(vertices) == 72 and sum(map(len, adj.values())) == 2128
pairs = {(i, j) for i in vertices for j in vertices if i != j}
counts = [len(pairs)]
while pairs:
    pairs = {(i, j) for i, j in pairs
             if all((tuple(p+q-r for p, q, r in zip(w, i, j)), w) in pairs
                    for w in adj[i])}
    assert len(pairs) < counts[-1]
    counts.append(len(pairs))
assert counts == [5112, 8, 0]
component = {vertices[0]}
while True:
    new = component.union(*(adj[m] for m in component))
    if new == component:
        break
    component = new
assert component == set(vertices)
print("Fermat check passed, 5112 -> 8 -> 0 off diagonal, one component.")

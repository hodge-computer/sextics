"""Exact group and double-octic calculations over Q(zeta_56).

Run with assertions and python-flint 0.9.0. Pass the path to instance.rec
as the only argument when running outside the repository.
"""

import csv
import re
import sys
from itertools import permutations
from math import prod
from pathlib import Path

from flint import fmpq_mat, fmpq_mpoly_ctx

from klein_record import read_record

if not __debug__:
    raise SystemExit("Enable assertions.")

ring = fmpq_mpoly_ctx.get(tuple("ptaxrbyzuvwL"))
p, t, a, x, r, b, y, z, u, v, w, lam = ring.gens()
one = ring.constant(1)
zero = ring.constant(0)
phi = sum((-1)**i * p**(4*i) for i in range(7))  # Phi_56
xi, eps = p**8, p**7
ii = eps**2


def red(h):
    return h % phi


def replace(h, **changes):
    args = [changes.get(i, g) for i, g in zip("ptaxrbyzuvwL", ring.gens())]
    return red(h.compose(*args))


X, Y = [a, x, r], [b, y, z]


def K(A):
    return sum(h**3*A[(i+1) % 3] for i, h in enumerate(A))


def H(A):
    return sum(h**5*A[i-1] for i, h in enumerate(A)) - 5*prod(A)**2


def mixed(A, B):
    total = zero
    for i in range(3):
        j, k, l = A[i:] + A[:i]
        m, n, o = B[i:] + B[:i]
        total += j**4*o**2 + 4*j**3*l*m*n - 2*j**2*k**2*m*o - 4*j**2*k*l*n**2
    return total


def pencil(A, B):
    return red(H(A) + H(B) + t*(mixed(A, B) + mixed(B, A)))


def dot(A, B):
    return red(sum(h*k for h, k in zip(A, B)))


def mv(A, V):
    return [dot(row, V) for row in A]


def mm(A, B):
    return [[dot(row, col) for col in zip(*B)] for row in A]


def det(A):
    return red(sum(A[0][i]*(A[1][i-2]*A[2][i-1] - A[1][i-1]*A[2][i-2])
                   for i in range(3)))


# Check the Hessian formulas as well as the displayed polynomial.
L = [[K(X).derivative(i).derivative(j)/3 for j in (2, 3, 4)] for i in (2, 3, 4)]
adj = [[L[j-2][i-2]*L[j-1][i-1]-L[j-2][i-1]*L[j-1][i-2]
        for j in range(3)] for i in range(3)]
assert H(X) == -det(L)/2 and mixed(X, Y) == -dot(Y, mv(adj, Y))
F = pencil(X, Y)
Q = dot(X, Y)
here = Path(__file__).resolve().parent
target_f, target_a = read_record(ring, X+Y, sys.argv[1] if len(sys.argv) > 1 else None)
assert target_f == F.subs({"t": 5}) and target_a == Q**3
print("Matched F, q and A to the protected record.")

I = [[one*int(i == j) for i in range(3)] for j in range(3)]
h = [red(xi**i - xi**(7-i)) for i in (1, 2, 4)]
s = sum(h)
assert red(s*s) == -7
J = [[red(s*h[(i+j) % 3]/7) for i in range(3)] for j in range(3)]
D = [[red(q*xi**k) for q in row] for k, row in zip((1, 4, 2), I)]
Dinv = [[red(q*xi**(7-k)) for q in row] for k, row in zip((1, 4, 2), I)]
A = mm(mm(D, J), Dinv)
B = mm(mm(Dinv, J), D)
assert A == [list(row) for row in zip(*B)]
assert mm(A, A) == mm(B, B) == I
R = mm(A, B)
assert mm(J, J) == I and det(J) == det(D) == one
assert red(K(mv(J, X))) == red(K(mv(D, X))) == K(X)
assert sum(R[i][i] for i in range(3)) == one
assert mm(mm(R, R), mm(R, R)) == I
assert mm(A, list(zip(*B))) == I
assert pencil(mv(A, X), mv(B, Y)) == pencil(mv(A, Y), mv(B, X)) == F
assert dot(mv(A, Y), mv(B, X)) == Q == dot(mv(A, X), mv(B, Y))
assert pencil(X, [-k for k in Y]) == F
print("Verified the symmetries for indeterminate t.")


def project(eigen):
    V = I[0]
    out = V
    for j in (3, 2, 1):
        V = mv(R, V)
        out = [red(q + eigen**j*b) for q, b in zip(out, V)]
    assert mv(R, out) == [red(eigen*q) for q in out]
    return out


e0, ep = project(one), project(ii)
em = mv(A, ep)
U = list(zip(e0, ep, em))
V = mm(B, U)
V = [[row[0], red(eps**7*row[1]), red(eps*row[2])] for row in V]
assert det(U) and det(V)
X1, Y1 = mv(U, X), mv(V, Y)
assert mv(A, X1) == mv(U, [-a, r, x])
assert mv(B, Y1) == mv(V, [-b, z, y])
assert mv(A, Y1) == mv(U, [b, eps*y, eps**7*z])
assert mv(B, X1) == mv(V, [a, eps*x, eps**7*r])
# Quadratic invariants over the real cubic subfield.
T = mm(list(zip(*U)), V)
h0, c = dot(e0, e0), T[1][2]
assert T == [[-h0, zero, zero], [zero, zero, c], [zero, c, zero]]
assert h0 and c
phi_c = red(c*(eps+eps**7))
u0 = red(dot(X1, mv(B, X1))+h0*a*a)
v0 = red(dot(Y1, mv(A, Y1))+h0*b*b)
w0 = red(dot(X1, Y1)+h0*a*b)
m0 = red(-ii*(dot(mv(R, X1), Y1)+h0*a*b))
assert u0 == phi_c*x*r and v0 == phi_c*y*z
assert w0 == c*(x*z+r*y) and m0 == c*(x*z-r*y)
assert red(m0**2-w0**2+2*u0*v0) == zero
F1 = pencil(X1, Y1)


def split_weights(form):
    parts = {h: {} for h in (0, 4, -4)}
    for m, q in form.to_dict().items():
        parts[m[3]-m[4]+m[6]-m[7]][m] = q
    return tuple(ring.from_dict(parts[h]) for h in (0, 4, -4))


F0, plus, minus = split_weights(F1)
assert plus and minus


def inverse(h):
    # Q[p]/Phi_56 via the column basis 1,...,p^23.
    cols = [red(h*p**i) for i in range(24)]
    mul = fmpq_mat([[g[(i,)+(0,)*11] for i in range(24)] for g in cols])
    sol = mul.inv()
    ans = sum(sol[0, i]*p**i for i in range(24))
    assert red(h*ans) == 1
    return ans


ci, bi = inverse(c), inverse(phi_c)


def cubic(P):
    # These exponents represent all units modulo 56 that are +/-1 modulo 7.
    for k in (13, 15, 27, 29, 41, 43, 55):
        assert replace(P, p=red(p**k)) == P


def descend(P):
    """Rewrite an invariant of angular weight zero in a, b, u, v, w."""
    sums = [2*one, w]
    for _ in range(2, 7):
        sums.append(w*sums[-1]-u*v*sums[-2])
    out = zero
    for (i, j, a0, l, k, b0, n, o, *extra), q in P.to_dict().items():
        assert not any(extra) and l+n == k+o
        if l < k:
            continue
        factor = one if l == k else sums[l-k]
        out += q*p**i*t**j*a**a0*b**b0*u**k*v**n*factor
    assert replace(out, u=x*r, v=y*z, w=x*z+r*y) == P
    out = replace(out, u=bi*u, v=bi*v, w=ci*w)
    assert replace(out, u=u0, v=v0, w=w0) == P
    cubic(out)
    return out


E = descend(red(plus*minus))
C = red(descend(F0)**2 - 4*E)
assert C
cross = m0
Z = red(cross*(plus-minus))
assert replace(Z, a=b, b=a, x=eps*y, r=eps**7*z, y=eps*x, z=eps**7*r) == -Z
assert replace(Z, b=-b, y=-y, z=-z) == -Z
assert replace(Z, a=-a, b=-b, x=r, r=x, y=z, z=y) == Z
assert red(Z**2-cross**2*replace(C, u=u0, v=v0, w=w0)
           -cross**2*F1*(plus+minus-F0)) == zero


# Return a,b,u,v,w,Z to the original X,Y variables to check descent.
def inv3(M):
    d = inverse(det(M))
    ans = [[red(d*(M[j-2][i-2]*M[j-1][i-1]-M[j-2][i-1]*M[j-1][i-2]))
            for j in range(3)] for i in range(3)]
    assert mm(M, ans) == I
    return ans


inv = dict(zip("axrbyz", mv(inv3(U), X)+mv(inv3(V), Y)))
assert replace(F1, **inv) == F
for S in (a, b, u0, v0, w0, Z):
    cubic(replace(S, **inv))
print("Verified descent of the six coordinates to the real cubic field.")
print("Verified the first quadratic extension and the signs on its generator.")


def to_base(G, degree, sign=1):
    """After substitution a,b denote the sum and difference and u denotes U."""
    P = replace(G, a=(a+b)/2, b=(a-b)/2, u=(u+lam*a*b)/2, v=(u-lam*a*b)/2)
    coeff = {}
    for m, q in P.to_dict().items():
        assert m[2] % 2 == m[5] % 2 == 0
        assert all(m[i] == 0 for i in (3, 4, 6, 7, 9))
        n = list(m)
        n[2] //= 2
        n[5] //= 2
        assert n[2]+n[5]+n[8]+n[10] == degree and n[11] <= degree
        coeff[tuple(n)] = q
    out = ring.from_dict(coeff)
    assert replace(out, a=a**2, b=b**2) == P
    assert replace(out, a=b, b=a, w=-w) == sign*out
    return out


C6, E6 = to_base(C, 6), to_base(E, 6)
P3 = to_base(descend(F0), 3)
branch = red((w**2-u**2/2+lam**2*a*b/2)*C6)
cubic(branch)
assert replace(branch, a=b, b=a, w=-w) == branch
assert branch.subs({"t": 5}) and E6.subs({"t": 5})
print("Verified the invariant octic, including all lambda and t coefficients.")

# The optional rational model. The normalized A,B are -h0 times the old
# ones. Its parameter L satisfies lambda = -h0*L. In this block a,u,b,w
# are respectively p0,p1,p2,p3 of the normalized equation.
scale = inverse(-h0)
changes = dict(a=scale*(a+b)/2, b=scale*(a-b)/2, L=-h0*lam)
rational = replace(C6, **changes)
assert all(not m[0] for m in rational.to_dict())
D2 = w**2-u**2/2+lam**2*(a**2-b**2)/8
assert replace(branch, **changes) == D2*rational
with (here / "octic.csv").open(newline="") as f:
    rows = csv.reader(f)
    assert next(rows) == ["p0", "p1", "p2", "p3"] + [f"lambda{i}" for i in range(7)]
    terms = zero
    tex = (here / "dihedral.tex").read_text().splitlines()
    table = [re.findall(r"\$([^$]+)\$", line) for line in tex
             if re.match(r"^\$[0-6]{4}\$ & ", line)]
    assert len(table) == 42
    for row, tex_row in zip(rows, table, strict=True):
        i, j, k, l, *coeff = map(int, row)
        assert i+j+k+l == 6 and (k+l) % 2 == 0 and len(coeff) == 7
        assert tex_row[0] == "".join(row[:4])
        assert [0 if x == r"\cdot" else int(x) for x in tex_row[1:]] == coeff
        terms += a**i*u**j*b**k*w**l*sum(q*lam**m for m, q in enumerate(coeff))
assert len(terms) == 135 and terms == 65536*rational.subs({"t": 5})
assert 256*replace(P3, **changes).subs({"t": 5}) == (
    (8+60*lam-225*lam**2)*a**3 + (-200+220*lam-90*lam**2)*a*a*u
    + (-26-60*lam+225*lam**2)*a*b*b + 320*a*b*w + 540*a*u*u - 1600*a*w*w
    + (180-220*lam+90*lam**2)*u*b*b - 320*u*b*w + 520*u**3 - 640*u*w*w)
assert replace(w-h0*(a-b)/4, **changes) == w+b/4
print("Verified the rational cubic and all 135 nonzero sextic coefficients at five.")

# The companion uses mu=1/lambda. Every lambda power can be cleared
# after p1,p3 -> p1/mu,p3/mu by multiplication by mu^6.
assert all(m[8]+m[10]+m[11] <= 6 for m in rational.to_dict())

# Explicit projector in the original coordinates, and the substitution
# for the inverse-Jacobian proof.
Rinv = mm(R, mm(R, R))
proj = [[(j+k)/2 for j, k in zip(row, col)] for row, col in zip(R, Rinv)]
assert mm(proj, proj) == proj
assert mv(proj, X1) == [g*a for g in e0]
assert mv(proj, Y1) == [-g*b for g in e0]
assert dot(X1, mv(proj, X1)) == h0*a*a and dot(Y1, mv(proj, Y1)) == h0*b*b
assert dot(X1, mv(proj, Y1)) == -h0*a*b
assert dot(X1, Y1) == w0-h0*a*b


def determinant(rows):
    out = zero
    for perm in permutations(range(len(rows))):
        sign = (-1)**sum(i > j for k, i in enumerate(perm) for j in perm[k+1:])
        out += sign*prod(row[i] for row, i in zip(rows, perm))
    return red(out)


# Jacobian in the four angular coordinates.
cols = (3, 4, 6, 7)
assert determinant([[g.derivative(i) for i in cols] for g in (x, u0, v0, w0)]) == red(
    phi_c**2*x*m0)
assert red(sum(k*F1.derivative(i)*ring.gens()[i]
               for k, i in zip((1, -1, 1, -1), cols))) == 4*(plus-minus)

# Remaining factor, with the denominator of d lambda cleared.
cols = (2, 5, 8, 9, 10)
L0 = a*a-b*b
rows = [[L0*(u-v).derivative(i)-(u-v)*L0.derivative(i) for i in cols]]
rows += [[g.derivative(i) for i in cols] for g in
         (-2*h0*(a*a+b*b), u+v, -4*h0*a*b, w)]
J0 = determinant(rows)
assert J0 == red(32*h0**2*L0**2) or J0 == red(-32*h0**2*L0**2)
print("Verified both Jacobian factors, the angular derivative and the projector.")


def gradient(A):
    return [3*h**2*A[(i+1) % 3]+A[i-1]**3 for i, h in enumerate(A)]


# Check the first obstruction directly by the angular derivative. The
# three sextics are the ones used in the fixed-fiber pairing criterion.
def angular(G):
    return red(sum(k*G.derivative(i)*ring.gens()[i]
                   for k, i in zip((1, -1, 1, -1), (3, 4, 6, 7)))/4)


targets = (Q**3, Q*(K(X)+K(Y)), dot(gradient(X), gradient(Y)))
for index, target in enumerate(targets):
    H1 = replace(target, **dict(zip("axrbyz", X1+Y1)))
    assert replace(H1, a=b, b=a, x=eps*y, r=eps**7*z, y=eps*x, z=eps**7*r) == H1
    assert replace(H1, a=-a, b=-b, x=r, r=x, y=z, z=y) == H1
    assert replace(H1, b=-b, y=-y, z=-z) == -H1
    H0, hp, hm = split_weights(H1)
    numerator = red(F0*H0-2*(hp*minus+hm*plus))
    assert red(angular(H1)*(plus-minus)-H1*(plus+minus)) == red(numerator-H0*F1)
    small = to_base(descend(numerator), 6, -1)
    assert small.subs({"t": 5})
    if index == 0:
        assert small == red(P3*(w-h0*(a-b)/4)**3)
    normalized = replace(small, **changes)
    assert all(not m[0] for m in normalized.to_dict())
print("Verified the first-order cancellation and rational descent for all three sextics.")

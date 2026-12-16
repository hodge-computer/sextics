"""Verify the short proof's one determinant identity over the real cubic.

Requires python-flint 0.9.0 and assertions. Pass the path to instance.rec
as the only argument outside the repository. No coefficient tables or
eigenbasis are used.
"""

from functools import cache
import sys

from flint import fmpq_mpoly_ctx

from klein_record import read_record

if not __debug__:
    raise SystemExit("Enable assertions.")

R = fmpq_mpoly_ctx.get(tuple("habcdef"))
h, *z = R.gens()
X, Y = z[:3], z[3:]
F, A = read_record(R, z, sys.argv[1] if len(sys.argv) > 1 else None)
phi = h**3+h**2-2*h-1
one = R.constant(1)


def red(g):
    return g % phi


def mul(a, b):
    return red(a*b)


def power(a, n):
    return one if n == 0 else mul(a, power(a, n-1))


def symmetric(a, b, c, d, e, f):
    return ((a, b, c), (b, d, e), (c, e, f))


# The matrices below are 14 times the matrices of the paper.
P = symmetric(h*h+3*h+4, 2*h*h-h-6, -3*h*h-2*h+2,
              -3*h*h-2*h+9, h*h+3*h-3, 2*h*h-h+1)
B = symmetric(5*h*h+h-8, 3*h*h+2*h-2, -h*h-3*h+3,
              -h*h+4*h+3, -2*h*h+h+6, -4*h*h-5*h+5)


def bilinear(M, x, y):
    return sum(xi*yj*M[i][j] for i, xi in enumerate(x)
               for j, yj in enumerate(y))/14


a, b, c = bilinear(P, X, X), bilinear(P, Y, Y), bilinear(P, X, Y)
u, v = bilinear(B, X, X), bilinear(B, Y, Y)
Q = sum(x*y for x, y in zip(X, Y))
L, V = b-a, u-v
p = [-2*(a+b), u+v, 4*c, Q-c]
assert not red(a*b-c*c)
assert not red(p[0]**2-p[2]**2-4*L**2)
assert p[3]+p[2]/4 == Q and Q**3 == A

# Branch formulas. Write t,w for the paper's u,v. As r=4L^2 and
# lambda=V/L we only need L*kappa, L*c_1 and L*b_2.
x, y, t, w = p
K = 7*(3*V+5*L)
a2 = red(20*y*t+(5*x-2*y)*w)
C = red(20*V*t-(19*V+5*L)*w)
D = red(20*V*(x*y+8*t*w)+(20*L+68*V)*y*y-320*(L+V)*w*w-4*K*V*V)
d2 = red(w*w-y*y/2+V*V/2)
Ec = red(7*(4*D*D+256*d2*(4*K*w*C-a2*a2)))
Pc = red(8*x**3-200*x*x*y+540*x*y*y+520*y**3-26*x*t*t+320*x*t*w
         -1600*x*w*w+180*y*t*t-320*y*t*w-640*y*w*w
         +4*V*(L*(60*x+220*y)-V*(225*x+90*y)))
for g, deg, sign in ((d2, 4, 0), (Pc, 6, 0), (Ec, 12, 0), (Q, 2, 1)):
    assert g and all(sum(m[1:]) == deg and sum(m[4:]) % 2 == sign
                     for m in g.to_dict())
print("Checked the quadratic coordinates and the small equation's degrees and signs.")


# The second row is L^2 times the derivative of V/L.
rows = [[F.derivative(i) for i in range(1, 7)]]
rows.append([red(L*V.derivative(i)-V*L.derivative(i)) for i in range(1, 7)])
rows.extend([[g.derivative(i) for i in range(1, 7)] for g in p])


@cache
def minor(columns):
    if not columns:
        return one
    row = rows[6-len(columns)]
    return sum((-1)**i*mul(row[j], minor(columns[:i]+columns[i+1:]))
               for i, j in enumerate(columns))


J = minor(tuple(range(6)))
assert J % F
point = dict(zip("abcdef", (0, 0, 1, 0, 0, 2)))
assert not F.subs(point)
assert 14*L.subs(point) == 3*(2*h*h-h+1)
assert J.subs(point) == 648*(1+h-2*h*h)
rhs = mul(d2, red((256*F-Pc)**2+Ec))
assert mul(J, J) == mul(power(L, 4), rhs)
print("Verified the squared determinant identity. The cleared determinant is nonzero modulo F.")

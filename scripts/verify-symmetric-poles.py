"""Finite fibers of the 34-sheet field in symmetric-sextic-residual.

Run with Python 3 and SymPy 1.14. All inversions in a sheet algebra are
checked for units. The eliminations only find candidates. Substitution and
Jacobian tests verify the points independently.
"""
from itertools import permutations

import sympy as sp
from sympy.polys.agca.extensions import FiniteExtension

if not __debug__:
    raise RuntimeError("Run without -O")

P = 1009


def cubic(s, q, t, w, u, v):
    """243 times H_cub in SheetCalculus."""
    return ((-4*(s - 3*q)**3*u - 4*(t - 3*w)**3*v
             + 143*(s**3 + t**3) - 828*(s*s*q + t*t*w)
             + 1404*(s*q*q + t*w*w) - 594*(q**3 + w**3)
             + (1215*(q*q*w + 2*q*w*w))/7)*u*v
            - 25*s*(5*s - 9*q)**2*v - 25*t*(5*t - 9*w)**2*u)


def directional(s, q, t, one, u, v, e0):
    """Eliminate the first direction, then compute the binary resultant.

    Return its numerator and denominator separately, along with the
    coefficients needed to recover the direction by back substitution.
    """
    def terms(a, b, c):
        plus = cubic(s+a, q+b, t+c, one, u, v)
        minus = cubic(s-a, q-b, t-c, one, u, v)
        top = cubic(a, b, c, 0*u, u, v)
        return ((plus-minus)/2 - top, (plus+minus)/2 - e0, top)

    # The direction is (-ft-fb*b, fa*b, fa).
    fa, fb, ft = [terms(*d)[0] for d in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    _, q0, c0 = terms(-ft, 0, fa)
    _, qp, cp = terms(-ft-fb, fa, fa)
    _, qm, cm = terms(-ft+fb, -fa, fa)
    _, q2, c3 = terms(-fb, fa, 0)
    q1, c1, c2 = (qp-qm)/2, (cp-cm)/2-c3, (cp+cm)/2-c0
    r0 = q2**2*c0 - q0*(q2*c2-q1*c3)
    r1 = q2**2*c1 - q2*q0*c3 - q1*(q2*c2-q1*c3)
    num = q2*r0**2 - q1*r0*r1 + q0*r1**2
    den = q2**2 * fa**6 * u**2 * v**5
    return num, den, fa, fb, ft, q2, r0, r1


def find_lines(t):
    """Eliminate a by E1, then b by a quadratic and a cubic, then V by E0."""
    _, u, v = sp.ring("U,V", sp.QQ)
    s, q, t, one = (0*u + n for n in (2, 3, t, 1))
    e0 = cubic(s, q, t, one, u, v)

    num, den, fa, fb, ft, q2, r0, r1 = directional(s, q, t, one, u, v, e0)
    res = num.exquo(den)
    x, y = sp.symbols("x y")
    raw = sp.Poly(sp.resultant(e0.as_expr(x, y), res.as_expr(x, y), y), x)
    raw = raw.exquo(sp.Poly(x**11, x)).clear_denoms(convert=True)[1]
    modulus = raw.set_modulus(P).monic()
    assert modulus.degree() == 34 and modulus.is_sqf
    ring = FiniteExtension(modulus)
    U = ring.generator

    def coeffs(f):
        row = [ring.zero]*(f.degree(v)+1)
        for (j, k), n in f.items():
            row[k] += U**j * int(n.numerator) / int(n.denominator)
        return row

    # Reduce the resultant modulo the quadratic e0 in V.
    c, d, e = coeffs(e0)
    g, h = -d * inverse(e), -c * inverse(e)
    b0 = b1 = ring.zero
    for n in reversed(coeffs(res)):
        b0, b1 = n + b1*h, b0 + b1*g
    V = -b0 * inverse(b1)

    def value(f):
        return sum(a*V**k for k, a in enumerate(coeffs(f)))

    for f in (U, V, U-1, V-1, value(fa), value(fb), value(q2)):
        inverse(f)
    b = -value(r0)*inverse(value(r1))
    a = (-value(ft) - value(fb)*b)*inverse(value(fa))
    return ring, a, b, U, V


def inverse(f):
    g = f.inverse()
    assert f*g == f**0
    return g


def determinant(rows):
    result = 0
    for p in permutations(range(len(rows))):
        term = 1
        for i, j in enumerate(p):
            term *= rows[i][j] * (-1)**sum(k > j for k in p[:i])
        result += term
    return result


def partial(point, i):
    # Central differences exact through degree three.
    def shift(n):
        args = list(point)
        args[i] += n
        return cubic(*args)

    return (8*(shift(1)-shift(-1)) - shift(2)+shift(-2))/12


def check_line(s, q, t, a, b, u, v):
    rows = []
    for j in range(4):
        point = (s+j*a, q+j*b, t+j, u**0, u, v)
        assert cubic(*point) == 0*u
        ds, dq, du, dv = (partial(point, i) for i in (0, 1, 4, 5))
        rows.append([j*ds, j*dq, du, dv])
    inverse(determinant(rows))  # Evaluation at 0,1,2,3 replaces coefficient rows.


def check_weight(K, S, Q, T, a, b, U, V):
    """Check the scalar left after setting G=0, using numM and the four weights."""
    r, s = S-a*T, Q-b*T

    def grad(x, y, w):
        return [partial((x, y, T, w, U, V), i)/243 for i in (0, 1)]

    p2, p0 = grad(a, b, 0), grad(r, s, 1)
    p1 = [x-y-z for x, y, z in zip(grad(r+a, s+b, 1), p2, p0)]
    d20, d10, d21 = (determinant(pair) for pair in ((p2, p0), (p1, p0), (p2, p1)))
    inverse(d20**2-d21*d10)
    m2 = [a*a, a*b, b*b, a, 0, b, 0, 1, 0, 0]
    m1 = [2*a*r, a*s+b*r, 2*b*s, r, a, s, b, 0, 1, 0]
    m0 = [r*r, r*s, s*s, 0, r, 0, s, 0, 0, 1]
    m = [(i*d10 - j*d20 + k*d21)/16 for i, j, k in zip(m2, m1, m0)]
    au = (-K(19708)/1257375*(5*m[0]-9*m[1]) + K(1472)/1257375*(5*m[1]-9*m[2])
          - K(16)/729*(5*m[3]-9*m[5]) + K(188)/2025*(5*m[4]-9*m[6]))
    av = (-K(892)/3645*(5*m[3]-9*m[4]) + K(40)/81*(5*m[5]-9*m[6])
          - K(112)/2395*(5*m[7]-9*m[8]) + K(392)/11975*(5*m[8]-9*m[9]))
    ay = (-K(100)/243*(25*m[3]-45*m[4]-45*m[5]+81*m[6])
          + V*(-K(907876)/33949125*(5*m[0]-9*m[1]) + K(2258324)/33949125*(5*m[1]-9*m[2])
               + K(8)/243*(5*m[3]-9*m[5]) - K(64)/675*(5*m[4]-9*m[6]))
          + U*V*(-K(123236)/24249375*(m[0]+K(2790)/77*m[6]+28*m[8]-K(5904)/77*m[9])
                 + K(492944)/33949125*(m[1]+K(927)/77*m[6]+K(49)/5*m[8]-K(21159)/770*m[9])))
    ax = U*(-K(8)/405*(5*m[3]-9*m[4]) - K(476)/7185*(5*m[7]-9*m[8])
            + K(6916)/35925*(5*m[8]-9*m[9]))
    inverse((U-1)*ay + (V-1)*ax - 9*V*au - 9*U*av)


def base(s, q, t):
    return (-2*s**3+6*s*s*q-3*s*q*q-2*q**3-2*t**3+6*t*t-3*t-2
          + (5*q*q+10*q)*pow(7, -1, P)) % P


def fiber(t):
    K, a, b, U, V = find_lines(t)
    check_line(K(2), K(3), K(t), a, b, U, V)
    check_weight(K, K(2), K(3), K(t), a, b, U, V)

    # Characteristic polynomial of multiplication by the slope.
    slope = (V-1)*inverse(U-1)
    rows = []
    for j in range(34):
        co = [int(c) for c in (slope*U**j).rep.to_list()]
        rows.append(co[::-1] + [0]*(34-len(co)))
    h = sp.Symbol("h")
    poly = sp.Poly(sp.Matrix(rows).charpoly(h).as_expr(), h, modulus=P)
    assert poly.degree() == 34 and poly.is_sqf

    # Evaluate the binary slope polynomial at (-DX, DY) using x^2=f(y).
    R, y = sp.ring("y", sp.GF(P))
    s, q = 2, 3
    h0 = base(s, q, t)
    assert h0
    f = -(3*t*y*y+h0)*pow(3*s, -1, P)
    r = -s+2*q
    dx0 = s*q*q-4*q**3-4*s*s*r-27*s*(r*r+f)+18*s*q*r
    dx1 = -4*s*s-54*s*r+18*s*q
    z = y-t+2
    dy = t-4-4*t*t*z-27*t*z*z+18*t*z
    even = odd = R.zero
    for j, n in enumerate(poly.all_coeffs()):
        even, odd = -dx0*even-dx1*f*odd+int(n)*dy**j, -dx0*odd-dx1*even
    norm = even**2-f*odd**2
    assert norm.degree() == 136 and norm.gcd(norm.diff(y)) == 1
    assert norm.gcd(dy*f) == 1
    return sorted(g.degree() for g, _ in norm.factor_list()[1])


def check_lifts():
    """Check five simple points and their ordered projective fibers."""
    s, q = 2, 3
    x, y, z, a, b, u, v, h = sp.symbols("x y z a b u v h")

    def regular(equations, variables, values):
        pt = dict(zip(variables, values))
        assert all(int(f.subs(pt)) % P == 0 for f in equations)
        assert sp.Matrix(equations).jacobian(variables).subs(pt).det() % P != 0

    def disc(s, q, r):
        e = r-s+2*q
        return s*q*q - 4*q**3 - 4*s*s*e - 27*s*e**2 + 18*s*q*e

    def cycle(s, q, r):
        f = sp.Poly(s*z**3-s*z**2+q*z-(r-s+2*q), z, modulus=P)
        assert f.degree() == 3 and f.is_sqf
        return max(g.degree() for g, _ in f.factor_list()[1])

    points = [
        # T, x, y, a, b, U, V, types on roots and relative sign
        (135, 88, 344, 406, 336, 443, 740, (1, 1, 1)),
        (112, 679, 787, 680, 615, 440, 765, (2, 1, 1)),
        (100, 540, 601, 214, 548, 619, 728, (1, 2, 1)),
        (41, 50, 265, 129, 554, 132, 544, (3, 3, 1)),
        (19, 316, 88, 137, 871, 881, 916, (3, 2, -1)),
    ]
    for t, X, Y, A, B, U, V, expected in points:
        assert U not in (0, 1) and V not in (0, 1)
        line = sp.Poly(7*cubic(s+h*a, q+h*b, t+h, 1, u, v), h)
        equations = [line.nth(i) for i in range(4)]
        regular(equations, [a, b, u, v], [A, B, U, V])
        assert equations[1].diff(b).subs({u: U, v: V}) % P != 0
        f = 3*s*x*x + 3*t*y*y + base(s, q, t)
        g = (U-1)*disc(s, q, x) + (V-1)*disc(t, 1, y)
        regular([f, g], [x, y], [X, Y])
        sign = pow(s*t, (P-1)//2, P)
        assert (cycle(s, q, X), cycle(t, 1, Y), sign) == (*expected[:2], expected[2] % P)
        print("Projective lift", t, expected)


def slope_value(s, q, t, w, k, prime):
    """Evaluate J after boundary division in the cubic algebra of e."""
    z = sp.Symbol("z")
    e = sp.Poly(7*cubic(s, sp.Integer(q), t, w, z, 1+k*(z-1)), z, modulus=prime)
    assert e.degree() == 3
    K = FiniteExtension(e.monic())
    u = K.generator
    v = 1+k*(u-1)
    S, Q, T, W = map(K, (s, q, t, w))
    assert cubic(S, Q, T, W, u, v) == K.zero

    num, den, *_ = directional(S, Q, T, W, u, v, K.zero)
    value = num*inverse(den)
    f = sp.Poly(value.as_expr(), z, modulus=prime)
    norm = int(e.monic().resultant(f))
    lc = int(e.LC())*pow(7, -1, prime) % prime
    boundary = k**12*(k-1)**5*(-4*(s-3*q)**3-4*k*(t-3*w)**3)**3
    return pow(lc, 24, prime)*norm*pow(boundary, -1, prime) % prime


def check_content():
    """Rule out a common factor in the homogeneous base coordinates."""
    prime = 1000003
    z = sp.Symbol("z")
    s, q, t, w = 3+7*z, 5+11*z, 13+17*z, 19+23*z
    fixed = sp.Poly(w**18*s**3*(5*s-9*q)**12*(5*t-9*w)**6, z, modulus=prime)
    x = sp.Poly(z, z, modulus=prime)
    polys = []
    for k in (7, 11, 13):
        row = [slope_value(3+7*i, 5+11*i, 13+17*i, 19+23*i, k, prime) for i in range(109)]
        # Interpolate J after dividing out boundary factors involving k.
        coeffs = []
        fact = 1
        while row:
            coeffs.append(row[0]*pow(fact, -1, prime) % prime)
            fact = fact*len(coeffs) % prime
            row = [(b-a) % prime for a, b in zip(row, row[1:])]
        poly = 0*x
        for i in reversed(range(109)):
            poly = poly*(x-i)+coeffs[i]
        reduced = poly.exquo(fixed)
        assert reduced.degree() == 69
        polys.append(reduced)
    assert polys[0].gcd(polys[1]).gcd(polys[2]).degree() == 0
    print("The slope form is primitive of base degree 69.")


if __name__ == "__main__":
    for t, expected in [(5, [10, 10, 116]), (11, [4, 66, 66]), (17, [1, 1, 2, 10, 10, 20, 92])]:
        degrees = fiber(t)
        assert degrees == expected
        print(f"T = {t}, degrees mod {P}: {degrees}")
    check_lifts()
    check_content()

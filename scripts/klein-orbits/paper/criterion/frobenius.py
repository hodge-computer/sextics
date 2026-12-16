"""Frobenius divided by 11 on the Klein subspace. Standard Python only."""

from collections import defaultdict
from itertools import combinations_with_replacement

if not __debug__:
    raise SystemExit("Enable assertions.")


# Multiply monomials by adding their encoded exponents. No exponent can
# exceed 126. Lexicographic order is unnecessary.
p = 11
m = p*p
basis = [128**i for i in range(6)]
X, Y = basis[:3], basis[3:]


def mul(f, g):
    h = defaultdict(int)
    for i, a in f.items():
        for j, b in g.items():
            h[i+j] += a*b
    return {i: v % m for i, v in h.items() if v % m}


F, Q, K, C = {}, {}, {}, defaultdict(int)
for x, y in ((X, Y), (Y, X)):
    F[2*sum(x)] = -5
    for i in range(3):
        a, b, c = x[i:]+x[:i]
        u, v, w = y[i:]+y[:i]
        F[5*a+c] = 1
        F[4*a+2*w] = 5
        F[3*a+c+u+v] = 20
        F[2*a+2*b+u+w] = -10
        F[2*a+b+c+2*v] = -20
        K[3*a+b] = 1
        if x is X:
            Q[a+u] = 1
            for n, s in mul({2*a+b: 3, 3*c: 1}, {2*u+v: 3, 3*w: 1}).items():
                C[n] += s

B = [mul(mul(Q, Q), Q), mul(Q, K), C]
A = {0: 1}
for k in range(10):
    A = mul(A, F)
assert len(A) == 439514
# Only the coefficients with odd Y-degree and C7 weight zero can contribute.
# Reduce further by the cyclic shift of both triples and by exchanging them.
weights = [1, 4, 2, -1, -4, -2]
targets = []
for t in combinations_with_replacement(range(6), 6):
    if sum(i>=3 for i in t)%2 == 0 or sum(weights[i] for i in t)%7:
        continue
    i = sum(basis[j] for j in t)
    orbit = [sum(z[j] for j in t)
             for k in range(3) for x,y in ((X,Y),(Y,X))
             for z in [x[k:]+x[:k]+y[k:]+y[:k]]]
    if i == min(orbit):
        targets.append(i)
assert len(targets) == 8
M = [[10, 6, 8], [1, 8, 7], [6, 2, 7]]
# Coefficient of z^n in F^20 modulo 121.
def square(n):
    return sum(v*A.get(n-k, 0) for k, v in A.items()) % m

for i in targets:
    n = p*i+(p-1)*sum(basis)
    coeff = {k: square(n-k) for b in B for k in b}
    got = [-sum(v*coeff[k] for k, v in b.items()) % m for b in B]
    want = [p*sum(a*b.get(i,0) for a,b in zip(row,B)) % m for row in M]
    assert got == want
    print(''.join(str(i//k%128) for k in basis), got)

def det(t):
    (a,b,c), (d,e,f), (g,h,i) = M
    return ((t-a)*((t-e)*(t-i)-h*f)-b*d*(t-i)-c*g*(t-e)-b*f*g-c*d*h) % p

for t in range(p):
    assert det(t) == (t**3+8*t**2+6*t+2) % p != 0
print("x^3 + 8x^2 + 6x + 2 is irreducible over F_11.")

"""Fourth-order period calculation. Only the Python standard library is needed."""

from collections import defaultdict
from math import factorial

if not __debug__:
    raise SystemExit("Enable assertions.")

# A monomial is a tuple of six exponents. Work in the residue field at 5.
def mon(word):
    return tuple(word.count(i) for i in range(6))


def mul(f, g):
    h = defaultdict(int)
    for m, a in f.items():
        for n, b in g.items():
            h[tuple(i + j for i, j in zip(m, n))] += a * b
    return {m: v % 5 for m, v in h.items() if v % 5}


def grad(i):
    a = 3 * (i // 3)
    return {mon([i, i, a + (i+1) % 3]): 3, mon([a + (i-1) % 3] * 3): 1}


P, Q, K, C = {}, {}, {}, defaultdict(int)
for i in range(3):
    Q[mon([i, i+3])] = 1
    for m, v in mul(grad(i), grad(i+3)).items():
        C[m] += v
    for j in (0, 3):
        a, b, c = [j + (i+r) % 3 for r in range(3)]
        u, v, w = [(k + 3) % 6 for k in (a, b, c)]
        K[mon([a, a, a, b])] = 1
        P[mon([a, a, a, a, w, w])] = 1
        P[mon([a, a, a, c, u, v])] = 4
        P[mon([a, a, b, b, u, w])] = -2
        P[mon([a, a, b, c, v, v])] = -4


def reduce_form(f, n):
    out = defaultdict(int)
    for exp, v in f.items():
        m = list(exp)
        v *= pow((-1)**n * factorial(n), -1, 5)
        while v % 5 and max(m) >= 5:
            j = next(j for j in range(6) if m[j] >= 5)
            i = 3 * (j // 3) + (j-1) % 3
            m[j] -= 5
            v *= m[i]
            m[i] -= 1
        if v % 5:
            out[tuple(m)] += v
    return out


def eliminate(M):
    A = [r[:] for r in M]
    det = 1
    for j in range(len(A)):
        i = next(i for i in range(j, len(A)) if A[i][j] % 5)
        if i != j:
            A[i], A[j] = A[j], A[i]
            det = -det
        det *= A[j][j]
        u = pow(A[j][j], -1, 5)
        A[j] = [u * x % 5 for x in A[j]]
        for i in range(len(A)):
            if i != j:
                A[i] = [(x - A[i][j]*y) % 5 for x, y in zip(A[i], A[j])]
    return det % 5, A


def prod(A, B):
    return [[sum(x*y for x, y in zip(r, c)) % 5 for c in zip(*B)] for r in A]


def diff(A, B):
    return [[(x-y) % 5 for x, y in zip(r, s)] for r, s in zip(A, B)]


def fmt(A):
    return ' '.join(''.join(map(str, r)) for r in A)


forms = [mul(mul(Q, Q), Q), mul(Q, K), C]
jets = []
for n in range(5):
    if n:
        forms = [mul(f, P) for f in forms]
    jets.extend(reduce_form(f, n) for f in forms)
slots = '001032 003003 003210 003432 014133 014340 034344 144144 144423'
M = [[col[tuple(map(int, m))] % 5 for col in jets] for m in slots.split()]
for row in M:
    print(fmt([row[i:i+3] for i in range(0, 15, 3)]))
det, R = eliminate(M)
assert det == 1
print('determinant of frame', det)


def block(i, j):
    return [row[3*j:3*j+3] for row in R[3*i:3*i+3]]


A, B = block(1, 3), block(2, 3)
C, D = diff(block(1, 4), block(0, 3)), block(2, 4)
E = diff(diff(D, A), prod(B, B))
L = diff(diff(C, prod(A, B)), prod(B, diff([[0]*3]*3, E)))
for name, X in zip('ABCDEL', (A, B, C, D, E, L)):
    print(name, fmt(X))
I = [[int(i == j) for j in range(3)] for i in range(3)]
words = [sum(prod(U, V), []) for U in (I, E, prod(E, E)) for V in (I, L, prod(L, L))]
det, _ = eliminate(words)
assert det == 3
print('determinant of products', det)

"""Reconstruct the Pfaffian span at the diagonal member of §3D.8.

Run with Python 3 and NumPy, assertions enabled. The polynomial trace has
a universal factor 5. Work modulo 125 for its value and first derivatives
after division by 5. Order the variables X0,X1,X2,Y0,Y1,Y2.
"""

from itertools import combinations, permutations, product
import numpy as np

N = np.array([[[0, 3, 2, 1], [4, 1, 2, 4], [2, 0, 3, 1]],
              [[1, 4, 3, 1], [3, 0, 2, 1], [0, 2, 2, 4]],
              [[3, 0, 2, 4], [0, 3, 3, 1], [4, 4, 1, 3]]])
POINT = np.r_[4, N.ravel(), 2, 2, 3, 4, 2]  # c, N, R, s
DIAG = np.array([1, 1, 1, 1, 1, 2])
FREE = [38, 41]  # R1, s


def unpack(t):
    return t[0], t[1:37].reshape(3, 3, 4), t[37:41], t[41]


def sign(p):
    return (-1) ** sum(a > b for a, b in combinations(p, 2))


def kernel(t):
    """Return the two motions normalized at R1,s."""
    # Use the seven linear coordinates z0,z1,z2,z3,p0,p1,p2, with p2²=z2*z3.
    C, N, R, S = unpack(t)
    z, p = np.split(np.eye(7, dtype=np.int64), [4])
    n = N @ z
    r = R @ z

    def sq(a):
        return np.outer(a, a)

    def mul(a, b):
        return np.einsum("i,jk->ijk", a, b)

    delta = [sq(z[i]) - 4 * sq(p[i]) for i in range(2)]
    quad = delta[0] - S**2 * delta[1]
    cof = np.zeros((3, 3, 7, 7), dtype=np.int64)
    for perm in permutations(range(3)):
        for i in range(3):
            j, k = (i+1) % 3, (i+2) % 3
            cof[i, perm[i]] += sign(perm) * np.outer(n[j, perm[j]], n[k, perm[k]])
    det = sum(mul(n[0, i], cof[0, i]) for i in range(3))
    f = C * det + sum(mul(n[i, j], np.outer(p[i], p[j]))
                      for i in range(3) for j in range(3)) + mul(r, quad)
    diagonal = sum(DIAG[i] * mul(z[i], sq(z[i]) - 3*sq(p[i])) for i in range(2))
    diagonal += DIAG[2] * mul(z[2], sq(z[2])) + DIAG[5] * mul(z[3], sq(z[3]))
    columns = [det]
    columns += [mul(v, C * cof[i, j] + np.outer(p[i], p[j]))
                for i in range(3) for j in range(3) for v in z]
    columns += [mul(v, quad) for v in z] + [-2 * S * mul(r, delta[1])]
    coeff = np.zeros((7, 7, 7, 43), dtype=np.int64)
    terms = np.stack(columns + [f - diagonal], axis=-1)
    for term in product(range(7), repeat=3):
        i, j, k = sorted(term)
        if j == k == 6:
            i, j, k = sorted((i, 2, 3))
        coeff[i, j, k] += terms[term]
    rows = coeff.reshape(-1, 43) % 25
    # The basepoint and step have the same sextic modulo 25.
    assert not (rows[:, -1] % 5).any()
    pivots = [i for i in range(42) if i not in FREE]
    a = rows[(rows[:, :-1] % 5).any(axis=1)][:, pivots+FREE]
    assert a.shape == (40, 42)
    for i in range(40):
        j = i + np.flatnonzero(a[i:, i] % 5)[0]
        a[[i, j]] = a[[j, i]]
        a[i] = a[i] * pow(int(a[i, i]), -1, 25) % 25
        b = a[:, i].copy()
        b[i] = 0
        a = (a - b[:, None] * a[i]) % 25
    motions = np.zeros((42, 2), dtype=np.int64)
    motions[FREE] = np.eye(2, dtype=np.int64)
    motions[pivots] = -a[:, 40:] % 25
    assert not ((rows[:, :-1] @ motions) % 25).any()
    return motions, rows[:, -1]


def skew(p):
    a, b, c = p
    zero = 0*a
    return np.array([[zero, c, -b], [-c, zero, a], [b, -a, zero]])


def assemble(j, n, k):
    """Return the block matrix [j n; -nᵀ k] with all batch axes first."""
    axes = tuple(range(2, n.ndim)) + (0, 1)
    b = n.transpose(axes)
    return np.block([[j.transpose(axes), b], [-b.swapaxes(-2, -1), k.transpose(axes)]])


def evaluate(x, t, motions):
    """Values and first derivatives in the six spatial and two vertical directions."""
    C, N, R, S = unpack(t)
    num = x.shape[1]
    dx = np.broadcast_to(np.eye(6, 8, dtype=np.int64)[:, :, None], (6, 8, num))
    ds = np.zeros((42, 8), dtype=np.int64)
    ds[:, 6:] = motions
    dc, dR, dS = ds[0, :, None], ds[37:41], ds[-1, :, None]
    p = x[:3] * x[3:] % 125
    dp = (x[:3, None] * dx[3:] + x[3:, None] * dx[:3]) % 125

    def z(v):
        return np.array([v[0]+v[3], v[1]+v[4], v[2], v[5]])

    def delta(v):
        return v[:2]-v[3:5]

    Z, dZ = z(x**2), z(2 * x[:, None] * dx)
    a, b = delta(x**2)
    da, db = delta(2 * x[:, None] * dx)
    n, r = (N @ Z) % 125, (R @ Z) % 125
    dn = (np.einsum("ijk,kdn->ijdn", N, dZ)
          + np.einsum("ijkd,kn->ijdn", ds[1:37].reshape(3, 3, 4, 8), Z)) % 125
    dr = (dR.T @ Z + np.einsum("k,kdn->dn", R, dZ)) % 125
    m = assemble(C*skew(p), C*n, -skew(p)) % 125
    dm = assemble(dc*skew(p)[:, :, None]+C*skew(dp), dc*n[:, :, None]+C*dn, -skew(dp)) % 125
    # Congruence scaling the final coordinate by -1/C².
    ci = pow(int(C), -1, 125)
    for axis in [1, 2]:
        idx = [slice(None)]*3
        idx[axis] = 5
        dm[(slice(None), *idx)] = (2*ci**3 * dc[:, :, None] * m[tuple(idx)]
                                    - ci**2 * dm[(slice(None), *idx)]) % 125
        m[tuple(idx)] = -ci**2 * m[tuple(idx)] % 125
    dq = (da + S * db + dS*b) % 125
    dQ = ((da - S * db - dS*b)*r + (a-S*b)*dr) % 125
    return current(m, dm, dq, dQ)


def pairings(items):
    if not items:
        yield [], 1
        return
    i = items[0]
    for n, j in enumerate(items[1:]):
        for tail, s in pairings([k for k in items[1:] if k != j]):
            yield [(i, j)] + tail, (-1)**n * s


def adjugate(m, dm):
    """P is the signed complementary Pfaffian matrix satisfying M P = f I."""
    P, dP = np.zeros_like(m), np.zeros_like(dm)
    for i, j in combinations(range(6), 2):
        for ((a, b), (c, d)), s in pairings([k for k in range(6) if k != i and k != j]):
            t = (-1)**(i+j)*s
            P[:, i, j] += t*m[:, a, b]*m[:, c, d]
            dP[:, :, i, j] += t*(dm[:, :, a, b]*m[:, c, d] + m[:, a, b]*dm[:, :, c, d])
        P[:, j, i] = -P[:, i, j]
        dP[:, :, j, i] = -dP[:, :, i, j]
    return P % 125, dP % 125


def current(m, dm, q, Q):
    """Expand the wedge by the two slots occupied by dq and dQ."""
    _, B = adjugate(m, dm)
    T = {(a, b): (dm[a] @ B[b] - dm[b] @ B[a]) % 125
         for a, b in combinations(range(8), 2)}
    values = np.zeros_like(q[0])
    for i, j in combinations(range(8), 2):
        det = (q[i]*Q[j]-q[j]*Q[i]) % 125
        if not det.any():
            continue
        free = [k for k in range(8) if k not in (i, j)]
        traces = np.zeros_like(values)
        for (a, b, c), s in pairings(free):
            traces += s*np.einsum('nij,nji->n', T[a], T[b] @ T[c] + T[c] @ T[b])
        # Three cyclic orders of each trace agree.
        values += (-1)**(1+i+j) * 3 * det * (traces % 125)
    assert not (values % 5).any()
    return values % 125 // 5


def curve_check():
    """The restricted quadric and five Pfaffians generate every form of degree nine."""
    C, N, _, S = unpack(POINT)
    grid = np.array(list(product(range(5), repeat=4)), dtype=np.int64).T
    a, b, c, d = grid
    x = np.vstack([grid, a+3*b+4*c+3*d, 4*a+4*c]) % 5
    z = np.array([x[0]**2+x[3]**2, x[1]**2+x[4]**2, x[2]**2, x[5]**2]) % 5
    j = skew(x[:3]*x[3:] % 5)
    m = assemble(C*j, C*(N @ z), -j) % 5
    q = a*a-d*d+S*(b*b-x[4]**2)
    generators = [(2, q)]
    for i, j, k, l in combinations(range(5), 4):
        generators.append((4, m[:, i, j]*m[:, k, l] - m[:, i, k]*m[:, j, l]
                           + m[:, i, l]*m[:, j, k]))

    def monomials(degree):
        return [e for e in product(range(degree+1), repeat=4) if sum(e) == degree]

    # Homogeneity and the 5^4 grid recover the coefficients in degrees 2 and 4.
    basis = {e: i for i, e in enumerate(monomials(9))}
    rows = []
    for degree, values in generators:
        indices = np.array(monomials(degree))
        transform = (grid.T[None, :, :]**(4-indices[:, None, :]) % 5).prod(axis=2)
        coeff = transform @ (values % 5) % 5
        for v in monomials(9-degree):
            row = np.zeros(len(basis), dtype=np.int64)
            row[[basis[tuple(e)] for e in indices+v]] = coeff
            rows.append(row)
    a = np.array(rows)
    assert a.shape == (400, 220)
    for i in range(len(basis)):
        j = i + np.flatnonzero(a[i:, i])[0]
        a[[i, j]] = a[[j, i]]
        a[i+1:] = (a[i+1:] - a[i+1:, i, None] * pow(int(a[i, i]), -1, 5) * a[i]) % 5
    return len(basis)


def check():
    motions, f = kernel(POINT)
    # One representative of each F5 projective point. All summands in
    # coefficient extraction have degree 24, a multiple of four.
    x = np.array([(0,)*i + (1,) + v for i in range(6)
                  for v in product(range(5), repeat=5-i)], dtype=np.int64).T
    u = evaluate(x, POINT, motions)
    # The step along s is first order modulo 25. Recompute the two
    # normalized motions, since the frame itself varies.
    t = (POINT + 5*motions[:, 1]) % 25
    k, g = kernel(t)
    assert np.array_equal(g, f)
    difference = evaluate(x, t, k) - u
    assert not (difference % 5).any()
    jet = np.array([u % 5, difference // 5 % 5])

    def coefficient(e):
        # Sum over F5^6 against x^(4-e), accounting for all four lifts.
        return 4 * (jet @ (x**(4-np.array(e)[:, None]) % 5).prod(axis=0)) % 5

    blocks = {}
    for e in product(range(5), repeat=6):
        if sum(e) != 18 or sum(e[3:]) % 2 != 1:
            continue
        if any((e[i]+e[i+3]) % 2 for i in range(3)) or e[0] > e[3] or e[1] > e[4]:
            continue
        total = sum(coefficient((e[3*a], e[1+3*b], e[2], e[3-3*a], e[4-3*b], e[5]))
                    for a, b in product(range(2), repeat=2))
        weight = ((e[0]+e[3]) % 6, (e[1]+e[4]) % 6, e[2], e[5], e[3] % 2, e[4] % 2)
        blocks.setdefault(weight, []).append(total % 5)

    singles, pairs = 0, 0
    for columns in blocks.values():
        if len(columns) == 1:
            assert columns[0].any()
            singles += 1
        else:
            (a, b), (c, d) = columns
            assert (a*d-b*c) % 5
            pairs += 1
    assert (singles, pairs) == (25, 4)
    return {"prime": 5, "rank": 40, "blocks": [singles, pairs],
            "span": singles + 2*pairs, "macaulay": curve_check()}


if __name__ == "__main__":
    print(check())

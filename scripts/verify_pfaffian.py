"""Verify the diagonal Pfaffian sample for the paired exchanges in §3D.8.

Run with Python 3 and NumPy, with assertions enabled. All polynomial and
matrix calculations take place over F_7. The marked monomial has degree
18 and each exponent is at most four, so the Fermat Jacobian ideal cannot
affect its coefficient. Order the variables X0,X1,X2,Y0,Y1,Y2.
"""

from itertools import combinations, permutations, product
import numpy as np

C = 1
N = np.array([[[6, 6, 4, 4], [3, 3, 3, 2], [2, 5, 2, 2]],
              [[4, 4, 4, 5], [5, 2, 3, 3], [6, 1, 1, 0]],
              [[5, 2, 5, 5], [1, 6, 6, 0], [5, 5, 1, 2]]])
R = np.array([4, 5, 1, 1])
S = 1
DIAG = np.array([1, 2, 2, 1, 2, 2])
MARK = np.array([4, 1, 4, 4, 1, 4])


def sign(p):
    return (-1) ** sum(a > b for a, b in combinations(p, 2))


def kernel():
    """Return the two motions at the diagonal point, normalized at R3,s."""
    # Use the seven linear coordinates z0,z1,z2,z3,p0,p1,p2, with p2²=z2*z3.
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
    for t in permutations(range(3)):
        for i in range(3):
            j, k = (i+1) % 3, (i+2) % 3
            cof[i, t[i]] += sign(t) * np.outer(n[j, t[j]], n[k, t[k]])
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
    for t in product(range(7), repeat=3):
        i, j, k = sorted(t)
        if j == k == 6:
            i, j, k = sorted((i, 2, 3))
        coeff[i, j, k] += terms[t]
    rows = coeff.reshape(-1, 43) % 7
    assert not rows[:, -1].any()
    a = rows[rows.any(axis=1), :-1]
    assert a.shape == (40, 42)
    for i in range(40):
        j = i + np.flatnonzero(a[i:, i])[0]
        a[[i, j]] = a[[j, i]]
        a[i] = a[i] * pow(int(a[i, i]), -1, 7) % 7
        b = a[:, i].copy()
        b[i] = 0
        a = (a - b[:, None] * a[i]) % 7
    assert (a[:, :40] == np.eye(40)).all()
    return np.vstack((-a[:, 40:], np.eye(2, dtype=np.int64))) % 7


def skew(p):
    a, b, c = p
    zero = 0*a
    return np.array([[zero, c, -b], [-c, zero, a], [b, -a, zero]])


def assemble(j, n, k):
    """Return the block matrix [j n; -nᵀ k] with all batch axes first."""
    axes = tuple(range(2, n.ndim)) + (0, 1)
    b = n.transpose(axes)
    return np.block([[j.transpose(axes), b], [-b.swapaxes(-2, -1), k.transpose(axes)]])


def evaluate(x, motions):
    """Values and first derivatives in the six spatial and two vertical directions."""
    num = x.shape[1]
    dx = np.broadcast_to(np.eye(6, 8, dtype=np.int64)[:, :, None], (6, 8, num))
    ds = np.zeros((42, 8), dtype=np.int64)
    ds[:, 6:] = motions
    dc, dR, dS = ds[0, :, None], ds[37:41], ds[-1, :, None]
    p = x[:3] * x[3:] % 7
    dp = (x[:3, None] * dx[3:] + x[3:, None] * dx[:3]) % 7

    def z(v):
        return np.array([v[0]+v[3], v[1]+v[4], v[2], v[5]])

    def delta(v):
        return v[:2]-v[3:5]

    Z, dZ = z(x**2), z(2 * x[:, None] * dx)
    a, b = delta(x**2)
    da, db = delta(2 * x[:, None] * dx)
    n, r = (N @ Z) % 7, (R @ Z) % 7
    dn = (np.einsum("ijk,kdn->ijdn", N, dZ)
          + np.einsum("ijkd,kn->ijdn", ds[1:37].reshape(3, 3, 4, 8), Z)) % 7
    dr = (dR.T @ Z + np.einsum("k,kdn->dn", R, dZ)) % 7
    m = assemble(C*skew(p), C*n, -skew(p)) % 7
    dm = assemble(dc*skew(p)[:, :, None]+C*skew(dp), dc*n[:, :, None]+C*dn, -skew(dp)) % 7
    # The final row and column get factor -1/C². Here C=1 and d(-1/C²)=2dC.
    assert C == 1
    for axis in [1, 2]:
        idx = [slice(None)]*3
        idx[axis] = 5
        dm[(slice(None), *idx)] = (2 * dc[:, :, None] * m[tuple(idx)] - dm[(slice(None), *idx)]) % 7
        m[tuple(idx)] = -m[tuple(idx)] % 7
    dq = (da + S * db + dS*b) % 7
    dQ = ((da - S * db - dS*b)*r + (a-S*b)*dr) % 7
    return m, dm, dq, dQ, (DIAG @ (x**6) - (a**2 - (S*b)**2)*r) % 7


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
    return P % 7, dP % 7


def current(m, dm, q, Q, f):
    """Tr((dM ∧ dP)^3) ∧ dq ∧ dQ, including points where f vanishes."""
    values = np.zeros_like(f)
    keep = np.full(len(f), True)
    for i, j in combinations(range(8), 2):
        # Choose two pivot directions for dq,dQ and project the remaining six.
        # A point with no valid pivot has dq ∧ dQ = 0.
        det = (q[i]*Q[j]-q[j]*Q[i]) % 7
        idx = np.flatnonzero(keep & (det != 0))
        if len(idx) == 0:
            continue
        keep[idx] = False
        free = [k for k in range(8) if k not in (i, j)]
        inv = det[idx]**5 % 7
        u = (q[free][:, idx]*Q[j, idx]-Q[free][:, idx]*q[j, idx])*inv % 7
        v = (Q[free][:, idx]*q[i, idx]-q[free][:, idx]*Q[i, idx])*inv % 7
        A = (dm[free][:, idx]-u[:, :, None, None]*dm[i, idx]-v[:, :, None, None]*dm[j, idx]) % 7
        P, B = adjugate(m[idx], A)
        assert not ((m[idx] @ P - f[idx, None, None]*np.eye(6, dtype=np.int64)) % 7).any()
        T = {(a, b): (A[a] @ B[b] - A[b] @ B[a]) % 7 for a, b in combinations(range(6), 2)}
        # Three cyclic orders of each trace agree.
        for (a, b, c), s in pairings(list(range(6))):
            values[idx] += s*np.einsum('nij,nji->n', T[a], T[b] @ T[c] + T[c] @ T[b])
        values[idx] = values[idx]*3*(-1)**(1+i+j)*det[idx] % 7
    return values


def check():
    """Verify the chart and the coefficient of the ordinary trace form."""
    motions = kernel()
    x = np.array([(1,)+a for a in product(range(1, 7), repeat=5)], dtype=np.int64).T
    values = current(*evaluate(x, motions))
    # Orthogonality on (F7*)^5 isolates the marked coefficient. Homogeneity
    # forces the correct residue also in x0. All six exponents are <6, so
    # there are no other degree-18 monomials with those residues.
    character = (x**(6-MARK[:, None]) % 7).prod(axis=0)
    coeff = int(-values @ character % 7)  # 6^(-5) = -1
    assert coeff == 1
    return {"prime": 7, "rank": 40, "mark": MARK.tolist(), "coefficient": coeff}


if __name__ == "__main__":
    print(check())

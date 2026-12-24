"""Regenerate the weighted resultant trace for Cyclic triple cover · Fano density.

Run after building the atlas. With --check, test only the Taylor equations,
the Fermat seeds and their continuation at a sample direction.
"""

import argparse
import json
from pathlib import Path
import tempfile

import numpy as np
import sympy as sp

from curve_data import encode_curves, validate_curves
from home_curves import build_mesh, split

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / 'assets/atlas/cyclic-triple-fano/record.json'


def direction_equations(point, jets):
    """Return F and the six forms defining D by their weighted resultant.

    The weights of the jets are 1,1,2,1,2,3. Equivalently put w=W², s=U²,
    l=L³ and take the twelfth root of the ordinary homogeneous resultant.
    """
    a, b, T, x, y, z = point
    u, v, w, r, s, l = jets
    t = sp.Symbol('t')
    k = sp.Rational(5, 7)
    a += t*u
    S = 1 + t*v + t**2*w
    Z = T**3 + t*r + t**2*s + t**3*l
    C = k*(a**3 + (a*y*z + b*x*y)*S)
    G = (a**6 + b**6 + (x**6 + y**6 + z**6)*S**3
         + k*(a**3*b*x*y*S + (a**2*x*y*z**2 + a*b*y**3*z)*S**2))
    H = sp.Poly(Z**2 + C*Z + G, t)
    return [H.nth(j) for j in range(7)]


def fermat():
    """Generate the 240 graphs W² = S³ − a⁶ − b⁶.

    Coefficients of S (quadratic) then W (cubic), in ascending powers of b.
    Use the symmetries b ↦ ζ₆ b, S ↦ ζ₃ S and W ↦ −W.
    """
    v, d = np.cbrt(2.), np.sqrt(3.)
    base = [[1, 0, 0, 0, 0, 0, 1j], [0, 0, 1, 1j, 0, 0, 0], [0, v, 0, 1j, 0, 0, -1j]]
    for h in ([1, 0, v**2, 0, d*v, 0, d], [v**2, 1j*d*v, -2, d, 3j*v**2, -2*d*v, -3j]):
        base.extend([h, h[:3][::-1] + h[3:][::-1]])
    # S = v/4 ((a+b)² + q(a-b)²). The remaining quartic in W²/(a-b)²
    # is a perfect square for these q and for q = -1 (already included).
    for q in np.roots([1, -21, 51, -55]):
        m = np.sqrt((3*q-15)/32)
        n = (3*q*q-15)/(64*m)
        base.append([(q+1)*v/4, (1-q)*v/2, (q+1)*v/4, m+n, m-3*n, 3*n-m, -m-n])
    sections = []
    for h in base:
        for j in range(6):
            rotated = h*np.exp(1j*np.pi*j/3)**np.array([0, 1, 2, 0, 1, 2, 3])
            for k in range(3):
                for sign in (1, -1):
                    g = rotated.copy()
                    g[:3] *= np.exp(2j*np.pi*k/3)
                    g[3:] *= sign
                    if all(np.max(abs(g-r)) > 1e-6 for r in sections):
                        sections.append(g)
    return np.array(sections)


def representatives(sections):
    """Group by conjugation and W ↦ −W, remembering the signs to trace."""
    seen = np.zeros(len(sections), bool)
    for i, h in enumerate(sections):
        if seen[i]:
            continue
        other = h.copy()
        other[3:] *= -1
        for g in (h, h.conj(), other, other.conj()):
            seen |= np.max(abs(sections-g), axis=1) < 1e-6
        real = np.max(abs(h.imag)) < 1e-6
        signs = (1,) if np.max(abs(other-h.conj())) < 1e-6 else (1, -1)
        yield h.real if real else h, signs


def cubic(ray, a, b, k):
    # Y = i sqrt(S) (x,y,z), x⁶+y⁶+z⁶ = 1. Center W = Z + (C0+C1*S)/2
    # so the equation is W² = S³ + c2*S² + c1*S + c0.
    x, y, z = ray
    C0, C1 = k*a**3, -k*(a*y*z+b*x*y)
    c0 = C0**2/4-a**6-b**6
    c1 = C0*C1/2+k*a**3*b*x*y
    c2 = C1**2/4-k*(a**2*x*y*z**2+a*b*y**3*z)
    return c0, c1, c2, C0, C1


def basis(a, b):
    return np.array([a*a, a*b, b*b, a**3, a*a*b, a*b*b, b**3]).T


# Seven evaluations determine the binary sextic identity of a graph.
ANGLES = np.arange(7)*np.pi/7
A, B = np.cos(ANGLES), np.sin(ANGLES)
Q = basis(A, B)


def correction(h, coeff):
    c0, c1, c2 = coeff
    S = h[:, :3] @ Q[:, :3].T
    W = h[:, 3:] @ Q[:, 3:].T
    value = ((S+c2)*S+c1)*S+c0-W**2
    jac = np.concatenate([((3*S+2*c2)*S+c1)[:, :, None]*Q[None, :, :3],
                          (-2*W)[:, :, None]*Q[None, :, 3:]], axis=2)
    return np.linalg.solve(jac, value[..., None])[:, :, 0]


def follow(ray, seed):
    """Continue a section across the smooth deformation 0 ≤ k ≤ 5/7."""
    h = np.broadcast_to(seed, (len(ray), 7)).copy()
    for j in range(1, 6):
        coeff = cubic(ray.T[:, :, None], A, B, j/7)[:3]
        for _ in range(6):
            h -= correction(h, coeff)
        if not np.max(abs(correction(h, coeff))) < 1e-7:
            raise ValueError('Section continuation failed')
    return h


def check(record, sections):
    point = sp.symbols('X0 X1 X2 Y0 Y1 Y2')
    jets = sp.symbols('u v w r s l')
    equations = direction_equations(point, jets)
    F = sp.Poly.from_dict({tuple(e): sp.Rational(c) for c, e in record['F']['terms']}, point)
    if sp.Poly(equations[0], *point) != F or record['render']['phaseSigns'] != [1, 1, 1, -1, -1, -1]:
        raise ValueError('Unexpected sextic or phases')
    ray = np.array([1., -2., 3.]) / (1+2**6+3**6)**(1/6)
    coeff = cubic(ray, A, B, 0)[:3]
    if len(sections) != 240 or not np.max(abs(correction(sections, coeff))) < 1e-7:
        raise ValueError('Invalid Fermat sections')
    # Translate each continued graph to jets in the original variables, at
    # a common (a,b), and test all seven coefficients directly.
    x, y, z = ray
    a, b = .43, -.28
    h = follow(np.tile(ray, (len(sections), 1)), sections)
    S = h[:, :3] @ basis(a, b)[:3]
    W = h[:, 3:] @ basis(a, b)[3:]
    p, q, _, m, n, o, _ = h.T
    v, w = 2*a*p+b*q, p
    L = a*y*z+b*x*y
    Z = W-5/14*(a**3-L*S)
    r = 3*a*a*m+2*a*b*n+b*b*o-5/14*(3*a*a-L*v-y*z*S)
    s = 3*a*m+b*n-5/14*(3*a-L*w-y*z*v)
    l = m-5/14*(1-y*z*w)
    evaluate = sp.lambdify([point, jets], equations, 'numpy')
    values = evaluate((a, b, Z**(1/3), *(1j*np.sqrt(S)*t for t in ray)), (1, v/S, w/S, r, s, l))
    if not np.max(np.abs(values)) < 1e-7:
        raise ValueError('Section and Taylor equations disagree')
    print('All 240 sample graphs satisfy the Taylor equations', flush=True)


class Tracer:
    def __init__(self, record):
        render = record['render']
        self.scale = render['displayScale']
        self.center = np.array(render['centerOriginal'])
        self.matrix = np.array(render['planeMatrix'])

    def physical(self, P):
        q = P*self.scale + self.center
        h = (q*q).sum(axis=1)
        return np.column_stack((2*q, h-1)) @ self.matrix.T / (1+h[:, None])

    def data(self, P):
        xyz = self.physical(P)
        a, b, T = xyz[:, :3].T
        y = xyz[:, 3:]
        S = (y**6).sum(axis=1)**(1/3)
        ray = y/np.sqrt(S[:, None])
        c0, c1, c2, C0, C1 = cubic(ray.T, a, b, 5/7)
        W = T**3+(C0+C1*S)/2
        return a, b, ray, S, W, ((S+c2)*S+c1)*S+c0-W**2

    def residual(self, P, h, sign, steps=0):
        a, b, ray, S, W, F = self.data(P)
        if h is None:
            return np.column_stack((F, b)), h
        if steps:
            coeff = cubic(ray.T[:, :, None], A, B, 5/7)[:3]
            for _ in range(steps):
                h = h-correction(h, coeff)
        terms = h*basis(a, b)
        u = terms[:, :3].sum(axis=1)-S
        v = terms[:, 3:].sum(axis=1)-sign*W
        if np.isrealobj(h):
            return np.column_stack((u, v)), h
        return np.column_stack((u.real, u.imag, v.real, v.imag)), h

    def refine(self, start, h, sign):
        """Solve for two real equations on curves, four at conjugate pairs."""
        P = start.copy()
        for _ in range(10):
            value, h = self.residual(P, h, sign, 5)

            def shifted(d):
                return self.residual(P+d, h, sign, 2)[0]

            jac = np.stack([(shifted(e)-shifted(-e))/2e-6 for e in 1e-6*np.eye(3)], axis=2)
            P -= (np.linalg.pinv(jac) @ value[:, :, None])[:, :, 0].clip(-.025, .025)
        value, h = self.residual(P, h, sign, 5)
        good = ((np.max(abs(value), axis=1) < 1e-8) & (np.max(abs(P-start), axis=1) < .05)
                & (abs(self.data(P)[-1]) < 1e-8))
        return P[good]

    def loops(self, P, faces, values, h=None, sign=1):
        edges, lines, _ = split(faces, values)
        if not len(edges):
            return
        a, b = edges.T
        t = (values[a]/(values[a]-values[b]))[:, None]
        start = P[a]*(1-t)+P[b]*t
        initial = None if h is None else h[a]*(1-t)+h[b]*t
        points = self.refine(start, initial, sign)
        if len(points) != len(edges):
            raise ValueError('Unresolved crossing')
        adjacent = [[] for _ in points]
        for a, b in lines:
            adjacent[a].append(b)
            adjacent[b].append(a)
        if any(len(pair) != 2 for pair in adjacent):
            raise ValueError('Open contour')
        seen = set()
        for a in range(len(points)):
            if a in seen:
                continue
            loop = [a]
            while loop[-1] not in seen:
                seen.add(loop[-1])
                u, v = adjacent[loop[-1]]
                loop.append(v if len(loop) > 1 and u == loop[-2] else u)
            if loop[-1] != a:
                raise ValueError('Broken contour')
            yield points[loop]

    def trace(self, record, sections):
        P, faces = build_mesh({**record, 'render': {**record['render'], 'resolution': 160}})
        _, b, ray, *_ = self.data(P)
        loops = list(self.loops(P, faces, b))
        isolated = []
        for seed, signs in representatives(sections):
            h = follow(ray, seed)
            for sign in signs:
                values, _ = self.residual(P, h, sign)
                if np.isrealobj(h):
                    # There is just one real S at given (a,b,W). A crossing
                    # of the centered cubic on the surface suffices.
                    loops.extend(self.loops(P, faces, values[:, 1], h, sign))
                    continue
                # A real point on a nonreal section also lies on its conjugate.
                # Seed from nearby triangles, allowing zeros without sign changes.
                test = values[faces]
                close = abs(test.mean(axis=1)) <= 1.25*np.ptp(test, axis=1)+3e-6
                use = faces[close.all(axis=1)]
                if len(use):
                    for p in self.refine(P[use].mean(axis=1), h[use].mean(axis=1), sign):
                        if all(np.linalg.norm(p-q) > 1e-6 for q in isolated):
                            isolated.append(p)
        if isolated:
            xyz = self.physical(np.array(isolated))
            if any(np.min(np.linalg.norm(xyz+p, axis=1)) > 1e-6 for p in xyz):
                raise ValueError('Unpaired antipodal point')
        print(f'{len(loops)} loops, {len(isolated)} isolated points')
        return loops + [np.array([p, p]) for p in isolated]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    record = json.loads(RECORD.read_text())
    sections = fermat()
    check(record, sections)
    if args.check:
        return
    paths = Tracer(record).trace(record, sections)
    if any(len(p) > 65535 or not np.max(abs(p)) <= 1 for p in paths):
        raise ValueError('Invalid display coordinates')
    data = encode_curves(record, [(len(p), 1) for p in paths],
                         [np.rint(p*32767).astype('<i2') for p in paths])
    output = ROOT / 'assets' / record['render']['divisorProgram']['curves']
    with tempfile.TemporaryDirectory() as folder:
        candidate = Path(folder) / output.name
        candidate.write_bytes(data)
        validate_curves(candidate, record, {1})
    output.write_bytes(data)
    print(f'Wrote {len(data):,} bytes to {output.name}')


if __name__ == '__main__':
    main()

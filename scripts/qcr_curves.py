"""Regenerate a sample of the moving Pfaffian divisor on quadric-contact-residual.

Run after building the atlas. Each seed is an approximate simultaneous solution
of the presentation, incidence and real-section equations. The tracer corrects
the seed and follows the smooth real curve in the joint space. The ordinary
atlas tracer handles the gradient factor of the pole reduction. Other real
points and components may be missing.
"""

import argparse
from fractions import Fraction
import itertools
import json
from pathlib import Path
import subprocess
import tempfile

import numpy as np

from curve_data import encode_curves, validate_curves
from home_curves import chains, simplify


ROOT = Path(__file__).resolve().parents[1]
SEEDS = Path(__file__).with_name('qcr_seeds.json')
INSTANCE = 'quadric-contact-residual'
# Cubic interpolation nodes, normalized below for conditioning.
Z = np.array([
    [0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0],
    [0, 1, -1, -1], [1, -1, -1, 0], [1, 0, 1, -1], [1, 1, 0, 1],
    [1, -1, 0, -1], [1, 0, -1, 1], [1, 1, 1, 0], [1, 0, -1, -1],
    [1, -1, 0, 1], [0, 1, -1, 1], [1, 0, 1, 1], [1, 1, 0, -1],
    [1, -1, 1, 0], [0, 1, 1, 1], [1, 1, -1, 0], [0, 1, 1, -1],
], dtype=float)
Z /= np.linalg.norm(Z, axis=1)[:, None]


def coefficients(z):
    a, b, c, d = z.T
    return (2*a, 5*a - 3*b, 5/14*(c + 2*d), 2.5*a,
            a**3 + b**3 + c**3 + d**3 + 5*a*c*d)


U, W, V, T, C = coefficients(Z)


class Tracer:
    def __init__(self, record):
        r = record['render']
        if r['phaseSigns'] != [1, 1, -1, -1, -1, 1]:
            raise ValueError('Expected the paired imaginary phases')
        self.plane = np.asarray(r['planeMatrix'])
        self.scale = r['displayScale']
        self.center = np.asarray(r['centerOriginal'])
        self.terms = record['F']['terms']
        m = np.array([np.prod(Z[:, e], axis=1)
                      for e in itertools.combinations_with_replacement(range(4), 3)])
        if np.linalg.matrix_rank(m) != 20:
            raise ValueError('Cubic interpolation matrix is singular')

    def residual(self, q, seed):
        # First twenty coordinates are coefficient vectors of h0,h1,h2,L,R.
        # N has symmetric part [[u,v,0],[v,w,T],[0,T,L]] and skew part J(h).
        # Last six coordinates give log |s²|, log |1/c| and a point on S³.
        q = np.atleast_2d(q)
        h = q[:, :20].reshape(-1, 5, 4)
        t = seed['t'] * np.exp(q[:, 20])
        y = seed['y'] * np.exp(q[:, 21])
        a, b, k, ell, r = (h @ Z.T).transpose(1, 0, 2)
        tr = t[:, None]*r
        u, w = U + 4*r, W - 4*tr
        det = ((u*w - V*V + k*k)*ell + u*(a*a - T*T)
               + w*b*b + 2*b*(V*a + T*k))
        cubic = det/y[:, None] - (C - Z[:, 0]**2*r + Z[:, 1]**2*tr - Z[:, 2]*Z[:, 3]*ell)

        x = q[:, 22:]
        x0, x1, x2, y0, y1, y2 = (x @ self.plane.T).T
        # The actual three products are i times the real values below.
        p0, p1, p2 = x0*y0, x1*y1, x2*y2
        z = np.column_stack((x0*x0-y0*y0, x1*x1-y1*y1, -x2*x2, y2*y2))
        a, b, k, _, r = np.einsum('ijk,ik->ji', h, z)
        u, w, v, d, _ = coefficients(z)
        u, w = u + 4*r, w - 4*t*r
        # With p2 nonzero the leading 5-by-5 Pfaffian rank drop is equivalent
        # to the following three entries of the skew Schur complement.
        col0 = p0*u + p1*(v-k) + p2*b
        col1 = p0*(v+k) + p1*w + p2*(d-a)
        minor = u*w - v*v + k*k - y*p2*p2
        branch = ((x0*x0 + y0*y0)**2 - t*(x1*x1 + y1*y1)**2
                  if seed['branch'] == 'Q' else r)
        sphere = np.sum(x*x, axis=1)-1
        return np.column_stack((cubic, 20*col0, 20*col1, 10*minor, 10*branch, 5*sphere))

    def jacobian(self, q, seed):
        # Holomorphic equations, differentiated by complex steps.
        return self.residual(q + 1e-24j*np.eye(26), seed).imag.T * 1e24

    @staticmethod
    def metric(q):
        # A scaled tangent distance resolves movements on S³ even when some
        # presentation coefficients grow large near the edge of this chart.
        scales = np.maximum([3, 3, 3, 1, 1], np.linalg.norm(q[:20].reshape(5, 4), axis=1)/2)
        return np.concatenate((np.repeat(scales, 4), [2., 2.], np.full(4, 15.**-1)))

    @staticmethod
    def normalized(j):
        return j / np.maximum(1., np.linalg.norm(j, axis=1))[:, None]

    def correct(self, seed, q, scale, tangent):
        # Newton correction on the affine normal plane of a predictor step.
        for _ in range(7):
            f = self.residual(q, seed)[0]
            if not np.all(np.isfinite(f)):
                return None
            if np.max(np.abs(f)) < 2e-10:
                return q
            jac = np.vstack((self.jacobian(q, seed)*scale, tangent))
            try:
                step = np.linalg.solve(jac, np.append(-f, 0.))
            except np.linalg.LinAlgError:
                return None
            if np.linalg.norm(step) > .25:
                return None
            q = q + scale*step
        return None

    def initial(self, seed):
        q = np.asarray(seed['q'])
        scale = self.metric(q)
        t = np.linalg.svd(self.normalized(self.jacobian(q, seed)*scale))[2][-1]
        z = self.correct(seed, q, scale, t)
        if z is None or not np.all(np.isfinite(z)):
            raise ValueError('Could not correct an initial point')
        return z

    def follow(self, seed, start, direction):
        q = start
        prev, out, size = None, [], .08
        minimum = np.ones(3)
        for i in range(1300):
            if np.linalg.norm(q[:20]) > 400 or np.max(abs(q[20:22])) > 11:
                break
            physical = self.plane @ q[22:]
            if abs(physical[2]*physical[5]) < 1e-5:
                break
            scale = self.metric(q)
            jac = self.normalized(self.jacobian(q, seed)*scale)
            # The presentation has dimension two. The incidence on the section
            # is a smooth curve and the projection to S³ is immersive here.
            _, singular, frame = np.linalg.svd(jac)
            gaps = np.array([np.linalg.svd(jac[:20, :22], compute_uv=False)[-1],
                             singular[-1], np.linalg.svd(jac[:, :22], compute_uv=False)[-1]])
            if gaps.min() < 1e-7:
                break
            minimum = np.minimum(minimum, gaps)
            tangent = frame[-1]
            pivot = tangent[np.argmax(abs(tangent))]
            if (direction*pivot if prev is None else (prev/scale) @ tangent) < 0:
                tangent = -tangent
            if i == 0:
                initial = scale*tangent
            elif i > 12:
                d = initial/scale
                if (np.linalg.norm((q-start)/scale) < .7*size
                        and d @ tangent > .95*np.linalg.norm(d)):
                    return out+[start], True, minimum
            out.append(q)
            prev = scale*tangent
            while size > 1e-5:
                pred = q + prev*size
                new = self.correct(seed, pred, scale, tangent)
                if new is not None:
                    error = np.linalg.norm((new-pred)/scale)/size
                    if error < .06:
                        q = new
                        if error < .016:
                            size = min(.145, size*1.25)
                        elif error > .045:
                            size *= .8
                        break
                size *= .5
            else:
                break
        return out, False, minimum

    def trace(self, seed, check=False):
        start = self.initial(seed)
        if check:
            q = np.array([start])
            j = self.normalized(self.jacobian(start, seed)*self.metric(start))
            gaps = np.array([np.linalg.svd(b, compute_uv=False)[-1]
                             for b in (j[:20, :22], j, j[:, :22])])
            closed = False
        else:
            out, closed, gaps = self.follow(seed, start, 1)
            if not closed:
                out, closed, gaps = self.follow(seed, start, -1)
            q = np.array(out)
        if not len(q) or gaps.min() < 1e-7:
            raise ValueError('Transversality test failed')
        # Evaluate the actual protected polynomial independently of the chart.
        p = (q[:, 22:] @ self.plane.T).astype(complex)
        p[:, [2, 3, 4]] *= 1j
        f = np.zeros(len(p), dtype=complex)
        for value, exps in self.terms:
            f += float(Fraction(value))*np.prod(p**exps, axis=1)
        errors = [np.max(abs(self.residual(q, seed))), np.max(abs(f))]
        if not np.max(errors) < 1e-8:
            raise ValueError('Incidence point failed the residual check')
        return q, closed, gaps, errors


def display_paths(tracer, q):
    # Homogeneity gives both lifts of each point of the real projective section.
    for x in (q[:, 22:], -q[:, 22:]):
        yield (x[:, :3]/(1-x[:, 3:4]) - tracer.center) / tracer.scale


def gradient_paths(record):
    """Trace the pole-lowering chart ∂F/∂X₀ with the existing atlas tracer."""
    derivative = [[float(Fraction(c)*a), [a-1, *e]] for c, (a, *e)
                  in record['F']['terms'] if a]
    script = """
        require('./assets/slice-mesh.js');
        require('./assets/trace-divisor.js');
        const record = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
        HodgeSliceMesh.build({terms: record.F, ...record.render, resolution: 164})
          .then(mesh => HodgeTrace.build({record, mesh}))
          .then(segments => process.stdout.write(Buffer.from(segments.buffer)));
    """
    config = dict(F=record['F']['terms'], render={**record['render'],
                  'divisorProgram': None, 'divisorTerms': derivative})
    raw = subprocess.check_output(['node', '-e', script], cwd=ROOT,
                                   input=json.dumps(config).encode())
    endpoints = np.frombuffer(raw, '=f4').reshape(-1, 7)[:, :6].reshape(-1, 2, 3)
    return list(chains(endpoints.astype(float)))


def encode(record, paths):
    lines = []
    for path in paths:
        if not np.array_equal(path[0], path[-1]) or not np.max(abs(path)) <= 1:
            raise ValueError('Unclosed or out-of-bounds trace')
        line = simplify(path)
        if not 2 <= len(line) <= 65535:
            raise ValueError('Invalid path')
        lines.append(np.rint(line*32767).astype('<i2'))
    packet = encode_curves(record, [(len(p), 1) for p in lines], lines)
    with tempfile.TemporaryDirectory() as folder:
        file = Path(folder) / 'test.bin.gz'
        file.write_bytes(packet)
        validate_curves(file, record, {1})
    return packet


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='test seeds without tracing')
    args = parser.parse_args()
    record = json.loads((ROOT / 'assets/atlas' / INSTANCE / 'record.json').read_text())
    seeds = json.loads(SEEDS.read_text())
    tracer = Tracer(record)
    paths = []
    gaps, errors = [], []
    for seed in seeds:
        q, closed, gap, error = tracer.trace(seed, args.check)
        gaps.append(gap)
        errors.append(error)
        if not args.check:
            if not closed:
                raise ValueError(f'Curve did not close near {seed["id"]}')
            paths.extend(display_paths(tracer, q))
    for branch in 'QR':
        print(branch, sum(s['branch'] == branch for s in seeds), 'seeds')
    print('Minimum singular values for the presentation, section, and projection',
          np.min(gaps, axis=0))
    print('Largest incidence and sextic residuals', np.max(errors, axis=0))
    if args.check:
        return
    gradient = gradient_paths(record)
    if not gradient:
        raise ValueError('Missing trace of the normal derivative')
    paths.extend(gradient)
    path = ROOT / 'assets' / record['render']['divisorProgram']['curves']
    packet = encode(record, paths)
    path.write_bytes(packet)
    print(f'Wrote {len(packet):,} bytes to {path.name}')


if __name__ == '__main__':
    main()

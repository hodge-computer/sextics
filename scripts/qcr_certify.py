"""Check regular real points near the Pfaffian seeds using integer arithmetic.

Use --vertices to check every traced sample before simplification and packing.

The equations use t=s² and y=1/c directly. Fixing one spatial coordinate
makes the system square. An exact contraction test in a rational box verifies
that it contains a solution with invertible Jacobian. Thus the unpinned
system cuts a curve with nonzero spatial tangent. The continuation and
drawing beyond these boxes remain numerical.
"""

from decimal import Decimal
import math

import numpy as np


# Integer scales for the variables and an approximate inverse.
S = 10**86
B = 10**22


def equations(seed, plane, scale, nodes):
    """Clear constant denominators from the 25 polynomial equations."""
    m = 14*S*S
    d = (scale*S)**2
    branch = seed['branch']
    dens = ([m**3]*20 + [m*d*d, m*d*d, m*m*d*d,
                        m*d if branch == 'R' else S*d*d, S*S])
    common = math.lcm(*dens)
    weights = [common // e for e in dens]

    def run(q):
        h0, h1, h2, ell, form = [q[i:i+4] for i in range(0, 20, 4)]
        t, y = q[20:22]
        y = y*(m*m//S)
        x0, x1, x2, y0, y1, y2 = [sum(v*w for v, w in zip(row, q[22:])) for row in plane]
        p0, p1, p2 = x0*y0, x1*y1, x2*y2
        spatial = (x0*x0-y0*y0, x1*x1-y1*y1, -x2*x2, y2*y2)
        out = []
        for z in [*nodes, spatial]:
            a, b, c, e = z
            def dot(v):
                return v[0]*a + v[1]*b + v[2]*c + v[3]*e
            h, j, k, l, r = [14*S*dot(v) for v in (h0, h1, h2, ell, form)]
            tr = 14*t*dot(form)
            u, w = 2*m*a + 4*r, m*(5*a-3*b) - 4*tr
            v, g = 5*S*S*(c+2*e), 35*S*S*a
            minor = u*w-v*v+k*k
            if z is spatial:
                out.extend((p0*u + p1*(v-k) + p2*j, p0*(v+k) + p1*w + p2*(g-h),
                            minor-y*p2*p2, r if branch == 'R' else
                            S*(x0*x0 + y0*y0)**2 - t*(x1*x1 + y1*y1)**2,
                            sum(u*u for u in q[22:])-S*S))
            else:
                det = minor*l + u*(h*h-g*g) + w*j*j + 2*j*(v*h+g*k)
                cubic = a**3 + b**3 + c**3 + e**3 + 5*a*c*e
                out.append(det - y*(m*cubic-a*a*r+b*b*tr-c*e*l))
        return [v*w for v, w in zip(out, weights)]
    return run, common


def derivatives(run, q):
    # Each individual variable has exponent at most four. The centered
    # five-point difference therefore recovers the derivatives exactly.
    columns = []
    for i in range(26):
        def at(k):
            return run(q[:i] + [q[i]+k] + q[i+1:])
        columns.append([(a-8*b+8*c-d)*S
                        for a,b,c,d in zip(at(-2), at(-1), at(1), at(2))])
    return list(map(list, zip(*columns)))


def certify(seed, plane, nodes):
    decimal = [[Decimal(str(x)) for x in row] for row in plane]
    scale = 10**max(-x.as_tuple().exponent for row in decimal for x in row)
    plane = [[int(x*scale) for x in row] for row in decimal]
    if max(abs(x) for row in plane for x in row) > scale:
        raise ValueError('Plane entry outside the coefficient bound')
    nodes = np.sign(nodes).astype(int).tolist()
    run, common = equations(seed, plane, scale, nodes)
    q = seed['q'].copy()
    q[20] = seed['t']*math.exp(q[20])
    q[21] = seed['y']*math.exp(q[21])
    q = [n*S//d for x in q for n, d in [float(x).as_integer_ratio()]]
    rd = 12*common
    j0 = np.array([[v/rd for v in row] for row in derivatives(run, q)])
    pin = 22 + int(np.argmax(abs(np.linalg.svd(j0)[2][-1, 22:])))
    matrix = np.vstack((j0, np.eye(26)[pin]))
    inv = [[int(x*B) for x in row] for row in np.linalg.inv(matrix)]
    # Iteration merely proposes a center. The checks below are exact and
    # independent of the approximate inverse and initial guess algorithms.
    original = q.copy()
    for _ in range(20):
        residual = run(q) + [(q[pin]-original[pin])*(common//S)]
        if max(map(abs, residual))*10**65 < common:
            break
        q = [v - S*sum(a*b for a,b in zip(row, residual))//(B*common)
             for v,row in zip(q,inv)]
    else:
        raise ValueError('Residual exceeds 10^(-65)')
    if max(abs(a-b) for a,b in zip(q,original)) > S//10**4:
        raise ValueError('Center moved too far from the seed')
    if max(map(abs,q)) >= 99999*S or min(abs(q[20]),abs(q[21]))*10**8 < S:
        raise ValueError('Outside the affine coefficient chart')
    for i in (2,5):
        if abs(sum(a*b for a,b in zip(plane[i],q[22:])))*10**8 < S*scale:
            raise ValueError('Rank pivot too small')
    jac = derivatives(run, q) + [[rd*int(i==pin) for i in range(26)]]
    # Refresh the preconditioner at the corrected center before verification.
    matrix = np.array([[v/rd for v in row] for row in jac])
    inv = [[int(x*B) for x in row] for row in np.linalg.inv(matrix)]
    if max(sum(map(abs, row)) for row in inv) > 10**10*B:
        raise ValueError('Approximate inverse too large')
    cols = list(zip(*jac))
    for i, row in enumerate(inv):
        err = sum(abs(int(i==j)*B*rd - sum(a*b for a,b in zip(row,col)))
                  for j,col in enumerate(cols))
        if 4*err >= B*rd:
            raise ValueError('Approximate inverse failed its contraction test')

    # Each polynomial has total degree <=7 and coefficient 1-norm <10^9.
    # Indeed z has norm <=32, each of the five linear forms in z <=128,
    # the three-by-three matrix entries <=1024, and the cubic identity
    # is evaluated at integer nodes of size <=1. On the ball of radius
    # 10^(-50) all variables have size <=10^5. Each row Hessian has summed
    # absolute entries <=42*10^9*(10^5)^5. Multiplying by the ball radius
    # and inverse norm <=10^10 gives <1/4. Hence x -> x - inv*f(x) has
    # Lipschitz constant <1/2 there and moves the center by <10^(-55).
    return max(abs(a-b) for a, b in zip(q[22:], original[22:]))


def check_path(args):
    from qcr_curves import Tracer
    record, nodes, seed = args
    points, closed, _, _ = Tracer(record).trace(seed)
    if not closed or not np.array_equal(points[0], points[-1]):
        raise ValueError(f'Open path for {seed["id"]}')
    for row in points[:-1]:
        move = certify(dict(seed, q=row.tolist()), record['render']['planeMatrix'], nodes)
        # Include the contraction radius and the input rounding error.
        if move + S//10**50 + 1 >= S//10**9:
            raise ValueError('Spatial displacement bound exceeds 10^(-9)')
    return len(points)-1


def main():
    import argparse
    import itertools
    import json
    from qcr_curves import ROOT, INSTANCE, SEEDS, Z

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vertices', action='store_true')
    parser.add_argument('--jobs', type=int, default=1, help='workers for --vertices')
    args = parser.parse_args()
    record = json.loads((ROOT / 'assets/atlas' / INSTANCE / 'record.json').read_text())
    if record['render']['phaseSigns'] != [1, 1, -1, -1, -1, 1]:
        raise ValueError('Expected the paired imaginary phases')
    nodes = np.sign(Z).astype(int)
    # Independence modulo 5 implies independence over the rationals.
    m = np.array([np.prod(nodes[:, e], axis=1)
                  for e in itertools.combinations_with_replacement(range(4), 3)])
    for j in range(20):
        i = next(i for i in range(j, 20) if m[i, j] % 5)
        m[[i, j]] = m[[j, i]]
        m[j] = m[j]*pow(int(m[j, j]), -1, 5) % 5
        m[j+1:] = (m[j+1:] - m[j+1:, j, None]*m[j]) % 5

    seeds = json.loads(SEEDS.read_text())
    for seed in seeds:
        certify(seed, record['render']['planeMatrix'], nodes)
    print('Verified a nonsingular real point near each of', len(seeds), 'seeds.', flush=True)
    if args.vertices:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            total = sum(pool.map(check_path, ((record, nodes, seed) for seed in seeds)))
        print('Verified a nonsingular real point near each of', total, 'Pfaffian samples.')


if __name__ == '__main__':
    main()

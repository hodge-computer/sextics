"""Trace and pack the four decorative curve layers on the One reflection homepage.

For regeneration only, use Linux with Node.js, g++, OpenMP, GMP development
headers and the content requirements. After building the atlas, run
`python3 scripts/home_curves.py` at the repository root. Neither GMP nor the
generator is used in a normal build or in the browser.
"""

from collections import defaultdict
import ctypes as ct
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import time

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / 'assets/home-scene.json'
OUTPUT = ROOT / 'assets/meshes/home-curves.bin.gz'


def fingerprint(record):
    # The camera and palette can change independently of the physical curves.
    source = {k: record['render'][k] for k in (
        'planeMatrix', 'phaseSigns', 'displayScale', 'centerOriginal')}
    source['F'] = record['F']['terms']
    return hashlib.sha256(json.dumps(source, sort_keys=True, separators=(',', ':')).encode()).digest()


def validate_home_curves(path, record):
    raw = gzip.decompress(path.read_bytes())
    if len(raw) < 40 or raw[:4] != b'HCV1' or raw[8:40] != fingerprint(record):
        raise ValueError('Stale homepage curves. Run python3 scripts/home_curves.py.')
    count = struct.unpack_from('<I', raw, 4)[0]
    start = 40 + 4 * count
    if not count or start > len(raw):
        raise ValueError('Invalid homepage curve header')
    sizes = list(struct.iter_unpack('<HH', raw[40:start]))
    points = sum(n for n, _ in sizes)
    if (points > 250000 or len(raw) != start + 6 * points
            or min(n for n, _ in sizes) < 2 or {flag for _, flag in sizes} != {1, 2, 4, 8}):
        raise ValueError('Invalid homepage polylines')


def build_mesh(record):
    # Same real surface as the browser, before the renderer computes curvature.
    program = """
        require('./assets/slice-mesh.js');
        const config = JSON.parse(require('fs').readFileSync(0, 'utf8'));
        HodgeSliceMesh.build(config).then(({buffer, indexBuffer, meta}) => {
          process.stdout.write(Buffer.from(Uint32Array.of(meta.vertexCount).buffer));
          process.stdout.write(Buffer.from(buffer));
          process.stdout.write(Buffer.from(indexBuffer));
        });
    """
    config = {**record['render'], 'terms': record['F']['terms']}
    data = subprocess.check_output(['node', '-e', program], cwd=ROOT,
                                   input=json.dumps(config).encode())
    n, = struct.unpack_from('=I', data)
    vertices = np.frombuffer(data, 'f4', 9*n, 4).reshape(n, 9)[:, :3]
    triangles = np.frombuffer(data, 'u4', offset=4+36*n).reshape(-1, 3)
    return vertices.astype(float), triangles.astype(np.int64)


def unique_edges(pairs, n):
    a, b = np.sort(pairs, axis=-1).reshape(-1, 2).T
    ids, local = np.unique(n*a + b, return_inverse=True)
    return np.column_stack((ids // n, ids % n)), local.reshape(pairs.shape[:-1])


def subdivide(vertices, triangles):
    edges, local = unique_edges(triangles[:, [[0, 1], [1, 2], [2, 0]]], len(vertices))
    midpoints = vertices[edges].mean(axis=1)
    i, j, k = triangles.T
    a, b, c = local.T + len(vertices)
    children = [(i, a, c), (a, j, b), (c, b, k), (a, b, c)]
    return np.vstack((vertices, midpoints)), np.concatenate([np.column_stack(u) for u in children])


def split(triangles, values):
    """Each triangle with mixed signs contributes one segment across two edges."""
    neg = values[triangles] < 0
    count = neg.sum(axis=1)
    mixed = np.flatnonzero((count > 0) & (count < 3))
    odd = neg[mixed] == (count[mixed] == 1)[:, None]
    order = (odd.argmax(axis=1)[:, None] + np.arange(3)) % 3
    ids = triangles[mixed[:, None], order]
    edges, lines = unique_edges(ids[:, [[0, 1], [0, 2]]], len(values))
    return edges, lines, ids


class Tracer:
    def __init__(self, record, temp):
        render = record['render']
        self.matrix = np.array(render['planeMatrix'])
        self.center = np.array(render['centerOriginal'])
        self.scale = render['displayScale']
        sextic = ('X0**6 + X0**3*X1*Y0*Y1 + X1**6 + X1**3*X2*Y0*Y1'
                  ' + X2**6 + Y0**6 + Y1**6 + Y2**6')
        if record['F']['expression'] != sextic or render['phaseSigns'] != [1, 1, 1, -1, -1, -1]:
            raise ValueError('The bitangent calculation requires One reflection at (x,y,w,ia,ib,it).')
        binary = Path(temp) / 'bitangents.so'
        subprocess.run(['g++', '-O3', '-std=c++17', '-fPIC', '-shared', '-fopenmp',
                        str(ROOT / 'scripts/home-bitangents.cc'), '-lgmpxx', '-lgmp',
                        '-o', str(binary)], check=True)
        self.evaluate = ct.CDLL(str(binary)).evaluate
        self.evaluate.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_int, ct.c_int]
        self.evaluate.restype = None

    def physical(self, v, steps=4):
        """Lift display coordinates to S³ and take Newton steps tangent to the sphere."""
        q = v * self.scale + self.center
        r2 = (q*q).sum(axis=1, keepdims=True)
        u = np.hstack((2*q, r2-1)) / (1+r2)
        for _ in range(steps):
            x, y, w, a, b, t = (u @ self.matrix.T).T
            f = x**6 + y**6 + w**6 - a**6 - b**6 - t**6 - (x**3*y + y**3*w)*a*b
            grad = np.column_stack((
                6*x**5 - 3*x**2*y*a*b, 6*y**5 - (x**3 + 3*y*y*w)*a*b,
                6*w**5 - y**3*a*b, -6*a**5 - (x**3*y + y**3*w)*b,
                -6*b**5 - (x**3*y + y**3*w)*a, -6*t**5,
            )) @ self.matrix
            grad -= (6*f[:, None])*u
            u -= grad*(f/(grad*grad).sum(axis=1))[:, None]
            u /= np.linalg.norm(u, axis=1)[:, None]
        return u @ self.matrix.T, (u[:, :3]/(1-u[:, 3:4]) - self.center) / self.scale

    def crossing(self, v, edges, values, fn, steps):
        left, right = v[edges].transpose(1, 0, 2)
        neg = values[edges[:, 0]] < 0
        for _ in range(steps):
            mid = (left + right)*0.5
            same = (fn(self.physical(mid, 2)[0]) < 0) == neg
            left[same] = mid[same]
            right[~same] = mid[~same]
        return (left + right)*0.5

    def clip(self, v, points, faces, plane):
        """Clip a real sheet at one of t = ±x before evaluating the square root."""
        values = plane(points)
        edges, lines, ids = split(faces, values)
        cut = self.crossing(v, edges, values, plane, 27)
        inside = faces[(values[faces] >= 0).all(axis=1)]
        a, b, c = ids.T
        left, right = lines.T + len(v)
        first = values[a] >= 0
        faces = np.concatenate([inside, np.column_stack((a, left, right))[first],
                                np.column_stack((left, b, c))[~first],
                                np.column_stack((left, right, c))[~first]])
        keep, index = np.unique(faces, return_inverse=True)
        return (np.vstack((v, cut))[keep], np.vstack((points, self.physical(cut)[0]))[keep],
                index.reshape(-1, 3))

    def signs(self, points, sheet, bits=384):
        # Approach each clipping edge from t² > x², where the two sheets are real.
        p = np.array(points, dtype='float64', order='C', copy=True)
        p[:, 5] = np.copysign(np.maximum(abs(p[:, 5]), abs(p[:, 0])*(1 + 3e-10)), p[:, 5])
        result = np.empty(len(p), dtype='int8')
        self.evaluate(len(p), p.ctypes.data, result.ctypes.data, sheet, bits)
        return result

    def layers(self, v, faces):
        for _ in range(2):
            v, faces = subdivide(v, faces)
        points = np.concatenate([self.physical(chunk, 3)[0] for chunk in
                                 np.array_split(v, 1+len(v)//90000)])
        print(f'{len(v):,} samples on {len(faces):,} triangles', flush=True)

        def contour(fn):
            values = fn(points)
            edges, lines, _ = split(faces, values)
            crossing = self.crossing(v, edges, values, fn, 14)
            return self.physical(crossing)[1][lines]

        yield 4, contour(lambda p: p[:, 2])  # w
        for i in [0, 1, 3, 4]:               # extra chart factors x, y, a, b
            yield 8, contour(lambda p: p[:, i])
        for sign in [1, -1]:                 # g = x⁶ − t⁶
            yield 2, contour(lambda p: p[:, 5] + sign*p[:, 0])
        # Only the two regions with g < 0 have two real sheets. Tracing the
        # sheets separately avoids cancellations in their product. Like any
        # sign scan this can miss isolated zeros, tangencies and tiny loops.
        for sign in [1, -1]:
            args = self.clip(v, points, faces, lambda p: sign*(p[:, 5] + p[:, 0]))
            mesh, coords, tri = self.clip(*args, lambda p: sign*(p[:, 5] - p[:, 0]))
            for sheet in [1, -1]:
                values = self.signs(coords, sheet)
                if not np.array_equal(values, self.signs(coords, sheet, 768)):
                    raise ValueError('Unstable bitangent signs at sampled vertices')
                edges, lines, _ = split(tri, values)
                cut = self.crossing(mesh, edges, values, lambda p: self.signs(p, sheet), 10)
                yield 1, self.physical(cut)[1][lines]


def chains(edges):
    """Follow each edge once, stopping at junctions and closed loops."""
    vertices, ids = np.unique(edges.reshape(-1, 3), axis=0, return_inverse=True)
    links = defaultdict(list)
    for i, (a, b) in enumerate(ids.reshape(-1, 2)):
        links[a].append((i, b))
        links[b].append((i, a))
    marked = set()
    for start in sorted(links, key=lambda i: len(links[i]) == 2):
        for i, t in links[start]:
            if i in marked:
                continue
            path = [start, t]
            marked.add(i)
            while len(links[t]) == 2:
                (i, end), other = links[t]
                if i in marked:
                    i, end = other
                if i in marked:
                    break
                path.append(end)
                marked.add(i)
                t = end
            yield vertices[path]


def simplify(path):
    """Bound the deviation from each chord, and its length for the spatial index."""
    keep = [0, len(path)-1]
    stack = [tuple(keep)]
    while stack:
        i, j = stack.pop()
        if j-i < 2:
            continue
        v = path[j] - path[i]
        if v @ v >= 0.008**2:
            k = (i+j) // 2
        else:
            offset = path[i+1:j] - path[i]
            t = np.clip(offset @ v / max(v @ v, 1e-24), 0, 1)
            err = offset - t[:, None]*v
            dist2 = (err*err).sum(axis=1)
            k = dist2.argmax()
            if dist2[k] <= 0.000025**2:
                continue
            k += i+1
        keep.append(k)
        stack.extend([(i, k), (k, j)])
    return path[sorted(keep)]


def pack(record, layers):
    sizes, points = [], []
    for flag, segments in layers:
        print(f'Layer {flag} has {len(segments):,} segments', flush=True)
        for path in chains(segments):
            line = simplify(path)
            if len(line) > 65535 or not (np.abs(line) <= 1).all():
                raise ValueError('Polyline outside packing range')
            sizes.append((len(line), flag))
            points.append(np.rint(line*32767).astype('<i2'))
    # Modular first differences with the low and high bytes stored separately.
    xyz = np.concatenate(points)
    xyz[1:] -= xyz[:-1]
    planes = xyz.view('u1').reshape(-1, 2).T.tobytes()
    raw = (struct.pack('<4sI', b'HCV1', len(sizes)) + fingerprint(record)
           + np.asarray(sizes, dtype='<u2').tobytes() + planes)
    return gzip.compress(raw, compresslevel=9, mtime=0)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '6')
    start = time.monotonic()
    source = json.loads(RECORD.read_text())
    with tempfile.TemporaryDirectory() as folder:
        tracer = Tracer(source, folder)
        data = pack(source, tracer.layers(*build_mesh(source)))
        candidate = Path(folder) / OUTPUT.name
        candidate.write_bytes(data)
        validate_home_curves(candidate, source)
    OUTPUT.parent.mkdir(exist_ok=True)
    OUTPUT.write_bytes(data)
    print(f'Wrote {len(data):,} bytes in {time.monotonic()-start:.1f} seconds')

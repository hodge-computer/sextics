"""Packed polylines for the homepage illustration. See assets/packed-curves.js."""

import gzip
import hashlib
import json
import struct

import numpy as np


def fingerprint(record):
    # The camera and palette can change independently of the physical curves.
    source = {k: record['render'][k] for k in (
        'planeMatrix', 'phaseSigns', 'displayScale', 'centerOriginal')}
    source['F'] = record['F']['terms']
    return hashlib.sha256(json.dumps(source, sort_keys=True, separators=(',', ':')).encode()).digest()


def validate_curves(path, record, layers):
    raw = gzip.decompress(path.read_bytes())
    if len(raw) < 40 or raw[:4] != b'HCV1' or raw[8:40] != fingerprint(record):
        raise ValueError(f'Stale curve data in {path.name}. Regenerate it for this section.')
    count = struct.unpack_from('<I', raw, 4)[0]
    start = 40 + 4 * count
    if not count or start > len(raw):
        raise ValueError('Invalid saved curve header')
    sizes = list(struct.iter_unpack('<HH', raw[40:start]))
    points = sum(n for n, _ in sizes)
    if (points > 250000 or len(raw) != start + 6 * points
            or min(n for n, _ in sizes) < 2 or {flag for _, flag in sizes} != layers):
        raise ValueError('Invalid saved polylines')


def encode_curves(record, sizes, points):
    # Modular first differences with the low and high bytes stored separately.
    xyz = np.concatenate(points)
    xyz[1:] -= xyz[:-1]
    planes = xyz.view('u1').reshape(-1, 2).T.tobytes()
    raw = (struct.pack('<4sI', b'HCV1', len(sizes)) + fingerprint(record)
           + np.asarray(sizes, dtype='<u2').tobytes() + planes)
    return gzip.compress(raw, compresslevel=9, mtime=0)

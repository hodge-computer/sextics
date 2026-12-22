// Run after building the atlas, from the repository root.
//   node scripts/symmetric_curves.cjs <output.f32>
//   node scripts/symmetric_curves.cjs check
// The second command prints rounded samples and their signs for exact comparison.
// See https://github.com/hodge-computer/sextics/discussions/117#discussioncomment-20637922
// for the degree-342 polynomial and its relation to the three-conic field.
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const root = process.cwd();
require(path.join(root, 'assets/slice-mesh.js'));
const record = require(path.join(root, 'assets/atlas/symmetric-sextic-residual/record.json'));
const { render: r, F: { terms } } = record;
if (r.phaseSigns.join() !== '1,1,1,-1,-1,-1')
  throw Error('Expected the real X, imaginary Y section');
const output = process.argv[2];
if (process.argv.length !== 3) throw Error('Specify an output path or check');
if (output !== 'check' && fs.existsSync(output)) throw Error('Output path already exists');

// Real sign on the (+++---) section. No negative-phase coordinate is pre-multiplied by i.
function slopeSign(z) {
  const sq = (x) => x * x,
    cu = (x) => x * x * x,
    abs = Math.abs;
  const s = sq(z[0] + z[1] + z[2]),
    q = z[0] * z[1] + z[1] * z[2] + z[0] * z[2],
    t = -sq(z[3] + z[4] + z[5]),
    w = -(z[3] * z[4] + z[4] * z[5] + z[3] * z[5]);
  const X = s - 3 * q,
    Y = t - 3 * w;
  let l = sq((z[3] - z[4]) * (z[4] - z[5]) * (z[5] - z[3])),
    m = sq((z[0] - z[1]) * (z[1] - z[2]) * (z[2] - z[0]));
  if (m > l) {
    l /= m;
    m = 1;
  } else {
    m /= l;
    l = 1;
  }
  const A = -4 * cu(X),
    B = -4 * cu(Y),
    D = -25 * s * sq(5 * s - 9 * q),
    E = -25 * t * sq(5 * t - 9 * w);
  const C =
    143 * (cu(X) + cu(Y)) +
    459 * (sq(X) * q + sq(Y) * w) +
    297 * (X * sq(q) + Y * sq(w)) +
    27 * (cu(q) + cu(w)) +
    (1215 / 7) * q * w * (q + 2 * w);
  // Substitute U=1+l*x, V=1+m*x in e. With max(l,m)=1 the coefficients
  // stay bounded even at extreme slopes. Deflate by the largest real root
  // in absolute value to avoid losing a small one.
  const h = A * l + B * m,
    g = A + B + C;
  const a = h * l * m,
    b = g * l * m + h * (l + m),
    c = g * (l + m) + h + D * m + E * l,
    d = g + D + E;
  const p = b * b - 3 * a * c,
    r = 2 * cu(b) - 9 * a * b * c + 27 * a * a * d;
  const disc =
    b * b * c * c -
    4 * a * cu(c) -
    4 * cu(b) * d -
    27 * a * a * d * d +
    18 * a * b * c * d;
  let root;
  if (disc > 0) {
    const theta = Math.atan2(Math.sqrt(27 * disc) * abs(a), -r) / 3;
    const f = 2 * Math.sqrt(p);
    const left = f * Math.cos(theta + (2 * Math.PI) / 3) - b,
      right = f * Math.cos(theta) - b;
    root = (abs(left) > abs(right) ? left : right) / (3 * a);
  } else {
    const f = Math.cbrt(
      (-r - (r < 0 ? -1 : 1) * Math.sqrt(-27 * disc) * abs(a)) / 2,
    );
    root = (f + (f ? p / f : 0) - b) / (3 * a);
  }
  function improve(x) {
    for (let j = 0; j < 3; j++)
      x -= (((a * x + b) * x + c) * x + d) / ((3 * a * x + 2 * b) * x + c);
    return x;
  }
  root = improve(root);
  function sheet(x) {
    let u = 1 + l * x,
      v = 1 + m * x;
    for (let j = 0; j < 2; j++) {
      const f = (A * u + B * v + C) * u * v + D * v + E * u;
      const dr =
        ((2 * A * u + B * v + C) * v + E) * l +
        ((A * u + 2 * B * v + C) * u + D) * m;
      u -= l * (f / dr);
      v -= m * (f / dr);
    }
    // Taylor coefficients with u and v held fixed, in coordinates X,q,Y,w.
    const uv = u * v,
      dd = -25 * v,
      ee = -25 * u;
    const xxx = (143 - 4 * u) * uv + 25 * dd,
      xxq = 459 * uv + 135 * dd,
      xqq = 297 * uv + 216 * dd,
      qqq = 27 * uv + 108 * dd;
    const yyy = (143 - 4 * v) * uv + 25 * ee,
      yyw = 459 * uv + 135 * ee,
      yww = 297 * uv + 216 * ee;
    const fxx = 3 * xxx * X + xxq * q,
      fxq = 2 * (xxq * X + xqq * q),
      fqq = xqq * X + 3 * qqq * q + (1215 / 7) * w * uv,
      fyy = 3 * yyy * Y + yyw * w;
    const fx = fxx * X + (fxq * q) / 2,
      fq = (fxq * X) / 2 + fqq * q + (1215 / 7) * w * (q + 2 * w) * uv,
      fy = fyy * Y + yyw * Y * w + yww * w * w;
    const www = 27 * uv + 108 * ee,
      mix = (1215 / 7) * uv;
    const fyw = 2 * (yyw * Y + yww * w),
      fww = yww * Y + 3 * www * w + 2 * mix * q,
      fqw = 2 * mix * (q + 2 * w);
    const fw = (fyw * Y) / 2 + fww * w + mix * q * (q + 2 * w);
    // The direction plane is the tangent space modulo the point.
    // Work in the best-conditioned affine chart, including at W = 0.
    const point = [X, q, Y, w],
      grad = [fx, fq, fy, fw];
    let frame = 0;
    for (let i = 1; i < 4; i++)
      if (abs(point[i]) > abs(point[frame])) frame = i;
    let k = (frame + 1) % 4;
    for (let i = 0; i < 4; i++)
      if (i !== frame && abs(grad[i]) > abs(grad[k])) k = i;
    let i = (frame + 1) % 4;
    if (i === k) i = (i + 1) % 4;
    const other = 6 - i - k - frame,
      j = [0, 0, 0, 0],
      o = [0, 0, 0, 0];
    j[i] = 1;
    o[other] = 1;
    j[k] = -grad[i] / grad[k];
    o[k] = -grad[other] / grad[k];
    const quad = (x, q, y, w) =>
      fxx * x * x +
      fxq * x * q +
      fqq * q * q +
      fyy * y * y +
      fyw * y * w +
      fww * w * w +
      fqw * q * w;
    const cubic = (x, q, y, w) =>
      xxx * cu(x) +
      xxq * x * x * q +
      xqq * x * q * q +
      qqq * cu(q) +
      yyy * cu(y) +
      yyw * y * y * w +
      yww * y * w * w +
      www * cu(w) +
      mix * q * w * (q + 2 * w);
    let q0 = quad(...j),
      q2 = quad(...o);
    const q1 =
      quad(j[0] + o[0], j[1] + o[1], j[2] + o[2], j[3] + o[3]) - q0 - q2;
    let c0 = cubic(...j),
      c3 = cubic(...o);
    const cp = cubic(j[0] + o[0], j[1] + o[1], j[2] + o[2], j[3] + o[3]),
      cm = cubic(j[0] - o[0], j[1] - o[1], j[2] - o[2], j[3] - o[3]);
    let c1 = (cp - cm) / 2 - c3,
      c2 = (cp + cm) / 2 - c0;
    // The pseudo-remainder r0 + r1*z gives the binary resultant times
    // q2 squared. Use the larger leading coefficient in the reduction.
    if (abs(q0) > abs(q2)) {
      [q0, q2] = [q2, q0];
      [c0, c3] = [c3, c0];
      [c1, c2] = [c2, c1];
    }
    const r0 = q2 * q2 * c0 - q0 * (q2 * c2 - q1 * c3),
      r1 = q2 * q2 * c1 - q2 * q0 * c3 - q1 * (q2 * c2 - q1 * c3);
    return Math.sign(q2 * r0 * r0 - q1 * r0 * r1 + q0 * r1 * r1);
  }
  // Conjugate sheets contribute a positive product. For k=m/l > 0,
  // product(V) = -k E (k-1)/(A+kB). In the polynomial quotient the odd
  // powers of product(V), k-1 and A+kB therefore give one minus sign.
  let out = -sheet(root);
  if (disc > 0) {
    const v = -d / root,
      k = (v - c) / root;
    const u =
      -(k + (k < 0 ? -1 : 1) * Math.sqrt(Math.max(0, k * k - 4 * a * v))) / 2;
    out *= sheet(improve(u / a)) * sheet(improve(v / u));
  }
  return out;
}

const { gradient } = HodgeSliceMesh.evaluator(
  HodgeSliceMesh.restrict(terms, r.planeMatrix, r.phaseSigns),
);
function sphere(v) {
  const [x, y, z] = v.map((a, k) => a * r.displayScale + r.centerOriginal[k]),
    t = 2 / (1 + x * x + y * y + z * z);
  return [x * t, y * t, z * t, 1 - t];
}

function coordinates(s) {
  return r.planeMatrix.map(p => p[0] * s[0] + p[1] * s[1] + p[2] * s[2] + p[3] * s[3]);
}

// Bring each new midpoint back to the sextic on the unit sphere before
// testing it or subdividing further. Adjacent faces share the same points.
let calls = 0;
function sample(v) {
  const s = sphere(v), g = [0, 0, 0, 0];
  for (let j = 0; j < 3; j++) {
    const f = gradient(s, g);
    let norm = 0;
    for (let k = 0; k < 4; k++) {
      g[k] -= 6 * f * s[k];
      norm += g[k] ** 2;
    }
    if (f * f < 1e-27 * norm) break;
    const scale = f / norm,
      unit = 1 / Math.sqrt(1 + f * scale);
    for (let k = 0; k < 4; k++) s[k] = (s[k] - scale * g[k]) * unit;
  }
  const sign = slopeSign(coordinates(s));
  if (!sign) throw Error('Indeterminate sign at ' + v.join(','));
  calls++;
  const p = s.slice(0, 3).map((v, k) => (v / (1 - s[3]) - r.centerOriginal[k]) / r.displayScale);
  return [sign, p];
}

async function trace() {
  const mesh = await HodgeSliceMesh.build({ ...r, terms, resolution: 128 });
  const V = new Float32Array(mesh.buffer),
    I = new Uint32Array(mesh.indexBuffer);
  if (output === 'check') {
    const coords = [];
    for (let i = 0; i < V.length; i += 9 * 68) {
      const s = sphere(Array.from(V.slice(i, i + 3)));
      const u = coordinates(s).map(x => Math.round(1e7 * x));
      coords.push([u, slopeSign(u)]);
    }
    console.log(JSON.stringify(coords));
    return;
  }
  // Refine all faces to capture multiple crossings on a coarse edge.
  const levels = 5;
  const mid = (a, b) => [
    (a[0] + b[0]) / 2,
    (a[1] + b[1]) / 2,
    (a[2] + b[2]) / 2,
  ];
  const diff = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const key = (a) => a.join(',');
  const adj = new Map();
  let edges = 0;
  function cut(a, b) {
    for (let i = 0; i < 8; i++) {
      const m = sample(mid(a[1], b[1]));
      if (m[0] === a[0]) a = m;
      else b = m;
    }
    return mid(a[1], b[1]);
  }
  function link(a, b) {
    const k = key(a);
    if (!adj.has(k)) adj.set(k, [a, []]);
    adj.get(k)[1].push(key(b));
  }
  function tri(a, b, c, depth) {
    if (depth > 0) {
      const x = sample(mid(a[1], b[1])),
        y = sample(mid(b[1], c[1])),
        z = sample(mid(c[1], a[1]));
      tri(a, x, z, depth - 1);
      tri(x, b, y, depth - 1);
      tri(z, y, c, depth - 1);
      tri(x, y, z, depth - 1);
    } else if (a[0] !== b[0] || a[0] !== c[0]) {
      const p = a[0] !== b[0] ? cut(a, b) : cut(a, c),
        q = b[0] !== c[0] ? cut(b, c) : cut(a, c);
      link(p, q);
      link(q, p);
      edges++;
    }
  }
  const pts = Array.from({ length: V.length / 9 }, (_, i) =>
    sample(Array.from(V.slice(i * 9, i * 9 + 3))),
  );
  console.time('trace');
  for (let i = 0; i < I.length; i += 3)
    tri(pts[I[i]], pts[I[i + 1]], pts[I[i + 2]], levels);
  for (const [, neighbors] of adj.values())
    if (neighbors.length !== 2) throw Error('Expected a union of closed contours');

  // Simplify each contour to display precision. Tiny contours become
  // point marks. The seventh float is the atlas highlight layer.
  const out = [];
  function reduce(line, i, j) {
    let err = 0,
      idx;
    const a = line[i],
      b = line[j],
      d = diff(b, a);
    for (let k = i + 1; k < j; k++) {
      const s = diff(line[k], a),
        t = Math.max(0, Math.min(1, dot(s, d) / (dot(d, d) || 1)));
      const e = dot(s, s) - 2 * t * dot(s, d) + t * t * dot(d, d);
      if (e > err) {
        err = e;
        idx = k;
      }
    }
    if (err > 0.00028 ** 2) {
      reduce(line, i, idx);
      reduce(line, idx, j);
    } else out.push(...a, ...b, 1);
  }
  let loops = 0;
  for (const [start, [p]] of adj) {
    const line = [p];
    let k = start;
    do {
      const [, ns] = adj.get(k);
      adj.delete(k);
      k = ns.find((a) => adj.has(a));
      if (k) line.push(adj.get(k)[0]);
    } while (k);
    line.push(p);
    loops++;
    reduce(line, 0, line.length - 1);
  }
  console.timeEnd('trace');
  console.log({ loops, calls, edges, count: out.length / 7 });
  fs.writeFileSync(output, Float32Array.from(out), { flag: 'wx' });
}
trace();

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
  // Put (U,V)=(1+l*h,1+m*h). Solve for the largest real root first.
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
    if (abs(q0) > abs(q2)) {
      [q0, q2] = [q2, q0];
      [c0, c3] = [c3, c0];
      [c1, c2] = [c2, c1];
    }
    const r0 = q2 * q2 * c0 - q0 * (q2 * c2 - q1 * c3),
      r1 = q2 * q2 * c1 - q2 * q0 * c3 - q1 * (q2 * c2 - q1 * c3);
    return Math.sign(q2 * r0 * r0 - q1 * r0 * r1 + q0 * r1 * r1);
  }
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
globalThis.slopeSign = slopeSign;

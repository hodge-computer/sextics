const fs = require("fs");
const path = require("path");
const root = process.cwd();
require(path.join(root, "assets/slice-mesh.js"));
require("./slope.cjs");
const r = require(path.join(root, "slices/symmetric-sextic-residual.json"));
function sexticTerms() {
  const vars = Array.from({length:6}, (_,i) =>
    Array.from({length:6}, (_,j) => +(i === j)));
  const sum = (...vs) => vars.map((_,i) => vs.reduce((n,v) => n+v[i],0));
  const pairs = i => [sum(vars[i],vars[i+1]),sum(vars[i],vars[i+2]),sum(vars[i+1],vars[i+2])];
  const X = pairs(0), Y = pairs(3);
  const counts = new Map();
  for(const [block,other,weight] of [[X,Y,5],[Y,X,10]])
    for(const u of block) for(const v of block) for(const w of other) {
      const key = sum(u,v,w).join("");
      counts.set(key,(counts.get(key)||0)+weight);
    }
  const terms = vars.map(v => ["1",v.map(n => 6*n)]);
  for (const [key,n] of counts) terms.push([n+"/7",Array.from(key,Number)]);
  return terms.sort((a,b) => b[1].join("").localeCompare(a[1].join("")));
}
const terms = sexticTerms();
const { gradient } = HodgeSliceMesh.evaluator(
  HodgeSliceMesh.restrict(terms, r.planeMatrix, r.phaseSigns),
);
let calls = 0;
function sample(v) {
  const [x, y, z] = v.map((a, k) => a * r.displayScale + r.centerOriginal[k]),
    t = 2 / (1 + x * x + y * y + z * z);
  const s = [x * t, y * t, z * t, 1 - t],
    g = [0, 0, 0, 0];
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
  const a = r.planeMatrix.map(
    (p) => p[0] * s[0] + p[1] * s[1] + p[2] * s[2] + p[3] * s[3],
  );
  const sign = slopeSign(a);
  if (!sign) throw Error("bad sign");
  calls++;
  return [
    sign,
    s
      .slice(0, 3)
      .map((v, k) => (v / (1 - s[3]) - r.centerOriginal[k]) / r.displayScale),
  ];
}
async function trace() {
  const mesh = await HodgeSliceMesh.build({ ...r, terms, resolution: 128 });
  const V = new Float32Array(mesh.buffer),
    I = new Uint32Array(mesh.indexBuffer);
  if (process.argv[2] === "check") {
    const coords = [];
    for (let i = 0; i < V.length; i += 9 * 68) {
      const [x, y, z] = Array.from(V.slice(i, i + 3)).map(
        (a, k) => a * r.displayScale + r.centerOriginal[k],
      );
      const t = 2 / (1 + x * x + y * y + z * z),
        s = [x * t, y * t, z * t, 1 - t];
      const u = r.planeMatrix.map((p) =>
        Math.round(
          1e7 * (p[0] * s[0] + p[1] * s[1] + p[2] * s[2] + p[3] * s[3]),
        ),
      );
      coords.push([u, slopeSign(u)]);
    }
    console.log(JSON.stringify(coords));
    return;
  }
  const lev = 5;
  const mid = (a, b) => [
    (a[0] + b[0]) / 2,
    (a[1] + b[1]) / 2,
    (a[2] + b[2]) / 2,
  ];
  const diff = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const key = (a) => a.join(",");
  let adj = new Map(),
    edges = 0;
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
    } else if (a[0] != b[0] || a[0] != c[0]) {
      const p = a[0] != b[0] ? cut(a, b) : cut(a, c),
        q = b[0] != c[0] ? cut(b, c) : cut(a, c);
      link(p, q);
      link(q, p);
      edges++;
    }
  }
  const pts = Array.from({ length: V.length / 9 }, (_, i) =>
    sample(Array.from(V.slice(i * 9, i * 9 + 3))),
  );
  console.time("trace");
  for (let i = 0; i < I.length; i += 3)
    tri(pts[I[i]], pts[I[i + 1]], pts[I[i + 2]], lev);
  if (Array.from(adj.values()).some((p) => p[1].length !== 2))
    throw Error("Nonregular trace graph");
  const out = [];
  function reduce(line, i, j) {
    let err = 0,
      idx;
    let a = line[i],
      b = line[j],
      d = diff(b, a);
    for (let k = i + 1; k < j; k++) {
      let s = diff(line[k], a),
        t = Math.max(0, Math.min(1, dot(s, d) / (dot(d, d) || 1)));
      let e = dot(s, s) - 2 * t * dot(s, d) + t * t * dot(d, d);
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
    let line = [p],
      k = start;
    do {
      let [pt, ns] = adj.get(k);
      adj.delete(k);
      k = ns.find((a) => adj.has(a));
      if (k) line.push(adj.get(k)[0]);
    } while (k);
    line.push(p);
    loops++;
    reduce(line, 0, line.length - 1);
  }
  console.timeEnd("trace");
  console.log({ loops, calls, edges, count: out.length / 7 });
  if (process.argv[2])
    fs.writeFileSync(process.argv[2], Float32Array.from(out), { flag: "wx" });
}
trace();

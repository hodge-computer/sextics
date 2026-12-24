/* Trace the real zero set of the saved divisor on a locally generated atlas mesh.
   The result is display geometry only. The certificate and any checked
   restriction to the selected plane remain the source of the equations. */
((root) => {
  'use strict';

  // Compile once per slice. Separate real and imaginary parts algebraically so
  // the inner loop only needs scalar additions and multiplications.
  function compile(formula, signs) {
    const nodes = [], keys = new Map();
    function node(op, a, b) {
      const key = op + ':' + a + ':' + b;
      if (keys.has(key)) return keys.get(key);
      keys.set(key, nodes.length);
      nodes.push([op, a, b]);
      return nodes.length - 1;
    }
    const constant = (x) => node('c', x);
    const zero = constant(0), one = constant(1);
    const axes = signs.map((_, i) => node('x', i));
    const z = axes.map((x, i) => signs[i] < 0 ? [zero, x] : [x, zero]);
    const number = (i) => nodes[i][0] === 'c' ? nodes[i][1] : null;
    function mul(a, b) {
      if (a === zero || b === zero) return zero;
      if (a === one) return b;
      if (b === one) return a;
      if (number(a) !== null && number(b) !== null) return constant(number(a) * number(b));
      return node('*', Math.min(a, b), Math.max(a, b));
    }
    function add(a, b) {
      if (a === zero) return b;
      if (b === zero) return a;
      if (number(a) !== null && number(b) !== null) return constant(number(a) + number(b));
      return node('+', Math.min(a, b), Math.max(a, b));
    }
    const plus = ([a, b], [c, d]) => [add(a, c), add(b, d)];
    const times = ([a, b], [c, d]) => [
      add(mul(a, c), mul(constant(-1), mul(b, d))), add(mul(a, d), mul(b, c))
    ];
    function power(x, n) {
      if (n === 0) return [one, zero];
      if (n === 1) return x;
      if (n % 2) return times(x, power(x, n - 1));
      const y = power(x, n / 2);
      return times(y, y);
    }
    // Split differences of scaled squares. A single sign test on their
    // product could overlook the two branches where they meet.
    function square(i, scale = 1) {
      const [op, a, b] = nodes[i];
      if (op !== '*') return null;
      if (a === b) return [a, scale];
      if (number(a) !== null) return square(b, scale * number(a));
      if (number(b) !== null) return square(a, scale * number(b));
      const l = square(a), r = square(b);
      return l && r ? [mul(l[0], r[0]), scale * l[1] * r[1]] : null;
    }
    const factors = [], seen = new Set();
    function collect([re, im]) {
      if (re !== zero && im !== zero) {
        if (!factors.some(([a, b]) => re === a && im === b)) factors.push([re, im]);
        return;
      }
      const i = re === zero ? im : re;
      if (seen.has(i)) return;
      seen.add(i);
      const [op, a, b] = nodes[i];
      if (op === 'c') return;
      if (op === '*') {
        collect([a, zero]);
        collect([b, zero]);
        return;
      }
      if (op === '+') {
        const x = square(a), y = square(b);
        if (x && y && x[1] * y[1] < 0) {
          const r = Math.sqrt(-y[1] / x[1]);
          collect([add(x[0], mul(constant(r), y[0])), zero]);
          collect([add(x[0], mul(constant(-r), y[0])), zero]);
          return;
        }
      }
      factors.push([i, zero]);
    }
    const p = [];
    for (const [op, a, b] of formula.nodes) {
      if (op === 'variable') p.push(z[a]);
      else if (op === 'rational') {
        const [n, d = 1] = a.split('/').map(Number);
        p.push([constant(n / d), zero]);
      } else if (op === 'sqrt')
        p.push(a < 0 ? [zero, constant(Math.sqrt(-a))] : [constant(Math.sqrt(a)), zero]);
      else if (op === 'add') p.push(plus(p[a], p[b]));
      else if (op === 'mul') p.push(times(p[a], p[b]));
      else if (op === 'pow') p.push(power(p[a], b));
      else throw new Error('Unknown divisor instruction.');
    }
    // Products and powers have the union of their factors' supports.
    // Split before tracing to retain even multiplicities and complex factors.
    const visited = new Set();
    function split(i) {
      if (visited.has(i)) return;
      visited.add(i);
      const [op, a, b] = formula.nodes[i];
      if (op === 'mul') {
        split(a);
        split(b);
      } else if (op === 'pow') split(a);
      else collect(p[i]);
    }
    split(formula.output);
    // A multiple isolated root may have no sign change in either component.
    // Detect coordinate pairs that make both vanish directly in the expression tree.
    const values = new Float64Array(nodes.length);
    const originalCount = factors.length;
    for (const [re, im] of factors.slice()) {
      if (!im) continue;
      function vanishes(i, j) {
        const forced = [];
        for (const [op, a, b] of nodes)
          forced.push(op === 'c' ? a === 0 : op === 'x' ? a === i || a === j :
            op === '+' ? forced[a] && forced[b] : forced[a] || forced[b]);
        return forced[re] && forced[im];
      }
      for (let i = 0; i < 6; i++) for (let j = i + 1; j < 6; j++)
        if (vanishes(i, j) && !vanishes(i, i) && !vanishes(j, j))
          collect([axes[i], axes[j]]);
    }
    // Store one small arithmetic program for all samples, independent of
    // the graphics driver. Each instruction gives a destination and two inputs.
    const code = [];
    nodes.forEach(([op, a, b], i) => {
      if (op === 'c') values[i] = a;
      if (op === '+' || op === '*') code.push(i, op === '+', a, b);
    });
    const program = Int32Array.from(code);
    // Each contour uses just one factor. Multiple factors can have
    // almost disjoint arithmetic, so discard unrelated instructions.
    function subprogram(indices) {
      const needed = new Uint8Array(nodes.length);
      for (const i of indices) needed[i] = 1;
      for (let i = program.length - 4; i >= 0; i -= 4)
        if (needed[program[i]]) needed[program[i + 2]] = needed[program[i + 3]] = 1;
      return program.filter((_, i) => needed[program[i - i % 4]]);
    }
    let activeOps = program;
    function select(re, im) {
      if (factors.length > 1)
        activeOps = subprogram([re, im]);
    }
    function evaluate(plane, s) {
      for (let j = 0; j < 6; j++) {
        const b = plane[j];
        values[axes[j]] = b[0] * s[0] + b[1] * s[1] + b[2] * s[2] + b[3] * s[3];
      }
      const ops = activeOps;
      for (let i = 0; i < ops.length; i += 4) {
        const a = values[ops[i + 2]], b = values[ops[i + 3]];
        values[ops[i]] = ops[i + 1] ? a + b : a * b;
      }
    }
    return { evaluate, select, values, factors, originalCount };
  }

  async function build({ record, mesh, checkpoint = async () => {} }) {
    const { planeMatrix, phaseSigns, displayScale, centerOriginal, vertexCount } = mesh.meta;
    const { divisorProgram } = record.render;
    if (!divisorProgram) return new Float32Array();
    const { evaluate, select, values, factors, originalCount } = compile(divisorProgram, phaseSigns);
    const { restrict, evaluator } = root.HodgeSliceMesh;
    const { gradient } = evaluator(restrict(record.F, planeMatrix, phaseSigns));
    const vertices = new Float32Array(mesh.buffer), indices = new Uint32Array(mesh.indexBuffer);
    const s = new Float64Array(4), g = new Float64Array(4);
    // Project toward F=0 on the unit sphere before testing the sign of D,
    // in particular at points inside a flat mesh triangle.
    function sample(x, y, z, steps = 3) {
      x = displayScale * x + centerOriginal[0];
      y = displayScale * y + centerOriginal[1];
      z = displayScale * z + centerOriginal[2];
      const t = 2 / (1 + x * x + y * y + z * z);
      s[0] = x * t;
      s[1] = y * t;
      s[2] = z * t;
      s[3] = 1 - t;
      project(steps);
    }
    function project(steps) {
      for (let step = 0; step < steps; step++) {
        const f = gradient(s, g);
        // The radial derivative of a homogeneous sextic is 6F.
        let norm = 0;
        for (let k = 0; k < 4; k++) {
          g[k] -= 6 * f * s[k];
          norm += g[k] * g[k];
        }
        if (!(norm > 0) || f * f < norm * 1e-26) break;
        const length = Math.sqrt(norm);
        const shift = Math.min(0.025, Math.abs(f) / length);
        const scale = Math.sign(f) * shift / length;
        const unit = 1 / Math.sqrt(1 + shift * shift);
        for (let k = 0; k < 4; k++) s[k] = (s[k] - scale * g[k]) * unit;
      }
      evaluate(planeMatrix, s);
    }

    // Mesh vertices have already been projected. One step suffices to
    // compensate for rounding their storage to single precision.
    const samples = factors.map(() => new Float64Array(vertexCount));
    for (let i = 0; i < vertexCount; i++) {
      if (!(i % 64)) await checkpoint();
      sample(vertices[9 * i], vertices[9 * i + 1], vertices[9 * i + 2], 1);
      for (let j = 0; j < factors.length; j++) samples[j][i] = values[factors[j][0]];
    }
    const segments = [], marks = [];
    // Use a pivoted orthogonal projection to find two axes tangent to S³ ∩ {F = 0}.
    function tangent(previous = [0, 0, 0, 0]) {
      let pivot = 0, length = 0;
      for (let k = 0; k < 4; k++) {
        const norm = 1 - s[k] ** 2 - g[k] ** 2 - previous[k] ** 2;
        if (norm > length) {
          pivot = k;
          length = norm;
        }
      }
      return s.map((a, k) =>
        ((k === pivot ? 1 : 0) - a * s[pivot] - g[k] * g[pivot] - previous[k] * previous[pivot]) /
        Math.sqrt(length));
    }
    // A sign change in Im D along a chord of Re D = 0 is only a seed.
    // Solve for both parts on the surface and keep only nearby, converged roots.
    function isolated(x, y, z, re, im) {
      function slope(axis) {
        const h = 1e-6;
        evaluate(planeMatrix, s.map((v, k) => v + h * axis[k]));
        const a = values[re], b = values[im];
        evaluate(planeMatrix, s.map((v, k) => v - h * axis[k]));
        return [(a - values[re]) / (2 * h), (b - values[im]) / (2 * h)];
      }
      sample(x, y, z, 6);
      for (let step = 0; step < 12; step++) {
        const f = gradient(s, g), norm = Math.hypot(...g);
        if (!(Math.abs(f) < 1e-9 * norm)) return;
        for (let k = 0; k < 4; k++) g[k] /= norm;
        const u = tangent(), v = tangent(u);
        const a = values[re], b = values[im];
        const [c, e] = slope(u), [d, h] = slope(v);
        const det = c * h - d * e;
        if (!(Math.abs(det) > 1e-6 * Math.hypot(c, d) * Math.hypot(e, h))) return;
        const du = (b * d - a * h) / det, dv = (a * e - b * c) / det;
        const move = Math.hypot(du, dv);
        const point = centerOriginal.map((o, k) => (s[k] / (1 - s[3]) - o) / displayScale);
        const distance = (p) => Math.hypot(point[0] - p[0], point[1] - p[1], point[2] - p[2]);
        if (!(distance([x, y, z]) < .01)) return;
        if (move < 1e-8) {
          if (marks.some(p => distance(p) < 1e-5)) return;
          marks.push(point);
          segments.push(...point, ...point, 1);
          return;
        }
        const scale = Math.min(1, .01 / move);
        const normal = Math.hypot(1, scale * move);
        for (let k = 0; k < 4; k++) s[k] = (s[k] + scale * (du * u[k] + dv * v[k])) / normal;
        project(4);
      }
    }
    for (let j = 0; j < factors.length; j++) {
      const [re, im] = factors[j], signs = samples[j];
      select(re, im);
      // Refine each triangle that straddles a zero or whose samples change
      // by a factor of four. In that band sample the three edge midpoints
      // on F=0, which can reveal two nearby crossings of a single edge.
      // This is a finite sampling heuristic and can still miss small loops.
      const active = new Uint8Array(vertexCount);
      for (let i = 0; i < indices.length; i += 3) {
        if (!(i % 12288)) await checkpoint();
        const a = indices[i], b = indices[i + 1], c = indices[i + 2];
        const lo = Math.min(signs[a], signs[b], signs[c]);
        const hi = Math.max(signs[a], signs[b], signs[c]);
        if (lo !== hi && lo * 4 <= hi && hi * 4 >= lo)
          active[a] = active[b] = active[c] = 1;
      }
      // Adjacent triangles must agree on which edges to split. Cache both
      // midpoints and crossings by unordered vertex pair. New vertices
      // append (x, y, z, factor value) in the compact extra array.
      const cache = new Map(), mids = new Map(), extra = [];
      function pos(i, k) {
        return i < vertexCount ? vertices[9 * i + k] : extra[4 * (i - vertexCount) + k];
      }
      const value = (i) => i < vertexCount ? signs[i] : extra[4 * (i - vertexCount) + 3];
      function mid(a, b) {
        const key = a < b ? a * vertexCount + b : b * vertexCount + a;
        const old = mids.get(key);
        if (old !== undefined) return old;
        const m = vertexCount + extra.length / 4;
        const x = (pos(a, 0) + pos(b, 0)) / 2;
        const y = (pos(a, 1) + pos(b, 1)) / 2;
        const z = (pos(a, 2) + pos(b, 2)) / 2;
        // At the outer boundary, keep the original sign on unsplit edges.
        const split = active[a] && active[b];
        if (split) sample(x, y, z);
        extra.push(x, y, z, split ? values[re] : (signs[a] + signs[b]) / 2);
        mids.set(key, m);
        return m;
      }
      // Each face can contribute at most three new vertices.
      const stride = vertexCount + indices.length;
      function crossing(a, b) {
        const key = a < b ? a * stride + b : b * stride + a;
        if (cache.has(key)) return cache.get(key);
        const negative = value(a) < 0;
        const x = pos(a, 0), y = pos(a, 1), z = pos(a, 2);
        const dx = pos(b, 0) - x, dy = pos(b, 1) - y, dz = pos(b, 2) - z;
        // Bracket the crossing, then use a secant step inside the bracket.
        let lo = 0, hi = 1, left = value(a), right = value(b);
        for (let step = 0; step < 7; step++) {
          const t = (lo + hi) / 2;
          sample(x + dx * t, y + dy * t, z + dz * t);
          if ((values[re] < 0) === negative) {
            lo = t;
            left = values[re];
          } else {
            hi = t;
            right = values[re];
          }
        }
        const t = lo + (hi - lo) * (left / (left - right));
        sample(x + dx * t, y + dy * t, z + dz * t);
        const point = [0, 0, 0, values[im]];
        for (let k = 0; k < 3; k++)
          point[k] = (s[k] / (1 - s[3]) - centerOriginal[k]) / displayScale;
        cache.set(key, point);
        return point;
      }
      function trace(a, b, c) {
        const u = value(a) < 0, v = value(b) < 0, w = value(c) < 0;
        if (u === v && v === w) return;
        const p = u !== v ? crossing(a, b) : crossing(a, c);
        const q = v !== w ? crossing(b, c) : crossing(a, c);
        if (im && (p[3] || q[3])) {
          // A genuinely complex factor needs both parts zero. Isolated
          // intersections are encoded as zero-length segments.
          if (p[3] && q[3] && (p[3] < 0) === (q[3] < 0)) return;
          const t = p[3] / (p[3] - q[3]);
          const x = p[0] + (q[0] - p[0]) * t;
          const y = p[1] + (q[1] - p[1]) * t;
          const z = p[2] + (q[2] - p[2]) * t;
          isolated(x, y, z, re, im);
        } else if (j < originalCount) {
          // Auxiliary coordinate pairs only contribute isolated marks.
          // Float32 rounding can collapse segments between close roots.
          // Avoid drawing these as spurious isolated points.
          if (Math.fround(p[0]) === Math.fround(q[0]) &&
              Math.fround(p[1]) === Math.fround(q[1]) && Math.fround(p[2]) === Math.fround(q[2])) return;
          segments.push(p[0], p[1], p[2], q[0], q[1], q[2], 1);
        }
      }
      for (let i = 0; i < indices.length; i += 3) {
        // A triangle can require dozens of evaluations near complex zeros.
        // Poll often here; the renderer yields only when its budget expires.
        if (!(i % 24)) await checkpoint();
        const a = indices[i], b = indices[i + 1], c = indices[i + 2];
        if (active[a] + active[b] + active[c] < 2) continue;
        const x = mid(a, b), y = mid(b, c), z = mid(a, c);
        trace(a, x, z);
        trace(x, b, y);
        trace(z, y, c);
        trace(x, y, z);
      }
    }
    return Float32Array.from(segments);
  }
  root.HodgeTrace = Object.freeze({ build });
})(globalThis);

/* Trace the real zero set of the saved divisor on a locally generated atlas mesh.
   The result is display geometry only. The certificate and any checked
   restriction to the selected plane remain the source of the equations. */
((root) => {
  'use strict';

  // A norm L(R)L(-R) is real on the section. Keep the two real factors
  // separate. Where R is imaginary the factors are conjugate, so the
  // simultaneous vanishing of the two components of L(R) is the test.
  function quadraticNorm({ inputs, groups }, nodes, values) {
    const [h, u, v, x, y, w, a, b, left, right] = inputs;
    const indices = [], coefficients = [], blocks = [];
    let maxPower = 0, width = 0;
    for (const [i, j, k, c, rows] of groups) {
      blocks.push(i, j, k, c, rows.length);
      maxPower = Math.max(maxPower, i, j, k);
      for (const [s, t, p, q, cs] of rows) {
        indices.push(s, t, p, q, cs.length);
        coefficients.push(...cs);
        width = Math.max(width, cs.length);
        maxPower = Math.max(maxPower, s, t, p, q, cs.length);
      }
    }
    const index = Int32Array.from(indices), coeff = Float64Array.from(coefficients);
    const line = Float64Array.from(blocks), binary = new Float64Array(width * width);
    const [Z, T, R, X, Y, W, A, B, L, M] = inputs.map(() => new Float64Array(maxPower + 1));
    function powers(table, value) {
      table[0] = 1;
      for (let i = 1; i <= maxPower; i++) table[i] = table[i - 1] * value;
    }
    const start = nodes.length;
    function run() {
      const real = values[h] >= 0, root = Math.sqrt(Math.abs(values[h]));
      // Every group has the same i+j+2k. Remove that common positive
      // power before computing high powers near the ramification locus.
      const scale = Math.max(Math.abs(values[x]), root) || 1;
      const r = root / scale, z = values[u] / scale, d = values[v] * r;
      powers(X, (values[x] / scale) ** 2);
      powers(R, r);
      powers(Y, values[y]);
      powers(W, values[w]);
      powers(A, values[a]);
      powers(B, values[b]);
      powers(L, values[left]);
      powers(M, values[right]);
      if (real) {
        powers(Z, z + d);
        powers(T, z - d);
      } else {
        Z[0] = 1;
        T[0] = 0;
        for (let i = 1; i <= maxPower; i++) {
          Z[i] = Z[i - 1] * z - T[i - 1] * d;
          T[i] = T[i - 1] * z + Z[i - 1] * d;
        }
      }
      for (let n = 0; n < width; n++)
        for (let i = 0; i <= n; i++) binary[width * n + i] = L[i] * M[n - i];

      let m = 0, p = 0, q = 0, f = 0, g = 0, af = 0, ag = 0;
      while (m < line.length) {
        const i = line[m++], j = line[m++], k = line[m++], c = line[m++], n = line[m++];
        let sum = 0;
        for (let t = 0; t < n; t++) {
          const s = Y[index[p++]] * W[index[p++]] * A[index[p++]] * B[index[p++]];
          const len = index[p++], end = q + len;
          let e = (len - 1) * width, bv = 0;
          while (q < end) bv += coeff[q++] * binary[e++];
          sum += bv * s;
        }
        const value = sum * c * R[j] * X[k];
        if (real) {
          f += value * Z[i];
          g += (j % 2 ? -value : value) * T[i];
        } else {
          const phase = j % 4 >= 2 ? -value : value;
          f += phase * (j % 2 ? -T[i] : Z[i]);
          g += phase * (j % 2 ? Z[i] : T[i]);
        }
        af += Math.abs(value * Z[i]);
        ag += Math.abs(value * T[i]);
      }
      // Relative magnitudes keep differences of scale from triggering
      // refinement of entire triangles far away from the zero set.
      values[start] = f / ((real ? af : af + ag) || 1);
      values[start + 1] = real ? g / (ag || 1) : values[start];
      values[start + 2] = real ? 0 : g / (af + ag || 1);
    }
    function axis(j) {
      return values[u] + (j ? -1 : 1) * values[v] * Math.sqrt(Math.max(0, values[h]));
    }
    return { run, h, axis, factors: [[start, start + 2], [start + 1, start + 2]] };
  }


  // Compile once per slice. Separate real and imaginary parts algebraically so
  // the inner loop only needs scalar additions and multiplications.
  function compile(formula, signs) {
    let args, branchProbe;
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
    if (Array.isArray(formula)) {
      const common = axes.map((_, j) => Math.min(...formula.map(([, e]) => e[j])));
      common.forEach((n, j) => {
        if (n) collect(z[j]);
      });
      let sum = [zero, zero];
      for (const [c, e] of formula) {
        let term = Array.isArray(c) ? c.map(constant) : [constant(c), zero];
        for (let j = 0; j < 6; j++) term = times(term, power(z[j], e[j] - common[j]));
        sum = plus(sum, term);
      }
      collect(sum);
    } else {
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
      const realInput = (i) => {
        if (p[i][1] !== zero) throw new Error('Tracing input must be real on this section.');
        return p[i][0];
      };
      if (formula.quadraticNorm) {
        args = formula.quadraticNorm.inputs.map(realInput);
        if (formula.quadraticNorm.branchProbe != null)
          branchProbe = realInput(formula.quadraticNorm.branchProbe);
      } else {
        split(formula.output);
        if (formula.branchProbe != null) branchProbe = realInput(formula.branchProbe);
      }
    }
    // A multiple isolated root may have no sign change in either component.
    // Detect coordinate pairs that make both vanish directly in the expression tree.
    const values = new Float64Array(nodes.length + (args ? 3 : 0));
    const norm = args && quadraticNorm({ ...formula.quadraticNorm, inputs: args }, nodes, values);
    if (norm) factors.push(...norm.factors);
    const originalCount = factors.length;
    for (const [re, im] of factors.slice()) {
      if (!im) continue;
      function vanishes(i, j) {
        const forced = [];
        for (const [op, a, b] of nodes)
          forced.push(op === 'c' ? a === 0 : op === 'x' ? a === i || a === j :
            op === '+' ? forced[a] && forced[b] : forced[a] || forced[b]);
        // At R = 0, u = x = 0 the common positive weight kills every group.
        if (norm) return forced[args[0]] && forced[args[1]] && forced[args[3]];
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
    const probeOps = !norm && branchProbe != null && subprogram([branchProbe]);
    let activeOps = program;
    function select(re, im) {
      if (!norm && factors.length > 1)
        activeOps = subprogram(probeOps && !im ? [re, branchProbe] : [re, im]);
    }
    function evaluate(plane, s, mode) {
      for (let j = 0; j < 6; j++) {
        const b = plane[j];
        values[axes[j]] = b[0] * s[0] + b[1] * s[1] + b[2] * s[2] + b[3] * s[3];
      }
      const ops = probeOps && mode === 'inputs' ? probeOps : activeOps;
      for (let i = 0; i < ops.length; i += 4) {
        const a = values[ops[i + 2]], b = values[ops[i + 3]];
        values[ops[i]] = ops[i + 1] ? a + b : a * b;
      }
      if (norm && mode !== 'inputs') {
        // Projected chords on a clipped triangle can drift slightly across
        // the branch. Respect its side, and use one common value at R = 0.
        if (mode === 'boundary') values[norm.h] = 0;
        if (mode === 'real') values[norm.h] = Math.max(0, values[norm.h]);
        norm.run();
      }
    }
    return { evaluate, select, values, factors, originalCount, norm, branchProbe };
  }

  async function build({ record, mesh, checkpoint = async () => {} }) {
    const { planeMatrix, phaseSigns, displayScale, centerOriginal, vertexCount } = mesh.meta;
    const { divisorProgram, divisorTerms } = record.render;
    if (!divisorProgram && !divisorTerms?.length) return new Float32Array();
    const { evaluate, select, values, factors, originalCount, norm, branchProbe } = compile(divisorProgram || divisorTerms, phaseSigns);
    const { restrict, evaluator } = root.HodgeSliceMesh;
    const { gradient } = evaluator(restrict(record.F, planeMatrix, phaseSigns));
    const vertices = new Float32Array(mesh.buffer), indices = new Uint32Array(mesh.indexBuffer);
    const s = new Float64Array(4), g = new Float64Array(4);
    // Project toward F=0 on the unit sphere before testing the sign of D,
    // in particular at points inside a flat mesh triangle.
    function sample(x, y, z, steps = 3, mode) {
      x = displayScale * x + centerOriginal[0];
      y = displayScale * y + centerOriginal[1];
      z = displayScale * z + centerOriginal[2];
      const t = 2 / (1 + x * x + y * y + z * z);
      s[0] = x * t;
      s[1] = y * t;
      s[2] = z * t;
      s[3] = 1 - t;
      project(steps, mode);
    }
    function project(steps, mode) {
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
      evaluate(planeMatrix, s, mode);
    }

    // Mesh vertices have already been projected. One step suffices to
    // compensate for rounding their storage to single precision.
    const imaginary = norm && new Float64Array(vertexCount);
    const radicand = norm && new Float64Array(vertexCount);
    const axes = norm && norm.factors.map(() => new Float64Array(vertexCount));
    const guide = !norm && branchProbe != null && new Float64Array(vertexCount);
    const samples = factors.map(() => new Float64Array(vertexCount));
    for (let i = 0; i < vertexCount; i++) {
      if (!(i % 64)) await checkpoint();
      sample(vertices[9 * i], vertices[9 * i + 1], vertices[9 * i + 2], 1);
      if (guide) guide[i] = values[branchProbe];
      if (norm) {
        imaginary[i] = values[factors[0][1]];
        radicand[i] = values[norm.h];
        axes[0][i] = norm.axis(0);
        axes[1][i] = norm.axis(1);
      }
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
    // Both sheets must split exactly the same edges, even at a crossing
    // of two branches of the radicand. Share the expensive midpoint samples.
    const secondSheet = norm && new Map();
    for (let j = 0; j < factors.length; j++) {
      const [re, im] = factors[j], signs = samples[j];
      select(re, im);
      const sheets = norm && j < originalCount;
      const guided = guide && !im;
      // Refine each triangle that straddles a zero or whose samples change
      // by a factor of four. In that band sample the three edge midpoints
      // on F=0, which can reveal two nearby crossings of a single edge.
      // This is a finite sampling heuristic and can still miss small loops.
      const active = new Uint8Array(vertexCount);
      for (let i = 0; i < indices.length; i += 3) {
        if (!(i % 12288)) await checkpoint();
        const a = indices[i], b = indices[i + 1], c = indices[i + 2];
        if (sheets) {
          if (Math.max(radicand[a], radicand[b], radicand[c]) < 0) {
            const lo = Math.min(imaginary[a], imaginary[b], imaginary[c]);
            const hi = Math.max(imaginary[a], imaginary[b], imaginary[c]);
            if (lo > 0 || hi < 0) continue;
          } else if (Math.min(radicand[a], radicand[b], radicand[c]) < 0) {
            active[a] = active[b] = active[c] = 1;
            continue;
          }
        }
        for (let k = sheets ? 0 : j; k < (sheets ? originalCount : j + 1); k++) {
          if (guided || (sheets && Math.min(radicand[a], radicand[b], radicand[c]) >= 0)) {
            const s = guide || axes[k];
            if ((s[a] < 0) !== (s[b] < 0) || (s[a] < 0) !== (s[c] < 0))
              active[a] = active[b] = active[c] = 1;
          }
          const data = samples[k];
          const lo = Math.min(data[a], data[b], data[c]);
          const hi = Math.max(data[a], data[b], data[c]);
          if (lo !== hi && lo * 4 <= hi && hi * 4 >= lo) active[a] = active[b] = active[c] = 1;
        }
      }
      // Adjacent triangles must agree on which edges to split. Cache both
      // midpoints and crossings by unordered vertex pair. New vertices
      // append (x, y, z, factor value) in the compact extra array.
      const cache = new Map(), mids = new Map(), extra = [];
      const probes = new Map(), heights = [], extraAxis = [];
      const axis = (i) => i < vertexCount ? (guide || axes[j])[i] : extraAxis[i - vertexCount];
      const height = (i) => i < vertexCount ? radicand[i] : heights[i - vertexCount];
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
        if (split && sheets && j === 1) {
          const [h, sign, zeta] = secondSheet.get(key);
          extraAxis.push(zeta);
          heights.push(h);
          extra.push(x, y, z, sign);
        } else {
          if (split) sample(x, y, z);
          if (guided) extraAxis.push(split ? values[branchProbe] : (axis(a) + axis(b)) / 2);
          if (sheets) {
            heights.push(split ? values[norm.h] : (radicand[a] + radicand[b]) / 2);
            extraAxis.push(split ? norm.axis(j) : (axis(a) + axis(b)) / 2);
            if (split) secondSheet.set(key, [values[norm.h], values[factors[1][0]], norm.axis(1)]);
          }
          extra.push(x, y, z, split ? values[re] : (signs[a] + signs[b]) / 2);
        }
        mids.set(key, m);
        return m;
      }
      // Three midpoints per face, then at most seven extra samples in
      // each of the four child triangles (two cut edges and one real edge).
      const stride = vertexCount + (sheets || guided ? 11 : 1) * indices.length;
      function probe(a, b, kind = 'shift') {
        const key = a < b ? a * stride + b : b * stride + a;
        if (probes.has(key)) return probes.get(key);
        const x = pos(a, 0), y = pos(a, 1), z = pos(a, 2);
        const dx = pos(b, 0) - x, dy = pos(b, 1) - y, dz = pos(b, 2) - z;
        // On a mixed edge find the boundary R = 0 first. On a real
        // edge, u ± vR = 0 can separate two nearly coincident roots
        // of the same factor even if the endpoint signs agree.
        const boundary = kind === 'boundary';
        const input = boundary ? norm.h : (guided || kind === 'inner') ? branchProbe : null;
        let negative = boundary || axis(a) < 0;
        let bracket = boundary || (axis(a) < 0) !== (axis(b) < 0);
        if (kind === 'inner') {
          // A supplied polynomial can locate a second close pair near R = 0.
          // It only chooses a sample. Always trace the original factor.
          sample(x, y, z, 3, 'inputs');
          negative = values[input] < 0;
          sample(x + dx, y + dy, z + dz, 3, 'inputs');
          bracket = negative !== (values[input] < 0);
        }
        let t = .25;
        if (bracket) {
          let lo = 0, hi = 1;
          for (let k = 0; k < 32; k++) {
            t = (lo + hi) / 2;
            sample(x + dx * t, y + dy * t, z + dz * t, 3, 'inputs');
            const value = input == null ? norm.axis(j) : values[input];
            if ((value < 0) === negative) lo = t;
            else hi = t;
          }
          t = hi;
        }
        const px = x + dx * t, py = y + dy * t, pz = z + dz * t;
        sample(px, py, pz, 3, boundary ? 'boundary' : 'real');
        const i = vertexCount + extraAxis.length;
        extra.push(px, py, pz, values[re]);
        if (sheets) heights.push(values[norm.h]);
        extraAxis.push(guided ? values[branchProbe] : norm.axis(j));
        probes.set(key, i);
        return i;
      }
      function cut(a, b) {
        // From the conjugate pair at a towards the two real roots at b.
        // If the shifted variable has no crossing, a quarter step
        // approximates the midpoint in R, which grows as a square root.
        const p = probe(a, b, 'boundary'), q = probe(p, b);
        return branchProbe == null ? [p, q] : [p, probe(p, q, 'inner'), q];
      }
      function crossing(a, b) {
        const key = a < b ? a * stride + b : b * stride + a;
        if (cache.has(key)) return cache.get(key);
        const negative = value(a) < 0;
        let mode;
        if (sheets && height(a) >= 0 && height(b) >= 0)
          mode = height(a) || height(b) ? 'real' : 'boundary';
        const x = pos(a, 0), y = pos(a, 1), z = pos(a, 2);
        const dx = pos(b, 0) - x, dy = pos(b, 1) - y, dz = pos(b, 2) - z;
        // Bracket the crossing, then use a secant step inside the bracket.
        let lo = 0, hi = 1, left = value(a), right = value(b);
        for (let step = 0; step < 7; step++) {
          const t = (lo + hi) / 2;
          sample(x + dx * t, y + dy * t, z + dz * t, 3, mode);
          if ((values[re] < 0) === negative) {
            lo = t;
            left = values[re];
          } else {
            hi = t;
            right = values[re];
          }
        }
        const t = lo + (hi - lo) * (left / (left - right));
        sample(x + dx * t, y + dy * t, z + dz * t, 3, mode);
        const point = [0, 0, 0, values[im]];
        for (let k = 0; k < 3; k++)
          point[k] = (s[k] / (1 - s[3]) - centerOriginal[k]) / displayScale;
        cache.set(key, point);
        return point;
      }
      function trace(a, b, c, pointsOnly = false) {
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
        } else if (!pointsOnly && j < originalCount) {
          // Auxiliary coordinate pairs only contribute isolated marks.
          // Float32 rounding can collapse segments between close roots.
          // Avoid drawing these as spurious isolated points.
          if ((sheets || guided) && Math.fround(p[0]) === Math.fround(q[0]) &&
              Math.fround(p[1]) === Math.fround(q[1]) && Math.fround(p[2]) === Math.fround(q[2])) return;
          segments.push(p[0], p[1], p[2], q[0], q[1], q[2], 1);
        }
      }
      function contour(a, b, c) {
        if (!sheets && !guided) return trace(a, b, c);
        const u = sheets && height(a) < 0, v = sheets && height(b) < 0, w = sheets && height(c) < 0;
        if (u === v && v === w) {
          if (u) {
            if (j === 0) trace(a, b, c, true);
            return;
          }
          // A supplied polynomial can pass between two close roots. It
          // chooses extra samples only. Trace still tests the divisor.
          const f = axis(a) < 0, g = axis(b) < 0, h = axis(c) < 0;
          if (f === g && g === h) return trace(a, b, c);
          if (f === g) [a, b, c] = [c, a, b];
          else if (f === h) [a, b, c] = [b, c, a];
          const p = probe(a, b), q = probe(a, c);
          trace(a, p, q);
          trace(p, b, c);
          trace(p, q, c);
          return;
        }
        // Use the original triangle for isolated complex zeros. For curves,
        // clip to the real side. Discarding a whole mixed triangle breaks
        // the curves into dashes wherever they run alongside the branch.
        if (j === 0) trace(a, b, c, true);
        if (u === v) [a, b, c] = [c, a, b];
        else if (u === w) [a, b, c] = [b, c, a];
        const alone = height(a) >= 0;
        const left = alone ? cut(b, a) : cut(a, b);
        const right = alone ? cut(c, a) : cut(a, c);
        for (let k = 1; k < left.length; k++) {
          trace(left[k - 1], right[k - 1], left[k]);
          trace(left[k], right[k], right[k - 1]);
        }
        const m = left.at(-1), n = right.at(-1);
        if (alone) trace(a, m, n);
        else {
          if ((axis(b) < 0) !== (axis(c) < 0)) {
            const p = probe(b, c);
            trace(m, b, p);
            trace(m, p, c);
          } else trace(m, b, c);
          trace(m, n, c);
        }
      }
      for (let i = 0; i < indices.length; i += 3) {
        // A triangle can require dozens of evaluations near complex zeros.
        // Poll often here; the renderer yields only when its budget expires.
        if (!(i % 24)) await checkpoint();
        const a = indices[i], b = indices[i + 1], c = indices[i + 2];
        if (active[a] + active[b] + active[c] < 2) continue;
        const x = mid(a, b), y = mid(b, c), z = mid(a, c);
        contour(a, x, z);
        contour(x, b, y);
        contour(z, y, c);
        contour(x, y, z);
      }
    }
    return Float32Array.from(segments);
  }
  root.HodgeTrace = Object.freeze({ build });
})(globalThis);

/* Trace the real zero set of the saved divisor on a locally generated atlas mesh.
   The result is display geometry only. The certificate and any checked
   restriction to the selected plane remain the source of the equations. */
((root) => {
  'use strict';

  // Coefficient (i,j) multiplies the monomial with exponents m+i*d+j*e
  // on the input nodes. These are standalone real factors. Normalize by
  // the sum of absolute terms so the common monomial cancels and even
  // high powers close to a coordinate plane stay in floating-point range.
  function compileGrid(axes, rows) {
    const nx = rows[0].length, ny = rows.length, cache = new Map();
    const powers = new Float64Array(nx), weights = new Float64Array(ny);
    const partials = new Float64Array(axes.length);
    let center = null;

    // Handle exact zeros before taking logs. Only terms with exponent
    // zero on all vanishing inputs can survive on the boundary.
    function boundary(v) {
      let best = -Infinity, value = 0, mass = 0;
      for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++) {
        if (!rows[j][i]) continue;
        let sign = Math.sign(rows[j][i]), log = Math.log(Math.abs(rows[j][i]));
        for (let k = 0; k < axes.length; k++) {
          const [, m, d, e] = axes[k], exponent = m + i*d + j*e;
          if (!exponent) continue;
          log += exponent * Math.log(Math.abs(v[k]));
          if (v[k] < 0 && exponent % 2) sign = -sign;
        }
        if (log === -Infinity) continue;
        if (log > best) {
          const scale = Math.exp(best - log);
          value *= scale;
          mass *= scale;
          best = log;
        }
        const term = Math.exp(log - best);
        value += sign * term;
        mass += term;
      }
      return mass ? value / mass : 0;
    }

    // In the bin |log2(X)-x0| <= 1/2 scale each row by a power of two.
    // At distance n from the pivot a term can improve by at most 2^(n/2)
    // relative to it. Skip terms below roundoff throughout this whole bin.
    function prepare(x0) {
      const coefficients = new Float64Array(nx * ny);
      const info = new Int32Array(ny * 4);
      for (let j = 0; j < ny; j++) {
        const row = rows[j];
        let largest = -Infinity, pivot = 0;
        for (let i = 0; i < nx; i++) {
          const weight = Math.log2(Math.abs(row[i])) + i*x0;
          if (weight > largest) {
            pivot = i;
            largest = weight;
          }
        }
        if (largest === -Infinity) continue;
        const shift = Math.ceil(largest);
        let lo = nx, hi = 0;
        for (let i = 0; i < nx; i++) {
          const c = row[i] * 2 ** (i*x0 - shift);
          if (Math.abs(c) >= 2 ** (-65 - Math.abs(pivot - i) / 2)) {
            lo = Math.min(lo, i);
            hi = i + 1;
            coefficients[j*nx + i] = c;
          }
        }
        info.set([shift, pivot, lo, hi], 4*j);
      }
      return { coefficients, info };
    }

    return function (linearize, ...v) {
      // The tracer estimates slopes by perturbing each input. Use the
      // exact first derivative at the center for this expensive factor.
      if (linearize && center) {
        let slope = 0;
        for (let k = 0; k < axes.length; k++) slope += partials[k] * (v[k] - center[k]);
        return slope;
      }
      center = null;
      let x = 0, y = 0, sign = 1, sx = 1, sy = 1;
      for (let k = 0; k < axes.length; k++) {
        if (v[k] === 0) return boundary(v);
        const [, m, d, e] = axes[k], l = Math.log2(Math.abs(v[k]));
        x += d*l;
        y += e*l;
        if (v[k] < 0) {
          if (m % 2) sign = -sign;
          if (d % 2) sx = -sx;
          if (e % 2) sy = -sy;
        }
      }
      const x0 = Math.round(x), dx = x - x0;
      if (!cache.has(x0)) cache.set(x0, prepare(x0));
      const { coefficients, info } = cache.get(x0);
      const X = sx * 2**dx;
      powers[0] = 1;
      for (let i = 1; i < nx; i++) powers[i] = powers[i-1] * X;

      let best = -Infinity;
      for (let j = 0; j < ny; j++) {
        if (!info[4*j+3]) continue;
        weights[j] = info[4*j] + j*y + info[4*j+1]*dx;
        best = Math.max(best, weights[j]);
      }
      let value = 0, mass = 0, vi = 0, mi = 0, vj = 0, mj = 0;
      for (let j = 0; j < ny; j++) {
        const lo = info[4*j+2], hi = info[4*j+3], pivot = info[4*j+1];
        if (!hi || weights[j] + ((dx < 0 ? lo : hi) - pivot)*dx < best - 65) continue;
        let f = 0, n = 0, fi = 0, ni = 0;
        const offset = j*nx;
        for (let i = lo; i < hi; i++) {
          const term = coefficients[offset+i] * powers[i];
          f += term;
          n += Math.abs(term);
          fi += i*term;
          ni += i*Math.abs(term);
        }
        const a = Math.exp((info[4*j] + j*y - best) * Math.LN2);
        const b = a * (j % 2 ? sy : 1);
        value += f*b;
        mass += n*a;
        vi += fi*b;
        mi += ni*a;
        vj += j*f*b;
        mj += j*n*a;
      }
      // The first moments give derivatives with respect to log|X|, log|Y|.
      const f = value / mass;
      const gx = sign * (vi - f*mi) / mass, gy = sign * (vj - f*mj) / mass;
      for (let k = 0; k < axes.length; k++)
        partials[k] = (gx*axes[k][2] + gy*axes[k][3]) / v[k];
      if (!linearize) center = v;
      return sign * f;
    };
  }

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
    const p = [], grids = [], inputs = [];
    for (const [op, a, b] of formula.nodes) {
      if (op === 'variable') p.push(z[a]);
      else if (op === 'rational') {
        const [n, d = 1] = a.split('/').map(Number);
        p.push([constant(n / d), zero]);
      } else if (op === 'sqrt')
        p.push(a < 0 ? [zero, constant(Math.sqrt(-a))] : [constant(Math.sqrt(a)), zero]);
      else if (op === 'grid') {
        if (a.some(([index]) => p[index][1] !== zero))
          throw new Error('Grid inputs must be real on this section.');
        inputs.push(a.map(([index]) => p[index][0]));
        p.push([node('grid', grids.length), zero]);
        grids.push(compileGrid(a, b));
      } else if (op === 'add') p.push(plus(p[a], p[b]));
      else if (op === 'mul') p.push(times(p[a], p[b]));
      else if (op === 'pow') p.push(power(p[a], b));
      else throw new Error('Unknown divisor instruction.');
    }
    // Products and powers have the union of their factors' supports.
    // Split before tracing to retain even multiplicities and complex factors.
    const visited = new Set(), layers = [];
    // A product or power can assign a colour to the factors below it.
    // Unlabelled curves keep the material's usual highlight (layer zero).
    function split(i, inherited = 0) {
      const layer = formula.layers?.[i] ?? inherited;
      if (visited.has(i)) return;
      visited.add(i);
      const [op, a, b] = formula.nodes[i];
      if (op === 'mul') {
        split(a, layer);
        split(b, layer);
      } else if (op === 'pow') split(a, layer);
      else {
        collect(p[i]);
        while (layers.length < factors.length) layers.push(layer);
      }
    }
    split(formula.output);
    // A multiple isolated root may have no sign change in either component.
    // Detect coordinate pairs that make both vanish directly in the expression tree.
    const values = new Float64Array(nodes.length);
    const originalCount = factors.length;
    for (const [index, [re, im]] of factors.slice().entries()) {
      if (!im) continue;
      function vanishes(i, j) {
        const forced = [];
        for (const [op, a, b] of nodes)
          forced.push(op === 'grid' ? false : op === 'c' ? a === 0 : op === 'x' ? a === i || a === j :
            op === '+' ? forced[a] && forced[b] : forced[a] || forced[b]);
        return forced[re] && forced[im];
      }
      for (let i = 0; i < 6; i++) for (let j = i + 1; j < 6; j++)
        if (vanishes(i, j) && !vanishes(i, i) && !vanishes(j, j))
          collect([axes[i], axes[j]]);
      while (layers.length < factors.length) layers.push(layers[index]);
    }
    // Like the surface evaluator, compile straight-line arithmetic. The
    // initial mesh pass needs every factor. During continuation, compile
    // just the operations that reach the current factor. All indices and
    // operators are internal, and constants are already JS numbers.
    function kernel(outputs) {
      const needed = new Uint8Array(nodes.length);
      for (const i of outputs) needed[i] = 1;
      const code = [];
      for (let i = nodes.length - 1; i >= 0; i--) {
        if (!needed[i]) continue;
        const [op, a, b] = nodes[i];
        if (op === 'c') code.push(`const t${i}=${a};`);
        else if (op === 'grid') {
          for (const index of inputs[a]) needed[index] = 1;
          code.push(`const t${i}=grids[${a}](slope,${inputs[a].map(j => 't'+j).join(',')});`);
        } else if (op === 'x') code.push(`const t${i}=v[${i}];`);
        else {
          needed[a] = needed[b] = 1;
          code.push(`const t${i}=t${a}${op}t${b};`);
        }
      }
      const body = code.reverse().concat(outputs.map(i => `v[${i}]=t${i};`)).join('\n');
      return new Function('grids', 'v', 'slope', body).bind(null, grids);
    }
    let run = kernel(factors.flat());
    function select(re, im) {
      if (factors.length > 1) run = kernel([re, im]);
    }
    function evaluate(plane, s, slope = false) {
      for (let j = 0; j < 6; j++) {
        const b = plane[j];
        values[axes[j]] = b[0] * s[0] + b[1] * s[1] + b[2] * s[2] + b[3] * s[3];
      }
      run(values, slope);
    }
    return { evaluate, select, values, factors, layers, originalCount };
  }

  // A collapsed chord would be drawn as an isolated point.
  function collapsed(p, q) {
    return Math.fround(p[0]) === Math.fround(q[0]) &&
      Math.fround(p[1]) === Math.fround(q[1]) && Math.fround(p[2]) === Math.fround(q[2]);
  }

  // Track a real contour from each uncovered mesh crossing. A face can
  // contain several strands, even when only two of its edges change sign.
  // The direction of the zero set determines how to follow each strand.
  function contours(emit, correct, checkpoint) {
    const dot = (a, b) => a[0]*b[0] + a[1]*b[1] + a[2]*b[2];
    const advance = (p, t, h) => [p[0] + h*t[0], p[1] + h*t[1], p[2] + h*t[2]];
    const distance = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1], p[2] - q[2]);

    // Index accepted segments in display space. A crossing may be anywhere
    // along an earlier segment. While following a branch, also require
    // tangent agreement so that a transverse intersection doesn't end it.
    const grid = new Map();
    // The mesh samples the display cube [-1, 1]³.
    const cell = x => Math.floor(100 * x);
    const key = (x, y, z) => (x * 512 + y) * 512 + z;
    // Allow extra room for the initial crossing, whose edge has only
    // been bisected seven times. Corrected points use the tighter bound.
    const tolerance = 3e-5, bracket = 1e-4;
    function covered(p, tangent, radius = tolerance) {
      const bin = grid.get(key(cell(p[0]), cell(p[1]), cell(p[2])));
      if (!bin) return false;
      for (const { origin, delta, norm2 } of bin) {
        if (tangent && dot(delta, tangent) ** 2 < .96 * norm2) continue;
        const t = dot(advance(p, origin, -1), delta) / norm2;
        const nearest = advance(origin, delta, Math.max(0, Math.min(1, t)));
        if (distance(p, nearest) < radius) return true;
      }
      return false;
    }
    function append(p, q) {
      const delta = advance(q, p, -1), norm2 = dot(delta, delta);
      if (collapsed(p, q)) return;
      const line = { origin: p, delta, norm2 };
      const lo = p.map((x, k) => cell(Math.min(x, q[k]) - bracket));
      const hi = p.map((x, k) => cell(Math.max(x, q[k]) + bracket));
      for (let x = lo[0]; x <= hi[0]; x++)
        for (let y = lo[1]; y <= hi[1]; y++)
          for (let z = lo[2]; z <= hi[2]; z++) {
            const id = key(x, y, z);
            if (!grid.has(id)) grid.set(id, []);
            grid.get(id).push(line);
          }
      emit(p, q);
    }

    // Predict along the tangent and correct onto F = D = 0. Limit both
    // turning and departure from the tangent. Halving the step resolves
    // tight bends without oversampling long, nearly straight stretches.
    async function walk(start, sign, re) {
      let { point, direction } = start, h = .005;
      // Limit work from one seed. Unvisited crossings can restart the walk.
      for (let step = 0; step < 16384; step++) {
        if (step % 64 === 63) await checkpoint();
        const guess = advance(point, direction, sign * h);
        const next = correct(guess, re, .14 * h);
        const alignment = next && dot(direction, next.direction);
        const error = next && distance(guess, next.point);
        if (!next || Math.abs(alignment) < .985 || error > 2 * tolerance) {
          h *= .5;
          if (h < 5e-5) return false;
          continue;
        }
        const done = covered(next.point, next.direction);
        if (done && step > 3 && Math.abs(dot(direction, start.direction)) > .985 &&
            distance(point, start.point) < 1.05 * h &&
            sign * dot(advance(start.point, point, -1), direction) > 0) {
          append(point, start.point);
          return true;
        }
        append(point, next.point);
        if (done) return false;
        if (alignment < 0) sign = -sign;
        point = next.point;
        direction = next.direction;
        if (error < 2.2e-5) h = Math.min(.006, 1.4 * h);
      }
      return false;
    }
    async function follow(seeds, re) {
      let count = 0;
      for (const p of seeds) {
        if (++count % 128 === 0) await checkpoint();
        if (covered(p)) continue;
        const start = correct(p, re, bracket);
        if (!start || covered(start.point, start.direction)) continue;
        const closed = await walk(start, 1, re);
        if (!closed) await walk(start, -1, re);
      }
    }
    return { follow, reached: p => covered(p, null, bracket) };
  }

  async function build({ record, mesh, checkpoint = async () => {} }) {
    const { planeMatrix, phaseSigns, displayScale, centerOriginal, vertexCount } = mesh.meta;
    const { divisorProgram } = record.render;
    if (!divisorProgram) return new Float32Array();
    const { evaluate, select, values, factors, layers, originalCount } = compile(divisorProgram, phaseSigns);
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
    let layer;
    function emit(p, q, color = layer) {
      segments.push(p[0], p[1], p[2], q[0], q[1], q[2], color);
    }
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
    function frame() {
      const f = gradient(s, g), norm = Math.hypot(...g);
      if (!(Math.abs(f) < 1e-9 * norm)) return;
      for (let k = 0; k < 4; k++) g[k] /= norm;
      const u = tangent();
      return [u, tangent(u)];
    }
    function slope(axis, re, im, h) {
      evaluate(planeMatrix, s.map((v, k) => v + h * axis[k]), true);
      const a = values[re], b = values[im];
      evaluate(planeMatrix, s.map((v, k) => v - h * axis[k]), true);
      return [(a - values[re]) / (2 * h), (b - values[im]) / (2 * h)];
    }
    // A Newton step normal to the contour inside the tangent plane of
    // S³ ∩ {F = 0}. Stereographic projection is conformal, so the same
    // differential transports the normal and its quarter-turn to the view.
    function correct(guess, re, limit) {
      let point = guess;
      for (let step = 0; step < 8; step++) {
        sample(point[0], point[1], point[2], 5);
        const basis = frame();
        if (!basis) return;
        const [u, v] = basis;
        const d = values[re];
        const [a] = slope(u, re, 0, 1e-7), [b] = slope(v, re, 0, 1e-7);
        const scale = 1 / Math.hypot(a, b), l = 1 / (1 - s[3]);
        const move = -d * scale * l / displayScale;
        point = centerOriginal.map((c, k) => (l * s[k] - c) / displayScale);
        if (!(Math.abs(move) < limit) ||
            !point.every((x, k) => Math.abs(x) <= 1 && Math.abs(x - guess[k]) < limit)) return;
        function direction(x, y) {
          return point.map((_, k) => scale *
            (x * (u[k] + l * s[k] * u[3]) + y * (v[k] + l * s[k] * v[3])));
        }
        if (Math.abs(move) < 1e-8) return { point, direction: direction(b, -a) };
        const normal = direction(a, b);
        point = point.map((x, k) => x + move * normal[k]);
      }
    }

    // A sign change in Im D along a chord of Re D = 0 is only a seed.
    // Solve for both parts on the surface and keep only nearby, converged roots.
    function isolated(x, y, z, re, im) {
      sample(x, y, z, 6);
      for (let step = 0; step < 12; step++) {
        const basis = frame();
        if (!basis) return;
        const [u, v] = basis;
        const a = values[re], b = values[im];
        const [c, e] = slope(u, re, im, 1e-6), [d, h] = slope(v, re, im, 1e-6);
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
          emit(point, point);
          return;
        }
        const scale = Math.min(1, .01 / move);
        const normal = Math.hypot(1, scale * move);
        for (let k = 0; k < 4; k++) s[k] = (s[k] + scale * (du * u[k] + dv * v[k])) / normal;
        project(4);
      }
    }
    const curves = contours(emit, correct, checkpoint);
    const chords = [];
    for (let j = 0; j < factors.length; j++) {
      const [re, im] = factors[j], signs = samples[j];
      select(re, im);
      layer = layers[j];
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
          chords.push([p, q, layer]);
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
      // Continue only real factors. Two zeros of the imaginary part do
      // not justify following the real part alone beyond this triangle.
      if (!im) await curves.follow(cache.values(), re);
    }
    // At a multiple zero the tangent can be undefined. Keep the local
    // sign-bracketed chord only where continuation left a crossing
    // uncovered and both endpoint projections converged.
    function onSurface(p) {
      sample(p[0], p[1], p[2], 0);
      const f = gradient(s, g);
      return Math.abs(f) < 1e-8 * Math.hypot(...g);
    }
    let count = 0;
    for (const [p, q, color] of chords) {
      if (++count % 1024 === 0) await checkpoint();
      if (curves.reached(p) && curves.reached(q)) continue;
      if (!onSurface(p) || !onSurface(q)) continue;
      if (collapsed(p, q)) continue;
      emit(p, q, color);
    }
    return Float32Array.from(segments);
  }
  root.HodgeTrace = Object.freeze({ build });
})(globalThis);

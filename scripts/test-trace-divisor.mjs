// Run with node scripts/test-trace-divisor.mjs. No atlas data or WebGL required.
import assert from 'node:assert/strict';
import '../assets/slice-mesh.js';
import '../assets/trace-divisor.js';

// On (x, iy, z, w, 0, 0), write N = x² + y² + z² + w².
// F = (25w² - N)N² cuts the unit sphere in two spheres at w = ±1/5.
const phaseSigns = [1, -1, 1, 1, 1, 1];
const planeMatrix = phaseSigns.map((_, i) => [0, 1, 2, 3].map(j => Number(i === j)));
const F = [];
for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) for (let k = 0; k < 4; k++) {
  const exponents = [0, 0, 0, 0, 0, 0];
  for (const index of [i, j, k]) exponents[index] += 2;
  F.push([(i === 3 ? 24 : -1) * phaseSigns[i] * phaseSigns[j] * phaseSigns[k], exponents]);
}
const displayScale = 1.32;
const mesh = await HodgeSliceMesh.build({
  terms: F, phaseSigns, planeMatrix, displayScale, centerOriginal: [0, 0, 0], complexScale: 1
});
function trace(nodes, layers) {
  const divisorProgram = { nodes, output: nodes.length - 1, layers };
  return HodgeTrace.build({ record: { F, render: { divisorProgram } }, mesh });
}
function lift(segments, i) {
  const [x, y, z] = Array.from(segments.subarray(i, i + 3), t => t * displayScale);
  const u = 2 / (1 + x*x + y*y + z*z);
  assert(Math.abs(Math.abs(1 - u) - .2) < 1e-6);
  return [x*u, y*u, z*u, 1 - u];
}

// Each pair of circles (x + .37z)² = N / 10⁶ is closer than the mesh
// spacing. Check both the assignment of the endpoints and angular coverage.
const circles = await trace([
  ['variable', 0], ['variable', 1], ['variable', 2], ['variable', 3],
  ['pow', 0, 2], ['pow', 1, 2], ['pow', 2, 2], ['pow', 3, 2],
  ['rational', '-1'], ['mul', 8, 5], ['add', 4, 9], ['add', 6, 7], ['add', 10, 11],
  ['rational', '37/100'], ['mul', 13, 2], ['add', 0, 14], ['pow', 15, 2],
  ['rational', '-1/1000000'], ['mul', 17, 12], ['add', 16, 18]
]);
const angles = [[], [], [], []];
function circle(i) {
  const [x, y, z, w] = lift(circles, i);
  const t = x + .37*z;
  assert(Math.abs(Math.abs(t) - .001) < 1e-6);
  const index = (w > 0 ? 2 : 0) + (t > 0 ? 1 : 0);
  angles[index].push(Math.atan2(z, y));
  return index;
}
for (let i = 0; i < circles.length; i += 7)
  assert.equal(circle(i), circle(i + 3), 'Segment jumps between circles');
for (const samples of angles) {
  assert(samples.length > 0);
  samples.sort((a, b) => a - b);
  samples.push(samples[0] + 2 * Math.PI);
  for (let i = 1; i < samples.length; i++)
    assert(samples[i] - samples[i - 1] < .02, 'Gap in a circle');
}

// The complex factor x + iy instead gives two isolated points per sphere.
const points = await trace([['variable', 0], ['variable', 1], ['add', 0, 1]]);
assert.equal(points.length, 4 * 7);
const signs = new Set();
for (let i = 0; i < points.length; i += 7) {
  assert.deepEqual(points.slice(i, i + 3), points.slice(i + 3, i + 6));
  const [x, y, z, w] = lift(points, i);
  assert(Math.hypot(x, y) < 1e-6);
  signs.add(Math.sign(z) + 2 * Math.sign(w));
}
assert.equal(signs.size, 4);

// Each coordinate cut retains its layer through crossings and powers.
const tagged = await trace([
  ['variable', 0], ['variable', 2], ['pow', 0, 2], ['mul', 1, 2]
], { 3: 1, 2: 2 });
const seen = new Set();
for (let i = 0; i < tagged.length; i += 7) {
  const layer = tagged[i + 6];
  seen.add(layer);
  for (const j of [i, i + 3]) {
    const [x, , z] = lift(tagged, j);
    assert(Math.abs(layer === 1 ? z : x) < 1e-6);
  }
}
assert.deepEqual(seen, new Set([1, 2]));

// The extra monomial is purely imaginary but its fifth coordinate is
// identically zero. Keep rejecting mixed phases on surviving terms.
const restricted = HodgeSliceMesh.restrict(F, planeMatrix, phaseSigns);
const mixed = [...F, [1, [0, 1, 0, 0, 5, 0]]];
assert.deepEqual(HodgeSliceMesh.restrict(mixed, planeMatrix, phaseSigns), restricted);
assert.throws(() => HodgeSliceMesh.restrict(
  [...F, [1, [5, 1, 0, 0, 0, 0]]], planeMatrix, phaseSigns
), /scalar-real/);

// A homogeneous grid for x² + z² - 3w². Its normalization and first
// moments must preserve both circles on each component at this scale.
const grid = await trace([
  ['variable', 0], ['variable', 2], ['variable', 3],
  ['grid', [[0, 0, 2, 0], [1, 0, 0, 2], [2, 2, -2, -2]],
    [[-3e185, 1e185], [1e185, 0]]]
]);
const hemispheres = new Set();
for (let i = 0; i < grid.length; i += 7) {
  const [x, y, z, w] = lift(grid, i);
  assert(Math.abs(x*x + z*z - 3*w*w) < 1e-6);
  hemispheres.add(Math.sign(y) + 2 * Math.sign(w));
}
assert.equal(hemispheres.size, 4);

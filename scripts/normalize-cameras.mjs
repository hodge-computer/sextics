#!/usr/bin/env node
// Run after build-content.py. Only --write changes the saved camera distances.
import { readFileSync, writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import '../assets/slice-mesh.js';
import '../assets/renderer.js';

// Count the union of projected triangles at pixel centers, once per pixel.
// Both windings contribute, independent of material, shading and occlusion.
function silhouette(indices, x, y, mask, width, height) {
  mask.fill(0);
  let count = 0;
  for (let i = 0; i < indices.length; i += 3) {
    const a = indices[i], b = indices[i + 1], c = indices[i + 2];
    const ax = x[a], ay = y[a], bx = x[b], by = y[b], cx = x[c], cy = y[c];
    const left = Math.ceil(Math.min(ax, bx, cx) - 0.5);
    const right = Math.floor(Math.max(ax, bx, cx) - 0.5);
    const top = Math.ceil(Math.min(ay, by, cy) - 0.5);
    const bottom = Math.floor(Math.max(ay, by, cy) - 0.5);
    if (left > right || top > bottom) continue;
    const sign = Math.sign((bx - ax) * (cy - ay) - (by - ay) * (cx - ax));
    if (!sign) continue;
    for (let row = top; row <= bottom; row++) {
      for (let col = left; col <= right; col++) {
        const offset = row * width + col;
        if (mask[offset]) continue;
        const u = col + 0.5, v = row + 0.5;
        if (sign * ((bx - ax) * (v - ay) - (by - ay) * (u - ax)) < 0 ||
            sign * ((cx - bx) * (v - by) - (cy - by) * (u - bx)) < 0 ||
            sign * ((ax - cx) * (v - cy) - (ay - cy) * (u - cx)) < 0) continue;
        mask[offset] = 1;
        count++;
      }
    }
  }
  return count;
}

function fitCamera(mesh, { orientation, center }, projection) {
  const width = 320, height = 200, extent = 0.9, target = 0.32;
  const focal = height / (2 * Math.tan(projection.verticalFov(width / height) / 2));
  const { right, up, back } = projection.cameraBasis(orientation);
  const points = new Float32Array(mesh.buffer), indices = new Uint32Array(mesh.indexBuffer);
  const n = mesh.meta.vertexCount;
  if (!n || !indices.length) throw new Error('Empty mesh');
  const x = new Float64Array(n), y = new Float64Array(n), z = new Float64Array(n);
  let fit = 0.035;
  for (let i = 0; i < n; i++) {
    const j = i * 9; // position, normal, two phase components, curvature
    const a = points[j] - center[0], b = points[j + 1] - center[1], c = points[j + 2] - center[2];
    x[i] = focal * (a * right[0] + b * right[1] + c * right[2]);
    y[i] = focal * (a * up[0] + b * up[1] + c * up[2]);
    z[i] = a * back[0] + b * back[1] + c * back[2];
    // Perspective displacement is (x,y)/(distance-z) in pixels. Ensure
    // positive depth beyond the renderer's near plane and both extent bounds.
    fit = Math.max(fit, z[i] + 0.035, z[i] + 2 * Math.abs(x[i]) / (width * extent),
                   z[i] + 2 * Math.abs(y[i]) / (height * extent));
  }
  const mask = new Uint8Array(width * height);
  const sx = new Float64Array(n), sy = new Float64Array(n);
  function coverage(distance) {
    for (let i = 0; i < n; i++) {
      sx[i] = width / 2 + x[i] / (distance - z[i]);
      sy[i] = height / 2 - y[i] / (distance - z[i]);
    }
    return silhouette(indices, sx, sy, mask, width, height) / mask.length;
  }

  // Work directly in units of the saved precision. Keep the feasible endpoint
  // of the bracket, so decimal rounding cannot clip a boundary vertex.
  const units = 100000;
  let lo = Math.ceil(fit * units), hi = 12 * units;
  if (!Number.isFinite(lo) || lo > hi) throw new Error('Surface exceeds camera range');
  if (coverage(lo / units) <= target) hi = lo;
  while (hi - lo > 1) {
    const mid = Math.floor((lo + hi) / 2);
    if (coverage(mid / units) > target) lo = mid;
    else hi = mid;
  }
  const distance = hi / units, fraction = coverage(distance);
  if (!fraction || fraction > target) throw new Error('No valid silhouette in camera range');
  return { distance, coverage: fraction, fitDistance: fit };
}

const root = new URL('../', import.meta.url);
const read = path => JSON.parse(readFileSync(new URL(path, root), 'utf8'));
const catalogue = read('data/catalogue.json').instanceIds;
const args = process.argv.slice(2);
const write = args.includes('--write');
const requested = args.filter(x => x !== '--write' && x !== '--check');
if ((write && args.includes('--check')) || requested.some(id => !catalogue.includes(id))) {
  throw new Error('Usage: node scripts/normalize-cameras.mjs [--check | --write] [id ...]');
}

const cache = new Map(), changes = [];
for (const id of new Set(requested.length ? requested : catalogue)) {
  const path = new URL('slices/' + id + '/slice.json', root);
  const source = readFileSync(path, 'utf8');
  const view = JSON.parse(source);
  const { camera, phaseSigns, planeMatrix, centerOriginal, displayScale, complexScale } = view;
  const terms = read('assets/atlas/' + id + '/record.json').F.terms;
  const key = JSON.stringify([terms, phaseSigns, planeMatrix, centerOriginal, displayScale,
                              complexScale, camera.orientation, camera.center]);
  if (!cache.has(key)) {
    const mesh = await HodgeSliceMesh.build({
      terms, phaseSigns, planeMatrix, centerOriginal, displayScale, complexScale
    });
    cache.set(key, fitCamera(mesh, camera, HodgeSurfaceCore));
  }
  const { distance, coverage } = cache.get(key);
  if (distance === camera.distance) continue;
  console.log(id, camera.distance, '->', distance, (100 * coverage).toFixed(2) + '%');
  camera.distance = distance;
  const updated = source.replace(/("distance"\s*:\s*)[\d.eE+-]+/, (_, prefix) => prefix + distance);
  if (JSON.stringify(JSON.parse(updated)) !== JSON.stringify(view)) {
    throw new Error('Expected a single camera distance in ' + fileURLToPath(path));
  }
  changes.push([path, updated]);
}
if (write) for (const [path, updated] of changes) writeFileSync(path, updated);
console.log(cache.size, 'distinct views,', changes.length, write ? 'updated' : 'pending changes');
if (changes.length && !write) process.exitCode = 1;

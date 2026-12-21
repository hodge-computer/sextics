/* Coloured linework on the homepage only. See scripts/home_curves.py for the
   four layers, the high-precision tracing step and the saved slice check. */
(() => {
  async function decode(compressed) {
    if (typeof DecompressionStream === 'undefined')
      throw new Error('This browser cannot decompress the homepage curves.');
    const stream = new Response(compressed).body.pipeThrough(new DecompressionStream('gzip'));
    const buffer = await new Response(stream).arrayBuffer();
    const data = new DataView(buffer);
    const invalid = () => { throw new Error('Invalid homepage curves.'); };
    // HCV1, number of polylines, then the source digest checked at build time.
    if (buffer.byteLength < 40 || data.getUint32(0) !== 0x48435631) invalid();
    const paths = data.getUint32(4, true);
    const start = 40 + paths * 4, points = (buffer.byteLength - start) / 6;
    if (!Number.isInteger(points) || paths < 1 || points < 2 * paths || points > 250000) invalid();
    const deltas = new Uint8Array(buffer, start);
    const segments = new Float32Array((points - paths) * 7);
    const xyz = new Int16Array(3);
    let i = 0, j = 0;
    for (let p = 0; p < paths; p++) {
      const count = data.getUint16(40 + 4 * p, true);
      const layer = data.getUint16(42 + 4 * p, true);
      if (count < 2 || ![1, 2, 4, 8].includes(layer) || i + 3 * count > points * 3) invalid();
      for (let k = 0; k < count; k++) {
        if (k) for (let d = 0; d < 3; d++) segments[j++] = xyz[d] / 32767;
        // Low and high bytes are stored separately. Int16Array wraps the sum.
        for (let d = 0; d < 3; d++, i++)
          xyz[d] += deltas[i] | (deltas[3 * points + i] << 8);
        if (k) {
          for (let d = 0; d < 3; d++) segments[j++] = xyz[d] / 32767;
          segments[j++] = layer;
        }
      }
    }
    if (j !== segments.length) invalid();
    return segments;
  }

  async function load(url, signal) {
    const response = await fetch(url, { signal });
    if (!response.ok) throw new Error('Could not load the homepage curves.');
    const curves = await decode(await response.arrayBuffer());
    signal?.throwIfAborted();
    return curves;
  }

  globalThis.HodgeHomeCurves = Object.freeze({ load, decode });
})();

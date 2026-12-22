/* The optional WebGL view lives off the page's UI thread. */
'use strict';

const view = new EventTarget(),
  page = new EventTarget();
let renderer,
  canvas,
  stopped = false,
  currentSizeSeq = 0;
function send(type, value) {
  if (!stopped) postMessage({ type, value });
}
function fatal(message) {
  if (stopped) return;
  send('fatal', message);
  stopped = true;
  close();
}
function dispatch(target, name, properties = {}) {
  target.dispatchEvent(Object.assign(new Event(name, { cancelable: true }), properties));
}
function present() {
  if (stopped) return;
  const frame = canvas.transferToImageBitmap();
  postMessage({ type: 'frame', value: frame, sizeSeq: currentSizeSeq }, [frame]);
}
function resize(size, seq) {
  if (typeof seq === 'number') currentSizeSeq = seq;
  Object.assign(view, size);
  canvas.clientWidth = size.width;
  canvas.clientHeight = size.height;
  dispatch(view, 'resize');
}
// A live worker can still be waiting on a dead GPU: the core separately times
// out its GPU fence. This pulse catches blocked JS, shader compilation or drivers.
setInterval(() => send('pulse', renderer?.getCamera()), 500);
onerror = (event) => {
  event.preventDefault();
  fatal(event.message || 'Surface worker failed.');
};
onunhandledrejection = (event) => {
  event.preventDefault();
  fatal(event.reason?.message || 'Surface worker failed.');
};
// The page owns both workers. Give the tracer a private reply port so
// its result can never be delivered to a later scene.
function traceDivisor(record, mesh, signal) {
  const { port1, port2 } = new MessageChannel();
  return new Promise((resolve, reject) => {
    const cancel = () => reject(new Error('Cancelled'));
    signal.addEventListener('abort', cancel, { once: true });
    port1.onmessage = ({ data }) => {
      signal.removeEventListener('abort', cancel);
      if (data.error) reject(new Error(data.error));
      else resolve(data.segments);
    };
    port1.onmessageerror = () => reject(new Error('Invalid divisor data.'));
    // Keep the cached mesh here for other targets on the same section.
    postMessage({ type: 'trace', record, mesh, port: port2 }, [port2]);
  }).finally(() => port1.close());
}
function handleMessage({ data }) {
  if (stopped) return;
  try {
    switch (data.type) {
      case 'init':
        // A worker-owned canvas, not a transferred placeholder: iOS Safari showed
        // a transferred canvas at low resolution and with distorted proportions.
        canvas = new OffscreenCanvas(data.size.pixelWidth, data.size.pixelHeight);
        page.hidden = data.hidden;
        resize(data.size, data.seq);
        renderer = HodgeSurfaceCore.create(canvas, {
          host: { view, page, reducedMotion: data.reducedMotion },
          onStatus: (value) => send('status', value),
          onModeChange: (value) => send('mode', value),
          onControls: (value) => send('controls', value),
          onLabel: (value) => send('label', value),
          traceDivisor,
          onFatal: fatal,
          onFrame: present
        });
        if (data.shaderMode) renderer.setShaderMode(data.shaderMode);
        if (typeof data.divisorEnabled === 'boolean')
          renderer.setDivisorVisible(data.divisorEnabled);
        if (typeof data.autoRotate === 'boolean') renderer.setAutoRotate(data.autoRotate);
        if (data.theme) renderer.setTheme?.(data.theme);
        if (data.paused) renderer.setPaused(true);
        send('initialized');
        break;
      case 'case':
        renderer.setCase(data.record).catch((error) => {
          // Core reports current errors and ignores superseded loads.
          if (error.message !== 'Cancelled') console.warn('Surface:', error.message);
        });
        break;
      case 'mode':
        renderer.setMode(data.mode);
        break;
      case 'shader':
        renderer.setShaderMode(data.shaderMode);
        break;
      case 'divisor':
        renderer.setDivisorVisible(data.visible);
        break;
      case 'autoRotate':
        renderer.setAutoRotate(data.enabled);
        break;
      case 'theme':
        renderer.setTheme?.(data.theme);
        break;
      case 'paused':
        renderer.setPaused(data.paused);
        break;
      case 'reset':
        renderer.resetCamera(data.animate !== false);
        break;
      case 'size':
        resize(data.size, data.seq);
        renderer?.renderNow?.();
        break;
      case 'visibility':
        page.hidden = data.hidden;
        dispatch(page, 'visibilitychange');
        break;
      case 'input':
        dispatch(data.target === 'canvas' ? canvas : view, data.name, data.properties);
        break;
    }
  } catch (error) {
    fatal(error.message || String(error));
  }
}

// Fetch dependencies asynchronously: the heartbeat must remain live while the
// network is slow. Queue controls until the renderer is available.
const pending = [];
onmessage = (event) => pending.push(event);
send('booting');
const query = location.search;
Promise.all([
  import('./packed-curves.js' + query),
  import('./slice-mesh.js' + query),
  import('./renderer.js' + query)
])
  .then(() => {
    if (stopped) return;
    onmessage = handleMessage;
    for (const event of pending) {
      if (stopped) break;
      handleMessage(event);
    }
    pending.length = 0;
  })
  .catch((error) => fatal(error.message || 'The renderer could not be downloaded.'));

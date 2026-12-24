/* Page-side controls, ResizeObserver sizing, and watchdog. Never create a WebGL context on this thread. */
(() => {
  'use strict';
  const scriptURL = new URL(document.currentScript.src);
  const workerURL = new URL('surface-worker.js' + scriptURL.search, scriptURL);
  const traceURL = new URL('trace-worker.js' + scriptURL.search, scriptURL);
  const TIMEOUT = 5000,
    BOOT_TIMEOUT = 30000;

  function create(
    canvas,
    { onStatus = () => {}, onModeChange = () => {}, onControls = () => {} } = {}
  ) {
    let worker = null,
      tracer = null,
      failed = false,
      destroyed = false,
      mode = 'stage',
      meta = null,
      camera = null,
      record = null,
      paused = false,
      theme = document.documentElement.dataset.theme === 'dark' ? 'dark' : 'light';
    const motionPreference = matchMedia('(prefers-reduced-motion: reduce)');
    let controls = {
      shaderMode: 'observable',
      divisorEnabled: true,
      autoRotate: !motionPreference.matches
    };
    let lastPulse = performance.now(),
      lastTick = lastPulse,
      watchdog;
    let wasHidden = document.hidden,
      recoveryAllowed = false,
      recoveryPending = false,
      resumeUntil = 0;
    let lastSize = null,
      lastSizeConfirmed = false,
      resizeObserver = null,
      sizeSeq = 0,
      resizing = false,
      resizeTimer = 0;
    const listeners = [],
      canvasListeners = [];
    const listen = (target, name, callback, options, removers = listeners) => {
      target.addEventListener(name, callback, options);
      removers.push(() => target.removeEventListener(name, callback, options));
    };
    const send = (message) => {
      if (!destroyed && worker) worker.postMessage(message);
    };

    function finishResizeTransition() {
      if (resizeTimer) {
        clearTimeout(resizeTimer);
        resizeTimer = 0;
      }
      resizing = false;
      canvas.classList.remove('is-resizing');
    }

    function beginResizeTransition() {
      if (failed || destroyed) return;
      resizing = true;
      canvas.classList.add('is-resizing');
      if (resizeTimer) clearTimeout(resizeTimer);
      resizeTimer = setTimeout(finishResizeTransition, 420);
    }

    // Measure the stage canvas container cleanly; ignore collapsed 0x0 states while hidden.
    function measureSize() {
      const host = canvas.parentElement || canvas;
      const rect = host.getBoundingClientRect();
      const width = Math.round(rect.width || canvas.clientWidth);
      const height = Math.round(rect.height || canvas.clientHeight);
      if (width < 2 || height < 2) return null;
      const budget = innerWidth < 760 ? 1_500_000 : 2_800_000;
      const dpr = Math.min(devicePixelRatio || 1, 2, Math.sqrt(budget / (width * height)));
      return {
        width,
        height,
        pixelWidth: Math.max(1, Math.floor(width * dpr)),
        pixelHeight: Math.max(1, Math.floor(height * dpr)),
        innerWidth,
        innerHeight,
        devicePixelRatio: devicePixelRatio || 1
      };
    }

    function initialSize() {
      const measured = measureSize();
      if (measured) {
        lastSizeConfirmed = true;
        return measured;
      }
      lastSizeConfirmed = false;
      return {
        width: Math.max(320, Math.round(innerWidth * 0.45)),
        height: Math.max(320, Math.round(innerHeight * 0.7)),
        pixelWidth: 640,
        pixelHeight: 640,
        innerWidth,
        innerHeight,
        devicePixelRatio: devicePixelRatio || 1
      };
    }

    function syncSize(force = false) {
      const next = measureSize();
      if (!next) {
        if (resizing) finishResizeTransition();
        return;
      }
      const unchanged =
        lastSizeConfirmed &&
        lastSize &&
        lastSize.width === next.width &&
        lastSize.height === next.height &&
        lastSize.pixelWidth === next.pixelWidth &&
        lastSize.pixelHeight === next.pixelHeight;
      if (!force && unchanged) {
        if (resizing) finishResizeTransition();
        return;
      }
      if (lastSize && !resizing) {
        const prevAspect = lastSize.width / Math.max(1, lastSize.height);
        const nextAspect = next.width / Math.max(1, next.height);
        if (Math.abs(prevAspect - nextAspect) > 0.06) beginResizeTransition();
      }
      lastSize = next;
      lastSizeConfirmed = true;
      const seq = ++sizeSeq;
      send({ type: 'size', size: next, seq });
    }

    function cancelTrace() {
      tracer?.terminate();
      tracer = null;
    }

    // Start a sibling worker so input, animation and the graphics watchdog
    // stay independent of the cost of tracing the current denominator.
    function trace({ record: selected, mesh, port }) {
      if (selected.id !== record?.id) {
        port.close();
        return;
      }
      cancelTrace();
      function finish(result) {
        port.postMessage(result, result.segments ? [result.segments.buffer] : []);
        port.close();
        cancelTrace();
      }
      try {
        const current = tracer = new Worker(traceURL);
        current.onmessage = ({ data }) => {
          if (tracer === current) finish(data);
        };
        current.onerror = current.onmessageerror = (event) => {
          event.preventDefault();
          if (tracer === current) finish({ error: event.message || 'Tracing failed.' });
        };
        current.postMessage({ record: selected, mesh }, [mesh.buffer, mesh.indexBuffer]);
      } catch (error) {
        finish({ error: error.message });
      }
    }

    function release() {
      cancelTrace();
      clearInterval(watchdog);
      if (resizeTimer) {
        clearTimeout(resizeTimer);
        resizeTimer = 0;
      }
      resizing = false;
      worker?.terminate();
      worker = null;
      canvasListeners.splice(0).forEach((remove) => remove());
      // A new worker receives a new drawing surface. Never reuse GPU handles
      // from a lost context, even if the browser later restores that context.
      const blank = canvas.cloneNode(false);
      blank.classList.remove('free-camera', 'is-resizing');
      blank.style.touchAction = 'none';
      canvas.replaceWith(blank);
      canvas = blank;
      meta = null;
      camera = null;
    }

    function stop(message, recoverable = true) {
      if (failed || destroyed) return;
      const recovering =
        recoverable &&
        recoveryAllowed &&
        (document.hidden || wasHidden || performance.now() < resumeUntil);
      release();
      recoveryAllowed = false;
      if (recovering) {
        recoveryPending = true;
        onStatus({ state: 'loading', message: 'Restoring the saved slice…' });
        if (!document.hidden) start();
        return;
      }
      failed = true;
      recoveryPending = false;
      console.warn('Surface paused:', message);
      onStatus({ state: 'error', message });
    }

    function applyCanvasMode() {
      canvas.classList.toggle('free-camera', mode === 'free');
      canvas.style.touchAction = 'none';
    }

    function setMode(value) {
      mode = value === 'free' ? 'free' : 'stage';
      if (!failed && !destroyed && worker) {
        applyCanvasMode();
        send({ type: 'mode', mode });
      }
      onModeChange(mode);
    }

    function setShaderMode(shaderMode) {
      controls = { ...controls, shaderMode };
      send({ type: 'shader', shaderMode });
      onControls(controls);
    }

    function setDivisorVisible(visible) {
      controls = { ...controls, divisorEnabled: !!visible };
      send({ type: 'divisor', visible: controls.divisorEnabled });
      onControls(controls);
    }

    function setAutoRotate(enabled) {
      controls = { ...controls, autoRotate: !!enabled };
      send({ type: 'autoRotate', enabled: controls.autoRotate });
      onControls(controls);
    }

    function setTheme(value) {
      const next = value === 'dark' ? 'dark' : 'light';
      if (theme === next) return;
      theme = next;
      send({ type: 'theme', theme });
    }

    function setPaused(value) {
      const next = !!value;
      if (paused === next) return;
      paused = next;
      send({ type: 'paused', paused });
      if (!paused) requestAnimationFrame(() => syncSize(false));
    }

    const api = {
      async setCase(selected) {
        if (failed || destroyed) return;
        cancelTrace();
        // Only presentation data crosses the worker boundary, not the proof/text.
        record = {
          id: selected.id,
          title: selected.title,
          F: selected.F?.terms || null,
          render: selected.render,
          formalStatus: selected.formalStatus
        };
        meta = null;
        camera = null;
        onStatus({ state: 'loading', message: 'Preparing the saved slice…' });
        send({ type: 'case', record });
      },
      setMode,
      setShaderMode,
      setDivisorVisible,
      setAutoRotate,
      setTheme,
      setPaused,
      beginResizeTransition,
      refreshSize: () => syncSize(false),
      resetCamera: (animate = true) => send({ type: 'reset', animate }),
      getMode: () => mode,
      getMeta: () => meta,
      getCamera: () => camera,
      getControls: () => ({ ...controls }),
      destroy() {
        if (destroyed) return;
        destroyed = true;
        resizeObserver?.disconnect();
        resizeObserver = null;
        release();
        listeners.splice(0).forEach((remove) => remove());
      }
    };

    // Older browsers keep the atlas usable instead of falling back to blocking GL.
    if (
      typeof Worker === 'undefined' ||
      typeof OffscreenCanvas === 'undefined' ||
      typeof OffscreenCanvas.prototype.transferToImageBitmap !== 'function' ||
      typeof ImageBitmapRenderingContext === 'undefined'
    ) {
      stop('This browser cannot run the 3D view separately from the page.', false);
      return api;
    }

    const keys = [
      'pointerId',
      'pointerType',
      'clientX',
      'clientY',
      'button',
      'deltaY',
      'key',
      'shiftKey',
      'altKey',
      'ctrlKey',
      'metaKey'
    ];
    function input(target, name, event) {
      const properties = {};
      for (const key of keys) if (event[key] !== undefined) properties[key] = event[key];
      if (name === 'pointerdown') {
        properties.offsetX = event.offsetX;
        properties.offsetY = event.offsetY;
      }
      if (name === 'keydown') {
        if (
          event.metaKey ||
          event.ctrlKey ||
          event.altKey ||
          event.target?.closest?.('dialog,input,textarea,select,[contenteditable="true"]')
        )
          return;
        const canvasFocused = document.activeElement === canvas;
        if (mode !== 'free' && !canvasFocused) return;
        properties.canvasFocused = canvasFocused;
        if (event.key.startsWith('Arrow')) event.preventDefault();
      }
      send({ type: 'input', target, name, properties });
    }

    function start() {
      if (destroyed || failed || worker) return;
      recoveryPending = false;
      lastPulse = lastTick = performance.now();
      try {
        const current = new Worker(workerURL);
        worker = current;
        let booted = false;
        // Frames arrive as ImageBitmaps and are shown with a bitmap renderer, a
        // 2D copy without GL. Each frame carries its own size.
        const display = canvas.getContext('bitmaprenderer');
        if (!display) throw new Error('This browser cannot display the 3D view.');
        current.onmessage = ({ data }) => {
          if (worker !== current || destroyed) {
            if (data.type === 'frame') data.value.close();
            return;
          }
          lastPulse = performance.now();
          booted = true;
          if (data.type === 'frame') {
            const frame = data.value;
            if (resizing) {
              const staleSeq = typeof data.sizeSeq === 'number' && data.sizeSeq < sizeSeq;
              const wrongDims =
                lastSize &&
                (Math.abs(frame.width - lastSize.pixelWidth) > 2 ||
                  Math.abs(frame.height - lastSize.pixelHeight) > 2);
              if (staleSeq || wrongDims) {
                frame.close();
                return;
              }
            }
            if (canvas.width !== frame.width || canvas.height !== frame.height) {
              canvas.width = frame.width;
              canvas.height = frame.height;
            }
            display.transferFromImageBitmap(frame);
            if (resizing) {
              const targetSeq = sizeSeq;
              requestAnimationFrame(() => {
                if (!destroyed && resizing && sizeSeq === targetSeq) finishResizeTransition();
              });
            }
            return;
          }
          if (data.type === 'trace') {
            trace(data);
            return;
          }
          if (data.type === 'fatal') {
            stop(data.value);
            return;
          }
          if (data.type === 'status') {
            if (data.value.sceneId && data.value.sceneId !== record?.id) return;
            if (data.value.meta) meta = data.value.meta;
            onStatus(data.value);
          } else if (data.type === 'mode' && mode !== data.value) {
            mode = data.value;
            applyCanvasMode();
            onModeChange(mode);
          } else if (data.type === 'controls' && data.value) {
            controls = { ...controls, ...data.value };
            onControls(controls);
          } else if (data.type === 'label') canvas.setAttribute('aria-label', data.value);
          else if (data.type === 'pulse' && data.value) camera = data.value;
        };
        current.onerror = (event) => {
          event.preventDefault();
          if (worker === current) stop(event.message || 'The 3D view could not start.');
        };
        current.onmessageerror = () => {
          if (worker === current) stop('The 3D view could not communicate with the page.');
        };
        const initSize = initialSize();
        lastSize = initSize;
        const initSeq = ++sizeSeq;
        current.postMessage({
          type: 'init',
          size: initSize,
          seq: initSeq,
          hidden: document.hidden,
          paused,
          reducedMotion: motionPreference.matches,
          shaderMode: controls.shaderMode,
          divisorEnabled: controls.divisorEnabled,
          autoRotate: controls.autoRotate,
          theme
        });
        if (record) send({ type: 'case', record });
        applyCanvasMode();
        send({ type: 'mode', mode });
        watchdog = setInterval(() => {
          const now = performance.now(),
            delayed = now - lastTick > TIMEOUT;
          lastTick = now;
          if (document.hidden) return;
          // A suspended page may run a queued timer before visibilitychange.
          // Give it a fresh deadline; a continuously blocked worker still times out.
          if (delayed) {
            lastPulse = now;
            send({ type: 'visibility', hidden: false });
            return;
          }
          if (now - lastPulse > (booted ? TIMEOUT : BOOT_TIMEOUT))
            stop(
              booted
                ? 'The 3D view stopped responding and has been paused to keep the page usable.'
                : 'The 3D renderer could not finish downloading. Reload the page to try again.'
            );
        }, 500);
        for (const name of [
          'contextmenu',
          'dblclick',
          'wheel',
          'pointerdown',
          'pointermove',
          'pointerup',
          'pointercancel',
          'lostpointercapture'
        ])
          listen(
            canvas,
            name,
            (event) => {
              if (paused) return;
              if (event.cancelable) event.preventDefault();
              if (name === 'pointerdown') {
                canvas.classList.add('is-dragging');
                canvas.setPointerCapture?.(event.pointerId);
              }
              input('canvas', name, event);
              if (
                name === 'pointerup' ||
                name === 'pointercancel' ||
                name === 'lostpointercapture'
              ) {
                canvas.classList.remove('is-dragging');
                try {
                  canvas.releasePointerCapture?.(event.pointerId);
                } catch (_) {}
              }
            },
            { passive: false },
            canvasListeners
          );
      } catch (error) {
        stop(error.message || 'The 3D view could not start.', false);
      }
    }

    if (typeof ResizeObserver !== 'undefined') {
      resizeObserver = new ResizeObserver(() => {
        if (!paused) syncSize();
      });
      resizeObserver.observe(canvas.parentElement || canvas);
    }
    listen(window, 'resize', () => {
      if (!paused) syncSize();
    }, { passive: true });
    if (window.visualViewport) {
      listen(window.visualViewport, 'resize', () => {
        if (!paused) syncSize();
      }, { passive: true });
    }
    listen(document, 'visibilitychange', () => {
      const hidden = document.hidden,
        returning = wasHidden && !hidden;
      if (hidden && !wasHidden && !failed) recoveryAllowed = true;
      // Include the watchdog's next tick after the five-second deadline.
      if (returning) resumeUntil = performance.now() + TIMEOUT + 1000;
      wasHidden = hidden;
      lastPulse = lastTick = performance.now();
      if (returning && recoveryPending) start();
      else send({ type: 'visibility', hidden });
    });
    for (const name of ['blur', 'keydown', 'keyup'])
      listen(window, name, (event) => input('view', name, event), { passive: name !== 'keydown' });

    // An initially backgrounded tab need not allocate GPU resources yet.
    if (document.hidden) recoveryPending = true;
    else start();
    return api;
  }
  window.HodgeRenderer = Object.freeze({ create });
})();

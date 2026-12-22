/* One atlas denominator per worker. Changing scenes terminates the job. */
'use strict';

onmessage = async ({ data }) => {
  try {
    const query = location.search;
    await Promise.all([
      import('./slice-mesh.js' + query),
      import('./trace-divisor.js' + query)
    ]);
    const segments = await HodgeTrace.build(data);
    postMessage({ segments }, [segments.buffer]);
  } catch (error) {
    postMessage({ error: error.message || 'Tracing failed.' });
  }
};

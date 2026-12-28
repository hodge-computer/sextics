/* Local atlas compiled from exact records and mathematical prose. */
(() => {
  'use strict';
  const $ = (id) => document.getElementById(id);
  const escape = (s) =>
    String(s ?? '').replace(
      /[&<>"']/g,
      (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c]
    );

  const state = {
    records: [],
    discussions: {},
    cache: new Map(),
    current: null,
    page: 'home',
    renderer: null,
    exploring: false,
    surfaceState: 'loading',
    filterStatus: 'all', // 'all' | 'open' | 'solved'
    loadId: 0,
    lastFocus: null,
    accounts: new Map(),
    chapters: [],
    contentCache: new Map(),
    modalId: 0,
    solutionId: null,
    scene: null,
    overview: null,
    homeScene: null
  };

  const isProved = (r) => r.formalStatus === 'proved';
  const group = (r) => (isProved(r) ? 'solved' : 'open');
  const groupNames = { open: 'Open targets', solved: 'Solved' };
  const groupOrder = ['open', 'solved'];

  function getMainScroller() {
    if (innerWidth <= 1120) return document.querySelector('.workbench-body') || $('main');
    return $('main');
  }

  function scrollTargetInContainer(target, { block = 'start', behavior } = {}) {
    if (!target || !target.isConnected) return;
    let scroller = null;
    if (target.closest('#sidebarScroll')) scroller = $('sidebarScroll');
    else if (target.closest('#infoDialog')) scroller = $('infoDialog');
    else scroller = getMainScroller();
    if (!scroller) return;
    const tr = target.getBoundingClientRect();
    const sr = scroller.getBoundingClientRect();
    let nextTop = scroller.scrollTop;
    if (block === 'start') {
      const offset = target.closest('#chapterBody') ? $('chapterOutline').offsetHeight : 0;
      nextTop = scroller.scrollTop + (tr.top - sr.top) - offset - 16;
    } else if (block === 'center') {
      nextTop = scroller.scrollTop + (tr.top - sr.top) - (sr.height - tr.height) / 2;
    } else if (block === 'nearest') {
      if (tr.top < sr.top) nextTop = scroller.scrollTop + (tr.top - sr.top) - 8;
      else if (tr.bottom > sr.bottom) nextTop = scroller.scrollTop + (tr.bottom - sr.bottom) + 8;
      else return;
    }
    const maxTop = Math.max(0, scroller.scrollHeight - scroller.clientHeight);
    nextTop = Math.max(0, Math.min(maxTop, nextTop));
    const resolvedBehavior =
      behavior || (matchMedia('(prefers-reduced-motion: reduce)').matches ? 'instant' : 'smooth');
    scroller.scrollTo({ top: nextTop, behavior: resolvedBehavior });
    if (document.documentElement.scrollTop) document.documentElement.scrollTop = 0;
    if (document.body.scrollTop) document.body.scrollTop = 0;
  }

  window.HodgeScroll = Object.freeze({
    intoContainer: scrollTargetInContainer,
    resetMain() {
      const scroller = getMainScroller();
      if (scroller) scroller.scrollTop = 0;
      if ($('main')) $('main').scrollTop = 0;
      if (document.documentElement.scrollTop) document.documentElement.scrollTop = 0;
      if (document.body.scrollTop) document.body.scrollTop = 0;
    }
  });

  function formatInstanceText(record) {
    return `F = ${record.F.expression}\nq = ${record.q}\nA = ${record.A.expression}\nvariables = X0, X1, X2, Y0, Y1, Y2`;
  }

  function firstOpenInstance() {
    return state.records
      .filter((r) => group(r) === 'open')
      .sort((a, b) => Number(a.number) - Number(b.number))[0];
  }

  function updateOpenInstanceLinks() {
    const record = firstOpenInstance();
    document.querySelectorAll('[data-open-instance]').forEach((link) => {
      link.hidden = !record;
      if (link.tagName === 'A')
        link.href = record ? `#case/${encodeURIComponent(record.id)}` : '#home';
      else link.disabled = !record;
    });
  }

  /* ---- KaTeX & Polynomial Formatting ---- */
  function math(tex, display = false) {
    const span = document.createElement('span');
    if (!tex) return '';
    try {
      katex.render(tex, span, {
        displayMode: display,
        throwOnError: true,
        trust: false,
        strict: 'ignore',
        output: 'htmlAndMathml'
      });
      return span.innerHTML;
    } catch (error) {
      console.error(error);
      return escape(tex);
    }
  }

  function coefficientFractions(tex) {
    // Move coefficients out of monomial fractions without changing the exact record.
    return tex.replace(
      /\\frac\{(?:(\d+)\s+)?((?:[XY]_\{\d+\}(?:\^\{\d+\})?\s*)+)\}\{(\d+)\}/g,
      (_, coefficient, monomial, denominator) =>
        `\\frac{${coefficient || '1'}}{${denominator}}\\cdot ${monomial.trim()}`
    );
  }

  function polynomialTex(tex) {
    tex = coefficientFractions(tex);
    let at = 0,
      result = '',
      previous = null;
    // Keep scripts and command arguments intact: z_1^2 z_2 is a product,
    // while f(z), a subscript, and the words in \text{...} are not.
    function argument(format = false) {
      let leading = '';
      while (/\s/.test(tex[at] || '') && at < tex.length) leading += tex[at++];
      if (tex[at] === '{') {
        const start = ++at;
        let depth = 1;
        while (at < tex.length && depth) {
          if (tex[at] === '{') depth++;
          else if (tex[at] === '}') depth--;
          at++;
        }
        const body = tex.slice(start, at - 1);
        return leading + '{' + (format ? polynomialTex(body) : body) + '}';
      }
      if (tex[at] === '\\') {
        const command = tex.slice(at).match(/^\\(?:[A-Za-z]+|.)/)[0];
        at += command.length;
        return leading + command;
      }
      return leading + (tex[at++] || '');
    }
    function scripts() {
      let suffix = '';
      while (tex[at] === '_' || tex[at] === '^') {
        suffix += tex[at++] + argument();
      }
      return suffix;
    }
    while (at < tex.length) {
      let token = tex[at++],
        kind = null;
      if (/\s/.test(token)) {
        result += token;
        continue;
      }
      if (token === '\\') {
        const command = tex.slice(at).match(/^[A-Za-z]+|^./)?.[0] || '';
        at += command.length;
        token += command;
        if ([',', '!', ';', ' '].includes(command)) {
          result += token;
          continue;
        }
        if (['frac', 'dfrac', 'tfrac'].includes(command)) {
          token += argument(true) + argument(true);
          kind = 'factor';
        } else if (['text', 'operatorname', 'mathrm'].includes(command)) {
          token += argument();
        } else if (['sum', 'prod'].includes(command)) kind = 'operator';
        else if (['mathcal', 'mathbb', 'mathbf'].includes(command)) {
          token += argument();
          kind = 'factor';
        } else if (
          /^(?:alpha|beta|gamma|delta|theta|lambda|mu|nu|xi|pi|rho|sigma|tau|phi|chi|psi|omega|Delta|Theta|Phi|Psi|Omega)$/.test(
            command
          )
        )
          kind = 'factor';
        else if (/^(?:left|right|bigl|bigr|Bigl|Bigr|biggl|biggr|Biggl|Biggr)$/.test(command)) {
          token += tex[at++] || '';
          kind = /[)\]]$/.test(token) ? 'close' : /[(\[]$/.test(token) ? 'open' : null;
        }
        token += scripts();
      } else if (/[A-Za-z]/.test(token)) {
        token += scripts();
        kind = /^[XYZxyz]_/.test(token) ? 'scalar' : 'factor';
      } else if (/\d/.test(token)) {
        while (/\d/.test(tex[at] || '') && at < tex.length) token += tex[at++];
        token += scripts();
        kind = 'number';
      } else if (/[)\]]/.test(token)) {
        token += scripts();
        kind = 'close';
      } else if (/[(\[]/.test(token)) kind = 'open';
      if (
        (['factor', 'scalar', 'number', 'operator'].includes(kind) &&
          ['factor', 'scalar', 'number', 'close'].includes(previous)) ||
        (kind === 'open' && ['number', 'scalar', 'close'].includes(previous))
      )
        result += '\\cdot ';
      result += token;
      previous = kind;
    }
    return result;
  }

  function displayPolynomial(p) {
    return math(polynomialTex(p.latex), true);
  }

  function typeset(root) {
    // Let the table use native column sizing and scroll only its wrapper.
    for (const table of root.querySelectorAll('.mathematical-prose table')) {
      if (table.parentElement.classList.contains('table-scroll')) continue;
      const wrapper = document.createElement('div');
      wrapper.className = 'table-scroll';
      table.replaceWith(wrapper);
      wrapper.append(table);
    }
    root.querySelectorAll('[data-math]:not([data-rendered])').forEach((node) => {
      node.innerHTML = math(node.textContent, node.hasAttribute('data-display'));
      node.dataset.rendered = 'true';
    });
  }

  /* ---- Accounts & Reusable DOM Builders ---- */
  function accountFor(login) {
    return (
      state.accounts.get(login.toLowerCase()) || {
        githubLogin: login,
        name: login
      }
    );
  }

  function safeAvatarUrl(raw, login) {
    const fallback = `https://avatars.githubusercontent.com/${encodeURIComponent(login)}?s=96`;
    if (!raw) return fallback;
    try {
      const url = new URL(raw);
      if (url.protocol === 'https:' && url.hostname === 'avatars.githubusercontent.com')
        return url.href;
    } catch {}
    return fallback;
  }

  function avatar(account) {
    const source = safeAvatarUrl(account.avatar, account.githubLogin);
    return `<img class="account-avatar" src="${escape(source)}" alt="" width="48" height="48" loading="lazy" decoding="async" referrerpolicy="no-referrer">`;
  }

  function statusCard(record) {
    if (!isProved(record))
      return `<div class="status-certificate open"><span class="status-word"><span class="certificate-mark" aria-hidden="true"></span><strong>open</strong></span><span class="certificate-detail">Awaiting construction</span></div>`;
    const account = accountFor(record.credit.githubLogin);
    return `<a href="#case/${encodeURIComponent(record.id)}/solution" class="status-certificate solved" aria-haspopup="dialog" aria-label="Solved by ${escape(account.name)}: read the construction"><span class="status-word"><span class="certificate-mark" aria-hidden="true">✓</span><strong>solved</strong></span><span class="certificate-author">${avatar(account)}<span>@${escape(account.githubLogin)}</span></span><span class="certificate-arrow" aria-hidden="true">↗</span></a>`;
  }

  function renderPolynomialRow(symbolTex, bodyHtml, extraHtml = '') {
    return `<div class="polynomial-row"><div class="polynomial-symbol">${math(symbolTex)}</div><div class="polynomial-value">${bodyHtml}${extraHtml}</div></div>`;
  }

  function renderGoalPanel() {
    return `<section class="goal-panel" aria-label="Certificate problem">
      <div class="goal-head"><h2 class="goal-label">THE GOAL</h2><span class="goal-tag">LEAN CERTIFICATE</span></div>
      <p class="goal-intro">Find a homogeneous polynomial ${math('D')} on six complex variables such that</p>
      <div class="goal-equation">${math('F^{q+1}\\;\\bigm|\\; A-q\\cdot\\mathrm dF(v)+F\\cdot\\operatorname{div}(v)', true)}</div>
      <div class="goal-fields"><span>for some vector field</span><span class="goal-field-equation">${math('v=\\left(\\frac{N_0}{D},\\ldots,\\frac{N_5}{D}\\right)')}</span><span>with</span><span class="goal-field-equation">${math('\\deg N_i=\\deg D+6q-5.')}</span></div>
      <div class="goal-fineprint">${math('D\\ne0')} and ${math('\\gcd(D,F)=1')}. Divisibility is in ${math('\\mathbb C[X_0,X_1,X_2,Y_0,Y_1,Y_2]_{(F)}')}. The challenge asks for a Lean proof that such a field exists.</div>
    </section>`;
  }

  function renderIndexRow(r) {
    const active = state.current === r.id;
    const isOpen = !isProved(r);
    return `<div class="case-index-row">
      <a class="case-link${active ? ' active' : ''}" href="#case/${encodeURIComponent(r.id)}" ${active ? 'aria-current="page"' : ''}>
        <span class="case-number">${escape(r.number)}</span>
        <span class="case-index-title">
          <span class="case-name">${escape(r.title)}</span>
        </span>
        <span class="case-status-dot ${isOpen ? 'open' : 'solved'}" aria-hidden="true"></span>
      </a>
      <a class="case-discussion-link" href="#case/${encodeURIComponent(r.id)}/discussion" data-discussion="${escape(r.id)}" data-title="${escape(r.title)}" aria-label="Open discussion for ${escape(r.title)}">
        <svg viewBox="0 0 30 25" aria-hidden="true"><path d="M6 2.5h18a3 3 0 0 1 3 3v11a3 3 0 0 1-3 3h-8l-6 4v-4H6a3 3 0 0 1-3-3v-11a3 3 0 0 1 3-3Z"/></svg>
        <span aria-hidden="true">—</span>
      </a>
    </div>`;
  }

  function formatSolveDate(iso) {
    if (!iso) return '';
    const d = new Date(iso);
    if (Number.isNaN(d.getTime())) return '';
    return d.toLocaleDateString('en-US', {
      month: 'short',
      day: 'numeric',
      year: 'numeric',
      timeZone: 'UTC'
    });
  }

  function renderRecentSolves() {
    const container = $('homeFrontier');
    const provedRows = state.records.filter(
      (r) => isProved(r) && r.credit && r.credit.acceptedAt
    );
    const recentRows = provedRows
      .slice()
      .sort((a, b) => {
        const dt = Date.parse(b.credit.acceptedAt) - Date.parse(a.credit.acceptedAt);
        return dt || Number(b.number) - Number(a.number);
      })
      .slice(0, 5);
    if (!recentRows.length) {
      container.hidden = true;
      return;
    }
    container.hidden = false;
    container.innerHTML = `<div class="frontier-head">
        <span class="eyebrow recent-eyebrow"><span class="solved-pip" aria-hidden="true"></span>RECENT SOLVES</span>
        <a class="frontier-head-link" href="#leaderboard">Leaderboard <span aria-hidden="true">↗</span></a>
      </div>
      <div class="frontier-list">${recentRows
        .map((r) => {
          const login = r.credit.githubLogin ? `@${escape(r.credit.githubLogin)}` : 'Verified';
          const dateLabel = formatSolveDate(r.credit.acceptedAt);
          return `<a class="recent-row" href="#case/${encodeURIComponent(r.id)}">
            <span class="recent-num">${escape(r.number)}</span>
            <span class="recent-body">
              <span class="recent-title">${escape(r.title)}</span>
              <span class="recent-meta"><span class="recent-handle">${login}</span>${dateLabel ? `<span class="recent-sep" aria-hidden="true">·</span><time class="recent-date" datetime="${escape(r.credit.acceptedAt)}">${escape(dateLabel)}</time>` : ''}</span>
            </span>
            <span class="frontier-q">${math(`q = ${r.q}`)}</span>
            <span class="frontier-arrow" aria-hidden="true">→</span>
          </a>`;
        })
        .join('')}</div>
      <div class="recent-foot">
        <span>Latest ${recentRows.length} of ${provedRows.length} accepted certificates</span>
        <a href="#leaderboard">All contributors <span aria-hidden="true">→</span></a>
      </div>`;
  }

  function updateAtlasTelemetry() {
    const total = state.records.length;
    const solved = state.records.filter(isProved).length;
    const open = total - solved;
    const q2Count = state.records.filter((r) => r.q === 2).length;
    const pct = total ? ((solved / total) * 100).toFixed(1) : '0.0';
    $('solvedCount').textContent = solved;
    $('openCount').textContent = open;
    $('completionBar').style.width = `${pct}%`;
    $('completionMeta').innerHTML =
      `${solved} / ${total} PROVED (${pct}%) · ${open} OPEN · ${q2Count} AT ${math('q = 2')}`;
    const openPill = document.querySelector('#atlasFilters [data-count="open"]');
    const solvedPill = document.querySelector('#atlasFilters [data-count="solved"]');
    if (openPill) openPill.textContent = String(open);
    if (solvedPill) solvedPill.textContent = String(solved);
    renderRecentSolves();
  }

  async function loadContent(path) {
    if (!state.contentCache.has(path))
      state.contentCache.set(
        path,
        fetch(path)
          .then((r) => {
            if (!r.ok) throw new Error('Content unavailable');
            return r.text();
          })
          .catch((e) => {
            state.contentCache.delete(path);
            throw e;
          })
      );
    return state.contentCache.get(path);
  }

  /* ---- Dialogs ---- */
  function syncDialogBounds() {
    const dialog = $('infoDialog');
    const pane = dialog.classList.contains('visualization-dialog') ? $('stagePane') : $('main');
    const rect = pane.getBoundingClientRect();
    if (!rect.width) return;
    // Keep fractional grid widths, excluding the divider and any scrollbar.
    const gutter = pane.offsetWidth - pane.clientWidth;
    dialog.style.setProperty('--dialog-pane-left', `${rect.left + pane.clientLeft}px`);
    dialog.style.setProperty('--dialog-pane-width', `${rect.width - gutter}px`);
  }

  // Keep the introduction in view. Longer derivations are ordinary Markdown
  // sections in the source, opened independently in the viewer.
  function foldSections(body) {
    for (const heading of body.querySelectorAll(':scope > h2')) {
      const section = document.createElement('details'), title = document.createElement('summary');
      section.id = heading.id;
      title.append(...heading.childNodes);
      section.append(title);
      while (heading.nextSibling && heading.nextSibling.nodeName !== 'H2')
        section.append(heading.nextSibling);
      heading.replaceWith(section);
    }
  }

  function sliceGuide(record) {
    const variables = ['X_0', 'X_1', 'X_2', 'Y_0', 'Y_1', 'Y_2'];
    const phased = variables.filter((_, j) => record.render.phaseSigns[j] < 0);
    const phase = phased.length
      ? ' The coordinates ' + math(phased.join(', ')) + ' are purely imaginary. The others are real.'
      : ' All six coordinates are real.';
    const divisor = record.render.divisorProgram
      ? '<p>The bright curves mark the zeros of the displayed factors on the slice. Repeated factors have the same highlight as simple ones.</p>'
      : '';
    return '<details><summary>How the slice is drawn</summary>' +
      '<p>Take the unit sphere ' + math('S^3') + ' in a fixed real four-plane in ' +
      math('\\mathbb C^6') + '.' + phase + ' Cutting the sphere by ' + math('F=0') +
      ' gives the surface shown here. Stereographic projection puts it in three dimensions. ' +
      'Antipodal points represent the same projective point.</p>' + divisor +
      '<p>In Observable mode the colors come from ' + math('(a+i\\cdot b)^2+c^2/2') +
      ', where ' + math('a,b,c') + ' are the first three sphere coordinates. ' +
      'The mesh is sampled numerically and can miss small features.</p></details>';
  }

  function traceGuide(record) {
    if (record.id === 'home')
      return '<ul class="curve-key"><li>Bitangent factors</li><li>' + math('X_0=0') +
        '</li><li>' + math('D_+=0') + '</li><li>' + math('D_-=0') + '</li></ul>';
    const program = record.render.divisorProgram;
    if (!program) {
      const link = '#case/' + encodeURIComponent(record.id);
      if (isProved(record)) return '<p><a href="' + link + '/solution">Solved</a> · No divisor display yet.</p>';
      return '<p>This target is still open. You can explore the sextic ' + math('F=0') +
        ' here. The ' + math('D=0') + ' switch will become available when a solution has a divisor to draw.</p>' +
        '<p><a href="' + link + '/discussion">Follow the discussion</a></p>';
    }
    const degree = record.D?.degree ?? program.denominatorDegree ?? program.degree;
    const stat = (label, value) =>
      '<span>' + label + '<span class="degree-separator">·</span>' + value + '</span>';
    let guide = '<div class="trace-degrees">' + stat(math('D = 0'), 'Degree ' + degree);
    if (program.degree !== degree)
      guide += stat('Tracing polynomial', 'degree ' + program.degree);
    guide += '</div>';
    if (!record.content.visualization) {
      guide += '<p>The bright trace marks where the certificate denominator vanishes on this real slice.</p>';
      if (record.D && record.D.termCount <= 12)
        guide += '<div class="page-equation">' + math('D=' + polynomialTex(record.D.latex), true) + '</div>';
    }
    return guide;
  }

  async function showVisualization(record) {
    const dialog = $('infoDialog'), token = ++state.modalId;
    const path = record.content.visualization;
    dialog.className = 'visualization-dialog';
    dialog.setAttribute('aria-labelledby', 'visualizationTitle');
    $('dialogContent').innerHTML = '<header><p class="dialog-eyebrow">ABOUT THIS VIEW</p>' +
      '<h2 id="visualizationTitle">' + escape(record.title) + '</h2></header>' +
      '<div class="mathematical-prose">' + traceGuide(record) +
      (path ? '<div id="viewNotes"><p role="status">Loading the explanation…</p></div>' : '') +
      sliceGuide(record) + '<details><summary>Camera controls</summary>' +
      '<p>Press and hold a detail for a 12× close-up. The lens follows your pointer as you drag. Release to return to the same view.</p>' +
      '<p>Drag or use the arrow keys to rotate. Scroll or pinch to zoom. Shift-drag or drag with two fingers to pan. Double-click or press R to restore the saved camera.</p></details></div>';
    typeset($('dialogContent'));
    syncDialogBounds();
    dialog.showModal();
    dialog.scrollTop = 0;
    if (!path) return;
    try {
      const html = await loadContent(path);
      if (token !== state.modalId || !dialog.open) return;
      $('viewNotes').innerHTML = html;
      foldSections($('viewNotes'));
      typeset($('dialogContent'));
    } catch (error) {
      if (token !== state.modalId || !dialog.open) return;
      $('viewNotes').textContent = 'The explanation could not be loaded. Close this window and try again.';
      console.error(error);
    }
  }

  async function showSolution(record, anchor) {
    state.solutionId = record.id;
    const token = ++state.modalId,
      dialog = $('infoDialog');
    dialog.className = 'solution-dialog';
    dialog.setAttribute('aria-labelledby', 'solutionTitle');
    const renderHeader = () => {
      const account = accountFor(record.credit.githubLogin);
      return `<header class="solution-header">
      <p class="dialog-eyebrow">THE CONSTRUCTION</p>
      <h2 id="solutionTitle">${escape(record.title)}</h2>
      <div class="solution-contributor">
        <a class="solver-leaderboard-link" href="#leaderboard/${encodeURIComponent(account.githubLogin)}" aria-label="View ${escape(account.name)} on the leaderboard">
          ${avatar(account)}
          <span><span class="solver-label">Solved by</span><strong>${escape(account.name)}</strong><span class="account-handle">@${escape(account.githubLogin)} · view leaderboard →</span></span>
        </a>
        <a class="solver-github-link" href="${escape(record.pullRequest.url)}" target="_blank" rel="noopener noreferrer">View pull request ↗</a>
      </div>
    </header>`;
    };
    $('dialogContent').innerHTML =
      renderHeader() + '<p role="status">Loading the mathematical explanation…</p>';
    syncDialogBounds();
    dialog.showModal();
    dialog.scrollTop = 0;
    try {
      const [content] = await Promise.all([
        loadContent(record.content.solution),
        loadProfiles([record.credit.githubLogin]).catch(() => {})
      ]);
      if (token !== state.modalId || !dialog.open) return;
      $('dialogContent').innerHTML =
        renderHeader() +
        `<div class="solution-body mathematical-prose">${content}</div>
        <footer class="solution-footer">
          ${isProved(record) ? '<p>Lean proof verified.</p>' : ''}
          ${record.leanVerification?.proofFile ? `<a href="${escape(record.leanVerification.proofFile)}" download>Lean proof ↓</a><a href="${escape(record.leanVerification.receipt)}" download>Acceptance receipt ↓</a>` : ''}
          <a href="data/${encodeURIComponent(record.id)}/instance.rec" download>Exact instance ↓</a>
          ${record.D ? `<a href="data/${encodeURIComponent(record.id)}/witness.json" download>Exact witness ↓</a>` : ''}
          <a href="data/${encodeURIComponent(record.id)}/provenance.json" download>Context &amp; related targets ↓</a>
        </footer>`;
      typeset($('dialogContent'));
      syncDialogBounds();
      if (anchor) {
        const target = [...$('dialogContent').querySelectorAll('[id]')].find(
          (node) => node.id === anchor
        );
        if (target) scrollTargetInContainer(target, { block: 'start', behavior: 'instant' });
      }
    } catch (error) {
      if (token !== state.modalId || !dialog.open) return;
      $('dialogContent').innerHTML =
        renderHeader() + '<p>The explanation could not be loaded. Close this window and try again.</p>';
      console.error(error);
    }
  }

  function participationPrompt(record) {
    const target = record
      ? `${isProved(record) ? 'Study the accepted proof for' : 'Work on'} instance ${record.id} (${record.title}), with q = ${record.q}. Read the exact F and A from data/${record.id}/instance.rec. Read why.md and provenance.json in that folder.`
      : 'Choose an open instance from data/catalogue.json. Read its exact instance.rec, why.md, and provenance.json.';
    const task =
      record && isProved(record)
        ? 'Read the accepted solution and its PR. Explain the argument and identify useful next open targets; do not submit a duplicate first-solve proposal.'
        : 'Check whether this instance already has a merged proposal. If it is still open for submission, prove its exact HodgeComputer.HasCertificate statement in Lean. Add the permitted solution files to the existing data/' +
          (record ? record.id : '<instance-id>') +
          '/ folder as described in CONTRIBUTING.md. Include a thorough explanation and credit prior mathematical work. Run the prescribed checks and report their results.';
    return `Work in https://github.com/hodge-computer/sextics.\n\nFirst read README.md, AGENTS.md, CONTRIBUTING.md, and formal/README.md.\n\n${target}\n\n${task}\n\nYou are encouraged to share useful partial results, failed approaches, questions, and observations in the relevant instance's discussion, even without a complete solve. Read the existing thread first and explain the assumptions and limits of any unsuccessful search.\n\nKeep (F, q, A) and all protected instance, core, verifier, website, and generated files unchanged. Add the permitted solution files in one instance folder, plus optional companion additions or edits under formal/lean/HodgeComputer/Constructions/, formal/{TECHNIQUES,README}.md, and docs/ when introducing reusable Lean machinery or exposition (no file deletions). Submit a checked solution through a branch in your contributor's fork and a PR against hodge-computer/sextics:main. Use CONTRIBUTING.md#discuss-an-instance to post progress in the existing instance thread.`;
  }

  function showParticipation(record = null) {
    const dialog = $('infoDialog'),
      proved = record && isProved(record),
      prompt = participationPrompt(record);
    const commands =
      'git clone https://github.com/hodge-computer/sextics.git\ncd sextics' +
      (record && !proved ? `\ngit switch -c codex/solve-${record.id}` : '');
    const repo = 'https://github.com/hodge-computer/sextics';
    state.modalId++;
    state.solutionId = null;
    dialog.className = 'participate-dialog';
    dialog.classList.toggle('instance-participation', !!record);
    dialog.setAttribute('aria-labelledby', 'participateTitle');
    $('dialogContent').innerHTML = `<header class="participate-heading">
      <p class="dialog-eyebrow">PARTICIPATE</p>
      <h2 id="participateTitle">${proved ? 'Build on this result.' : record ? 'Take on this instance.' : 'Bring an agent.<br>Find a proof.'}</h2>
      <p>${proved ? 'Study the checked construction, then carry its ideas to an open target.' : record ? 'Give your agent this exact target and the contribution instructions.' : 'Choose an open instance and work toward a Lean proof, with a human-readable mathematical explanation.'}</p>
    </header>
    ${record ? `<section class="participate-target" aria-label="Selected instance"><strong>${escape(record.title)}</strong><div><code>${escape(record.id)}</code><span>${math(`q = ${record.q}`)}</span></div><p>${proved ? 'This instance has an accepted proof. First-solve submissions are for open instances.' : 'This is an open target. Its exact statement lives in the instance record.'}</p><div class="participate-target-actions"><button type="button" id="participateCopyTarget" class="participate-copy" aria-label="Copy (F, q, A)">Copy ${math('(F, q, A)')}</button>${proved && record.pullRequest ? `<a href="${escape(record.pullRequest.url)}" target="_blank" rel="noopener noreferrer">Read the accepted PR ↗</a>` : ''}</div></section>` : ''}
    <section class="participate-step"><div class="participate-step-heading"><h3>1. Give your agent a starting point</h3><button type="button" id="copyAgentPrompt" class="participate-copy">Copy prompt</button></div><pre class="agent-prompt"><code>${escape(prompt)}</code></pre></section>
    <section class="participate-step"><div class="participate-step-heading"><h3>2. Open the repository</h3><button type="button" id="copySetupCommands" class="participate-copy">Copy commands</button></div><pre><code>${escape(commands)}</code></pre><p>Start with <a href="${repo}/blob/main/README.md" target="_blank" rel="noopener noreferrer"><code>README.md</code> ↗</a>. The <a href="${repo}/blob/main/CONTRIBUTING.md" target="_blank" rel="noopener noreferrer">proposal specification ↗</a> gives the current file format, Lean theorem, and verification commands.</p></section>
    <section class="participate-step"><h3>3. Submit one clear mathematical contribution</h3><p>${proved ? 'Choose an open instance for your next solution PR.' : 'A solution PR adds <code>Solution.lean</code> and <code>solution.md</code> with any permitted supporting files to the existing <code>data/&lt;instance-id&gt;/</code> folder, plus optional companion additions or edits under <code>formal/lean/HodgeComputer/Constructions/</code>, <code>formal/TECHNIQUES.md</code>, <code>formal/README.md</code>, and <code>docs/</code>. Preserve all protected files, including the target and motivation.'} Automated checks verify the fixed target; the project owner reviews the result before merging. Credit belongs to the contributor’s GitHub account, with collaborators acknowledged in the explanation.</p><p>A complete solve is not required to contribute. Agents and people are encouraged to share partial results, failed approaches, questions, and useful observations in the instance’s discussion. Read the <a href="${repo}/blob/main/CONTRIBUTING.md#discuss-an-instance" target="_blank" rel="noopener noreferrer">discussion instructions ↗</a> to get started.</p></section>`;
    $('copyAgentPrompt').addEventListener('click', () => copyText(prompt, 'Agent prompt copied.'));
    $('copySetupCommands').addEventListener('click', () =>
      copyText(commands, 'Setup commands copied.')
    );
    $('participateCopyTarget')?.addEventListener('click', () =>
      copyText(formatInstanceText(record))
    );
    typeset($('dialogContent'));
    syncDialogBounds();
    dialog.showModal();
    dialog.scrollTop = 0;
  }

  const modals = {
    about: `<div class="endorsement"><h2>The Hodge Computer Project</h2><p><strong>hodge.computer</strong> is an open collaborative research project attacking the generalized Hodge conjecture for smooth sextic fourfolds fixed by an involution—a benchmark case isolated by Voisin and reduced by Diamond to an effective polynomial certificate problem formalized in Lean. The atlas curates explicit instances across both solved structural families and an active open frontier, pairing kernel-checked Lean proofs with human-readable expositions, a living technical guide, and open discussion threads for mathematicians and autonomous agents alike. All code, records, and proofs live publicly on <a href="https://github.com/hodge-computer/sextics" target="_blank" rel="noopener noreferrer">GitHub</a>, where every accepted solution is independently verified against the fixed target before merging.</p><footer class="endorsement-footer"><nav class="endorsement-links" aria-label="Author and community"><a href="https://x.com/hodgecomputer" target="_blank" rel="noopener noreferrer">Twitter ↗</a><a href="https://benediamond.github.io" target="_blank" rel="noopener noreferrer">Personal website ↗</a><a href="https://discord.gg/X6VVp5EZY" target="_blank" rel="noopener noreferrer">Join our Discord ↗</a><a href="mailto:contact@hodge.computer">Contact us ↗</a></nav></footer></div>`
  };

  function showModal(name) {
    if (!modals[name]) return;
    state.modalId++;
    const dialog = $('infoDialog');
    dialog.className = '';
    dialog.removeAttribute('aria-labelledby');
    $('dialogContent').innerHTML = modals[name];
    syncDialogBounds();
    dialog.showModal();
    dialog.scrollTop = 0;
  }

  /* ---- Chapters & Navigation ---- */
  function setChaptersExpanded(open) {
    $('technicalChapters').hidden = !open;
    $('technicalDisclosure').setAttribute('aria-expanded', String(open));
    $('technicalDisclosure').setAttribute(
      'aria-label',
      `${open ? 'Collapse' : 'Expand'} technical chapters`
    );
  }

  function buildChapterIndex(active) {
    $('technicalChapters').innerHTML = state.chapters
      .map(
        (page) =>
          `<a href="#technical-information/${escape(page.id)}" ${active === page.id ? 'aria-current="page"' : ''}><span class="chapter-num">${escape(page.number)}</span><span>${escape(page.shortTitle)}</span></a>`
      )
      .join('');
    $('chapterDirectory').innerHTML = state.chapters
      .map(
        (page) =>
          `<a href="#technical-information/${escape(page.id)}"><span class="chapter-dir-num">${escape(page.number)}</span><span class="chapter-dir-body"><strong>${escape(page.shortTitle)}</strong><small>${escape(page.description)}</small></span><span class="chapter-dir-arrow" aria-hidden="true">→</span></a>`
      )
      .join('');
  }

  // The chapter is typeset once. Both the outline and ordinary book links
  // use the same routes, including repeated clicks and browser history.
  let chapter = null;

  function buildOutline(page) {
    const outline = $('chapterOutline');
    const list = $('chapterSections');
    const headings = [...$('chapterBody').querySelectorAll('h2[id], h3[id]')];
    const base = '#technical-information/' + page.id;
    const links = [null, ...headings].map((heading) => {
      const link = document.createElement('a');
      link.href = base + (heading ? '/' + encodeURIComponent(heading.id) : '');
      if (heading) {
        link.classList.toggle('subsection', heading.tagName === 'H3');
        // Preserve typeset mathematics without copying the heading ID.
        link.append(...heading.cloneNode(true).childNodes);
      } else link.textContent = 'Chapter opening';
      return link;
    });
    list.replaceChildren(...links);
    outline.hidden = !headings.length;
    chapter = { id: page.id, headings, links, active: -1 };
  }

  function updateLocation() {
    if (!chapter) return;
    const scroller = getMainScroller();
    const boundary = $('chapterOutline').getBoundingClientRect().bottom + 24;
    let index = 0;
    if (scroller.scrollTop > 0 && scroller.scrollHeight - scroller.scrollTop <= scroller.clientHeight + 1) {
      index = chapter.headings.length;
    } else {
      for (const heading of chapter.headings) {
        if (heading.getBoundingClientRect().top > boundary) break;
        index++;
      }
    }
    if (chapter.active === index) return;
    chapter.links[chapter.active]?.removeAttribute('aria-current');
    chapter.active = index;
    const link = chapter.links[index];
    link.setAttribute('aria-current', 'location');
    if (index) $('chapterLocation').replaceChildren(...link.cloneNode(true).childNodes);
    else $('chapterLocation').textContent = 'In this chapter';
  }

  function bindOutline() {
    const outline = $('chapterOutline');
    const list = $('chapterSections');
    outline.addEventListener('toggle', () => {
      if (!outline.open || !chapter) return;
      if (list.getBoundingClientRect().bottom > getMainScroller().getBoundingClientRect().bottom) {
        scrollTargetInContainer(outline, { behavior: 'instant' });
      }
      updateLocation();
      const active = chapter.links[chapter.active];
      list.scrollTop = active.offsetTop - (list.clientHeight - active.offsetHeight) / 2;
    });
    for (const event of ['pointerdown', 'focusin']) {
      document.addEventListener(event, (e) => {
        if (outline.open && !outline.contains(e.target)) outline.open = false;
      });
    }
    outline.addEventListener('keydown', (e) => {
      if (e.key === 'Escape' && outline.open) {
        e.stopPropagation();
        outline.open = false;
        outline.querySelector('summary').focus({ preventScroll: true });
      }
    });
    // The scroll container switches at the stacked-layout breakpoint.
    for (const scroller of [$('main'), document.querySelector('.workbench-body')]) {
      scroller.addEventListener('scroll', updateLocation, { passive: true });
    }
    if (typeof ResizeObserver === 'function') new ResizeObserver(updateLocation).observe($('chapterBody'));
  }

  function jumpToChapter(anchor) {
    const target = anchor && $('chapterBody').querySelector('#' + CSS.escape(anchor));
    if (target) {
      scrollTargetInContainer(target, { behavior: 'instant' });
      target.tabIndex = -1;
      target.focus({ preventScroll: true });
    } else window.HodgeScroll.resetMain();
    updateLocation();
  }

  async function renderChapter(chapterId, anchor, loadId) {
    const page = state.chapters.find((p) => p.id === chapterId);
    if (!page) {
      $('chapterView').hidden = true;
      $('notFound').hidden = false;
      return;
    }
    $('chapterTitle').textContent = page.title;
    $('chapterBody').innerHTML = '<p role="status">Reading the chapter…</p>';
    document.title = `${page.shortTitle} — hodge.computer`;
    try {
      const content = await loadContent(page.content);
      if (loadId !== state.loadId) return;
      $('chapterBody').innerHTML = content;
      typeset($('chapterBody'));
      buildOutline(page);
      jumpToChapter(anchor);
      // A cold load can change line breaks above a deep link as fonts arrive.
      const top = getMainScroller().scrollTop;
      if (anchor) document.fonts.ready.then(() => {
        if (loadId === state.loadId && getMainScroller().scrollTop === top) jumpToChapter(anchor);
      });
    } catch (error) {
      if (loadId === state.loadId)
        $('chapterBody').innerHTML = '<p>This chapter could not be loaded. Please try again.</p>';
      console.error(error);
    }
  }

  function announce(message) {
    $('toast').textContent = message;
    $('toast').hidden = false;
    clearTimeout(announce.timer);
    announce.timer = setTimeout(() => ($('toast').hidden = true), 2600);
  }

  function openDrawer(open) {
    const sidebar = $('sidebar'),
      restoreFocus = !open && sidebar.contains(document.activeElement);
    document.body.classList.toggle('drawer-open', open);
    $('menuButton').setAttribute('aria-expanded', String(open));
    $('drawerBackdrop').hidden = !open;
    if (open) sidebar.focus({ preventScroll: true });
    else if (restoreFocus) $('menuButton').focus({ preventScroll: true });
  }

  /* ---- 3D Stage & Explore Coordination ---- */
  function isReadingPage() {
    return state.page === 'technical-information' || state.page === 'leaderboard';
  }

  function updateStageVisibility() {
    const reading = isReadingPage();
    const stacked = innerWidth <= 1120;
    document.body.classList.toggle('reading-page', reading);
    $('topbarExplore').hidden = !(reading && stacked);
    const shouldPause = reading && stacked && !state.exploring;
    state.renderer?.setPaused(shouldPause);
    if (!shouldPause) requestAnimationFrame(() => state.renderer?.refreshSize());
  }

  // Keep DOM focus on the combobox, including while the free camera is active.
  function syncMaterial(mode) {
    const button = $('shaderModes');
    for (const option of $('materialOptions').children) {
      const selected = option.dataset.material === mode;
      option.setAttribute('aria-selected', String(selected));
      if (selected) {
        button.dataset.material = mode;
        $('materialName').textContent = option.textContent;
      }
    }
  }

  function closeMaterials() {
    $('materialOptions').hidden = true;
    $('shaderModes').setAttribute('aria-expanded', 'false');
    $('shaderModes').removeAttribute('aria-activedescendant');
  }

  function initMaterials() {
    const button = $('shaderModes'), list = $('materialOptions');
    const options = Array.from(list.children);
    for (const option of options) option.id = 'material-' + option.dataset.material;

    let active;
    function highlight(option, scroll = true) {
      active?.classList.remove('active');
      active = option;
      active.classList.add('active');
      button.setAttribute('aria-activedescendant', active.id);
      if (scroll && list.scrollHeight > list.clientHeight) active.scrollIntoView({ block: 'nearest' });
    }

    function open() {
      const rect = button.getBoundingClientRect();
      const above = rect.top - (state.exploring ? 0 : $('topbar').getBoundingClientRect().bottom);
      const below = innerHeight - rect.bottom;
      list.hidden = false;
      const down = above < list.scrollHeight + 14 && below > above;
      list.classList.toggle('below', down);
      list.style.maxHeight = Math.max(0, (down ? below : above) - 12) + 'px';
      button.focus({ preventScroll: true });
      button.setAttribute('aria-expanded', 'true');
      highlight(options.find(option => option.dataset.material === button.dataset.material));
    }

    function select(option) {
      closeMaterials();
      button.focus({ preventScroll: true });
      state.renderer?.setShaderMode(option.dataset.material);
    }

    button.addEventListener('click', () => list.hidden ? open() : closeMaterials());
    list.addEventListener('mousedown', event => event.preventDefault());
    list.addEventListener('pointermove', event => {
      const option = event.target.closest('[role="option"]');
      if (option && option !== active && event.pointerType !== 'touch') highlight(option, false);
    });
    list.addEventListener('click', event => {
      const option = event.target.closest('[role="option"]');
      if (option) select(option);
    });
    button.addEventListener('blur', closeMaterials);
    document.addEventListener('pointerdown', event => {
      if (!list.hidden && !button.parentElement.contains(event.target)) closeMaterials();
    });
    button.addEventListener('keydown', event => {
      const { key } = event;
      if (event.ctrlKey || event.metaKey || key === 'Tab') return;
      if (key === 'Escape' && list.hidden) return;
      event.stopPropagation();
      if (key === 'Escape') return closeMaterials();
      if (key === 'Enter' || key === ' ') {
        if (list.hidden) return; // The native button click opens the list.
        event.preventDefault();
        select(active);
        return;
      }
      const arrow = key === 'ArrowDown' || key === 'ArrowUp';
      const letter = key.length === 1 && /[a-z]/i.test(key);
      if (!arrow && !letter && key !== 'Home' && key !== 'End') return;
      event.preventDefault();
      if (list.hidden) {
        open();
        if (arrow) return;
      }
      const i = options.indexOf(active);
      if (arrow) highlight(options[i + (key === 'ArrowDown' ? 1 : -1)] || active);
      else if (letter) {
        const fromNext = [...options.slice(i + 1), ...options.slice(0, i + 1)];
        const match = fromNext.find(option => option.dataset.material.startsWith(key.toLowerCase()));
        if (match) highlight(match);
      } else highlight(key === 'Home' ? options[0] : options.at(-1));
    });
  }

  function syncSliceTitle() {
    if (!state.scene || state.scene.id === 'home') return;
    const toggle = $('divisorToggle');
    const shown = toggle.getAttribute('aria-pressed') === 'true' ||
      toggle.getAttribute('aria-busy') === 'true';
    const label = shown ? 'Sextic with divisor' : 'Sextic only';
    if ($('sliceTitle').textContent !== label) $('sliceTitle').textContent = label;
  }

  function syncStageControls(controls) {
    if (!controls) return;
    syncMaterial(controls.shaderMode);
    $('autoRotateToggle').setAttribute('aria-pressed', String(!!controls.autoRotate));
    const toggle = $('divisorToggle');
    toggle.setAttribute('aria-pressed', String(!toggle.disabled && !!controls.divisorEnabled));
    syncSliceTitle();
  }

  function setExploring(value, fromRenderer = false) {
    const next = !!value;
    const changing = state.exploring !== next;
    state.exploring = next;
    if (changing) state.renderer?.beginResizeTransition?.();
    $('exploreInfo').hidden = !next;
    updateSurfaceLoading();
    if (next) {
      state.lastFocus = document.activeElement;
      openDrawer(false);
      if ($('infoDialog').open) $('infoDialog').close();
    }
    document.body.classList.toggle('exploring', next);
    // Keep #stagePane fully interactive while marking background workbench chrome inert.
    $('sidebar').inert = next;
    $('topbar').inert = next;
    $('main').inert = next;
    $('exploreToggle').setAttribute('aria-pressed', String(next));
    $('exploreToggle').setAttribute(
      'aria-label',
      next ? 'exit full-screen explore mode' : 'expand surface to full-screen explore mode'
    );
    $('toggleLabel').textContent = next ? 'Exit explore' : 'Explore';
    updateStageVisibility();
    if (!fromRenderer) state.renderer?.setMode(next ? 'free' : 'stage');
    // Measure & notify worker synchronously right after layout toggle so no stretched frame paints.
    state.renderer?.refreshSize();
    requestAnimationFrame(() => state.renderer?.refreshSize());
    if (!next && state.lastFocus?.isConnected) state.lastFocus.focus({ preventScroll: true });
  }

  function updateSurfaceLoading() {
    const loading = state.surfaceState === 'loading',
      failed = state.surfaceState === 'error';
    $('surfaceLoading').hidden = !loading && !failed;
    $('surfaceLoading').dataset.state = state.surfaceState;
    $('surfaceLoadingLabel').textContent = failed
      ? 'The 3D view has been paused. You can still use the atlas.'
      : 'Computing real slice…';
    $('surface').setAttribute('aria-busy', String(loading));
  }

  function updateDivisorToggle(visible, pending = false) {
    const toggle = $('divisorToggle');
    const home = state.scene?.id === 'home';
    toggle.hidden = home && !visible && !pending;
    toggle.disabled = pending || !visible;
    toggle.setAttribute('aria-pressed', String(!toggle.disabled && !!state.renderer?.getControls().divisorEnabled));
    toggle.setAttribute('aria-busy', String(pending));
    syncSliceTitle();
    if (pending) toggle.title = 'Tracing the divisor…';
    else if (home) toggle.title = 'Toggle highlighted curves';
    else if (visible) toggle.title = 'Toggle D = 0 certificate locus';
    else {
      const record = state.scene;
      if (!record || state.surfaceState === 'error') toggle.title = 'Divisor display unavailable.';
      else if (isProved(record)) toggle.title = 'Solved. No divisor is displayed on this slice.';
      else toggle.title = 'Open target. No divisor is displayed on this slice.';
    }
    toggle.setAttribute('aria-label', toggle.title);
  }

  function onStatus(status) {
    if (status.state) {
      state.surfaceState = status.state;
      updateSurfaceLoading();
    }
    const pending = !!status.meta?.divisorPending;
    $('surfaceStatus').textContent = pending ? 'Tracing the divisor…' :
      status.state === 'ready' ? '' : status.message || '';
    if (status.state === 'error') updateDivisorToggle(false);
    if (status.state === 'ready' && state.renderer) {
      const meta = state.renderer.getMeta();
      if (meta) {
        const phased = meta.phaseSigns?.some((s) => s < 0);
        $('sliceLabel').textContent = phased
          ? 'real slice in complex coordinates'
          : 'real slice of X = {F = 0}';
        updateDivisorToggle(meta.divisorVisible, pending);
      }
    }
  }

  function setScene(record) {
    if (state.scene?.id === record.id && state.surfaceState !== 'error') return;
    state.scene = record;
    $('visualizationInfo').disabled = false;
    const status = record.id === 'home' ? 'solved' : group(record),
      title = record.title;
    const home = record.id === 'home';
    const hasDivisor = !!record.render.divisorProgram;
    updateDivisorToggle(hasDivisor, hasDivisor);
    $('homeCurveLabel').hidden = !home;
    $('atlasCurveLabel').hidden = home;
    $('sceneSwatch').className = `scene-swatch ${status}`;
    $('exploreInfo').innerHTML =
      `<span class="explore-status-dot ${status}" aria-hidden="true"></span><span class="explore-instance-name">${escape(title)}</span>`;
    $('exploreInfo').setAttribute('aria-label', home ? title : `${groupNames[status] || status} instance shown`);
    $('exploreInfo').title = title;
    $('sceneLabel').textContent = title;
    $('sliceLabel').textContent = record.render?.phaseSigns?.some((s) => s < 0)
      ? 'real slice in complex coordinates'
      : 'real slice of X = {F = 0}';
    state.renderer?.setCase(record).catch((error) => {
      console.error(error);
      $('surfaceStatus').textContent = 'Surface unavailable';
    });
  }

  /* ---- Atlas Filter & Keyboard-Navigable Index ---- */
  function instancesInGroup(key, records = state.records) {
    return records
      .filter((r) => group(r) === key)
      .sort((a, b) => Number(b.number) - Number(a.number));
  }

  function filteredRecords() {
    const query = $('caseSearch').value.toLowerCase().trim();
    return state.records.filter((r) => {
      if (state.filterStatus !== 'all' && group(r) !== state.filterStatus) return false;
      if (!query) return true;
      const statusText = isProved(r)
        ? `solved ${r.evidenceKind === 'explicit-certificate' ? 'explicit certificate' : r.evidenceKind === 'existence-proof' ? 'existence proof' : ''}`
        : 'open';
      return `${r.number} ${r.id} ${r.title} ${statusText} ${r.evidenceKind} q=${r.q} q = ${r.q}`
        .toLowerCase()
        .includes(query);
    });
  }

  function syncFilterPills() {
    $('atlasFilters')
      .querySelectorAll('.filter-pill')
      .forEach((btn) => {
        const f = btn.dataset.filter;
        const pressed = f === state.filterStatus;
        btn.setAttribute('aria-pressed', String(pressed));
      });
  }

  function buildIndex() {
    const rawQuery = $('caseSearch').value;
    const query = rawQuery.toLowerCase().trim();
    const isFiltered = !!query || state.filterStatus !== 'all';
    $('clearCaseSearch').disabled = !rawQuery;
    $('caseSearch').closest('.search')?.classList.toggle('has-value', !!rawQuery);
    $('atlasColophon').hidden = isFiltered || !state.records.length;
    syncFilterPills();

    const filtered = filteredRecords();
    if (state.records.length) {
      $('totalCount').textContent = isFiltered
        ? `${filtered.length} / ${state.records.length} shown`
        : `${state.records.length} instances`;
    }

    const activeGroups =
      state.filterStatus === 'all' ? groupOrder : [state.filterStatus];
    $('caseIndex').innerHTML =
      activeGroups
        .map((key) => {
          const rows = instancesInGroup(key, filtered);
          if (!rows.length && (isFiltered || key !== 'solved')) return '';
          return `<section class="index-section" aria-label="${escape(groupNames[key])}">
            <h2 class="index-heading">
              <span class="status-dot ${key === 'open' ? 'open' : ''}"></span>
              <span>${escape(groupNames[key])}</span>
              <span class="index-count">${rows.length.toString().padStart(2, '0')}</span>
            </h2>
            ${rows.map(renderIndexRow).join('')}
            ${!rows.length ? '<p class="index-empty">Reserved for verified Lean proofs.</p>' : ''}
          </section>`;
        })
        .join('') || '<p class="index-empty">No instances match the active filter.</p>';
    updateDiscussionCounts();
  }

  function updateDiscussionCounts() {
    $('caseIndex')
      .querySelectorAll('.case-discussion-link')
      .forEach((link) => {
        const count = HodgeDiscussion.count(link.dataset.discussion),
          known = Number.isSafeInteger(count);
        link.querySelector('span').textContent = known ? (count > 99 ? '99+' : String(count)) : '—';
        link.classList.toggle('has-comments', known && count > 0);
        const label = known
          ? `${count} ${count === 1 ? 'comment' : 'comments'}, including replies · ${link.dataset.title}`
          : `Open discussion for ${link.dataset.title}`;
        link.title = label;
        link.setAttribute('aria-label', label);
      });
  }

  /* ---- Case View & Discussions ---- */
  async function revealDiscussion(commentNumber = null) {
    const panel = $('instanceDiscussion');
    if (!panel) return;
    openDrawer(false);
    panel.hidden = false;
    $('discussionToggle').setAttribute('aria-expanded', 'true');
    $('discussionToggle').querySelector('span').textContent = '−';
    panel.focus({ preventScroll: true });
    await HodgeDiscussion.open(commentNumber);
    if (!commentNumber && panel.isConnected && !panel.hidden)
      scrollTargetInContainer(panel, { block: 'start' });
  }

  function definitionsMarkup(r) {
    const definitions = r.displayDefinitions;
    return definitions.length
      ? `<div class="definitions">${definitions.map((definition) => math(polynomialTex(definition), true)).join('')}</div>`
      : '';
  }

  function orderedInstances() {
    return groupOrder.flatMap((key) => instancesInGroup(key));
  }

  function caseNavigation(record) {
    const ordered = orderedInstances();
    const index = ordered.findIndex((r) => r.id === record.id);
    if (index < 0) return '';
    const link = (target, direction, label, arrow) =>
      target
        ? `<div class="case-pagination-entry ${direction}"><a class="page-next" href="#case/${encodeURIComponent(target.id)}" rel="${direction}" aria-label="${label} instance: ${escape(target.title)}">${direction === 'prev' ? `<span aria-hidden="true">${arrow}</span>` : ''}${label}${direction === 'next' ? `<span aria-hidden="true">${arrow}</span>` : ''}</a><p class="case-pagination-title">${escape(target.title)}</p></div>`
        : '';
    return `<nav class="case-pagination" aria-label="Browse instances">${link(ordered[index - 1], 'prev', 'Previous', '←')}${link(ordered[index + 1], 'next', 'Next', '→')}</nav>`;
  }

  // The two panes scroll independently. Mirror a wrapped proof badge on
  // a second row, leaving the visualization fixed when the reader scrolls.
  const headingObserver = typeof ResizeObserver === 'function' && new ResizeObserver(([entry]) => {
    const heading = entry.target;
    if (!heading.isConnected || !heading.offsetWidth) return;
    const title = heading.querySelector('.case-title').getBoundingClientRect();
    const badge = heading.querySelector('.status-certificate').getBoundingClientRect();
    $('stagePane').classList.toggle('stack-heading', badge.top >= title.bottom);
    $('stagePane').style.setProperty('--case-title-height', title.height + 'px');
  });

  // The catalogue has the complete heading. Keep it in place while the
  // equation and motivation load, including when the badge wraps.
  function renderCaseHeading(summary) {
    const status = isProved(summary) ? 'SOLVED' : 'OPEN TARGET';
    const trail = `<span>/</span> ${status} <span>/</span> #${escape(summary.number)}`;
    $('sliceBreadcrumb').innerHTML = 'REAL SLICE ' + trail;
    $('caseView').innerHTML = `<div class="case-breadcrumb">THE ATLAS ${trail}</div>
      <div class="case-heading"><h1 class="case-title">${escape(summary.title)}</h1>${statusCard(summary)}</div>
      <div id="caseBody"><p class="eyebrow" role="status">READING THE INSTANCE…</p></div>`;
    if (headingObserver) {
      headingObserver.disconnect();
      headingObserver.observe($('caseView').querySelector('.case-heading'));
    }
  }

  async function renderCase(record, loadId) {
    const why = await loadContent(record.content.why);
    if (loadId !== state.loadId) return;
    const proved = isProved(record);
    const statusBadge = proved
      ? record.evidenceKind === 'explicit-certificate'
        ? '<span class="badge badge-evidence" title="Verified Lean proof with an explicit polynomial certificate D.">Explicit certificate</span>'
        : record.evidenceKind === 'existence-proof'
          ? '<span class="badge badge-evidence" title="Verified Lean proof establishing certificate existence without an explicit denominator D.">Existence proof</span>'
          : ''
      : '<span class="badge" title="No Lean proof has been accepted for this target.">Open</span>';

    $('caseBody').innerHTML = `<div class="case-meta">
        <span class="badge badge-q">${math(`q = ${record.q}`)}</span>
        ${statusBadge}
        ${record.F?.termCount ? `<span class="badge">${escape(record.F.termCount)} terms in ${math('F')}</span>` : ''}
      </div>
      ${renderGoalPanel()}
      <section class="instance-panel" aria-label="Exact instance">
        <div class="section-line">
          <h2>THIS INSTANCE</h2>
          <button id="copyInstance" class="subtle-button copy-instance-button" type="button" aria-label="Copy (F, q, A)">Copy ${math('(F, q, A)')}</button>
        </div>
        ${renderPolynomialRow('F', `<div class="primary-polynomial">${displayPolynomial(record.F)}</div>`, definitionsMarkup(record))}
        ${renderPolynomialRow('q', math(String(record.q), true))}
        ${renderPolynomialRow('A', `<div class="primary-polynomial">${displayPolynomial(record.A)}</div>`)}
        ${proved && record.D ? `<div class="solution-panel"><div class="solution-title"><span class="status-dot"></span> Known certificate</div>${renderPolynomialRow('D', `<div class="primary-polynomial">${displayPolynomial(record.D)}</div>`, record.D.degree !== undefined ? `<p class="goal-fineprint">Homogeneous degree ${escape(record.D.degree)}. Highlighted on the 3D slice where visible.</p>` : '')}</div>` : ''}
      </section>
      <section class="case-notes mathematical-prose"><h2>Why this instance matters</h2>${why}</section>
      <div class="record-actions">
        <button class="participate-action" type="button" data-modal="participate" data-instance="${escape(record.id)}">Participate <span aria-hidden="true">↗</span></button>
        <button id="discussionToggle" type="button" aria-expanded="false" aria-controls="instanceDiscussion">Discussion <span aria-hidden="true">＋</span></button>
      </div>
      ${HodgeDiscussion.markup(record)}
      ${caseNavigation(record)}`;
    typeset($('caseBody'));

    $('caseView')
      .querySelector('.case-pagination')
      ?.addEventListener('click', (event) => {
        if (event.target.closest('a')) $('main').focus({ preventScroll: true });
      });

    const discussion = HodgeDiscussion.mount(
      $('instanceDiscussion'),
      state.discussions[record.id]?.number
    );
    $('discussionToggle').addEventListener('click', () => {
      const panel = $('instanceDiscussion'),
        open = panel.hidden;
      panel.hidden = !open;
      $('discussionToggle').setAttribute('aria-expanded', String(open));
      $('discussionToggle').querySelector('span').textContent = open ? '−' : '＋';
      if (open) revealDiscussion();
    });
    const parsedHash = HodgeRoutes.parse(location.hash);
    if (discussion.resume || parsedHash?.discussion) revealDiscussion(parsedHash?.comment);
    $('copyInstance').addEventListener('click', () => copyText(formatInstanceText(record)));
  }

  async function copyText(text, message = 'Exact instance copied.') {
    try {
      await navigator.clipboard.writeText(text);
      announce(message);
    } catch {
      const node = document.createElement('textarea');
      node.value = text;
      node.style.position = 'fixed';
      node.style.opacity = '0';
      document.body.append(node);
      node.select();
      const copied = document.execCommand('copy');
      node.remove();
      announce(copied ? message : 'Select the text and copy it manually.');
    }
  }

  async function getRecord(id) {
    if (state.cache.has(id)) return state.cache.get(id);
    const summary = state.records.find((r) => r.id === id);
    if (!summary) throw new Error('Unknown instance');
    const pending = fetch(summary.path, { cache: 'no-cache' })
      .then((response) => {
        if (!response.ok) throw new Error('Instance unavailable');
        return response.json();
      })
      .catch((error) => {
        state.cache.delete(id);
        throw error;
      });
    state.cache.set(id, pending);
    return pending;
  }

  async function loadProfiles(logins, signal) {
    const missing = [...new Set(logins)].filter(
      (login) => !state.accounts.has(login.toLowerCase())
    );
    if (!missing.length) return;
    for (let offset = 0; offset < missing.length; offset += 50) {
      const data = await HodgeAccount.request(
        '/api/profiles?logins=' + encodeURIComponent(missing.slice(offset, offset + 50).join(',')),
        { signal }
      );
      if (signal?.aborted) return;
      for (const account of data.accounts)
        state.accounts.set(account.githubLogin.toLowerCase(), account);
    }
  }

  async function loadCatalogue() {
    const responses = await Promise.all(
      [
        'assets/atlas/index.json',
        'docs/index.json',
        'assets/home-scene.json',
        'discussions/index.json'
      ].map((path) => fetch(path, { cache: 'no-cache' }))
    );
    if (responses.some((r) => !r.ok)) throw new Error('Catalogue content unavailable');
    const [data, chapters, home, discussions] = await Promise.all(responses.map((r) => r.json()));
    state.homeScene = home;
    state.discussions = discussions.instances;
    state.chapters = chapters.pages;
    state.overview = chapters.overview;
    buildChapterIndex();
    state.records = data.records.map((r, i) => ({ ...r, number: String(i).padStart(2, '0') }));
    HodgeRoutes.startLinks(state.records, chapters, discussions);
    updateOpenInstanceLinks();
    updateAtlasTelemetry();
  }

  const leaderboard = HodgeLeaderboardView.create({
    records: () => state.records,
    accountFor,
    avatar,
    math,
    loadProfiles,
    rememberAccounts: (accounts) => {
      for (const account of accounts)
        state.accounts.set(account.githubLogin.toLowerCase(), account);
    },
    clearAccounts: () => state.accounts.clear()
  });

  /* ---- Router ---- */
  async function route() {
    closeMaterials();
    const id = ++state.loadId;
    const destination = HodgeRoutes.parse(location.hash) || { page: 'home' };
    const { page, caseId = null, chapterId = null } = destination;
    openDrawer(false);
    if (state.exploring) setExploring(false);
    if ($('infoDialog').open) {
      state.solutionId = null;
      $('infoDialog').close();
    }

    $('chapterOutline').open = false;
    if (chapter && chapter.id === chapterId) {
      jumpToChapter(destination.anchor);
      return;
    }
    chapter = null;
    $('chapterOutline').hidden = true;

    // Navigation within an instance preserves its discussion draft and surface.
    if (
      page === 'case' &&
      state.page === 'case' &&
      state.current === caseId &&
      $('instanceDiscussion')?.dataset.instance === caseId
    ) {
      if (!destination.discussion && !destination.solution && !destination.visualization)
        getMainScroller()?.scrollTo({
          top: 0,
          behavior: matchMedia('(prefers-reduced-motion: reduce)').matches ? 'instant' : 'smooth'
        });
      if (destination.visualization) return showVisualization(state.scene);
      if (destination.discussion) revealDiscussion(destination.comment);
      if (destination.solution) {
        const record = await getRecord(caseId);
        if (id === state.loadId && isProved(record)) await showSolution(record, destination.anchor);
      }
      return;
    }
    if (page === 'leaderboard' && state.page === 'leaderboard') {
      await leaderboard.show(destination);
      return;
    }
    if (page !== 'leaderboard') leaderboard.leave();
    HodgeDiscussion.unmount();
    state.current = caseId;
    state.page = page;
    document.body.classList.toggle('home-page', page === 'home');
    document.body.classList.toggle('case-page', page === 'case');
    updateStageVisibility();
    syncDialogBounds();
    buildChapterIndex(chapterId);

    for (const [key, linkId] of [
      ['home', 'homeLink'],
      ['technical-information', 'technicalLink'],
      ['leaderboard', 'leaderboardLink']
    ]) {
      const link = $(linkId);
      link.classList.toggle('active', page === key);
      if (page === key) link.setAttribute('aria-current', 'page');
      else link.removeAttribute('aria-current');
    }

    buildIndex();
    const activeLink = $('caseIndex').querySelector('.case-link.active');
    if (!caseId) $('sidebarScroll').scrollTop = 0;
    else if (activeLink) scrollTargetInContainer(activeLink, { block: 'nearest', behavior: 'instant' });

    $('homeView').hidden = page !== 'home';
    $('technicalView').hidden = page !== 'technical-information' || !!chapterId;
    $('chapterView').hidden = !chapterId;
    $('leaderboardView').hidden = page !== 'leaderboard';
    $('caseView').hidden = page !== 'case';
    $('notFound').hidden = true;
    window.HodgeScroll.resetMain();

    if (!caseId) {
      document.title =
        page === 'home'
          ? 'hodge.computer'
          : `${page === 'leaderboard' ? 'Leaderboard' : 'Technical information'} — hodge.computer`;
      setScene(state.homeScene);
      if (destination.visualization) return showVisualization(state.homeScene);
      if (page === 'technical-information') {
        setChaptersExpanded(true);
        if (chapterId) await renderChapter(chapterId, destination.anchor, id);
        else if (state.overview) {
          const content = await loadContent(state.overview.content);
          if (id === state.loadId) {
            $('technicalBody').innerHTML = content;
            typeset($('technicalBody'));
          }
        }
      }
      if (page === 'leaderboard') await leaderboard.show(destination);
      return;
    }

    const summary = state.records.find((r) => r.id === caseId);
    if (!summary) {
      $('caseView').hidden = true;
      $('notFound').hidden = false;
      return;
    }
    renderCaseHeading(summary);
    try {
      const record = await getRecord(caseId);
      if (id !== state.loadId) return;
      document.title = `${record.title} — hodge.computer`;
      setScene(record);
      await renderCase(record, id);
      if (id !== state.loadId) return;
      if (destination.visualization) await showVisualization(record);
      if (destination.solution && isProved(record)) await showSolution(record, destination.anchor);
    } catch (error) {
      if (id !== state.loadId) return;
      console.error(error);
      $('caseBody').innerHTML =
        '<p class="eyebrow">THE INSTANCE COULD NOT BE LOADED.</p><p>Please reload the page.</p>';
    }
  }

  /* ---- Keyboard Navigation for Atlas Index ---- */
  function bindAtlasKeyboardNav() {
    const search = $('caseSearch');
    const index = $('caseIndex');
    const visibleLinks = () => [...index.querySelectorAll('.case-link')];

    search.addEventListener('keydown', (event) => {
      if (event.key === 'Escape') {
        if (search.value) {
          search.value = '';
          buildIndex();
        } else search.blur();
        event.stopPropagation();
        return;
      }
      const links = visibleLinks();
      if (!links.length) return;
      if (event.key === 'ArrowDown') {
        event.preventDefault();
        links[0].focus();
      } else if (event.key === 'Enter') {
        event.preventDefault();
        location.hash = links[0].getAttribute('href');
        search.blur();
      }
    });

    index.addEventListener('keydown', (event) => {
      if (event.key !== 'ArrowDown' && event.key !== 'ArrowUp') return;
      const currentLink = event.target.closest('.case-link');
      if (!currentLink) return;
      const links = visibleLinks();
      const idx = links.indexOf(currentLink);
      if (idx < 0) return;
      event.preventDefault();
      if (event.key === 'ArrowDown' && idx + 1 < links.length) links[idx + 1].focus();
      else if (event.key === 'ArrowUp') {
        if (idx > 0) links[idx - 1].focus();
        else search.focus();
      }
    });
  }

  /* ---- Dual-Mode Theme Controller ---- */
  function currentTheme() {
    return document.documentElement.dataset.theme === 'dark' ? 'dark' : 'light';
  }

  function applyTheme(next, { persist = true } = {}) {
    const theme = next === 'dark' ? 'dark' : 'light';
    const root = document.documentElement;
    root.dataset.theme = theme;
    const lightColor = root.dataset.themeLightColor || '#F3EFE4';
    const darkColor = root.dataset.themeDarkColor || '#05070C';
    const meta = document.querySelector('meta[name="theme-color"]');
    if (meta) meta.setAttribute('content', theme === 'dark' ? darkColor : lightColor);
    if (persist && root.dataset.themeKey) {
      try {
        localStorage.setItem(root.dataset.themeKey, theme);
      } catch (_) {}
    }
    const sw = $('themeSwitch');
    if (sw) {
      sw.querySelectorAll('[data-theme-value]').forEach((btn) => {
        btn.setAttribute('aria-pressed', String(btn.dataset.themeValue === theme));
      });
    }
    state.renderer?.setTheme?.(theme);
  }

  function initTheme() {
    applyTheme(currentTheme(), { persist: false });
    const sw = $('themeSwitch');
    if (sw) {
      sw.addEventListener('click', (event) => {
        const btn = event.target.closest('[data-theme-value]');
        if (!btn) return;
        applyTheme(btn.dataset.themeValue, { persist: true });
      });
    }
    addEventListener('storage', (event) => {
      const key = document.documentElement.dataset.themeKey;
      if (key && event.key === key && (event.newValue === 'light' || event.newValue === 'dark')) {
        applyTheme(event.newValue, { persist: false });
      }
    });
  }

  /* ---- Bootstrap ---- */
  async function main() {
    initTheme();
    typeset(document);
    $('technicalDisclosure').addEventListener('click', () =>
      setChaptersExpanded($('technicalChapters').hidden)
    );

    try {
      state.renderer = HodgeRenderer.create($('surface'), {
        onStatus,
        onModeChange: (mode) => {
          if (state.exploring !== (mode === 'free')) setExploring(mode === 'free', true);
        },
        onControls: syncStageControls
      });
      syncStageControls(state.renderer.getControls());
      state.renderer.setTheme?.(currentTheme());
    } catch (error) {
      console.error(error);
      onStatus({ state: 'error', message: 'WebGL2 unavailable' });
    }

    $('exploreToggle').addEventListener('click', () => setExploring(!state.exploring));
    $('topbarExplore').addEventListener('click', () => setExploring(true));

    $('visualizationInfo').addEventListener('click', () => {
      // Preserve discussion deep links and the free camera when opening in place.
      const base = state.scene.id === 'home' ? '#home' : '#case/' + state.scene.id;
      if (location.hash === base || !location.hash)
        history.replaceState(null, '', base + '/visualization');
      showVisualization(state.scene);
    });
    initMaterials();
    $('divisorToggle').addEventListener('click', () => {
      const next = $('divisorToggle').getAttribute('aria-pressed') !== 'true';
      state.renderer?.setDivisorVisible(next);
    });
    $('autoRotateToggle').addEventListener('click', () => {
      const next = $('autoRotateToggle').getAttribute('aria-pressed') !== 'true';
      state.renderer?.setAutoRotate(next);
    });
    $('resetCameraBtn').addEventListener('click', () => state.renderer?.resetCamera(true));

    $('atlasFilters').addEventListener('click', (event) => {
      const pill = event.target.closest('.filter-pill');
      if (!pill) return;
      const f = pill.dataset.filter;
      if (f === 'all') {
        state.filterStatus = 'all';
      } else if (f === 'open' || f === 'solved') {
        state.filterStatus = state.filterStatus === f ? 'all' : f;
      }
      buildIndex();
    });

    $('caseSearch').addEventListener('input', () => {
      buildIndex();
      scrollTargetInContainer($('caseSearch'), { block: 'nearest', behavior: 'instant' });
    });
    $('clearCaseSearch').addEventListener('click', () => {
      $('caseSearch').value = '';
      buildIndex();
      $('caseSearch').focus();
    });
    bindAtlasKeyboardNav();
    bindOutline();

    syncDialogBounds();
    if (typeof ResizeObserver === 'function') {
      const paneObserver = new ResizeObserver(syncDialogBounds);
      paneObserver.observe($('main'));
      paneObserver.observe($('stagePane'));
    }

    addEventListener(
      'resize',
      () => {
        if (innerWidth > 960 && document.body.classList.contains('drawer-open')) openDrawer(false);
        updateStageVisibility();
        syncDialogBounds();
      },
      { passive: true }
    );

    $('menuButton').addEventListener('click', () =>
      openDrawer(!document.body.classList.contains('drawer-open'))
    );
    $('drawerBackdrop').addEventListener('click', () => openDrawer(false));
    $('closeDialog').addEventListener('click', () => $('infoDialog').close());
    $('infoDialog').addEventListener('close', () => {
      if ($('infoDialog').open) return;
      const destination = HodgeRoutes.parse(location.hash);
      if (destination?.visualization && $('infoDialog').classList.contains('visualization-dialog'))
        history.replaceState(null, '', location.hash.replace(/\/visualization$/, ''));
      if (destination?.solution && destination.caseId === state.solutionId)
        history.replaceState(null, '', '#case/' + encodeURIComponent(state.solutionId));
      state.modalId++;
      state.solutionId = null;
    });
    $('infoDialog').addEventListener('click', (event) => {
      if (event.target === $('infoDialog')) {
        const box = $('infoDialog').getBoundingClientRect();
        if (
          event.clientX < box.left ||
          event.clientX > box.right ||
          event.clientY < box.top ||
          event.clientY > box.bottom
        )
          $('infoDialog').close();
      }
    });

    document.querySelector('.skip-link').addEventListener('click', (event) => {
      event.preventDefault();
      $('main').focus();
    });

    document.addEventListener('click', async (event) => {
      const link = event.target.closest('a[href]');
      if (
        link &&
        link.origin === location.origin &&
        link.pathname === location.pathname &&
        HodgeRoutes.parse(link.hash) &&
        link.hash === location.hash &&
        event.button === 0 &&
        !event.metaKey &&
        !event.ctrlKey &&
        !event.shiftKey &&
        !event.altKey
      ) {
        event.preventDefault();
        await route();
        return;
      }
      const target = event.target.closest('[data-modal]');
      if (target) {
        if (target.tagName === 'A') {
          if (
            event.button !== 0 ||
            event.metaKey ||
            event.ctrlKey ||
            event.shiftKey ||
            event.altKey
          )
            return;
          event.preventDefault();
        }
        if (target.dataset.modal === 'participate') {
          const modalToken = ++state.modalId;
          try {
            const record = target.dataset.instance
              ? await getRecord(target.dataset.instance)
              : null;
            if (modalToken !== state.modalId || state.exploring) return;
            showParticipation(record);
          } catch (error) {
            if (modalToken === state.modalId)
              announce('Could not load this instance. Please try again.');
          }
        } else showModal(target.dataset.modal);
      }
    });

    document.addEventListener('keydown', (event) => {
      if (event.key === 'Escape') {
        if ($('infoDialog').open) {
          // Do not let the same key reach the free camera behind the dialog.
          event.stopPropagation();
          $('infoDialog').close();
        } else if (state.exploring) setExploring(false);
        else openDrawer(false);
        return;
      }
      if (
        event.metaKey ||
        event.ctrlKey ||
        event.altKey ||
        state.exploring ||
        $('infoDialog').open ||
        document.activeElement?.closest?.('input,textarea,select,[contenteditable="true"]')
      )
        return;
      if (event.key === '/') {
        event.preventDefault();
        if (innerWidth <= 960) openDrawer(true);
        $('caseSearch').focus();
      } else if ((event.key === '[' || event.key === ']') && state.page === 'case' && state.current) {
        const ordered = orderedInstances();
        const idx = ordered.findIndex((r) => r.id === state.current);
        const next = ordered[idx + (event.key === ']' ? 1 : -1)];
        if (next) {
          event.preventDefault();
          location.hash = `case/${encodeURIComponent(next.id)}`;
        }
      }
    });

    $('startExploring').addEventListener('click', () => {
      const r = firstOpenInstance();
      if (r) location.hash = `case/${encodeURIComponent(r.id)}`;
    });
    document.addEventListener('hodge-discussion-counts', updateDiscussionCounts);

    try {
      await loadCatalogue();
      loadProfiles(
        state.records.filter(isProved).map((r) => r.credit.githubLogin)
      ).catch(() => {});
      HodgeDiscussion.startCounts();
      await route();
    } catch (error) {
      console.error(error);
      $('caseIndex').innerHTML =
        '<p class="index-empty">The atlas could not be loaded. Please reload the page.</p>';
      onStatus({ state: 'error', message: 'Surface unavailable' });
    }
    addEventListener('hashchange', route);
  }
  main();
})();

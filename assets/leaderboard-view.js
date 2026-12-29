/* Owns leaderboard ranking, fetching, refresh and rendering for the current route. */
(() => {
  'use strict';
  const $ = (id) => document.getElementById(id);
  const escape = (value) =>
    String(value ?? '').replace(
      /[&<>"']/g,
      (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c]
    );

  /* Credits are derived from instance records; they do not confer formal acceptance. */
  function rankSolves(records) {
    const accounts = new Map();
    for (const record of records) {
      if (record.formalStatus !== 'proved') continue;
      const { githubLogin, acceptedAt } = record.credit;
      const accepted = Date.parse(acceptedAt);
      if (!Number.isFinite(accepted)) throw new Error('Missing acceptance date.');
      const key = githubLogin.toLowerCase();
      let account = accounts.get(key);
      if (!account) accounts.set(key, (account = { githubLogin, solves: [], scoreReachedAt: 0 }));
      account.scoreReachedAt = Math.max(account.scoreReachedAt, accepted);
      account.solves.push(record);
    }
    return [...accounts.values()]
      .sort(
        (a, b) =>
          b.solves.length - a.solves.length ||
          a.scoreReachedAt - b.scoreReachedAt ||
          a.githubLogin.toLowerCase().localeCompare(b.githubLogin.toLowerCase(), 'en')
      )
      .map((a, i) => ({
        githubLogin: a.githubLogin,
        score: a.solves.length,
        solves: a.solves.reverse(),
        rank: i + 1
      }));
  }

  function create({ records, accountFor, avatar, math, loadProfiles, rememberAccounts, clearAccounts }) {
    const rankings = new Map(),
      contributorComments = new Map();
    let current = null,
      request = null,
      rankingSignature = '',
      detailsSignature = '',
      refreshing = false,
      scrollPending = false,
      refreshedAt = 0;

    function highlightContributor(login, scroll) {
      document
        .querySelectorAll('#leaderboardRows .contributor-highlight')
        .forEach((row) => row.classList.remove('contributor-highlight'));
      const row = login && $(`contributor-${login.toLowerCase()}`);
      if (!row) return;
      row.classList.add('contributor-highlight');
      if (!scroll) return;
      row.focus({ preventScroll: true });
      const panel = $('contributorDetails');
      if (!panel.hidden) window.HodgeScroll.intoContainer(panel, { block: 'start' });
    }

    function paint(rows) {
      const comments = current.mode === 'comments';
      const signature = JSON.stringify([
        current.mode,
        rows,
        rows.map((row) => accountFor(row.githubLogin))
      ]);
      if (signature !== rankingSignature) {
        const unit = comments ? 'comment' : 'solve';
        $('leaderboardRows').innerHTML = rows
          .map((row) => {
            const account = accountFor(row.githubLogin);
            return `<tr id="contributor-${escape(row.githubLogin.toLowerCase())}" tabindex="-1"><td class="leaderboard-rank">${escape(row.rank)}</td><td><a class="github-account" href="${HodgeRoutes.leaderboard(current.mode, row.githubLogin)}" aria-label="View ${comments ? 'comments by' : 'constructions by'} ${escape(account.name)}">${avatar(account)}<span><strong>${escape(account.name)}</strong><span class="account-handle">@${escape(account.githubLogin)}</span></span><span class="account-arrow" aria-hidden="true">↗</span></a></td><td class="leaderboard-score">${escape(row.score)}<span>${unit}${row.score === 1 ? '' : 's'}</span></td></tr>`;
          })
          .join('');
        rankingSignature = signature;
      }
      $('leaderboardMessage').hidden = rows.length > 0;
      $('leaderboardMessage').textContent = comments
        ? 'No discussion comments yet.'
        : 'The first solve starts the board.';
    }

    function details(row, comments = []) {
      const signature = JSON.stringify([
        current.mode,
        row,
        comments,
        row && accountFor(row.githubLogin)
      ]);
      if (signature === detailsSignature) return;
      detailsSignature = signature;
      const panel = $('contributorDetails');
      panel.hidden = !row;
      if (!row) {
        panel.innerHTML = '';
        return;
      }
      const account = accountFor(row.githubLogin);
      const profileLink = `<a href="https://github.com/${encodeURIComponent(account.githubLogin)}" target="_blank" rel="noopener noreferrer">@${escape(account.githubLogin)} ↗</a>`;
      if (current.mode === 'comments') {
        panel.innerHTML = `<header class="contributor-heading"><div class="contributor-title-line"><h2>Comments by <code>${escape(account.githubLogin)}</code></h2>${profileLink}</div></header><div class="comment-contribution-list">${comments
          .map((c) => {
            const title = records().find((r) => r.id === c.instanceId)?.title || c.instanceId;
            return `<article class="comment-contribution"><a href="#case/${encodeURIComponent(c.instanceId)}/discussion/${encodeURIComponent(c.number)}"><strong>${escape(title)}</strong><small>${escape(new Date(c.createdAt).toLocaleDateString(undefined, { year: 'numeric', month: 'short', day: 'numeric' }))} · ${c.isReply ? 'Reply' : 'Comment'} · Read comment →</small></a><div class="comment-preview discussion-markdown"></div></article>`;
          })
          .join('')}</div>`;
        panel.querySelectorAll('.comment-preview').forEach((node, i) => {
          HodgeDiscussionMarkdown.render(node, comments[i].body, comments[i].url, 240);
        });
      } else {
        panel.innerHTML = `<header class="contributor-heading"><p class="dialog-eyebrow">THE CONTRIBUTIONS</p><div class="contributor-title-line"><h2>Constructions by ${escape(account.name)}</h2>${profileLink}</div></header><div class="contribution-list">${row.solves
          .map(
            (r) =>
              `<div class="contribution-row"><a class="contribution-solution" href="#case/${encodeURIComponent(r.id)}/solution" aria-haspopup="dialog"><span class="contribution-check" aria-hidden="true">✓</span><span><strong>${escape(r.title)}</strong><small>Contributed construction · ${math(`q = ${r.q}`)}</small></span><span class="contribution-read">Read the construction ↗</span></a></div>`
          )
          .join('')}</div>`;
      }
    }

    async function show(destination, { refresh = false, quiet = false } = {}) {
      if (!quiet) scrollPending = !!destination.login;
      request?.abort();
      const pending = (request = new AbortController());
      current = destination;
      const valid = () => request === pending && !pending.signal.aborted;
      const { mode, login } = destination,
        comments = mode === 'comments';
      $('rankSolves').setAttribute('aria-pressed', String(!comments));
      $('rankComments').setAttribute('aria-pressed', String(comments));
      $('rankingColumn').textContent = comments ? 'Comments' : 'Solves';
      document
        .querySelector('.leaderboard-table')
        .setAttribute(
          'aria-label',
          `GitHub accounts ranked by ${comments ? 'comments' : 'known constructions'}`
        );
      document.querySelector('#leaderboardView .information-deck').textContent = comments
        ? 'Contributors ranked by comments and replies across the atlas.'
        : 'Contributors to the challenge, ranked by number of solves.';
      let rows = rankings.get(mode);
      const selected = () =>
        rows?.find((row) => row.githubLogin.toLowerCase() === login?.toLowerCase());
      if (rows) {
        paint(rows);
        details(selected(), contributorComments.get(login?.toLowerCase())?.comments);
      } else {
        $('leaderboardRows').replaceChildren();
        rankingSignature = '';
        details(null);
        $('leaderboardMessage').hidden = false;
        $('leaderboardMessage').textContent = 'Loading the leaderboard…';
      }
      $('leaderboardRetry').hidden = true;
      try {
        if (!rows || refresh) {
          if (comments) {
            const data = await HodgeAccount.request('/api/comment-leaderboard', {
              signal: pending.signal
            });
            if (!valid()) return;
            rows = data.rows;
            refreshedAt = Date.now();
            rememberAccounts(rows);
          } else {
            rows = rankSolves(records());
            try {
              await loadProfiles(
                rows.map((row) => row.githubLogin),
                pending.signal
              );
            } catch {
              /* Keep displaying the username when profiles are unavailable. */
            }
          }
          if (!valid()) return;
          rankings.set(mode, rows);
          paint(rows);
        }
        const row = selected(),
          key = row?.githubLogin.toLowerCase(),
          cached = contributorComments.get(key);
        details(row, cached?.comments);
        if (!comments || !row || (!refresh && cached && Date.now() - cached.time < 120000)) return;
        if (!cached)
          $('contributorDetails').querySelector('.comment-contribution-list').innerHTML =
            '<p class="comment-load-status" role="status">Loading comments…</p>';
        try {
          const data = await HodgeAccount.request(
            '/api/comment-leaderboard/' + encodeURIComponent(row.githubLogin),
            { signal: pending.signal }
          );
          if (!valid()) return;
          contributorComments.set(key, { comments: data.comments, time: Date.now() });
          // Always clear a previous loading/error message, including for an empty result.
          if ($('contributorDetails').querySelector('.comment-load-status,.comment-load-error'))
            detailsSignature = '';
          details(row, data.comments);
        } catch (error) {
          if (!valid()) return;
          const panel = $('contributorDetails');
          panel.querySelectorAll('.comment-load-status,.comment-load-error').forEach((n) => n.remove());
          panel.insertAdjacentHTML(
            'beforeend',
            '<p class="comment-load-error" role="status">Comments could not be refreshed. <button type="button" class="discussion-button">Try again</button></p>'
          );
          panel.querySelector('.comment-load-error button').onclick = () =>
            current && show(current, { refresh: true, quiet: true });
        }
      } catch (error) {
        if (!valid()) return;
        $('leaderboardMessage').hidden = false;
        $('leaderboardMessage').textContent = rows
          ? 'The leaderboard could not be refreshed.'
          : 'The leaderboard could not be loaded.';
        $('leaderboardRetry').hidden = false;
      } finally {
        if (valid()) {
          highlightContributor(login, scrollPending);
          scrollPending = false;
        }
      }
    }

    async function refresh() {
      if (document.hidden || current?.mode !== 'comments' || refreshing || Date.now() - refreshedAt < 60000) return;
      refreshing = true;
      try {
        await show(current, { refresh: true, quiet: true });
      } finally {
        refreshing = false;
      }
    }

    function leave() {
      request?.abort();
      current = null;
      scrollPending = false;
    }

    $('rankSolves').addEventListener('click', () => (location.hash = HodgeRoutes.leaderboard('solves')));
    $('rankComments').addEventListener('click', () => (location.hash = HodgeRoutes.leaderboard('comments')));
    $('leaderboardRetry').addEventListener('click', () => current && show(current, { refresh: true }));
    $('leaderboardRows').addEventListener('click', (event) => {
      if (event.target.closest('a')) return;
      event.target.closest('tr')?.querySelector('a.github-account')?.click();
    });
    setInterval(refresh, 60000);
    window.addEventListener('focus', refresh);
    document.addEventListener('visibilitychange', refresh);
    document.addEventListener('hodge-session-change', () => {
      request?.abort();
      rankings.clear();
      contributorComments.clear();
      clearAccounts();
      rankingSignature = detailsSignature = '';
      if (current) show(current, { refresh: true, quiet: true });
    });
    return { show, leave };
  }
  window.HodgeLeaderboardView = { create };
})();

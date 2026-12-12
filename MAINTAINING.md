# Maintaining the repository

Contributor instructions are in [`CONTRIBUTING.md`](CONTRIBUTING.md); this document covers the repository, acceptance pipeline, and website maintenance.

## Repository architecture

The project uses direct GitHub PRs with protected Lean verification, GitHub merge permissions, and a trusted publication step. GitHub provides contributor identities, PRs, and discussions; the website backend handles GitHub sign-in and discussion access. Contribution format and checks are documented in [`CONTRIBUTING.md`](CONTRIBUTING.md); the verification and publication procedure is described below.

Each instance lives permanently in `data/<id>/`. Its protected target and prospective context exist before a solve. A solve PR adds proof sources, an explanation, and optional witness data to that same folder. After a checked merge, the publisher adds an acceptance record. The atlas, explanations, PR links, and leaderboard are generated from the accepted sources and records. `/data` contains mathematical statements, context, proofs, and acceptance records. It contains no rendering settings or derived coefficient lists. The content builder expands exact expressions into coefficients and writes browser records and rendered explanations to `assets/atlas/`, which is untracked build output. Do not commit this directory.

`formal/lean/` pins the shared contract, Lean toolchain, and mathlib manifest. `scripts/proposals/` implements source restrictions, sandboxed compilation, kernel replay, theorem/axiom auditing, and publication. The protected `solve-proposal.yml` workflow invokes trusted base-branch code; candidate workflow and setup files are never executed as part of solve verification. The separate `repository-build.yml` workflow checks the proposed repository tree, including maintenance changes.

Treat the shared formal library as the Lean counterpart of the book: retain organized, generally useful machinery with explicit scope and concrete applications; keep failed experiments and instance-specific calculations out of it. Reusable constructions belong under `formal/lean/HodgeComputer/Constructions/` when they support concrete applications. Contributors may introduce reusable `HodgeComputer.Constructions.*` modules, `formal/{TECHNIQUES,README}.md` updates, and book chapters under `docs/` directly in a solve PR or consolidate them in a maintenance PR, preserving attribution. Maintain existing instance proofs against the current verifier and recheck affected applications in CI. Build changed shared modules, replay them with `leanchecker`, and check an application against the protected target before merging library changes. The protected dependency-cache key includes the shared Lean sources as well as the pinned toolchain and manifest. The library builds without warnings. Its Lake package sets `maxHeartbeats = 0` and `maxRecDepth = 0`, which lift both limits, for the whole repository: the verifier passes the package's Lean options to every solve module, and neither library modules nor solves set these limits themselves. The time limit of a build bounds elaboration. No module, in the library or in a solve, sets a `backward` option.

`docs/index.json` and its Markdown sources define the expandable technical chapters. The content builder produces `docs/*.html` and exports the homepage view from `slices/home.json` to `assets/home-scene.json`. Like `assets/atlas/`, these are untracked build outputs; do not commit them. `assets/` contains local runtime scripts, styles, fonts, and meshes. Navigation is parsed by `assets/routes.js`; `leaderboard-view.js` owns ranking requests and rendering, and `discussion-drafts.js` owns drafts across panel mounts. The app and renderer consume `formalStatus` for accepted proof status, independently of available divisor data. `slices/` is the authoritative source for per-instance planes, cameras, and mesh selections; `slices/divisors/` holds display-divisor formulas. `assets/atlas-presentation.json` holds category labels, curated formula typesetting, and its definitions. The atlas and mathematical content are static; sign-in and discussions use the backend API.

Changes on `main` trigger `.github/workflows/deploy-website.yml`, which publishes the static website. Backend deployments are documented in `infra/aws/README.md`.

## Catalogue curation

The catalogue lists fixed instances of the existence problem in `formal/README.md`. `data/catalogue.json` determines displayed instance numbers; append new instances to preserve existing numbers. Solving an instance does not renumber other entries. The sidebar shows both open and solved targets by descending number. Previous/next navigation follows that same order. These numbers are presentation labels; proofs, discussion mappings, and acceptance records use stable instance IDs. Each instance has an exact statement, motivation, mathematical context, and saved visualization.

A target is open until a checked and merged PR has an acceptance record. The publisher derives solved status, contributor attribution, and leaderboard credit from that record. Solution files are first introduced by their solve PR and remain beside the target after acceptance.

Instance descriptions in `why.md` explain the mathematical role of the target against the established state of knowledge. For an open instance, use the cumulative results of the known and solved instances as they stand now. For a solved instance, use the state immediately before its own solution: do not explain it through its own proof or later advances. Exclude discussion progress, proposed constructions, reported searches, and discussion links from both kinds of description. An established result may be explained directly or cited through the book or an applicable earlier accepted construction; removing a discussion link alone does not turn a research report into established context. Keep ongoing investigations in the discussions. The accepted `solution.md` explains the argument and retains its mathematical sources and attribution. `provenance.json` links to the exact statement, mathematical context, discussion, and other atlas targets on the same sextic. Do not treat a restricted negative search as proof of nonexistence.

Before adding a frontier target, screen it against the scope of every established construction, including coordinate changes, source linearity, all-polynomial-source results, finite-cover characters, and proven parameter or pole-order extensions. Breaking one displayed formula or one modular seed is not evidence of escaping the underlying method. Record the precise missing hypothesis and distinguish a known-existence certificate-extraction problem from a new geometric or character boundary. Nearby coefficient variants should not be added merely because their incidence matrices have not yet been calculated. A useful new entry isolates a mathematical obstacle that remains after these checks; an established method may still reveal an unexpected solution later.

A point in the leaderboard records an accepted target, not a claim of a new technique or literature priority. Progress toward the general even-sextic problem requires extending a method over a sufficiently large parameter family, not simply increasing the number of isolated targets.

Adding or changing targets requires a separate owner-reviewed maintenance PR. Keep the variable order `X0, X1, X2, Y0, Y1, Y2`; check exact rational coefficients, sextic homogeneity, target degree `6q`, and parity under the sign involution. Maintain precise family scope and avoid claiming that a representative example proves a whole family. The catalogue is representative; solving its current entries need not settle the general conjecture.

Meshes are approximations for navigation and exploration. A real slice and camera do not provide evidence of smoothness, topology, or certificate validity. Preserve exact statements independently of rendering settings. A new catalogue entry needs a saved slice in `slices/<id>.json` and typesetting in `assets/atlas-presentation.json`.

## Leaderboard

The board is generated from acceptance records. Each distinct accepted instance gives one point to its direct PR author. Equal scores are ordered by when the contributors reached that score: compare the acceptance time (solve PR merge time) of each contributor's latest counted solve, earliest first. Alphabetical login order breaks an exact timestamp tie. Displayed ranks follow that order. Do not edit scores manually or award credit merely for local compilation, an unmerged proof, or a status flag.

The atlas index contains each accepted instance’s contributor and acceptance time. The solve board ranks those records directly; profile lookup reads the same published index. Solve scores and attribution have no GitHub API dependency at runtime. Names and avatars come from GitHub profiles through the existing backend; no contributor receives a local profile override or bundled photograph.

The comments leaderboard uses `/api/comment-leaderboard` on the discussion service. It counts comments and replies across mapped atlas discussions and breaks ties by the earliest time a contributor reached their current count. The service caches identity/timestamp metadata and bounded contributor previews for two minutes; it fetches comment bodies only when an uncached contributor is selected, through `/api/comment-leaderboard/<login>`. GitHub remains the source of truth. The visible board refreshes at most once a minute, including on returning to the tab, including edits and deletions, without a commit or website deployment. Deleted accounts and minimized posts are omitted. Never commit discussion snapshots or generate static comment archives for this feature.

Solver portraits link to the contributor's leaderboard entry; the construction header links to the actual merged PR from its record. The explanation records collaborators and prior mathematical sources. Documentation contributions retain their authorship but do not add solve points.

## Verification, sign-off, and publication

Solve contributions are direct GitHub PRs. The protected checker validates the exact target and proof, and the owner decides whether to merge it. A separate trusted publisher records acceptance and rebuilds the atlas and leaderboard. No workflow merges a PR automatically.

### Protected checks

Before preparing Lean, CI builds content from the protected checkout, renders the proposed `solution.md` (and any companion `docs/*.md` chapters) with the publication renderer, validates local file links and chapter anchors against that content plus proposed files, and checks formulas with the bundled KaTeX. This check does not fetch external URLs or execute proposal code. `scripts/content.py` resolves Markdown links relative to the source document; a leading `/` selects the repository root.

`solve-proposal.yml` uses trusted base-branch code. Draft PRs wait until marked ready, or until the owner explicitly dispatches a check. Pinned protected Lean dependencies are cached between runs; each submitted proof and any companion shared-library modules are still compiled and checked independently. It fetches the PR as data and freezes the base and head commit IDs. A solve PR must add permitted proof, witness, and explanation files to one existing `data/<id>/` folder, and may optionally add or edit companion files under `formal/lean/HodgeComputer/Constructions/**`, `formal/{TECHNIQUES,README}.md`, `docs/*.md`, and `docs/index.json` (no deletions). Protected core Lean modules, Lake/toolchain files, existing target/context/solve records, infrastructure, scripts, and generated files are forbidden; changes to those require a separate maintenance PR.

The checker generates `HodgeTarget` from the base record, and optional `HodgeWitness` from exact witness data. When a solve PR includes companion `HodgeComputer.Constructions.*` modules, the checker computes their transitive closure within `Constructions`, rejects any impact on protected core modules, compiles them in a separate writable sandbox output directory placed after `protected`/`checked` and before the base `LEAN_PATH`, enforces strict artifact allowlists, and replays every non-umbrella companion module with `leanchecker`. It then compiles the proposal inside the OS sandbox, replays every submitted and protected module with `leanchecker` in a separate read-only process, and audits the protected theorem type and transitive axioms. Sequential replay bounds memory use even when a submission has many helpers; unused helpers are checked too. A submitted JSON witness requires an additional theorem binding the exact displayed polynomials to the same protected target. Meanwhile, `repository-build.yml` builds the candidate merge commit, validates the full website/book release, and via `scripts/check-library.py` rechecks any already-accepted solves affected by modified shared modules. Printed claims are never verification evidence.

Candidate code receives no networking, credentials, or repository write access. Protected target artifacts, candidate artifacts, and the final trusted wrapper have separate write permissions. Linux uses Docker; local macOS checking uses `sandbox-exec`. The pinned toolchain, dependencies, verifier, and OS remain trusted components. Verification fails if isolation is unavailable.

The CI report records base/head commits, the PR author, theorem, witness binding, toolchain, kernel replay, and axiom audit. The workflow posts `solve/lean` on the submitted commit and rejects a result if either PR commit changed during checking. For solve PRs, a green check means the proof passed. On maintenance PRs, that status only reports that there is no new solve; Repository build validates the release and rechecks affected accepted proofs. CI does not request approval or inspect GitHub reviews.

### Proposal limits

The [solve policy](.github/solve-policy.json) sets `maxFiles` to 2,000 across the solution and its companion files. The verifier enumerates the complete Git diff from the merge base. For large reviews, use `git diff --name-status --no-renames origin/main...HEAD` on the proposal branch to see files that the web interface may omit.

GitHub ends a hosted job at six hours. The proof budget (`timeoutSeconds`) is 330 minutes, and the verification jobs of `solve-proposal.yml` and `repository-build.yml` time out at 355, which leaves 25 minutes for preparation and reporting. The free Linux runner for public repositories has 16 GB of memory, and `memoryMb` leaves 2 GiB of it to the system. There is no limit on total source size: GitHub refuses any single file over 100 MB at push, and the size of what enters the repository is decided at merge.

### Merge permissions

GitHub repository access controls who can push and merge. `benediamond` is the only
human with write access; trusted GitHub Actions workflows can publish generated
results. CI validates the proposed changes independently of merge authorization.
There is no CI approval gate for solve or maintenance PRs and no approval-dispatch
step. The post-merge publisher relies on GitHub merge permissions too.
`.github/solve-policy.json` contains verification limits and publication mode.

If credit recording for an already merged solve failed, rerun **Publish accepted solve** with its PR number. Publication reads the merged PR and records its author, original link, and merge date. CI and repository write permissions govern what may enter main.

### Publication and maintained proofs

`publish-solve.yml` runs on a merged PR or an explicit retry. It checks out main and invokes `scripts/proposals/publish.py`. For each newly added solve, it writes `data/<id>/acceptance.json` with exactly these fields:

```json
{
  "schemaVersion": 2,
  "githubLogin": "contributor",
  "acceptedAt": "merge timestamp",
  "pullRequest": {"number": 123, "url": "original PR URL"}
}
```

These files record attribution. They contain no source hashes, verifier versions, workflow receipts, or stored claims of verification. The publication step does not inspect CI artifacts or require particular merge parents. Retries preserve existing attribution. The PR's `solve/publication` status reports whether recording credit succeeded; website deployment follows.

Accepted proof sources are maintained in ordinary maintenance PRs. `scripts/check-library.py` rechecks changed proofs, changed witnesses or targets, and applications affected by shared verifier or library changes. Keep the original contributor, PR, and acceptance date when maintaining a solve. Editorial changes to `solution.md` require content checks but no Lean run. Git retains the earlier revisions.

The website builds and publishes the current contents of main. It does not authenticate historical proof sources or repeat pre-merge verification. Instance definitions remain mathematical; contributor metadata stays in the acceptance files. The atlas and leaderboard need no GitHub service at runtime.

### Release validation

The Repository build workflow builds and validates the actual published content
and packages the public artifact. `validate-records.py` checks the exact records,
saved slices, and referenced assets; `check-content.py` renders formulas and checks
local links. The build generates current files directly, without a committed
revision hash or a stale-output gate. These checks do not grant formal acceptance.
For Lean maintenance, `scripts/check-library.py --base <commit>` builds and
replays changed shared modules and their dependents, then rechecks affected accepted
applications against their protected targets. CI first builds the shared library
once and passes those compiled outputs to the verification jobs. Each affected
instance then has an independent job, alongside shared-module kernel replay,
with no workflow concurrency cap. The deploy workflow builds and publishes main
without rerunning these checks.

Use `python3 scripts/check-library.py --base <commit> --plan` to inspect the
selection for a committed change. On a pull request, CI passes the first parent
of GitHub's candidate merge commit, which is the tip of main that the pull
request would merge into, so the selection covers exactly what the merge would
change. Changes to accepted Lean sources, manifests,
witnesses, or targets select those instances; shared Lean changes select their
dependents and applications. Verifier changes and non-Lean changes under
`formal/lean/` select the full shared library and its accepted applications.
This includes toolchain and dependency pins. Markdown files in that directory
are documentation and select nothing.

## Visualization maintenance

`assets/surface.js` provides the page-side `HodgeRenderer` controller. `assets/surface-worker.js` runs `assets/renderer.js` in a worker that draws into its own OffscreenCanvas and posts each finished frame as an ImageBitmap; the page shows it with a `bitmaprenderer` context. Do not use `transferControlToOffscreen()`: iOS Safari displayed a transferred canvas at low resolution and with distorted proportions. `assets/mesh.js` fetches, decodes and validates the homepage mesh; `assets/slice-mesh.js` generates atlas meshes. Superseded loads and generation are cancelled. Stationary free-camera and reduced-motion views stop drawing after settling, while GPU fences and the worker watchdog remain active. The page watchdog pauses an unresponsive view after about five seconds so the atlas remains usable. A temporary background context loss permits one fresh worker and canvas on returning to the page. GPU objects from a lost context are discarded. Browsers without the required worker/canvas support retain the atlas without the 3D view.

The page-side interface is:

```js
const view = HodgeRenderer.create(canvas, {
  onStatus({state, message, meta}) {},
  onModeChange(mode) {}
});
await view.setCase(record);
view.setMode('free');
view.setMode('parallax'); // ease back to the saved pose
view.resetCamera();
view.destroy();
```

Creation is synchronous and does not select a case. `setCase` requests a load; use `onStatus` to observe when the surface is ready. The parent UI manages the challenge content and exploration controls. Preserve Explore mode's return toggle, instance/status pill, and collapsible visualization guide. Free-camera controls are trackball rotation, right/shift-drag panning, wheel/pinch zoom, R or double-click to reset, and Escape to return. Inspect the local browser after UI changes.

Only the homepage has a saved `render.mesh` manifest, referring to compressed buffers under `assets/meshes/`; atlas meshes are generated in the browser (see below). Each record's `render.camera` stores a unit quaternion `orientation`, `distance`, and `center`; there are no saved Euler angles. Reset and exploration use this same pose. Mouse and phone parallax apply small rotations and translations along the saved camera's own horizontal and vertical axes, so a rolled view responds in screen directions too. These fields are copied into browser records from `slices/<id>.json` during the build; see [slice curation](slices/curation.md). The homepage uses its separately saved Contact cone view in `slices/home.json`, exported by the content builder to `assets/home-scene.json`. Atlas views retain the box at ±10 and transparent edge fade. The three front-page groups use a precomputed whole compact slice without that cutoff. X-ray reach remains 2.0. X-ray rendering uses up to six depth-peeling layers with a 16-bit floating-point accumulation target. Unsupported graphics or failed allocation pauses the view; the renderer does not switch precision or replace x-ray with opaque rendering.

The homepage manifest selects `quantized-p3-n3-phase2-delta-v1`, with gzip files and geometry validation. It uses quantized position, normal, and complex-observable buffers (about 1.37 MB compressed, 147,298 triangles). The mesh is coarsened with connectivity checks, refined where edges depart from the implicit surface, and reordered for GPU locality. Byte-plane packing of modular differences reduces transfer size without changing the decoded values. A depth prepass limits expensive shading to visible fragments. Parallax uses one camera-smoothing stage and a 60-fps ceiling, subject to GPU readiness. Its divisor shading projects interpolated positions back toward the exact contact-cone sextic using three bounded Newton steps on the unit sphere, avoiding false contours from flat triangle interpolation. The complex color observable is evaluated at that same corrected point, preserving the palette while avoiding triangular phase artifacts near zeros of the vertex approximation. Mobile tilt supplies parallax only when complete orientation readings and sensor access are already available; it never requests permission. Readings are relative to the initial phone pose and adjusted for screen rotation. Returning to the page or changing modes recalibrates the neutral pose.

The numerical surface is obtained from `z = diag(1 or i) B u`, where the columns of the real 6×4 matrix `B` are orthonormal and `u` lies on the unit three-sphere. The phase choices must make the sextic restrict to a scalar-real polynomial. The renderer shows the stereographic projection of the antipodal sphere cover of the projective real slice. Its mesh cannot establish smoothness, topology, or certificate validity. Accepted denominator data controls divisor highlighting independently of the saved geometric mesh.

Atlas meshes are generated in the visualization worker by `assets/slice-mesh.js`, from the record's `F` and its saved slice; the repository ships no atlas mesh. The generator expands `F(diag(1 or i) B u)` into a real sextic in `u` and samples it on a 128³ grid over the display cube `|p| ≤ 1`, which each saved display transform fits around its whole slice. Along each grid column the sampled value is a degree-12 polynomial in `z`, evaluated by Horner's rule from once-per-column coefficients. Dual contouring places one vertex per surface sheet in each cell, pairing crossings on ambiguous faces by the asymptotic decider, so sheets that meet one cell at a pinch stay separate. If any cell holds several sheets or an ambiguous face, the grid is resampled once with grid lines concentrated through those cells along each axis; it stays a tensor-product grid, so the mesh has no cracks. Vertices take up to six bounded Newton steps onto `F = 0`; up to four passes then split edges whose endpoint normals disagree and whose exact midpoint leaves the chord. A split is rejected when its midpoint does not reach the surface or a child triangle would oppose the surface normals; across a tight fold the midpoint lies far from the chord and the children turn away from their flat parent, and both are accepted, so the fold line receives vertices. Normals are the analytic gradient, colours are the shared quadratic stereographic observable, and triangles are wound to agree with the normals. Each slice file stores the display transform (`centerOriginal`, `displayScale`) that its saved camera is expressed in, and the colour normalization `complexScale`. The grid can miss features thinner than its spacing. Equal-polynomial instances should share a slice unless an intentional presentation difference is documented.

When the homepage mesh is replaced, delete manifests and buffers it no longer selects; Git history retains earlier versions.

Check finite values, normals, index bounds, projected extent, edge lengths, and polynomial residuals. Reject non-real phase restrictions rather than silently taking a real part. Compare refinements around narrow joins: a finite grid can miss small features. Use exact or direct polynomial evaluation to cross-check compact denominator evaluators.

A solve can prove the existential contract without the optional `witness.json` export. Such a proof still earns credit; its denominator must be extracted separately before it can be highlighted. A maintenance change may add `slices/divisors/<id>.json`, citing the relevant definitions and supplying an exact polynomial program. This presentation file does not modify the accepted proof, acceptance record, witness, or credit. It must not describe an arbitrary geometric curve as the certificate divisor.

Quadric contact · broken reflections and the pole-two holdout have no display divisor. Their recovered denominators are exact norms too large to evaluate per pixel on phones, and slices chosen to simplify them did not make them cheap enough. Their saved slices are unrestricted again. Their derivations and exporters remain in Git history.

All displayed denominators use per-pixel evaluation. Literal polynomials are compiled into multivariate Horner expressions; compact programs retain their arithmetic structure. The fragment shader evaluates each factor together with its derivatives along the two directions of the screen: every coordinate enters with the change it undergoes across one pixel, taken from the surface point's motion kept tangent to the surface. A sub-expression of degree at most six whose coefficients keep it within 2^±60 is evaluated in plain single precision, which it cannot leave except closer than a fraction of a pixel to where all its terms vanish. A larger one carries, with its value and derivatives, a shared exponent in steps of 2^64, shifted by exact power-of-two multiplications after products and aligned before sums, so factors of any degree stay inside single-precision range. One rule decides this for every display; only five of the present displays have a sub-expression above degree six. The value and derivatives give Newton's step to the factor's zero set in pixels. Where a factor vanishes to order k on the surface, that step covers 1/k of the distance; the change of the step between neighbouring pixels measures k, and the product is the distance that sets the curve's antialiased width. Simple curves therefore depend on no differences between pixels, and double curves and singular points keep the same width. A complex factor is drawn through its squared modulus. Products and powers are displayed as the union of their factors' zero sets, without multiplicity. There is no vertex-sampling fallback. Generated expressions have a 4,096-node budget and run inside the existing visualization worker; context-loss handling and graphics timeouts remain active. A scene that shows a divisor is drawn with a depth prepass in every pass of the transparent view: a first draw applies only the tests that decide which fragments the pass keeps, and the divisor is evaluated only where the depth then matches, once for each visible layer. Large formulas may still cost more on slower hardware.

Numerical rendering does not replace the surface mesh with an exact surface. A divisor need not intersect a chosen real slice; absence of a bright curve does not imply missing certificate data.

When a literal denominator becomes an exact power on a special slice, a display program may declare `sliceIdentity: {"power": n}`. The content builder checks the polynomial identity `D(Bu) = g(Bu)^n` exactly, with the saved coordinate phases, before displaying `g = 0`. It rejects an incorrect identity or a denominator that vanishes on the entire slice. This removes interpolation artifacts from repeated factors without changing the divisor's support or the accepted witness. Hesse · radial quartic uses `X2 = X0`, where `D = (X0^2 + Y2^2/3)^2`; its displayed square root is only valid on this section.

Atlas divisor evaluation first corrects each interpolated point toward `F = 0` with up to four bounded Newton steps on the unit sphere, stopping once a correction falls below two units in the last place, using the same polynomial compiler for every sextic. `F` is carried with its derivatives along the four coordinates of that sphere. This prevents a flat mesh triangle's departure from the surface from introducing false divisor contours. Atlas colours retain the shared quadratic stereographic observable. The homepage alone retains its separately curated Contact cone correction and cubic colour observable. These numerical corrections do not establish the existence or topology of a divisor curve.

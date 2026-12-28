# Maintaining the repository

Contributor instructions are in [`CONTRIBUTING.md`](CONTRIBUTING.md); this document covers the repository, acceptance pipeline, and website maintenance.

## Repository architecture

The project uses direct GitHub PRs with protected Lean verification, GitHub merge permissions, and a trusted publication step. GitHub provides contributor identities, PRs, and discussions; the website backend handles GitHub sign-in and discussion access. Contribution format and checks are documented in [`CONTRIBUTING.md`](CONTRIBUTING.md); the verification and publication procedure is described below.

Each active instance lives in `data/<id>/`. Its protected target and prospective context exist before a solve. A solve PR adds proof sources, an explanation, and optional witness data to that same folder. After a checked merge, the publisher adds an acceptance record. The atlas, explanations, PR links, and leaderboard are generated from the accepted sources and records. `/data` contains mathematical statements, context, proofs, and acceptance records. It contains no rendering settings or derived coefficient lists. The content builder expands exact expressions into coefficients and writes browser records and rendered explanations to `assets/atlas/`, which is untracked build output. Do not commit this directory.

`formal/lean/` pins the shared contract, Lean toolchain, and mathlib manifest. `scripts/proposals/` implements source restrictions, sandboxed compilation, kernel replay, theorem/axiom auditing, and publication. The protected `solve-proposal.yml` workflow invokes trusted base-branch code; candidate workflow and setup files are never executed as part of solve verification. The separate `repository-build.yml` workflow checks the proposed repository tree, including maintenance changes.

Treat the shared formal library as the Lean counterpart of the book: retain organized, generally useful machinery with explicit scope and concrete applications; keep failed experiments and instance-specific calculations out of it. Reusable constructions belong under `formal/lean/HodgeComputer/Constructions/` when they support concrete applications. Contributors may introduce reusable `HodgeComputer.Constructions.*` modules, `formal/{TECHNIQUES,README}.md` updates, and book chapters under `docs/` directly in a solve PR or consolidate them in a maintenance PR, preserving attribution. Maintain existing instance proofs against the current verifier and recheck affected applications in CI. Build changed shared modules, replay them with `leanchecker`, and check an application against the protected target before merging library changes. The protected dependency-cache key includes the shared Lean sources as well as the pinned toolchain and manifest. The library builds without warnings. Its Lake package sets `maxHeartbeats = 0` and `maxRecDepth = 0`, which lift both limits, for the whole repository: the verifier passes the package's Lean options to every solve module, and neither library modules nor solves set these limits themselves. The time limit of a build bounds elaboration. No module, in the library or in a solve, sets a `backward` option.

`docs/index.json` and its Markdown sources define the expandable technical chapters. The content builder produces `docs/*.html` and exports the homepage view from `slices/home/slice.json` to `assets/home-scene.json`. Like `assets/atlas/`, these are untracked build outputs; do not commit them. `assets/` contains local runtime scripts, styles and fonts. Navigation is parsed by `assets/routes.js`; `leaderboard-view.js` owns ranking requests and rendering, and `discussion-drafts.js` owns drafts across panel mounts. The app and renderer consume `formalStatus` for accepted proof status, independently of available divisor data. Each `slices/<id>/` folder groups the saved plane and camera in `slice.json` with its optional `note.md` and `divisor.json`. `assets/atlas-presentation.json` holds category labels, curated formula typesetting, and its definitions. The atlas and mathematical content are static; sign-in and discussions use the backend API.

Changes on `main` trigger `.github/workflows/deploy-website.yml`, which publishes the static website. Backend deployments are documented in `infra/aws/README.md`.

## Catalogue curation

The catalogue lists fixed instances of the existence problem in `formal/README.md`. Each instance has an exact statement, motivation, mathematical context, and saved visualization. Instance IDs are permanent. Use them in proofs, discussion mappings, acceptance records, Discord announcements and other persistent references.

The website numbers instances in `data/catalogue.json` order, starting at `00`. Reordering the catalogue changes these labels. Solving an instance leaves them unchanged. The sidebar lists open targets first, then solved targets, in descending numerical order within each group. Previous/next navigation follows that same order.

A target is open until a checked and merged PR has an acceptance record. The publisher derives solved status, contributor attribution, and leaderboard credit from that record. Solution files are first introduced by their solve PR and remain beside the target after acceptance.

Instance descriptions in `why.md` explain the mathematical role of the target against the established state of knowledge. For an open instance, use the cumulative results of the known and solved instances as they stand now. For a solved instance, use the state immediately before its own solution: do not explain it through its own proof or later advances. Exclude discussion progress, proposed constructions, reported searches, and discussion links from both kinds of description. An established result may be explained directly or cited through the book or an applicable earlier accepted construction; removing a discussion link alone does not turn a research report into established context. Keep ongoing investigations in the discussions. The accepted `solution.md` explains the argument and retains its mathematical sources and attribution. `provenance.json` links to the exact statement, mathematical context, discussion, and other atlas targets on the same sextic. Do not treat a restricted negative search as proof of nonexistence.

Before adding a frontier target, screen it against the scope of every established construction, including coordinate changes, source linearity, all-polynomial-source results, finite-cover characters, and proven parameter or pole-order extensions. Breaking one displayed formula or one modular seed is not evidence of escaping the underlying method. Record the precise missing hypothesis and distinguish a known-existence certificate-extraction problem from a new geometric or character boundary. Nearby coefficient variants should not be added merely because their incidence matrices have not yet been calculated. A useful new entry isolates a mathematical obstacle that remains after these checks; an established method may still reveal an unexpected solution later.

A point in the leaderboard records an accepted target, not a claim of a new technique or literature priority. Progress toward the general even-sextic problem requires extending a method over a sufficiently large parameter family, not simply increasing the number of isolated targets.

Adding or changing targets requires a separate owner-reviewed maintenance PR. Keep the variable order `X0, X1, X2, Y0, Y1, Y2`; check exact rational coefficients, sextic homogeneity, target degree `6q`, and parity under the sign involution. Maintain precise family scope and avoid claiming that a representative example proves a whole family. The catalogue is representative; solving its current entries need not settle the general conjecture.

Meshes are approximations for navigation and exploration. A real slice and camera do not provide evidence of smoothness, topology, or certificate validity. Preserve exact statements independently of rendering settings. A new catalogue entry needs a saved slice in `slices/<id>/slice.json` and typesetting in `assets/atlas-presentation.json`.

### Removing a redundant target

Preserve any distinct mathematical results and credit in the surviving explanation. Remove the target from the catalogue, data directory, presentation, slices, related-instance lists, technique index and discussion mapping. Update links in the remaining content. The atlas numbers the remaining entries consecutively in catalogue order.

Run the content checks, review Lean dependencies and compare the release manifests and leaderboards. Publish the site and [redeploy the discussion service](infra/aws/README.md) from the same revision. For any GitHub discussion approved for deletion, verify the original mapping, instance marker and comments, including replies, before deleting it.

## Leaderboard

The board is generated from acceptance records. Each distinct accepted instance in the current catalogue gives one point to its direct PR author. Equal scores are ordered by when the contributors reached that score: compare the acceptance time (solve PR merge time) of each contributor's latest counted solve, earliest first. Alphabetical login order breaks an exact timestamp tie. Displayed ranks follow that order. Do not edit scores manually or award credit merely for local compilation, an unmerged proof, or a status flag.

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

The limits in `.github/solve-policy.json` follow constraints of the hosting platform. GitHub lists at most 1,000 entries of one directory and shows at most 1,000 files of one pull request; `maxFiles` is 996 because an instance folder also holds `instance.rec`, `why.md`, `provenance.json`, and `acceptance.json`. GitHub ends a hosted job at six hours; `timeoutSeconds` is 330 minutes, and the verification jobs of `solve-proposal.yml` and `repository-build.yml` time out at 355, which leaves 25 minutes for preparation and reporting. The free Linux runner for public repositories has 16 GB of memory, and `memoryMb` leaves 2 GiB of it to the system. There is no limit on total source size: GitHub refuses any single file over 100 MB at push, and the size of what enters the repository is decided at merge.

### Merge permissions

GitHub repository access controls who can push and merge. `benediamond` is the only human with write access; trusted GitHub Actions workflows can publish generated results. CI validates the proposed changes independently of merge authorization. There is no CI approval gate for solve or maintenance PRs and no approval-dispatch step. The post-merge publisher relies on GitHub merge permissions too. `.github/solve-policy.json` contains verification limits and publication mode.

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

The Repository build workflow builds and validates the actual published content and packages the public artifact. `validate-records.py` checks the exact records, saved slices, and referenced assets; `check-content.py` renders formulas and checks local links. The build generates current files directly, without a committed revision hash or a stale-output gate. These checks do not grant formal acceptance. For Lean maintenance, `scripts/check-library.py --base <commit>` builds and replays changed shared modules and their dependents, then rechecks affected accepted applications against their protected targets. CI first builds the shared library once and passes those compiled outputs to the verification jobs. Each affected instance then has an independent job, alongside shared-module kernel replay, with no workflow concurrency cap. The deploy workflow builds and publishes main without rerunning these checks.

Use `python3 scripts/check-library.py --base <commit> --plan` to inspect the selection for a committed change. On a pull request, CI passes the first parent of GitHub's candidate merge commit, which is the tip of main that the pull request would merge into, so the selection covers exactly what the merge would change. Changes to accepted Lean sources, manifests, witnesses, or targets select those instances; shared Lean changes select their dependents and applications. Verifier changes and non-Lean changes under `formal/lean/` select the full shared library and its accepted applications. This includes toolchain and dependency pins. Markdown files in that directory are documentation and select nothing.

## Visualization maintenance

The ⓘ button opens the note for the current view, including in Explore. Link to a note with `#case/<id>/visualization` or `#home/visualization`. In repository Markdown use a relative link to the corresponding `note.md` under [slices](slices). The site rewrites it to the corresponding view.

Keep the mathematics of the image in `slices/<id>/note.md`. Use this note for all discussion of the divisor display, including why a display is unavailable. Keep `solution.md` focused on the proof. Start with what to look for on this particular section. Each level-two heading becomes an expandable section, suitable for the calculation relating a tracing polynomial to the field cleared in the proof. Use the usual mathematical Markdown. Give a count of loops or points only when a mathematical argument establishes it. Credit the construction and recheck the note whenever the section, denominator or proof changes. Keep independent mathematical developments and the history of superseded solutions in the discussion.

Use the same note path when a solved target has no display. Explain what remains between the proof and an evaluable denominator. Put longer calculations under headings. The reader can expand them even when the divisor switch is disabled.

The degree of the denominator comes from the witness when present. Otherwise it comes from the display program, whose `degree` describes the evaluator. Set `denominatorDegree` separately if a positive weight raises the evaluator’s degree and justify positivity in the note. The homepage has its own [color key and explanation](slices/home/note.md).

`assets/surface.js` provides the page-side `HodgeRenderer` controller. `assets/surface-worker.js` runs `assets/renderer.js` in a worker that draws into its own OffscreenCanvas and posts each finished frame as an ImageBitmap; the page shows it with a `bitmaprenderer` context. Do not use `transferControlToOffscreen()`: iOS Safari displayed a transferred canvas at low resolution and with distorted proportions. `assets/slice-mesh.js` generates every surface. For each trace, including the homepage, the page starts a separate worker, `assets/trace-worker.js`, which runs `assets/trace-divisor.js` on a copy of the mesh. Superseded loads and generation are cancelled. Stationary free-camera and reduced-motion views stop drawing after settling, while GPU fences and the worker watchdog remain active. The page watchdog pauses an unresponsive view after about five seconds so the atlas remains usable. A temporary background context loss permits one fresh worker and canvas on returning to the page. GPU objects from a lost context are discarded. Browsers without the required worker/canvas support retain the atlas without the 3D view.

The viewer presents the surface before tracing the curves. The first `ready` event enables interaction. While `meta.divisorPending` is true, the divisor toggle alone shows a spinner. The graphics worker keeps drawing, handling input and sending heartbeats throughout the trace. When the segments arrive, it updates the curve textures and sends a second `ready` event without changing the camera. Changing scenes terminates the tracing worker. Each trace has its own reply port so a late result cannot replace another scene’s curves.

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

Creation is synchronous and does not select a case. `setCase` requests a load; use `onStatus` to observe when the surface is ready. The parent UI manages the challenge content and exploration controls. Preserve Explore mode's return toggle, instance/status pill, and collapsible visualization guide. Free-camera controls are trackball rotation, right/shift-drag panning, wheel/pinch zoom, R or double-click to reset, and Escape to return. Press and hold for a 12× close-up. While held, the lens moves in the direction of the drag. Release to return to the original view. Inspect the local browser after UI changes.

Each record's `render.camera` stores a unit quaternion `orientation`, `distance`, and `center`; there are no saved Euler angles. Reset and exploration use this same pose. Mouse and phone parallax apply small rotations and translations along the saved camera's own horizontal and vertical axes, so a rolled view responds in screen directions too. These fields are copied into browser records from `slices/<id>/slice.json` during the build; see [slice curation](slices/curation.md). The [atlas fitter](scripts/normalize-cameras.mjs) changes only distance. After building the content, run `node scripts/normalize-cameras.mjs --write` and rebuild. Use `--check` to verify the saved distances. At 320 × 200 the target is 32% silhouette coverage, subject to keeping every vertex within the central 90% of both dimensions. Views retain the box at ±10 and transparent edge fade. X-ray reach remains 2.0. X-ray rendering uses up to six depth-peeling layers with a 16-bit floating-point accumulation target. Unsupported graphics or failed allocation pauses the view.

The [homepage](slices/home/slice.json) uses the first listed target’s sextic, section, orientation and center with an independent crop distance. List only targets with the same sextic and view. The builder multiplies their full denominator programs, preserving their factors for the shared tracer. Each program's color applies to all its factors except the overrides in `factors`, keyed by zero-based node index in the source program. On One reflection, node 31 of the transverse program gives the cyan coordinate power and node 110 of the residual program gives the green factor. If the programs change, check the indices against the [legend](slices/home/note.md). All curve geometry is computed in the browser.

Parallax uses one camera-smoothing stage and a 60-fps ceiling, subject to GPU readiness. Mobile tilt supplies parallax only when complete orientation readings and sensor access are already available; it never requests permission. Readings are relative to the initial phone pose and adjusted for screen rotation. Returning to the page or changing modes recalibrates the neutral pose.

The numerical surface is obtained from `z = diag(1 or i) B u`, where the columns of the real 6×4 matrix `B` are orthonormal and `u` lies on the unit three-sphere. The phase choices must make the sextic restrict to a scalar-real polynomial. The renderer shows the stereographic projection of the antipodal sphere cover of the projective real slice. Its mesh cannot establish smoothness, topology, or certificate validity. Accepted denominator data controls divisor highlighting independently of the surface geometry in the atlas.

Surface meshes are generated in the visualization worker by `assets/slice-mesh.js`, from the record's `F` and its saved slice; the repository ships no surface mesh. The generator expands `F(diag(1 or i) B u)` into a real sextic in `u` and samples it on a 128³ grid over the display cube `|p| ≤ 1`, which each saved display transform fits around its whole slice. Along each grid column the sampled value is a degree-12 polynomial in `z`, evaluated by Horner's rule from once-per-column coefficients. Dual contouring places one vertex per surface sheet in each cell, pairing crossings on ambiguous faces by the asymptotic decider, so sheets that meet one cell at a pinch stay separate. If any cell holds several sheets or an ambiguous face, the grid is resampled once with grid lines concentrated through those cells along each axis; it stays a tensor-product grid, so the mesh has no cracks. Vertices take up to six bounded Newton steps onto `F = 0`; up to four passes then split edges whose endpoint normals disagree and whose exact midpoint leaves the chord. A split is rejected when its midpoint does not reach the surface or a child triangle would oppose the surface normals; across a tight fold the midpoint lies far from the chord and the children turn away from their flat parent, and both are accepted, so the fold line receives vertices. Normals are the analytic gradient, colours are the shared quadratic stereographic observable, and triangles are wound to agree with the normals. Each slice file stores the display transform (`centerOriginal`, `displayScale`) that its saved camera is expressed in, and the colour normalization `complexScale`. The grid can miss features thinner than its spacing. Use the same section and camera for all atlas targets with the same sextic.

The worker can reuse a mesh across targets on the same section. It prepares the curve data separately on every scene change.

Check finite values, normals, index bounds, projected extent, edge lengths, and polynomial residuals. Reject non-real phase restrictions rather than silently taking a real part. Compare refinements around narrow joins: a finite grid can miss small features. Use exact or direct polynomial evaluation to cross-check compact denominator evaluators.

The atlas `D = 0` control represents the complete reduced zero set of one specified certificate denominator on the selected real section of `F = 0`. Include every factor, even those contributing only isolated real points. Omit repeated multiplicities. Trace all factors together with the same renderer. Alternative charts or different choices of certificate are separate constructions. Leave this control unavailable when only partial support is known.

Every display uses the same browser tracer. Supply polynomial data in the witness or an exact arithmetic program in `slices/<id>/divisor.json`. The build converts sparse witness terms into the same arithmetic instructions. Keep the instance mathematics in the data and view guide. Do not dispatch on instance identifiers, ship precomputed atlas curves or introduce a separate tracing algorithm for an individual denominator. If a reliable evaluation of the full support is unavailable, keep the proof and describe the gap in the guide.

A solve can prove the existential contract without the optional `witness.json` export. Such a proof still earns credit; its denominator must be extracted separately before it can be highlighted. A maintenance change may add `slices/<id>/divisor.json`, citing the relevant definitions and supplying an exact polynomial program. This presentation file does not modify the accepted proof, acceptance record, witness, or credit. It must not describe an arbitrary geometric curve as the certificate divisor.

For Quadric contact · broken reflections, evaluate the same degree-42 resultant twice in different coordinates. Each evaluation loses accuracy near a different coordinate plane. The degree-60 display polynomial weights the evaluations so their sum agrees on the sextic with the resultant times a strictly positive factor on the saved section. Keep its slice restriction in sync with the plane and phases.

The worker splits products, powers and recognizable differences of squares. It compiles the resulting arithmetic into a function for all factors at the mesh vertices and a smaller function for each factor during refinement. Triangles near sign changes or large variations are subdivided. The worker projects the samples toward `F = 0` and refines crossings along the edges.

Several strands can pass through the same triangle. For a real factor each crossing supplies a starting point. Follow the tangent of the factor’s zero set on the surface, correcting each predicted point back onto both equations by Newton iteration. Reduce the step when the tangent turns sharply or the correction is large. A spatial index detects previously traced segments. A walk can pass through a transverse crossing because meeting an earlier segment only stops the walk if the directions agree up to sign. Near multiple zeros where the tangent is unreliable, keep a local chord if a bracketed crossing remains uncovered and both endpoints have converged to the surface.

For a genuinely complex factor both parts must vanish. A sign change of the imaginary part along an estimated real crossing seeds a two-variable Newton solve in the surface tangent plane. Only nearby, convergent roots give point marks. The evaluator also checks for pairs of coordinates whose joint vanishing forces both parts to be zero. Tracing those pairs recovers some multiple roots without a sign change.

Run `node scripts/test-trace-divisor.mjs` to check the tracer on closely spaced circles and isolated points without building the site.

The worker indexes nearby segments in a 64³ grid. The fragment shader measures distance to the perspective projection of each segment to draw strokes of consistent pixel width. All atlas factors share one highlight style per material. Only the homepage distinguishes layers by colour. Rotation, panning and zooming reuse the same segments.

A divisor need not intersect a chosen real slice in a curve. Finite sampling can also miss small loops or tangencies, and nearby sheets can pick up one another’s highlights. Inspect the trace under rotation and compare a finer sampling around narrow features.

When a literal denominator becomes an exact power on a special slice, a display program may declare `sliceIdentity: {"power": n}`. The content builder checks the polynomial identity `D(Bu) = g(Bu)^n` exactly, with the saved coordinate phases, before displaying `g = 0`. It rejects an incorrect identity or a denominator that vanishes on the entire slice. This removes interpolation artifacts from repeated factors without changing the divisor's support or the accepted witness. Hesse · radial quartic uses `X2 = X0`, where `D = (X0^2 + Y2^2/3)^2`; its displayed square root is only valid on this section.

A factored program can set `moduloF: true` inside `sliceIdentity` to check equality on the surface. The builder divides the difference by the exact ambient equation, then checks that the remainder vanishes on the saved plane. For example, in `family-shear` the two factors in `-X0*T` represent the full sextic denominator since `D = F - X0*T`.

An identity may use one `["realRoot", coefficients, index]` node for a real algebraic coefficient. Supply the integer coefficients of its minimal polynomial in descending order and use a zero-based index among increasing real roots. The builder checks equality modulo the minimal polynomial. Only the worker input uses a decimal approximation. In `klein-hesse` this lets the tracer follow the three sides of the triangle separately.

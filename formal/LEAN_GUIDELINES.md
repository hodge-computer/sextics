# Lean 4 Engineering, Module-Sizing, and Golfing Guidelines

This guide collects practical lessons from large Lean 4 formalizations on this repository. It complements [`CONTRIBUTING.md`](../CONTRIBUTING.md) and [`formal/README.md`](README.md) with concrete practices for shared-library reuse, module sizing, `.olean` hygiene, computational reflection, and CI budget management.

All solve PRs run inside `.github/solve-policy.json` limits: at most **996 files**, a **5.5-hour (19,800 s)** combined serial compile + `leanchecker` replay budget, and a **14 GiB** memory ceiling on GitHub's 16 GB Linux runners.

## 1. Shared-Library First (`/formal` Reuse and Improvement)

Before writing local helper modules under `data/<instance-id>/`:

1. **Audit [`formal/TECHNIQUES.md`](TECHNIQUES.md) and `formal/lean/HodgeComputer/Constructions/`.** Import existing shared machinery (`HodgeComputer.Constructions.*`) whenever its hypotheses apply instead of duplicating general algebra, polynomial encoding, residue calculus, or Čech–de Rham infrastructure inside an instance directory.
2. **Propose improvements to `/formal` rather than working around limitations.** Contributors and agents are not constrained by existing shared-library architecture if it can be improved cleanly:
   - If a shared module already proves a useful theorem as `private`, expose a clean public API (or refactor it) instead of duplicating hundreds of lines downstream.
   - Extract domain-independent theorems (pure algebra, derivations, combinatorics, scheme cohomology) into `formal/lean/HodgeComputer/Constructions/` with clear docstrings and zero instance-specific jargon.
   - Companion additions or edits under `formal/lean/HodgeComputer/Constructions/`, `formal/TECHNIQUES.md`, `formal/README.md`, and `docs/` are permitted directly inside a solve PR (no deletions, zero warnings) or in a separate maintenance PR.

> **From practice:** During a large scheme-level formalization, encountering a `private` alternating-to-ordered Čech comparison lemma inside `formal/lean/HodgeComputer/Constructions/CechDeRham/` forced a downstream module to reproduce roughly 1,000 lines of local machinery (`1,551 LOC`, `8.1 MB` `.olean`, `115 s` compile) just to bridge two already-proved theorems. Exposing a thin public wrapper in `/formal` avoids that duplication for every subsequent instance.

## 2. Module-Size and Compilation Balancing

Target a sweet spot of **200–1,000 LOC** per `.lean` file (occasionally up to **~1,500 LOC** for cohesive algebraic engines), keeping each module under **~60 s** compile time, **< 15 MB** `.olean` size, and **< 6 GiB** peak RSS. Avoid both extremes:

- **Too small (`< 50 LOC`, single-lemma or single-`decide` stubs):** Every `.lean` file pays ~2–4 s of Mathlib `.olean` deserialization overhead during compilation *and* again during `leanchecker` replay. Hundreds of tiny files burn hours of startup tax inside the serial CI budget and clutter the directory.
- **Too large (`≥ 3,000 LOC`, especially `> 5,000 LOC`, or `> 15 MB` `.olean`):** Monolithic files trigger 6–15 GiB RAM spikes (OOM risk on 16 GiB CI runners), slow single-threaded critical-path compilation, and heavy `leanchecker` replays.

> **From practice:** Auditing a ~160-file, ~195k-LOC formalization showed that just **10% of the files** (~15 modules at `3,000–10,300 LOC` or `19–208 MB` `.olean`) accounted for **~38% of total LOC and over 65% of total `.olean` bytes**. By contrast, modules written in the 250–1,000 LOC sweet spot consistently compiled in `10–50 s` with `1–4 MB` `.olean`s and `4–5 GiB` peak RSS—staying comfortably below the 14 GiB runner limit even when built in parallel. Conversely, projects that generate hundreds of `< 50 LOC` one-theorem stubs routinely lose over an hour of the 5.5 h serial budget to pure `.olean` deserialization overhead across `lean` and `leanchecker`.

### Step-by-step balancing workflow (run after the proof is green)

Do **not** restructure or golf prematurely while core theorems are still being proved—upstream edits cause expensive downstream rebuild cascades. Once `Submission.certificate` compiles with zero `sorry` and clean axioms, run a dedicated audit and optimization pass:

1. **Audit first (seconds, not hours):**
   - Measure per-file LOC distribution (`p50`, `p90`, `p99`, `max`, counts in `<50`, `50–199`, `200–1,499`, `1,500–2,999`, `≥3,000`), `.olean` byte sizes, compile times, and `leanchecker` replay times.
   - Compute the transitive import cone of `Solution.lean` and prune any dead/unimported scratch modules before optimizing.
   - Identify tiny-file clusters (`< 50 LOC` sharing the same imports/namespace) and RAM/`.olean` monsters (`≥ 3,000 LOC` or `> 15 MB` `.olean` or `> 60 s` replay).
2. **Pack tiny-file clusters (bottom-up, API-preserving):**
   - Merge tiny single-theorem/certificate files sharing imports and namespace into ~20–35 theorems / ~300–600 LOC chunks (benchmarking 1–2 chunks first to confirm `< 30 s` compile and `< 4 GiB` RAM).
   - Keep intentional thin entry/summary barrels (such as `Solution.lean` or a pillar summary module) as-is.
   - Verify no external module outside the family's barrel imports the removed leaf names, and preserve public theorem names and types byte-for-byte.
3. **Split monolithic RAM monsters (top-down, API-preserving):**
   - Split `≥ 3,000–5,000 LOC` files along natural section/dependency boundaries into 4–6 submodules of ~600–1,500 LOC (`FooPart1.lean` … `FooPart5.lean`).
   - Keep the original `Foo.lean` as a thin barrel re-exporting all parts so zero downstream importers break and every public declaration retains its exact name and type.
   - While splitting, strip Lean deprecation warnings, unused `simp` arguments, slow `congr` calls (prefer explicit `congrArg`), dead imports, and redundant typeclass searches.

## 3. Eliminating `.olean` Bloat and Slow `leanchecker` Replays

Large `.olean` files hurt three times: they take longer to write, slow down every transitive importer that deserializes them, and blow up `leanchecker` kernel replay time and memory.

### Warning thresholds

Track `[compile_s | olean_MB | replay_s | peak_RSS]` per module during development and golfing. Flag any module with:

- `.olean > 15 MB`
- `leanchecker --verbose` replay `> 60 s`
- Peak RSS `> 6–8 GiB`

### Common causes and concrete fixes

- **Giant proof terms from `simp`/`ring`/`norm_num`/`omega` on large polynomials or matrices:** Factor computations into small intermediate lemmas, avoid `simp [*]` or broad `simp` calls over huge algebraic expressions, and prefer targeted `rw` / `simp only [...]` / structured algebraic lemmas.
- **Unfolded data terms leaking into theorem types or downstream modules:** Keep large reflection tables, polynomial coefficient lists, and intermediate helpers `private` or isolated in dedicated leaf modules whose public interface exposes only compact proved theorems. Use `irreducible` / local abstraction barriers when a proof does not need definitional unfolding of a large object.
- **Heavy `def` vs `theorem` misuse:** Never declare a proof as a `def` when `theorem` suffices; `def` bodies are unfolded by the elaborator and kernel across importers, whereas `theorem` proofs are opaque to downstream typechecking.
- **Duplicate local reproductions of shared machinery:** If a module grows large because it reproduces private lemmas from `HodgeComputer.Constructions.*`, expose a thin public wrapper in `/formal` and delete the local duplication.

> **From practice:** A single heavy proof module (`RegularImmersionClass.lean`) spent **329 s** in `leanchecker` replay alone, while a targeted proof-golf pass on two ~1,500-LOC Cartier modules cut compile times from `133 s → 45 s` and `110 s → 56 s` (and cut `.olean` sizes by ~25–30%) simply by factoring large tactic scripts and tightening `simp` calls. Keeping `.olean` size visible next to compile time catches blowups immediately before they accumulate across a dependency cone.

## 4. Computational Reflection and the `decide +kernel` Rule

For computational checks, understand the difference between `:= rfl`, plain `by decide`, and `by decide +kernel`:

- **Heavy computational reflection checks (`checkPoly ... = true`, large polynomial/matrix/table certificates): use `by decide +kernel`.**
  - Both `:= rfl` and plain `by decide` reduce the expression *first* inside Lean's elaborator WHNF (slow, high memory, and prone to hitting recursion depth limits) and *then* reduce it a second time in the kernel.
  - `by decide +kernel` skips elaborator reduction completely and performs a single reduction directly in the C++ kernel. On heavy reflection suites this routinely yields **2× or greater compilation speedups** and avoids elaborator `maxRecDepth` failures—while producing standard kernel-checked proofs with only the allowed axioms (`propext`, `Classical.choice`, `Quot.sound`) and full `leanchecker` compatibility (unlike `native_decide`, which is banned).
- **Trivial/shallow checks (`0 < 8`, `1 ≤ 2`, `fin_cases i <;> decide`, small `ZMod` arithmetic): keep plain `by decide` or `omega`.**
  - Benchmarks on Lean v4.36.0 show that blindly converting hundreds of tiny shallow checks to `by decide +kernel` is slightly *slower* (~15–25%) and increases `.olean` size (~15%) due to kernel dispatch overhead. Reserve `decide +kernel` for genuinely non-trivial reductions.

> **From practice (benchmarked on Lean v4.36.0):**
> - On a heavy iterative boolean check (`bigCheck 40000 = true`), both `:= rfl` and plain `by decide` failed with `maximum recursion depth` inside elaborator WHNF, whereas `by decide +kernel` succeeded cleanly in **8.16 s** with zero options. Across nearly 1,000 heavy polynomial and table reflection checks in a single proof, using `by decide +kernel` kept elaboration fast and `leanchecker`-clean; on other reflection-heavy suites, switching `= true := rfl` to `= true := by decide +kernel` delivered roughly **2×** faster builds.
> - On 250 trivial depth-12 checks, however, plain `by decide` took **2.99 s (`332 KB` `.olean`)** versus **3.79 s (`386 KB` `.olean`)** for `by decide +kernel`—confirming that `+kernel` should be applied selectively to heavy checks rather than as a blind global replacement.

## 5. Parallel Development, Local Verification, and CI Budget Discipline

- **Strict disjoint file ownership:** When coordinating multiple contributors or agents in parallel, assign strictly disjoint file lanes. Never edit a shared barrel file concurrently, and never modify an upstream module while another worker is compiling a downstream module that imports it.

> **From practice:** Refactoring a single mid-stack Cartier module mid-proof immediately invalidated 15 downstream `.olean` files. Authoring new proof modules in the 250–1,000 LOC sweet spot while freezing upstream modules—then running a single disjoint multi-worker split/golf wave once `Submission.certificate` is green—kept iteration fast and eliminated wasted rebuild cascades.
- **Monitor the serial CI budget sum:** Because the protected sandbox verifier (`scripts/proposals/sandbox.py`) compiles and kernel-replays every module serially inside the 5.5-hour (19,800 s) budget, track the serial total (`Σ compile_i + Σ replay_i < 19,800 s`) across all companion `/formal` modules and submitted `Proposal` modules, plus peak per-module RSS `< 14 GiB`.
- **Fast local iteration with zero-barrier parallel builds:** On multi-core machines, avoid alphabetical batch-barrier build scripts that stall on stragglers. Run a single zero-barrier parallel build (capped to safe worker concurrency so total RAM stays well below host memory), run `lake env leanchecker --verbose` across every changed library module and every submitted module, and verify:
  1. Zero compiler warnings and zero banned tokens/options (`scripts/check-lean-style.py`, `scripts/proposals/check.py`).
  2. `#print axioms Submission.certificate` is a subset of `[propext, Classical.choice, Quot.sound]`.
  3. Explanation and content checks pass (`scripts/proposals/check-explanation.py`, `scripts/build-content.py`, `scripts/validate-records.py`, `scripts/check-content.py`).

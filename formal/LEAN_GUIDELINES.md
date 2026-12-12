# Lean 4 Engineering, Organization, and Golfing Guidelines

This guide collects practical lessons from large Lean 4 formalizations on this repository. It complements [`CONTRIBUTING.md`](../CONTRIBUTING.md) and [`formal/README.md`](README.md) with concrete practices for shared-library reuse, mathematical module organization, `.olean` hygiene, computational reflection, and CI budget management.

All solve PRs are checked against the limits in `.github/solve-policy.json` (currently up to **996 files** and a **5.5-hour / 19,800 s** combined serial compile + `leanchecker` replay budget; memory limits are configured generously so module layout does not need to be contorted around RAM ceilings).

## 1. Shared-Library First (`/formal` Reuse and Improvement)

Before writing local helper modules under `data/<instance-id>/`:

1. **Audit [`formal/TECHNIQUES.md`](TECHNIQUES.md) and `formal/lean/HodgeComputer/Constructions/`.** Import existing shared machinery (`HodgeComputer.Constructions.*`) whenever its hypotheses apply instead of duplicating general algebra, polynomial encoding, residue calculus, or Čech–de Rham infrastructure inside an instance directory.
2. **Propose improvements to `/formal` rather than working around limitations.** Contributors and agents are not constrained by existing shared-library architecture if it can be improved cleanly:
   - If a shared module already proves a useful theorem as `private`, expose a clean public API (or refactor it) instead of duplicating hundreds of lines downstream.
   - Extract domain-independent theorems (pure algebra, derivations, combinatorics, scheme cohomology) into `formal/lean/HodgeComputer/Constructions/` with clear docstrings and zero instance-specific jargon.
   - Companion additions or edits under `formal/lean/HodgeComputer/Constructions/`, `formal/TECHNIQUES.md`, `formal/README.md`, and `docs/` are permitted directly inside a solve PR (no deletions, zero warnings) or in a separate maintenance PR.

> **From practice:** During a large scheme-level formalization, encountering a `private` alternating-to-ordered Čech comparison lemma inside `formal/lean/HodgeComputer/Constructions/CechDeRham/` forced a downstream module to reproduce roughly 1,000 lines of local machinery (`1,551 LOC`, `8.1 MB` `.olean`, `115 s` compile) just to bridge two already-proved theorems. Removing `private` so the lemma is public directly in `/formal` avoids that duplication for every subsequent instance.

## 2. Mathematical Module Organization

**Let mathematical considerations, conceptual structure, and elegance dictate file boundaries—not memory limits or arbitrary line counts.**

- **Do not chop cohesive files just to satisfy artificial size or memory caps.** Splitting a single mathematical argument into mechanical `FooPart1.lean` … `FooPart6.lean` slices plus a 1-line barrel file hurts readability and clutters the directory. When a large file is slow or produces a bloated `.olean`, fix the proof terms and abstraction barriers first (Section 3) rather than mechanically slicing the file.
- **Split only along genuine mathematical boundaries.** When a file naturally combines distinct mathematical components (for example, local normal-bundle algebra vs. exterior-power computations vs. global gluing), organizing those into clearly named thematic modules improves clarity and independent reuse.
- **Avoid tiny stub sprawl (`< 50 LOC`, single-lemma or single-`decide` files).** Every `.lean` file pays ~2–4 s of Mathlib `.olean` deserialization overhead during compilation *and* again during `leanchecker` replay. Hundreds of tiny leaf files burn an hour or more of the 5.5-hour serial CI budget on startup overhead alone and make proofs harder to read. Merge repetitive one-lemma/one-certificate stubs into cohesive mathematical modules, keeping intentional thin entry points (such as `Solution.lean`) as-is.
- **Consolidate staging files after the proof is green.** Parallel development often produces temporary incremental checkpoint files (`*Inst`, `*Close`, `*Seal`, etc.). Once `Submission.certificate` compiles with zero `sorry` and clean axioms, prune dead/diagnostic files outside the transitive import cone of `Solution.lean` and merge staging fragments into clean, mathematically named modules.

> **From practice:** On a ~200k-LOC formalization, fixing proof-term bloat *without any artificial file splitting* shrank a single cohesive incidence module's `.olean` from **`208.4 MiB → 18.0 MiB` (-91%)** and sped up a single cohesive Hodge-frame module from **`426.5 s → 61.0 s` (7.0× faster)** and **`40.6 MiB → 8.0 MiB` (-80%)**. Conversely, projects that emit hundreds of `< 50 LOC` single-theorem stubs routinely lose over an hour of serial CI time to pure `.olean` deserialization overhead across `lean` and `leanchecker`.

## 3. Eliminating `.olean` Bloat and Slow `leanchecker` Replays

Large `.olean` files hurt three times: they take longer to write, slow down every transitive importer that deserializes them, and inflate `leanchecker` kernel replay time.

### Diagnostic signals

Track `[compile_s | olean_MB | replay_s]` per module during development and post-proof cleanup. Investigate any module with unusually heavy artifacts or replay times (for example, `.olean > 15–20 MB` or `leanchecker --verbose` replay `> 60 s`) to see whether proof-term bloat or definitional unfolding is responsible.

### Common causes and concrete fixes

- **Giant proof terms from `simp`/`ring`/`norm_num`/`omega` on large polynomials or matrices:** Factor computations into small intermediate lemmas, avoid `simp [*]` or broad `simp` calls over huge algebraic expressions, and prefer targeted `rw` / `simp only [...]` / structured algebraic lemmas.
- **Unfolded data terms and typeclass diamonds leaking into kernel defeq:** Keep large reflection tables, polynomial coefficient lists, and intermediate helpers `private` or cleanly encapsulated behind opaque theorems. Use `attribute [local irreducible]` on heavy concrete definitions (`H_dR`, `H_dR_support`, concrete coefficient fields, pullback maps) and prove abstract homological/linear-algebra lemmas before specializing—preventing the kernel from unfolding concrete `FractionRing` / `CommRing` instances during `rfl` or `congrArg`.
- **Heavy `def` vs `theorem` misuse:** Never declare a proof as a `def` when `theorem` suffices; `def` bodies are unfolded by the elaborator and kernel across importers, whereas `theorem` proofs are opaque to downstream typechecking.
- **Slow `congr` and redundant warnings:** Strip Lean deprecation warnings, unused `simp` arguments, dead imports, and slow generic `congr` calls (prefer explicit `congrArg`).
- **Duplicate local reproductions of shared machinery:** If a module grows large because it reproduces `private` lemmas from `HodgeComputer.Constructions.*`, remove `private` directly in `/formal` and delete the local duplication (no thin public wrappers).

> **From practice:**
> - Isolating a concrete `FractionRing` `CommRing` diamond behind `attribute [local irreducible]` and an abstract helper cut a closing bridge module's type-checking time from **`84.0 s → 4.75 s` (17.7× faster)**.
> - Targeted proof-level cleanup on Cartier and Pfaffian modules cut compilation from **`858.7 s → 92.6 s` (9.3× faster)** and **`640.6 s → 123.8 s` (5.2× faster)** while cutting `.olean` sizes by 25–60%.
> - Keeping `.olean` size visible next to compile time catches blowups immediately before they accumulate across a dependency cone.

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

- **Defer golfing until the proof is green:** Do not refactor or golf upstream modules while downstream theorems are still being proved; upstream edits trigger expensive rebuild cascades.
- **Strict disjoint file ownership:** When coordinating multiple contributors or agents in parallel, assign strictly disjoint files. Never modify an upstream module while another worker is compiling a downstream module that imports it.

> **From practice:** Refactoring a single mid-stack Cartier module mid-proof immediately invalidated 15 downstream `.olean` files. Freezing upstream modules during active proving—then running a single post-seal cleanup, consolidation, and proof-golfing pass once `Submission.certificate` is green—kept iteration fast and eliminated wasted rebuild cascades.

- **Monitor the serial CI budget sum:** Because the protected sandbox verifier (`scripts/proposals/sandbox.py`) compiles and kernel-replays every module serially inside the 5.5-hour (19,800 s) budget, track the serial total (`Σ compile_i + Σ replay_i < 19,800 s`) across all companion `/formal` modules and submitted `Proposal` modules.
- **Fast local iteration with zero-barrier parallel builds:** On multi-core machines, avoid alphabetical batch-barrier build scripts that stall on stragglers. Run a single zero-barrier parallel build (capped to safe worker concurrency for your machine), run `lake env leanchecker --verbose` across every changed library module and every submitted module, and verify:
  1. Zero compiler warnings and zero banned tokens/options (`scripts/check-lean-style.py`, `scripts/proposals/check.py`).
  2. `#print axioms Submission.certificate` is a subset of `[propext, Classical.choice, Quot.sound]`.
  3. Explanation and content checks pass (`scripts/proposals/check-explanation.py`, `scripts/build-content.py`, `scripts/validate-records.py`, `scripts/check-content.py`).

## 6. Lean 4.36 `module` Hygiene and Palomar Registry Readiness

If formalizations from this repository (or standalone exports derived from them) may later be submitted to the **Palomar Registry** (`palomar-registry.org`), keep its mechanical verification requirements in mind alongside Sections 2–3:

- **What Palomar enforces:** Before running `lake comparator` across independent kernels (Lean + `con-ron` + `nanoda`), Palomar's `check-lean-sources.py` requires (1) a leading `module` header on every `.lean` file, (2) a hard **`≤ 10,000`-line** cap per `.lean` file (`≤ 1,000` lines and `≤ 100 KiB` for `Challenge.lean`), and (3) strict Lean 4.36 `module` visibility (no `private` definitions, structures, or lemmas referenced in `public` theorem types or `public` definitions).
- **Current repository status (`scripts/proposals/check.py`):** This repository presently uses standard (non-`module`) Lean files, and `scripts/proposals/check.py` currently parses plain `import` headers only. Do **not** add `module` headers to solve PRs unless the repository explicitly enables `module` support in `/formal` and the verifier.
- **Why adopting `module` early pays off (if/when opted in):**
  - **No retroactive conversion tax:** Migrating a large multi-hundred-file corpus to `module` after the fact changes the `.olean` ABI (forcing a full cold rebuild of the entire dependency tree) and surfaces latent visibility bugs (`private` helpers referenced in public signatures/defs, `private structure` field-notation issues, and separate matcher auxiliaries across `public`/`private` boundaries).
  - **Tighter `public import` cones and faster incremental builds:** In `module` mode, use `public import` strictly for types and definitions appearing in public signatures, and plain (private) `import` for proof-only tactics, helper lemmas, and large reflection tables. That prevents proof dependencies from leaking into downstream environments or RAM, and ensures private proof-body edits do not invalidate downstream `.olean`s.
- **Zero-cost habits today (even without `module` headers):**
  - Keep cohesive files well under Palomar's `10,000`-line ceiling (consistent with Section 2's mathematical organization—avoiding both `< 50 LOC` stub sprawl and monolithic `> 10,000 LOC` certificate dumps).
  - Do not reference `private` definitions, structures, or helper lemmas from public signatures or `def` bodies.
  - Separate lightweight interface modules from heavy proof/reflection modules so minimal `public import` vs. private `import` cones remain natural if exported to Palomar later.

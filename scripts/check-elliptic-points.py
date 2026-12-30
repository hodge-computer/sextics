#!/usr/bin/env python3
"""Check the moving-point and divisor-support proofs in a fresh build directory.

Run after preparing the pinned Mathlib dependencies. With --fresh, also replay
the four imports together with their library dependencies in an empty Lean kernel.
"""

from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import argparse
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1] / "formal/lean"
PACKAGE = "HodgeComputer.Constructions.EllipticPoints"
SOURCES = Path(*PACKAGE.split("."))
MODULES = {}
AUDIT = [
    "moving_point_criterion", "Skew.theoremA", "Skew.skew_criterion",
    "Skew.theoremsBC", "Skew.point_traces", "Skew.corollary6",
    "Smooth.mismatch", "Smooth.smooth", "Smooth.equation", "Smooth.equation_printed",
    "Residue.chart", "Residue.ambient", "Residue.on_cover", "Pencil.specialization",
    "ExampleCurve.one_point", "ExampleCurve.indispensable",
    "BoundedLift.lift", "supported_trace", "finite_bounds",
    "Forms.Chart.exact_iff", "Forms.spread", "Forms.generic_class_iff_away", "Forms.affine_natural",
    "Skew.generic_support", "Affine.degree_six", "Affine.embed_injective", "Affine.regular_primitive",
    "Projective.prime_I", "Projective.toChart_injective", "Projective.toChart_surjective",
    "Projective.refine_open", "Projective.gradient_prime", "Projective.atlasOpen_cover",
    "Projective.edge_diff", "Projective.triangle", "Projective.pull_residue_form",
    "Projective.pull_residue", "Projective.algebraic_criterion", "Projective.supported_residue",
    "Skew.equation_iff_support", "Skew.support_iff_moving", "Skew.support_criterion",
    "Forms.supported_iff", "Projective.divisorSupport_iff_lift", "Projective.support_iff_chart",
    "Projective.divisor_support", "Interior.logRes_eq", "Interior.logRes_independent",
    "Interior.logRes_unique", "Interior.d_onComplement", "Interior.logRes_d", "Projective.reduce_pole",
    "Projective.same_ambient_class", "Projective.ambient_reduction", "Projective.reduced_log",
    "Projective.overlap_log", "Projective.reduced_residue", "Projective.overlap_residue",
    "Projective.contracted_vertex", "Projective.contracted_edge", "Projective.unique_poincare_residue",
    "Projective.poincare_criterion", "Projective.Chart.wedge_J", "Projective.Chart.page_two",
    "Projective.Chart.page_two_residue", "Projective.chart_vertex",
    "Projective.Section.localEqn_regular", "Projective.Section.localEqn_glue",
    "Projective.Section.localEqn_open", "Projective.Section.divisor_complement",
    "Projective.EffectiveCartier.nonempty", "Projective.cartier_iff", "Projective.cartier_criterion",
    "Projective.cartier_lift", "Skew.equation_iff_cartier", "Skew.cartier_iff_moving",
    "Affine.chart_etale", "Affine.away_smooth", "Affine.away_finite_type", "Projective.patch_smooth",
    "Projective.smooth_X", "Projective.smooth_section", "Projective.finite_type_section",
    "Singular.pull_comp", "Singular.zero_iff_on_image", "Analytic.openEmbedding",
    "Analytic.AffPt.continuous_of_generators", "Projective.complexOpen_nonempty",
    "Projective.pointOf_continuous", "Projective.realize_bijective", "Projective.realize_open",
    "Projective.realize_continuous", "Projective.openPoints_embedding", "Projective.openPoints_range",
    "Projective.betti_iff_polynomial", "Projective.betti_principal",
    "Projective.affine_betti_criterion", "Projective.primitive_of_betti_support",
    "Projective.ComparisonOnSections.criterion", "Projective.betti_restriction",
    "Projective.compare_cartier", "Projective.betti_criterion", "Projective.betti_criterion_scaled",
    "Projective.betti_via_chart", "Projective.betti_gives_primitive", "Skew.equation_iff_betti",
    "Skew.betti_iff_moving",
    "Change.Skew.marking_degree", "moving_iff_traces", "quartic_twist_iff",
    "Orbits.bounded_identity", "Infinity.corrected_supported", "Expansion.full_degree_residue",

    "Projective.Reflection.fixed_F", "Projective.Reflection.neg_P",
    "Projective.Reflection.neg_omega", "Projective.Reflection.numerator_omega",
    "Projective.Reflection.vertex_fixed", "Projective.Reflection.edge_fixed",
    "Projective.Reflection.involution", "Projective.Reflection.overBase",
    "Projective.Reflection.stable_atlas", "Projective.Reflection.pull_frame",
    "Projective.Reflection.fixed_residue", "Projective.Reflection.signedLine_center",
    "Projective.Reflection.reflection_twice", "Projective.Reflection.betti_fixed",
    "Poincare.Log.diff", "Poincare.Log.unique", "Poincare.Patch.split_numerator",
    "Poincare.Patch.lower", "Poincare.Patch.reduce_closed", "Poincare.Patch.reduce_primitive",
    "Poincare.Patch.residue_exact", "Poincare.Patch.Graph.unique", "Poincare.Patch.total",
    "Poincare.Patch.residue_log", "Poincare.Patch.residue_regular", "Poincare.localized_injective",
    "Projective.Chart.Ambient.ker_cut", "Projective.Chart.Ambient.cut_surjective",
    "Projective.Chart.Ambient.normalD_f", "Projective.Chart.Ambient.same_class",
    "Projective.Chart.Ambient.presentation", "Projective.Chart.Ambient.residue_of_original",
    "Projective.restrict_residue", "Projective.ambient_criterion",
    "Projective.cartier_of_extraction", "Projective.singular_of_residue",
    "Projective.betti_residue_restriction", "Projective.singular_via_residue",
    "CyclicCover.recover", "Explicit.divergence", "Explicit.primitive_generic",
    "Explicit.regular_diff", "Explicit.homogeneous", "Explicit.chart_eval", "Explicit.open_eq",
    "Explicit.support", "Explicit.lift", "Explicit.betti_polynomial", "Explicit.explicit_criterion",
    "Explicit.explicit_betti_criterion", "Explicit.Allowed.differentiate", "Explicit.trace_allowed",
    "Explicit.pair_from_twists", "Explicit.normalized_twists", "Explicit.pair_of_primitive",
    "Explicit.primitive_iff", "Explicit.same_complement", "Explicit.fixed_divisor_criterion",
    "Explicit.fixed_lift_criterion", "Explicit.fixed_betti_criterion",
    "Explicit.fixed_polynomial_criterion",

    "PageTwo.moving", "PageTwo.algebraic", "PageTwo.singular", "PageTwo.fixed",

    "Explicit.Cyclic.rotate_product", "Explicit.Cyclic.multiple", "Explicit.Cyclic.degree_bound",
    "Explicit.Cyclic.eval_norm", "Explicit.Cyclic.norm_ne", "Explicit.Cyclic.smaller",
    "Explicit.Cyclic.cofinal", "Explicit.Cyclic.cofinal_algebraic",
    "Explicit.Cyclic.cofinal_singular", "Explicit.Cyclic.recover_section",
    "Explicit.Cyclic.recover_section_betti", "Explicit.Cyclic.recover_cartier",
    "Singular.kernel_iff_representative", "Singular.extend_cochain", "Singular.support_iff",
    "Explicit.cocycle_support", "Explicit.fixed_cocycle", "Explicit.cocycle_criterion",
    "Projective.AmbientSpace.cover_one", "Projective.AmbientSpace.injective",
    "Projective.AmbientSpace.global_unique", "Projective.AmbientSpace.global_closed",
    "Projective.AmbientSpace.global_pull", "Projective.AmbientSpace.class_pull",
    "Projective.AmbientSpace.cut_image", "Projective.AmbientSpace.closed",
    "Projective.AmbientSpace.disjoint_complement", "Projective.AmbientSpace.cut_over",
    "Projective.AmbientSpace.open_map", "Projective.AmbientSpace.chart_image",
    "Projective.AmbientSpace.restrict_complement", "Projective.AmbientSpace.point_eq",
    "Projective.AmbientSpace.Frame.injective", "Projective.AmbientSpace.Frame.surjective",
    "Projective.AmbientSpace.Frame.chart_range",
    "Projective.AmbientSpace.Frame.complement_pullback",
    "Projective.AmbientSpace.Frame.cut_pullback", "Projective.AmbientSpace.residue_compatibility",
    "Projective.AmbientSpace.generic_compatibility", "Projective.AmbientSpace.ambient_zero",
    "Projective.AmbientSpace.extension_iff", "Projective.AmbientSpace.criterion_of_generic",
    "Projective.AmbientSpace.criterion", "Projective.Coniveau.kernel",
    "Projective.Coniveau.same_generic", "Projective.Coniveau.generic_residue",
    "Projective.Coniveau.mem_iff", "Projective.Coniveau.independent",
    "Projective.Coniveau.modulo_support", "PageTwo.simplices", "PageTwo.degree",
    "PageTwo.extension",

    "Poincare.ResidueLaw.reduce_total", "Poincare.ResidueLaw.total_diff",
    "Poincare.ResidueLaw.exact_total", "Poincare.ResidueLaw.well_defined",
    "Poincare.ResidueLaw.exists_image", "Poincare.ResidueLaw.residue_of_total",
    "Poincare.Patch.regular_function", "Poincare.Patch.log_function", "Poincare.Log.change",
    "Poincare.Patch.Coeff.change", "Poincare.RingAtlas.dv_square",
    "Poincare.RingAtlas.scheme_bicomp", "Poincare.AtlasLaw.face_sum",
    "Poincare.AtlasLaw.changed_total", "Poincare.AtlasLaw.global_of_correction",
    "Poincare.RingAtlas.proj_residue", "Poincare.Patch.residue_natural",
    "Poincare.AtlasLaw.vertex_image", "Poincare.Vertex.ev_inverse", "Poincare.Vertex.affine_pull",
    "Poincare.AtlasLaw.affine_natural", "Projective.Pole.partial_ne", "Projective.Pole.normalD_f",
    "Projective.Pole.resA_comp", "Projective.Pole.resB_comp", "Projective.Pole.cut_square",
    "Projective.Pole.resB_fromO", "Projective.Pole.vertex_log", "Projective.Pole.edge_log",
    "Projective.Pole.res_correction", "Projective.Pole.vertex_law", "Projective.Pole.edge_law",
    "Projective.AmbientSpace.pole_image", "Projective.AmbientSpace.support_pole",
    "Projective.AmbientSpace.Local.fromO", "Projective.AmbientSpace.Local.closed_square",
    "Projective.AmbientSpace.chart_computation", "Projective.AmbientSpace.restriction",
    "Projective.AmbientSpace.resX_chart", "Projective.AmbientSpace.resX_generic",
    "Projective.AmbientSpace.support_iff_generic", "PageTwo.computed", "PageTwo.criterion",
    "PageTwo.comparison_independent",
]

# Inspect private and generated declarations as well as the named results.
CHECK_ALL = r"""
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  for name in env.header.moduleNames, m in env.header.moduleData do
    if [`HodgeComputer, `HodgeTestbed].any (·.isPrefixOf name) then
      n := n + 1
      for c in m.constants do
        count := count + 1
        if c.isTheorem then proofs := proofs + 1
        for ax in ← collectAxioms c.name do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "{c.name} depends on {ax}"
  logInfo m!"Checked {count} declarations including {proofs} theorems across {n} local modules."

#print EllipticPoints.Projective.equation
#print EllipticPoints.Projective.F
#print EllipticPoints.Projective.numerator
#print EllipticPoints.CyclicCover.Skew.G
#print EllipticPoints.PageTwo.equationOne
#print EllipticPoints.PageTwo.equationTwo
#print EllipticPoints.PageTwo.R
#print EllipticPoints.Projective.AmbientSpace.resX
#print EllipticPoints.Projective.AmbientSpace.complementClass
#check EllipticPoints.Projective.AmbientSpace.pole_image
#check EllipticPoints.Projective.AmbientSpace.resX_chart
#check EllipticPoints.Projective.AmbientSpace.support_iff_generic
#print EllipticPoints.Analytic.DeRhamComparison
#check EllipticPoints.Projective.AmbientSpace.generic_compatibility
#check EllipticPoints.PageTwo.algebraic
#check EllipticPoints.PageTwo.singular
#check EllipticPoints.PageTwo.fixed
#check EllipticPoints.PageTwo.degree
#check EllipticPoints.PageTwo.extension
#check EllipticPoints.PageTwo.simplices
"""

TRACE = r"""
/-! Inspect the references in the types and bodies of the declarations reachable
from page 2. Imported library code cannot refer back to the local modules. -/

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for root in #[`EllipticPoints.PageTwo.algebraic, `EllipticPoints.PageTwo.singular,
        `EllipticPoints.PageTwo.computed, `EllipticPoints.PageTwo.fixed,
        `EllipticPoints.PageTwo.degree, `EllipticPoints.PageTwo.extension,
        `EllipticPoints.PageTwo.simplices] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut mods : NameSet := {}
    let mut n : Nat := 0
    let mut m : Nat := 0
    let mut proofs : Nat := 0
    let mut analytics : Nat := 0
    while !todo.isEmpty do
      let k :: rest := todo | break
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      let some i := env.getModuleIdxFor? k | continue
      let md := env.header.moduleNames[i.toNat]!
      unless [`HodgeComputer, `HodgeTestbed].any (·.isPrefixOf md) do continue
      unless mods.contains md do
        mods := mods.insert md
        m := m + 1
      n := n + 1
      if [`EllipticPoints.Analytic, `EllipticPoints.Singular].any (·.isPrefixOf k) then
        analytics := analytics + 1
      let some ci := env.find? k | throwError "missing declaration {k}"
      if ci.isTheorem then proofs := proofs + 1
      for dep in ci.getUsedConstantsAsSet do
        if !seen.contains dep then todo := dep :: todo
    if m == 0 then throwError "no local dependencies for {root}"
    let betti := #[`EllipticPoints.PageTwo.singular, `EllipticPoints.PageTwo.simplices].contains root
    if betti != seen.contains `EllipticPoints.Analytic.DeRhamComparison then
      throwError "unexpected comparison dependency for {root}"
    if !betti && analytics != 0 then
      throwError "unexpected reference to the analytic or singular namespaces for {root}"
    if #[`EllipticPoints.PageTwo.algebraic, `EllipticPoints.PageTwo.singular].contains root then
      for dep in #[`EllipticPoints.Projective.AmbientSpace.resX_chart,
          `EllipticPoints.Projective.Chart.Ambient.residue_of_original,
          `EllipticPoints.Projective.Coniveau.kernel, `EllipticPoints.Projective.cartier_iff,
          `EllipticPoints.Forms.spread, `EllipticPoints.Skew.generic_support,
          `EllipticPoints.Skew.theoremA] do
        unless seen.contains dep do throwError "{root} did not use {dep}"
    logInfo m!"{root}"
    logInfo m!"  {n} local declarations including {proofs} theorems in {m} modules"
    logInfo m!"  {analytics} declarations in EllipticPoints.Analytic or EllipticPoints.Singular"
    logInfo m!"  References DeRhamComparison directly or transitively = {betti}"
    logInfo "  Selected dependencies"
    for dep in #[`EllipticPoints.Analytic.DeRhamComparison, `EllipticPoints.Projective.compare_cartier,
        `EllipticPoints.PageTwo.criterion, `EllipticPoints.PageTwo.moving,
        `EllipticPoints.Projective.AmbientSpace.resX, `EllipticPoints.Projective.AmbientSpace.complementClass,
        `EllipticPoints.Projective.AmbientSpace.pole_image, `EllipticPoints.Projective.AmbientSpace.resX_chart,
        `EllipticPoints.Projective.AmbientSpace.support_iff_generic, `EllipticPoints.Projective.Coniveau.kernel,
        `EllipticPoints.Projective.cartier_iff, `EllipticPoints.Forms.spread,
        `EllipticPoints.Skew.generic_support, `EllipticPoints.Skew.theoremA,
        `EllipticPoints.Poincare.ResidueLaw.well_defined, `EllipticPoints.Projective.Chart.Ambient.residue_of_original,
        `EllipticPoints.Projective.Chart.page_two_residue, `EllipticPoints.Projective.reduce_pole,
        `EllipticPoints.Projective.smooth_X, `EllipticPoints.Projective.pointsHomeo,
        `EllipticPoints.Explicit.fixed_divisor_criterion, `EllipticPoints.Explicit.Cyclic.recover_section] do
      if seen.contains dep then logInfo m!"    {dep}"
"""


def visit(name):
    if name in MODULES:
        return
    source = Path(*name.split(".")).with_suffix(".lean").read_text()
    deps = re.findall(r"^import ((?:HodgeComputer|HodgeTestbed)\.[\w.]+)", source, re.M)
    MODULES[name] = deps
    for dep in deps:
        visit(dep)


def run(*args, **opts):
    result = subprocess.run(args, capture_output=True, text=True, **opts)
    output = result.stdout + result.stderr
    if result.returncode or "warning:" in output or "error:" in output:
        raise RuntimeError(f"{' '.join(map(str, args))}\n{output}")
    return output


def verify(directory, fresh):
    for file in sorted(SOURCES.glob("*.lean")):
        visit(f"{PACKAGE}.{file.stem}")
    if not MODULES:
        raise RuntimeError("No proof modules found")
    # Use only pinned dependency artifacts, excluding any existing local proof objects.
    original = os.environ.get("ELLIPTIC_DEPS") or subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    old = (ROOT / ".lake/build/lib/lean").resolve()
    deps = [p for p in original.split(os.pathsep) if p and Path(p).resolve() != old]
    for p in deps:
        for ns in ("HodgeComputer", "HodgeTestbed"):
            if (Path(p) / ns).is_dir():
                raise RuntimeError(f"Unexpected local proof directory {p}/{ns} on the dependency path")
    if len(AUDIT) != len(set(AUDIT)):
        raise RuntimeError("Duplicate named results in the audit")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(directory), *deps])
    print(run("lean", "--version").strip(), flush=True)
    order = list(TopologicalSorter(MODULES).static_order())

    def compile_module(name):
        start = monotonic()
        stem = Path(*name.split("."))
        obj = (directory / stem).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run("lean", "-j2", "-DmaxHeartbeats=0", "-DmaxRecDepth=0", "-o", obj,
            stem.with_suffix(".lean"))
        print(f"Compiled {name} ({monotonic()-start:.1f}s, {obj.stat().st_size/2**20:.2f} MiB)",
              flush=True)

    def replay(name):
        start = monotonic()
        report = run("leanchecker", "--verbose", name)
        if f"replaying {name}" not in report:
            raise RuntimeError(f"No replay for {name}\n{report}")
        print(f"Replayed {name} ({monotonic()-start:.1f}s)", flush=True)

    targets = sorted(set(MODULES) - {dep for deps in MODULES.values() for dep in deps})
    imports = "".join(f"import {m}\n" for m in targets)
    with ThreadPoolExecutor(max_workers=3) as pool:
        plan = TopologicalSorter(MODULES)
        plan.prepare()
        while plan.is_active():
            ready = plan.get_ready()
            list(pool.map(compile_module, ready))
            plan.done(*ready)
    with ThreadPoolExecutor(max_workers=4 if fresh else 3) as pool:
        if fresh:
            combined = pool.submit(replay_imports, directory, imports)
        list(pool.map(replay, order))
        if fresh:
            combined.result()

    audit = directory / "AxiomAudit.lean"
    audit.write_text(imports +
                     "".join(f"#print axioms EllipticPoints.{a}\n" for a in AUDIT) + CHECK_ALL + TRACE)
    output = run("lean", "-j2", audit)
    print(output, end="")
    if f"across {len(order)} local modules." not in output:
        raise RuntimeError("The declaration audit did not cover the full local import graph")
    for name in AUDIT:
        match = re.search(rf"'EllipticPoints\.{re.escape(name)}' depends on axioms: \[([^]]*)\]", output)
        if not match or {a.strip() for a in match.group(1).split(",")} - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(f"Axiom audit failed for {name}")
    if output.count("References DeRhamComparison directly or transitively = ") != 7:
        raise RuntimeError("Incomplete proof dependency report")
    print(check_chart(directory), end="")
    print(f"Verified {len(order)} modules and audited {len(AUDIT)} named results.")


def check_chart(scratch):
    """Compile the single Lean example embedded in the divisor-support guide."""
    doc = (SOURCES / "DIVISOR_SUPPORT.md").read_text()
    (example,) = re.findall(r"^```lean\n(.*?)^```$", doc, re.S | re.M)
    name = "PrintedChart"
    source = scratch / (name + ".lean")
    source.write_text(example)
    log = run("lean", "-j2", "-R", scratch, "-o", source.with_suffix(".olean"), source)
    if "'printed_chart_failure' depends on axioms: [propext, Classical.choice, Quot.sound]" not in log:
        raise RuntimeError("Unexpected axiom report for the printed chart test")
    replay = run("leanchecker", "--verbose", name)
    if f"replaying {name}" not in replay:
        raise RuntimeError("Missing replay of the printed chart test")
    return log + replay + "The printed chart test passed.\n"


def replay_imports(folder, imports):
    name = "DivisorSupportAll"
    source = folder / (name + ".lean")
    source.write_text(imports)
    print("Lean kernel replay starting from an empty environment", flush=True)
    print(run("lean", "--version").strip(), flush=True)
    print(f"{len(MODULES)} local modules and their library dependencies", flush=True)
    print(source.read_text(), end="", flush=True)
    run("lean", "-j2", "-R", folder, "-o", source.with_suffix(".olean"), source)
    print(f"leanchecker --fresh --verbose {name}", flush=True)
    start = monotonic()
    log = run("leanchecker", "--fresh", "--verbose", name)
    print(log, end="", flush=True)
    if f"replaying {name} with --fresh" not in log:
        raise RuntimeError("Missing fresh replay confirmation")
    print(f"Fresh kernel replay passed in {monotonic()-start:.1f} seconds.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="also replay all imported libraries")
    args = parser.parse_args()
    os.chdir(ROOT)
    with TemporaryDirectory(prefix="elliptic-verification-") as scratch:
        verify(Path(scratch), args.fresh)

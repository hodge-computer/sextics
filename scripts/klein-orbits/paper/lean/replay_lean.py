"""Replay the Klein proof and audit its theorem against the generated protected target."""

import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
from tempfile import TemporaryDirectory

import yaml


here = Path(__file__).resolve().parent
modules = {
    "KleinMatrix": ["cliff_square", "trace_five", "trace_adjust", "trace_upper",
                    "odd_derivative", "path_quad"],
    "KleinKoszul": ["wedge_step", "determinant_ne", "boundary_matrix"],
    "KleinHomotopy": ["det_variation", "current_tangent", "integrate_derivative",
                      "exists_current", "select_coefficient", "spatial_current", "divide_tangent"],
    "KleinTrace": ["quotient_trace", "value_change_basis", "expand_square", "value_restrict"],
    "KleinDepth": ["kernel_injective", "kernel_regular", "free_of_parameters"],
    "KleinExact": ["basis_independent", "free_kernel", "value_exact"],
    "KleinLattice": ["free_value", "cover_surjective", "cover_commutes", "trace_regular"],
    "KleinRestriction": ["multiplication_rule", "restriction", "restricted_regular"],
    "KleinPole": ["clear_nilpotents", "clear_regular", "no_simple_pole", "generic_injective",
                  "obstruct"],
    "KleinParameters": ["mem_variables", "variables_regular", "chart_variables", "parameters"],
    "KleinLocalCalculus": ["extend_map", "intertwine", "tower"],
    "KleinChart": ["away", "regular"],
    "KleinCoordinate": ["scalar_has", "reduce_scalar", "obstruct_coordinate"],
    "KleinBlock": ["rep_monomial", "rep_base", "lift_rule"],
    "KleinFiber": ["coord_monomial", "trace_action", "trace_coordinate"],
    "KleinDirections": ["vertical_C", "vertical_X", "vertical_smul", "vertical_map_zero",
                        "five_commute"],
    "KleinEuler": ["chart_reduction", "on_scalar", "on_space", "fixed_space"],
    "KleinAtInfinity": ["rule", "regular_restriction", "no_residue"],
    "KleinNonexact": ["transcendental", "value_scale", "finite_over_line", "logarithmic",
                      "reciprocal", "trace_nonexact"],
    "KleinProjection": ["project_mul", "project_partial", "project_vertical", "project_coord",
                        "reconstruct", "exists_coordinate"],
    "KleinSeparation": ["value_cliff", "local_quotient", "project_trace", "separate"],
    "KleinTransfer": ["commute", "transfer_derivative", "transfer_vertical"],
    "KleinMovement": ["map_jac", "inverse_pair", "descend"],
    "KleinRelation": ["dx_extended", "current", "relation"],
    "KleinDimension": ["add_kernel", "drop_one", "drop_two", "four"],
    "KleinBezout": ["intermediate_prime", "bezout"],
    "KleinGrade": ["Pure.mul", "Pure.partialD", "Pure.vertical", "Pure.project", "Pure.cut_mul"],
    "KleinPresentation": ["Shape.determinant", "graded_boundary", "gradient_map", "survives",
                          "seed"],
    "KleinLabels": ["count_octic", "count_quartic_odd", "count_quartic_even", "count_quadric_odd",
                    "count_quadric_even", "count_sextic_even", "dimension"],
    "KleinRank": ["count_axis", "count_edge", "kernel_dim", "boundary_dim", "boundary_range",
                  "motion"],
    "KleinSample": ["reduction", "sample_contains", "onto"],
    "KleinSpecializes": ["Test.det", "Test.surjective", "Test.injective"],
    "KleinGeneric": ["at_forms", "tangent_rel", "onto"],
    "KleinCoprime": ["distinct", "no_relation", "generic"],
    "KleinNormal": ["fermat_partial", "change_step", "word_reduced", "independent",
                    "homogeneous_preimage", "bijective"],
    "KleinRegular": ["mem_powers", "powers_regular", "regular", "high", "radical"],
    "KleinSlice": ["coordinates", "choose_axis", "slice"],
    "KleinDifferential": ["drop", "constant", "chain", "independent", "along_X", "free"],
    "KleinFamily": ["at_zero", "equation", "family_map", "vertical_coeff", "base_deriv", "fiber"],
    "KleinSeed": ["dimension", "finite_type", "over_base", "fixed", "reg", "origin", "moving",
                  "first_relation"],
    "KleinTwist": ["commute", "rise_ne", "op_symb", "Exact.apply", "exact_iff", "lower",
                   "param_dx", "param_letter", "seed_exact"],
    "KleinFrame": ["levels", "reduced", "amplitude_step", "hit_step", "reduce_lower"],
    "KleinExpansion": ["cramer_at", "expand"],
    "KleinRepresent": ["realize_single", "highest_single", "Rep.add", "Rep.scale", "Rep.change",
                       "rep_sum"],
    "KleinReduction": ["small", "high", "word_reduce", "reduce"],
    "KleinKernel": ["clear", "nonzero", "polynomial_witness", "of_full", "all_poles", "numerator"],
    "KleinJets": ["oct_deriv", "step", "transport_exact", "both", "moments_mem"],
    "KleinValue": ["detects", "shortest", "leading", "exists_value", "ne_bot"],
    "KleinGraph": ["above", "below", "direction", "connected", "code_inj"],
    "KleinPivots": ["pivot_exists", "factor_of_missing", "dual_of_missing", "full"],
    "KleinPrimes": ["factor", "seven", "one"],
    "KleinShifts": ["progression", "crossing", "forward", "backward", "live_iff", "up", "down"],
    "KleinPropagation": ["survives", "support", "isolate", "move", "across", "propagate"],
    "KleinGoodPrime": ["sum_good", "allowed", "Allowed.partial", "exhausted"],
    "KleinIterate": ["commute", "diff_pow", "shift_pow", "compute", "iterate"],
    "KleinUniversal": ["paired", "orthogonal", "full", "divergence"],
    "KleinLine": ["At.unique", "commute", "regularize", "At.spatial", "At.parameter",
                  "At.twisted", "At.twisted_time"],
    "KleinRemoval": ["lower", "remove", "specialize"],
    "KleinCleared": ["evaluate", "universal_map", "bridge", "exists_cleared"],
    "KleinPencil": ["avoid", "center", "start", "finish", "spatial", "rule", "value"],
    "KleinOctic": ["along_line", "one_monomial", "all", "divergence", "first"],
    "KleinLegal": ["away_iff", "mixed", "regular", "common", "clear_normal", "clear_div",
                   "certificate"],
    "KleinPullback": ["chain", "square_density", "transform", "factor", "row", "normal",
                      "normal_pull"],
    "KleinLift": ["coord_regular", "finish", "transport", "certificate", "inverse_regular",
                  "density_regular", "of_chart"],
    "KleinRadix": ["times_eval", "power_eval", "reduce_eval", "digits_zero", "test_zero"],
    "KleinTangent": ["scale", "zero", "diff_eval"],
    "KleinGrid": ["grid_check", "check_zero", "on_grid"],
    "KleinAngular": ["rank_check", "square_check"],
    "KleinEnergy": ["energy_grade", "energy_bound", "energy_check", "identity"],
    "KleinMinor": ["det_eval", "degree", "minor_check", "cofactor"],
    "KleinRadial": ["rank", "cross_square", "energy", "acts", "determinant"],
    "KleinPencilJac": ["det_change", "cross", "column", "transform"],
    "KleinDiscriminant": ["factors", "angular_det", "square"],
    "KleinBranch": ["maps", "constant", "numeral", "parity"],
    "KleinBranchValue": ["r_base", "d_base", "p_base", "b_base", "e_base"],
    "KleinMatch": ["affine", "parameter", "pairing", "d_eval", "p_eval", "e_eval", "rank_formula",
                   "branch"],
    "KleinVanish": ["not_one", "Vanish.mul", "unit_outside", "inverse", "Vanish.deriv", "eval_mem",
                    "scalar", "outside"],
    "KleinEmbedding": ["regular_lift", "fixed", "partial_rule"],
    "KleinTower": ["acts", "ground", "tangent", "regular", "along", "embed"],
    "KleinCriterion": ["nonzero", "of_branch", "certificate"],
    "KleinPlane": ["degree_bound", "unit_lifts", "prime_of_section", "section_irreducible",
                   "plane_eq", "prime"],
    "KleinInput": ["sextic", "source", "homogeneous", "degree_F", "degree_A", "prime_F",
                   "map_form"],
    "KleinPoint": ["plug_eval", "check", "on_cone", "normal", "evaluate_L", "evaluate_c",
                   "evaluate_m", "evaluate_omega"],
    "KleinOpen": ["root", "inc_at", "derivative", "avoids", "transverse", "factors", "acts",
                  "input_root", "unit", "pencil_unit", "cross_ne", "m_unit", "omega_unit"],
    "KleinCertificate": ["chart_regular", "jacobian", "on_open"],
}

supplement = {
    "KleinOrder": ["top_mul", "Bound.mul", "Finite.exists_degree", "Degree.mul",
                   "Degree.le_of_dvd", "Degree.vanish"],
    "KleinDivision": ["step", "remainder", "minimal", "eliminate", "simultaneous"],
    "KleinAxis": ["finite", "parameter", "degree", "component", "fixed_component"],
    "KleinCut": ["factor_component", "congruent", "cut"],
    "KleinDefect": ["scale", "change", "carry", "bound", "vanish"],
    "KleinRadialCorrection": ["radial_div", "homogeneous", "corrected", "fixed"],
    "KleinStrictData": [],
    "KleinStrict": ["strengthen", "of_certificate", "legal", "verify", "value", "solution",
                    "strict_complex"],
    "KleinCoeffMap": ["trans", "direction", "div", "System.push", "pull", "solution"],
    "KleinSpecializeCoefficients": ["represent", "choose_ring", "descend"],
    "KleinMultiple": ["axis_extend", "iter_extend", "part_extend", "fixed_multiple",
                      "homogeneous_multiple"],
    "KleinRationalProjection": ["project_extend", "project_direction", "project_div",
                               "project_homogeneous", "descend"],
    "KleinRational": ["eval_args", "eval_form", "sextic_eq", "source_eq", "solution", "unit",
                      "legal", "verify", "strict_rational"],
    "KleinSign": ["twice", "twice_act", "derivative", "normal", "div", "divnum", "fixed",
                  "homogeneous"],
    "KleinAverage": ["sign", "normal", "div", "parity", "symmetrize"],
    "KleinParity": ["extend_flip", "flip_F", "flip_A", "even_denominator"],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    checkout = here.parent.parent.parent.parent
    parser.add_argument("--project", type=Path, default=checkout / "formal" / "lean",
                        help="directory with the pinned Hodge Computer lakefile.toml")
    parser.add_argument("--strict", action="store_true",
                        help="Also replay the stronger theorems in the strict supplement")
    args = parser.parse_args()
    project = args.project.resolve()
    toolchain = project / "lean-toolchain"
    if not toolchain.exists() or toolchain.read_text().strip() != "leanprover/lean4:v4.36.0":
        raise SystemExit("Point --project at formal/lean of the PR checkout (Lean v4.36.0).")

    def lake(*args):
        return subprocess.check_output(["lake", *args], text=True, cwd=project).strip()

    # Regenerate the target with the same translator used by the solve checker.
    root = project.parent.parent
    if not (root / "scripts/proposals/check.py").is_file():
        root = checkout
    proposals = root / "scripts/proposals"
    record = root / "data/klein-conjugate-invariant/instance.rec"
    target_source = runpy.run_path(str(proposals / "check.py"))["target_source"]
    target = target_source(yaml.safe_load(record.read_text()))
    checked = (
        "import HodgeTarget\nimport KleinCertificate\n"
        "theorem HodgeSubmission.checked : HodgeComputer.HasCertificate "
        "(n := HodgeSubmission.n) HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A "
        ":= Submission.certificate\n"
    )
    sources = {"HodgeTarget": target}
    sources.update({name: (here / (name + ".lean")).read_text() for name in modules})
    results = modules.copy()
    if args.strict:
        overlap = modules.keys() & supplement.keys()
        if overlap:
            raise SystemExit(f"Duplicate proof module names in strict supplement: {sorted(overlap)}")
        sources.update({name: (here / "strict" / (name + ".lean")).read_text()
                        for name in supplement})
        results.update(supplement)
    sources["HodgeChecked"] = checked
    imports = {m for source in sources.values()
               for m in re.findall(r"^import ([\w.]+)$", source, re.M) if m not in sources}
    print("Building imported modules in the pinned project.", flush=True)
    subprocess.run(["lake", "build", *sorted(imports)], cwd=project, check=True)
    lean_bin = Path(lake("env", "lean", "--print-prefix")) / "bin"
    paths = lake("env", "printenv", "LEAN_PATH").split(os.pathsep)
    with TemporaryDirectory(prefix="klein-lean-") as work:
        tmp = Path(work)
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([work] + [str((project / p).resolve()) for p in paths])

        def run(cmd, *args):
            subprocess.run([lean_bin / cmd, *args], cwd=work, env=env, check=True)

        for name, source in sources.items():
            (tmp / (name + ".lean")).write_text(source)
            print("Compiling", name, flush=True)
            run("lean", "-DmaxHeartbeats=0", "-DmaxRecDepth=0", "-DwarningAsError=true",
                "-o", name + ".olean", name + ".lean")
            run("leanchecker", "--verbose", name)

        lines = ["import " + m for m in sources]
        names = [module + "." + thm for module, thms in results.items() for thm in thms]
        names += ["Submission.certificate", "HodgeSubmission.checked"]
        lines += ["#print axioms " + name for name in names]
        (tmp / "Audit.lean").write_text("\n".join(lines) + "\n")
        audit = subprocess.check_output([lean_bin / "lean", "Audit.lean"], cwd=work,
                                        env=env, text=True)
        print(audit, end="")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for name in names:
            match = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", audit)
            if match is None:
                if f"'{name}' does not depend on any axioms" not in audit:
                    raise SystemExit(f"Missing axiom report for {name}")
            elif not {a.strip() for a in match[1].split(",")} <= allowed:
                raise SystemExit(f"Unexpected axioms for {name}")
        report = json.loads(subprocess.check_output(
            [lean_bin / "lean", "--run", proposals / "Audit.lean"], cwd=work, env=env, text=True))
        if report["theorem"] != "HodgeSubmission.checked" or report["witnessChecked"]:
            raise SystemExit("Unexpected target audit")
        print(json.dumps(report, sort_keys=True))
        print(f"Checked {len(results)} proof modules and {len(names)} named results.")
    print("All listed lemmas passed compilation, kernel replay and the axiom check.")


if __name__ == "__main__":
    main()

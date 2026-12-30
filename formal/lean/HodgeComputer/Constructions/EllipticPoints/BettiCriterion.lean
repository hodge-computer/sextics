import HodgeComputer.Constructions.EllipticPoints.PointHomeomorphism
import HodgeComputer.Constructions.EllipticPoints.SmoothScheme
import HodgeComputer.Constructions.EllipticPoints.Grothendieck
import HodgeComputer.Constructions.EllipticPoints.ComparisonTransfer

/-!
# Page 2 in singular cohomology, relative to Grothendieck comparison

The external theorem applies to arbitrary smooth separated complex
schemes with finite affine covers. Every geometric hypothesis for the
fourfold and its opens is verified here. The topological residue is the
comparison image of the explicit global Čech residue.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham Analytic Singular

variable (C : DeRhamComparison)

def toBetti : Cohomology 4 →ₗ[ℂ] Betti :=
  (pull realization 4).comp (C.iso base covered smooth_X).toLinearMap

def bettiResidue : Betti := toBetti C residue

theorem realize_lines : realization.comp lines = ContinuousMap.id (Pt base) :=
  ContinuousMap.ext fun x => pointsHomeo.apply_symm_apply x

theorem pull_betti {Y : Scheme} {t : Y ⟶ Scalar} {i : Y ⟶ X}
    [IsOpenImmersion i] (hi : i ≫ base = t) (z : Cohomology 4) :
    pull (openPoints hi) 4 (toBetti C z) =
      pull (Analytic.map hi) 4 (C.iso base covered smooth_X z) := by
  change pull (lines.comp _) 4 (pull realization 4 _) = _
  rw [pull_comp,← pull_comp lines realization,realize_lines,pull_id]
  rfl

theorem betti_restriction {Y : Scheme} [Y.IsSeparated] {t : Y ⟶ Scalar} {i : Y ⟶ X}
    [IsOpenImmersion i] (hi : i ≫ base = t) (hY : Nonempty (FinAffineCover Y))
    (z : Cohomology 4) :
    bettiRes i.opensRange (toBetti C z) = 0 ↔ H_dR_pullback hi hY covered 4 z = 0 := by
  have ht : AlgebraicGeometry.Smooth t := by
    have : AlgebraicGeometry.Smooth base := smooth_X
    rw [← hi]
    infer_instance
  have he := (zero_iff_on_image (openPoints hi) (openPoints_embedding hi).isEmbedding
    (openPoints_range hi) 4 (toBetti C z)).symm
  rw [pull_betti C hi] at he
  exact he.trans (C.restriction hi hY covered ht smooth_X z)

theorem compare_cartier (D : EffectiveCartier) (z : Cohomology 4) :
    bettiRes D.complement (toBetti C z) = 0 ↔ D.restriction 4 z = 0 := by
  have h := betti_restriction C D.overBase D.covered z
  rw [Scheme.Opens.opensRange_ι] at h
  exact h

theorem compare_support (z : Cohomology 4) :
    BettiSupport (toBetti C z) ↔ CartierSupport z :=
  exists_congr fun D => compare_cartier C D z

/-- The only input here is the standard comparison theorem in degree four. -/
theorem betti_criterion : Solvable ↔ BettiSupport (bettiResidue C) :=
  cartier_criterion.trans (compare_support C residue).symm

theorem betti_criterion_scaled {k : ℂ} (hk : k ≠ 0) :
    Solvable ↔ BettiSupport (k • bettiResidue C) :=
  (betti_criterion C).trans (betti_scale _ hk).symm

end EllipticPoints.Projective

namespace EllipticPoints.Skew
open Polynomial IntermediateField CyclicCover.Skew Change.Skew Ambient Analytic
open Projective (BettiSupport bettiResidue betti_criterion)

theorem equation_iff_betti (C : DeRhamComparison) :
    (∃ u v : Base, 6/5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3) ↔
      BettiSupport (bettiResidue C) :=
  betti_criterion C

theorem betti_iff_moving (C : DeRhamComparison)
    (h q : Param[X]) (red : Pencil.Reduces P.toPoly h q)
    (r s α : K) (hr : aeval r (Pencil.Q P) = 0)
    (hs : s^2 = aeval r P.toPoly) (hα : α^3 = algebraMap Param K P.a) :
    BettiSupport (bettiResidue C) ↔
      OverMarking d (adjoin Param {r,s,α}) (aeval r (Pencil.R h q) / (α*s)) :=
  (equation_iff_betti C).symm.trans (theoremA h q red r s α hr hs hα)

end EllipticPoints.Skew

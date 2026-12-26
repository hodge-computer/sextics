import HodgeComputer.Constructions.EllipticPoints.AmbientClass
import HodgeComputer.Constructions.EllipticPoints.ComparisonCompatibility
import HodgeComputer.Constructions.EllipticPoints.ResidueExtraction

/-!
# The global residue and the cohomological residue of the actual pole

After restricting to w ≠ 0 in the a-chart, the global Čech class is
the residue of the ambient cohomology class. This identity works for
all cohomologous representatives, without a bound on the order of poles.
The final two results express the singular test using this identity.
-/

noncomputable section
namespace EllipticPoints.Projective
open HodgeComputer.CechDeRham Forms EllipticPoints.Affine Analytic Singular
open Chart.Ambient (res ambientClass residue_of_original)

variable (χ : ℂ) (hχ : χ^6 = -1)

theorem restrict_residue :
    H_dR_pullback (embedding_over χ hχ) (cover U) covered 4 residue =
      affineClass ℂ U 4 (res (ambientClass χ hχ)) := by
  rw [pull_residue,residue_of_original]

theorem ambient_criterion (R : Cohomology 4)
    (hR : H_dR_pullback (embedding_over χ hχ) (cover U) covered 4 R =
      affineClass ℂ U 4 (res (ambientClass χ hχ))) :
    Solvable ↔ CartierSupport R := by
  rw [residue_of_original] at hR
  exact (divisor_support χ hχ R hR).trans (cartier_iff R)

theorem cartier_of_extraction {R : Cech.ResidueSections base atlas} (h : Extracted R) :
    Solvable ↔ CartierSupport (R.cohomologyClass covered) := by
  obtain ⟨ζ,hζ⟩ := root_exists
  rw [extracted_unique h]
  exact ambient_criterion ζ hζ residue (restrict_residue ζ hζ)

/-- For any singular class R the comparison on the one affine chart
and its principal opens suffices. -/
theorem singular_of_residue (C : Analytic.AffineComparison) (R : Betti)
    (hR : pull (affinePoints (embedding_over χ hχ)) 4 R =
      C.compare U chart_smooth (res (ambientClass χ hχ))) :
    Solvable ↔ BettiSupport R := by
  rw [residue_of_original] at hR
  exact affine_betti_criterion C χ hχ R hR

theorem betti_residue_restriction (C : DeRhamComparison) :
    pull (affinePoints (embedding_over χ hχ)) 4 (bettiResidue C) =
      C.affine.compare U chart_smooth (res (ambientClass χ hχ)) := by
  rw [betti_chart,residue_of_original]

theorem singular_via_residue (C : DeRhamComparison) :
    Solvable ↔ BettiSupport (bettiResidue C) := by
  obtain ⟨ζ,hζ⟩ := root_exists
  exact singular_of_residue ζ hζ C.affine _ (betti_residue_restriction ζ hζ C)

end EllipticPoints.Projective

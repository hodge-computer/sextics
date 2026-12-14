import Proposal.GeometricFirstOrderCurveCharts
import Proposal.GeometricFirstOrderCurvePivotCover
import Proposal.GeometricFirstOrderCurveSeedFiber
import Proposal.GeometricSeedSectionNonempty

/-!
# A proper flat first-order curve with nonempty closed fiber

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## A proper flat first-order deformation of the original fixed-section curve

The finite regular-section choice, original matrix-pivot cover, actual
tensor quotient comparisons, and source descent provide a nonzero
complex section vector for which the original first-order curve is flat
and proper over the dual numbers. Its closed fiber is the existing
specialized projective curve for that very same vector.

All flatness and covering premises are discharged in this existence
statement. The isomorphism witness is not a nonemptiness assertion for
the curve. Nonempty curves, relative dimension one, integration over a
reduced parameter base, and the Abel--Jacobi comparison remain separate
obligations. This theorem does not assert residue vanishing.

Prepared for `fqlx` with OpenAI ChatGPT assistance, following Ben Diamond
and the geometric strategy credited in solution.md.
-/

noncomputable section

namespace CycleQ2FirstOrderFlatCurve

open CategoryTheory AlgebraicGeometry
open CycleQ2IncidencePolynomialJacobianBinding CycleQ2SpecializedProjectiveCurve
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts
  CycleQ2FirstOrderCurvePivotCover CycleQ2FirstOrderCurveSeedFiber

/-- A single original nonzero complex section gives an actual proper,
flat first-order curve with its unchanged specialized curve as closed fiber. -/
theorem exists_proper_flat_firstOrderCurve :
    ∃ t : Fin 3 → ℂ, t ≠ 0 ∧
      AlgebraicGeometry.Flat (firstOrderCurveToBase t) ∧
      IsProper (firstOrderCurveToBase t) ∧
      Nonempty (specializedCurve (seedPoint (57 : ℂ) Complex.I) t ≅
        FirstOrderCurveSeedFiber t) := by
  obtain ⟨t, ht, hflat⟩ := exists_nonzero_firstOrderCurveCharts_flat
  exact ⟨t, ht, firstOrderCurveToBase_flat_of_affineCharts t hflat,
    firstOrderCurveToBase_proper t, ⟨firstOrderCurveSeedFiberIso t⟩⟩

end CycleQ2FirstOrderFlatCurve

end

/-!
## The same proper flat first-order curve has a nonempty original closed fiber

The nonemptiness theorem applies to every original section vector, hence
in particular to the vector already chosen for the first-order flatness
construction. The existing seed-fiber isomorphism transports an actual
point. No replacement vector or auxiliary parameter family is used.
-/

noncomputable section

namespace CycleQ2FirstOrderNonemptyFlatCurve

open CategoryTheory AlgebraicGeometry
open CycleQ2IncidencePolynomialJacobianBinding CycleQ2SpecializedProjectiveCurve
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveSeedFiber
  CycleQ2FirstOrderFlatCurve CycleQ2SeedSectionNonempty

/-- The closed first-order construction now retains both its original
seed-fiber isomorphism and actual nonemptiness of that fiber. -/
theorem exists_nonempty_proper_flat_firstOrderCurve :
    ∃ t : Fin 3 → ℂ, t ≠ 0 ∧
      AlgebraicGeometry.Flat (firstOrderCurveToBase t) ∧
      IsProper (firstOrderCurveToBase t) ∧
      Nonempty (specializedCurve (seedPoint (57 : ℂ) Complex.I) t ≅
        FirstOrderCurveSeedFiber t) ∧
      Nonempty (specializedCurve (seedPoint (57 : ℂ) Complex.I) t) ∧
      Nonempty (FirstOrderCurveSeedFiber t) := by
  obtain ⟨t, ht, hflat, hproper, ⟨e⟩⟩ := exists_proper_flat_firstOrderCurve
  obtain ⟨x⟩ := seed_specializedCurve_nonempty t
  exact ⟨t, ht, hflat, hproper, ⟨e⟩, ⟨x⟩, ⟨e.hom x⟩⟩

end CycleQ2FirstOrderNonemptyFlatCurve

end

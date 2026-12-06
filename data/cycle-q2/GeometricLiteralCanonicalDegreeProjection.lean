import Proposal.GeometricGradedLocalizationDegree
import Proposal.GeometricCanonicalCoordinateCoefficients
import Proposal.GeometricGradedCechDescent

/-!
# Degree-three projection on the literal coordinate localizations

Projecting the numerator of a fraction of pole order `n` onto its component of
degree `t + n*d` extracts its degree-`t` component. On the actual coordinate
cover this gives an additive projection that commutes with restriction and
fixes the signed cubic coefficient of every canonical form.

Prepared for fqlx with OpenAI ChatGPT assistance; see solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralCanonicalDegreeProjection

open CycleQ2GradedLocalizationProjection



open CategoryTheory Opposite CycleQ2GeometricSurfaceCoordinates CycleQ2CartierSurfaceGrading
  CycleQ2GeometricCartierNormalLift CycleQ2ProjectiveCoordinateCohomology
  CycleQ2CanonicalCoordinateCoefficients CycleQ2SurfaceSectionCoefficients
  CycleQ2SurfaceCoordinateFrames CycleQ2SurfaceCoordinateCubicFrames

/-- Degree three in the actual coordinate localization. -/
def degreeThree (s : Finset (Fin 3)) (_hs : s.Nonempty) :
    CoordinateLocal 57 1 s →+ CoordinateLocal 57 1 s :=
  degreePlus (surfaceGrade 57 1) (coordinateProduct_mem_grade 57 1 s) 3

theorem degreeThree_restrict {s t : Finset (Fin 3)} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : s ⊆ t) (p : CoordinateLocal 57 1 s) :
    degreeThree t ht (coordinateRestriction 57 1 hst p) =
      coordinateRestriction 57 1 hst (degreeThree s hs p) :=
  degreePlus_restrict _ _ 3 (coordinateProduct_mem_grade 57 1 (t \ s)) _
    (coordinateProduct_factor 57 1 hst)
    (by rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card hst]) _ p

theorem degreeThree_canonicalCoefficientOn (s : Finset (Fin 3)) (hs : s.Nonempty)
    (ω : CycleQ2CanonicalCoordinateCoefficients.CanonicalForms.val.obj
      (op (coordinateIntersection 57 1 s))) :
    degreeThree s hs (canonicalCoefficientOn s hs ω) = canonicalCoefficientOn s hs ω := by
  let i := hs.choose
  let hi : i ∈ s := hs.choose_spec
  let q := (coordinateSections 57 1 s hs).symm
    ((coordinateExteriorFrame i).app _ (intersection_le_chart 57 1 i hi) ω)
  let x := algebraMap (CycleQ2GeometricSeedNormalIdeals.SurfaceRing 57 1)
    (CoordinateLocal 57 1 s) ((coordinateElement 57 1 i)^3)
  have hf : degreeThree s hs (x * q.val) = x * q.val :=
    degreePlus_mul_homogeneous_val _ _ _ (by
      simpa using SetLike.pow_mem_graded 3 (coordinateElement_mem_grade 57 1 i)) q
  change degreeThree s hs ((orientation i : _) * x * q.val) = _
  change _ = (orientation i : _) * x * q.val
  rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, hf]

end CycleQ2LiteralCanonicalDegreeProjection

end

#print axioms CycleQ2LiteralCanonicalDegreeProjection.degreeThree_restrict
#print axioms CycleQ2LiteralCanonicalDegreeProjection.degreeThree_canonicalCoefficientOn

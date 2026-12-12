import Proposal.GeometricSurfaceResidueOverlap
import Proposal.GeometricIncidenceFirstOrderTrace

/-! The weighted cubic of the original first-order direction, shared by
the fixed chart equations and the canonical residue calculation. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceFirstOrderCanonicalH2
open CycleQ2IncidenceNormalForm CycleQ2GeometricIncidenceProj CycleQ2IncidenceFirstOrderTrace

/-- The unchanged cubic component of the actual retained incidence tangent.
Its degree is proved from its existing full invariant grading. -/
def firstOrderWeightedCubic : CycleQ2SurfaceCubicGluing.WeightedCubic :=
  ⟨fullInvariantPolynomial 3 (fun j => firstOrderDirection (Sum.inl j)),
    homogeneous_of_character
      (fullInvariantPolynomial_homogeneous 3
        (fun j => firstOrderDirection (Sum.inl j)))⟩

end CycleQ2IncidenceFirstOrderCanonicalH2

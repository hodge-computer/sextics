import Proposal.GeometricProjectiveCartierSpecialization
import Proposal.GeometricCartierMarkedSurfaceFiber
import Proposal.GeometricColumnCartierContraction

/-! Contraction of the actual marked projective face on subopens of its
scheme-theoretic closed fiber. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2CartierFaceEvaluation
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham KaehlerDifferential
  CycleQ2ProjectiveColumnFaces CycleQ2ProjectiveCartierSpecialization CycleQ2CartierMarkedSurfaceFiber
  CycleQ2ThreefoldContractionAlongMap CycleQ2ExteriorSectionNaturality CycleQ2ColumnCartierFaces
  CycleQ2SegreCech

variable (α : Fin 3 → Fin N)
abbrev overlap := opensInter markedAtlas α
abbrev edgeRing := Sec markedBase (overlap α)
abbrev closedBase := signedInclusion ≫ markedBase

abbrev frameUnit : (edgeRing α)ˣ := CycleQ2CartierCechSpecialization.restrictedUnit mark over_coefficients atlas u α
abbrev nativeEdge : deRhamModule ℂ (edgeRing α) 2 := CycleQ2CartierCechSpecialization.restrictedEdge mark over_coefficients atlas column α

theorem face_eq : markedFaces α =
    deRhamWedge ℂ (edgeRing α) 1 2 (embedOne (unitDlog ℂ (frameUnit α))) (nativeEdge α) := rfl

variable {W : (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).Opens}

def reduction (h : W ≤ signedInclusion ⁻¹ᵁ overlap α) : edgeRing α →ₐ[ℂ] Sec closedBase W :=
  secPullback (sY := markedBase) (sX := closedBase) (f := signedInclusion) rfl h

/-- The two contributions use the actual projective transition, the native
first-column edge, and the section map to the signed surface. -/
theorem contracted_face (h : W ≤ signedInclusion ⁻¹ᵁ overlap α)
    (v : Ω[edgeRing α⁄ℂ] →ₛₗ[(reduction α h).toRingHom] Sec closedBase W) :
    along 2 (reduction α h) v (markedFaces α) =
      (reduction α h ((frameUnit α)⁻¹).val * v (D ℂ _ (frameUnit α).val)) •
        exteriorDifferentialMap (reduction α h) 2 (nativeEdge α) -
      deRhamWedge ℂ (Sec closedBase W) 1 1
        (embedOne (unitDlog ℂ (Units.map (reduction α h).toMonoidHom (frameUnit α))))
        (along 1 (reduction α h) v (nativeEdge α)) := by
  rw [face_eq]
  exact CycleQ2ColumnCartierContraction.contract_log _ v _ _

end CycleQ2CartierFaceEvaluation
end
#print axioms CycleQ2CartierFaceEvaluation.contracted_face

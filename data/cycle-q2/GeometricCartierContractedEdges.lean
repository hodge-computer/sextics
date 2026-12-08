import Proposal.GeometricCartierFaceEvaluation
import Proposal.GeometricCartierAffineTime
import Proposal.GeometricCartierEdgeDivisor

/-! Direct time evaluation of the projective pole on the marked affine basis.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2CartierContractedEdges
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CartierMarkedSurfaceFiber CycleQ2ProjectiveCartierSpecialization CycleQ2ProjectiveColumnFaces
  CycleQ2CartierFaceEvaluation CycleQ2ThreefoldContractionAlongMap
variable (α : Fin 3 → Fin N) {W : (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).Opens}
private abbrev movingOpen := opensInter atlas α

private theorem inter_pre {X Y : Scheme} (f : X ⟶ Y) {n : ℕ} (U : Fin n → Y.Opens) (a : Fin 3 → Fin n) :
    opensInter (fun i => f ⁻¹ᵁ U i) a ≤ f ⁻¹ᵁ opensInter U a :=
  fun x hx => (mem_opensInter U a _).mpr ((mem_opensInter (fun i => f ⁻¹ᵁ U i) a x).mp hx)

private abbrev toMoving : overlap α ≤ CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface ⁻¹ᵁ movingOpen α :=
  inter_pre CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface atlas α

theorem withinPivot (h : W ≤ signedInclusion ⁻¹ᵁ overlap α) (j : Fin 3) :
    W ≤ CycleQ2CartierEdgeDivisor.toIncidence ⁻¹ᵁ CycleQ2RelativeConstantCurve.relativePivotOpen
      CycleQ2IncidenceEtaleParameter.incidencePoint (pivot (α j)) :=
  h.trans (signedInclusion.preimage_mono ((toMoving α).trans
    (CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface.preimage_mono ((opensInter_le atlas α j).trans inf_le_right))))

/-- The scalar in the contracted boundary is the section of the original
Cartier divisor pulled to this very open. -/
theorem reduced_equation (h : W ≤ signedInclusion ⁻¹ᵁ overlap α) (t : Fin 3 → ℂ) (j : Fin 3) :
    reduction α h (markedEquation α t j) = CycleQ2CartierEdgeDivisor.toIncidence.appLE _ W (withinPivot α h j)
      (CycleQ2RelativeConstantCurve.relativeEquationSection CycleQ2IncidenceEtaleParameter.incidencePoint t (pivot (α j))) := by
  let M := CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface
  let g := CycleQ2RelativeConstantCurve.relativeEquationSection CycleQ2IncidenceEtaleParameter.incidencePoint t (pivot (α j))
  let hj := (opensInter_le atlas α j).trans (show atlas (α j) ≤ _ from inf_le_right)
  change ((CycleQ2ProjectiveColumnFaces.T.presheaf.map (homOfLE hj).op ≫
    M.appLE (movingOpen α) (overlap α) (toMoving α) ≫ signedInclusion.appLE _ W h).hom g) = _
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE]

theorem reduced_equation_kernel (h : W ≤ signedInclusion ⁻¹ᵁ overlap α) (hW : IsAffineOpen W) (t : Fin 3 → ℂ) (j : Fin 3) :
    RingHom.ker ((CycleQ2CartierEdgeDivisor.markedDivisor t).app W).hom = Ideal.span {reduction α h (markedEquation α t j)} := by
  rw [reduced_equation]
  exact CycleQ2CartierEdgeDivisor.marked_kernel t _ hW _

variable {O : CycleQ2FirstOrderSurface.firstOrderSurface.Opens} (hO : IsAffineOpen O) (h : O ≤ overlap α)
private abbrev under := signedInclusion.preimage_mono h

/-- Evaluate the moving pole numerator on the affine basis using the
normalized time tangent of the marked surface. -/
def affineNumerator (t : Fin 3 → ℂ) (i j : Fin 3) :=
  contractedNumerator α (under α h) (CycleQ2CartierAffineTime.affineSlot h hO) t i j

theorem affineNumerator_boundary (t : Fin 3 → ℂ) :
    affineNumerator α hO h t 1 2 - affineNumerator α hO h t 0 2 +
      reduction α (under α h) ((frameUnit α)⁻¹).val • affineNumerator α hO h t 0 1 =
    reduction α (under α h) (markedEquation α t 2) • along 2 (reduction α (under α h))
      (CycleQ2CartierAffineTime.affineSlot h hO) (markedFaces α) :=
  contractedNumerator_boundary α (under α h) (CycleQ2CartierAffineTime.affineSlot h hO) t

/-- The direct numerator after passage to the canonical sheaf used in the marked trace. -/
def canonicalNumerator (t : Fin 3 → ℂ) (i j : Fin 3) :=
  CycleQ2CartierAffineTime.nativeRealize _ (affineNumerator α hO h t i j)

/-- The last-frame boundary identity holds inside the original canonical sheaf. -/
theorem canonicalNumerator_boundary (t : Fin 3 → ℂ) :
    canonicalNumerator α hO h t 1 2 - canonicalNumerator α hO h t 0 2 +
      reduction α (under α h) ((frameUnit α)⁻¹).val • canonicalNumerator α hO h t 0 1 =
    reduction α (under α h) (markedEquation α t 2) • CycleQ2CartierAffineTime.nativeRealize _
      (along 2 (reduction α (under α h)) (CycleQ2CartierAffineTime.affineSlot h hO) (markedFaces α)) := by
  simpa only [canonicalNumerator, map_add, map_sub, map_smulₛₗ, RingHom.id_apply] using
    congrArg (CycleQ2CartierAffineTime.nativeRealize _) (affineNumerator_boundary α hO h t)

end CycleQ2CartierContractedEdges
end
#print axioms CycleQ2CartierContractedEdges.affineNumerator_boundary
#print axioms CycleQ2CartierContractedEdges.reduced_equation_kernel
#print axioms CycleQ2CartierContractedEdges.canonicalNumerator_boundary

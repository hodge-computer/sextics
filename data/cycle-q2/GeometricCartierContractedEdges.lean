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

open CycleQ2CartierAffineTime (signedBase affine_velocity timeSection)
open CycleQ2ColumnCartierFaces (embedOne)
open KaehlerDifferential

abbrev affineEquation (t : Fin 3 → ℂ) (j : Fin 3) :=
  secRes markedBase h (markedEquation α t j)

private theorem thickWithinPivot (h : O ≤ overlap α) (k : Fin 3) :
    O ≤ CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface ⁻¹ᵁ CycleQ2RelativeConstantCurve.relativePivotOpen
      CycleQ2IncidenceEtaleParameter.incidencePoint (pivot (α k)) := by
  intro x hx
  exact ((mem_opensInter markedAtlas α x).mp (h hx) k).2

include hO in
theorem affineEquation_on_curve (t : Fin 3 → ℂ) (k : Fin 3) :
    (CycleQ2FirstOrderCurve.firstOrderCurveToSurface t).app O (affineEquation α h t k) = 0 := by
  let M := CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface
  let g := CycleQ2RelativeConstantCurve.relativeEquationSection CycleQ2IncidenceEtaleParameter.incidencePoint t (pivot (α k))
  have eqn : affineEquation α h t k = M.appLE _ O (thickWithinPivot α h k) g := by
    let hj := (opensInter_le atlas α k).trans (show atlas (α k) ≤ _ from inf_le_right)
    change ((T.presheaf.map (homOfLE hj).op ≫ M.appLE (movingOpen α) (overlap α) (toMoving α) ≫
      CycleQ2FirstOrderSurface.firstOrderSurface.presheaf.map (homOfLE h).op).hom g) = _
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  rw [eqn]
  exact (CycleQ2CartierEdgeDivisor.firstOrder_kernel t _ hO (thickWithinPivot α h k)).ge
    (Ideal.subset_span (Set.mem_singleton _))

abbrev affineEdge (i j : Fin 3) := deRhamSecRes markedBase h 2 (markedEdge α i j)

/-- Identify the input of the chosen affine time contraction in its own
section ring, with the terminal Cartier equation in the first slot. -/
theorem affineNumerator_eq (t : Fin 3 → ℂ) (i j : Fin 3) :
    affineNumerator α hO h t i j =
      along 2 (CycleQ2CartierAffineTime.reduction O) (affine_velocity O hO).choose
        (deRhamWedge ℂ _ 1 2 (embedOne (D ℂ _ (affineEquation α h t j))) (affineEdge α h i j)) := by
  refine (contractedNumerator_eq α (under α h) (CycleQ2CartierAffineTime.affineSlot h hO) t i j).trans ?_
  refine (CycleQ2CartierAffineTime.along_affineSlot h hO _).trans ?_
  apply congrArg (along 2 (CycleQ2CartierAffineTime.reduction O) (affine_velocity O hO).choose)
  refine (deRhamMap_wedge (secRes markedBase h) 1 2 _ _).trans ?_
  exact congrArg (fun q => deRhamWedge ℂ (Sec markedBase O) 1 2 q (affineEdge α h i j))
    (CycleQ2CartierCechSpecialization.map_equationDifferential (secRes markedBase h) (markedEquation α t j))

abbrev curveBase (t : Fin 3 → ℂ) := CycleQ2CartierEdgeDivisor.markedDivisor t ≫ signedBase
abbrev toCurve (t : Fin 3 → ℂ) (U : (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).Opens) :
    Sec signedBase U →ₐ[ℂ] Sec (curveBase t) ((CycleQ2CartierEdgeDivisor.markedDivisor t) ⁻¹ᵁ U) :=
  secPullback (f := CycleQ2CartierEdgeDivisor.markedDivisor t) rfl le_rfl

theorem toCurve_eq_app (t : Fin 3 → ℂ) (U : (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).Opens) :
    (toCurve t U).toRingHom = ((CycleQ2CartierEdgeDivisor.markedDivisor t).app U).hom :=
  congrArg CommRingCat.Hom.hom (CycleQ2CartierEdgeDivisor.markedDivisor t).appLE_eq_app

/-- For the actual moving numerator on an affine subopen, lifting a normalized
curve velocity produces both the curve one-form lift and the regular multiple.
All three coefficient rings are the section rings of the indicated schemes. -/
theorem affineNumerator_residue_lift (t : Fin 3 → ℂ) (i j : Fin 3)
    (w : Ω[Sec markedBase O⁄ℂ] →ₛₗ[((toCurve t (signedInclusion ⁻¹ᵁ O)).comp
      (CycleQ2CartierAffineTime.reduction O)).toRingHom]
      Sec (curveBase t) ((CycleQ2CartierEdgeDivisor.markedDivisor t) ⁻¹ᵁ (signedInclusion ⁻¹ᵁ O)))
    (hw : w (D ℂ _ (timeSection O)) = 1) (hg : w (D ℂ _ (affineEquation α h t j)) = 0) :
    let π := toCurve t (signedInclusion ⁻¹ᵁ O)
    let r := CycleQ2CartierAffineTime.reduction O
    let g := affineEquation α h t j
    ∃ (b : deRhamSec signedBase (signedInclusion ⁻¹ᵁ O) 1) (z : deRhamSec signedBase (signedInclusion ⁻¹ᵁ O) 2),
      CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap π 1 b =
          along 1 (π.comp r) w (affineEdge α h i j) ∧
        affineNumerator α hO h t i j - r g • z = -(deRhamWedge ℂ _ 1 1 (embedOne (D ℂ _ (r g))) b) := by
  dsimp only
  let π := toCurve t (signedInclusion ⁻¹ᵁ O)
  have hk : RingHom.ker π.toRingHom = Ideal.span {CycleQ2CartierAffineTime.reduction O (affineEquation α h t j)} := by
    rw [show π.toRingHom = _ from toCurve_eq_app t _, affineEquation, CycleQ2CartierAffineTime.reduce_res]
    exact reduced_equation_kernel α (under α h) (hO.preimage signedInclusion) t j
  have hs : Function.Surjective π := by
    change Function.Surjective (toCurve t _).toRingHom
    rw [toCurve_eq_app]
    exact (CycleQ2CartierEdgeDivisor.markedDivisor t).app_surjective _ (hO.preimage signedInclusion)
  rw [affineNumerator_eq]
  exact CycleQ2CartierAffineTime.affine_residue_lift O hO π hs
    (affineEquation α h t j) hk w hw hg (affineEdge α h i j)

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

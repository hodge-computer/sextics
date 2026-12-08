import Proposal.GeometricCartierDividedPole
import Proposal.GeometricCartierCurveVelocity
import Proposal.GeometricCartierCurvePoleLift
import Proposal.GeometricCartierCurveEvaluation
import Proposal.GeometricLiteralMovingResidueCurve

/-! Residues of the actual divided moving poles in the marked curve's
residue quotient. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace CycleQ2CartierResidueComparison
open CategoryTheory AlgebraicGeometry
open CycleQ2CartierCommonCover (Index closedOpen)
open CycleQ2FirstOrderSurface (firstOrderSurface)
open CycleQ2LiteralNativeDifferentialSections (Surface)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2CartierFaceEvaluation (overlap)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2SeedSectionDivisorTransitions (FrameData)
open CycleQ2LiteralMovingResidueCurve (curveResidue)
open CycleQ2LiteralMovingResidueExact (residueComplex)
open CycleQ2CartierMovingPoles (poleOn)
open CycleQ2CechTwoToDerived (app)

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (reg : ∀ a, ChartRegular t a)

section AffineNumerator

open Opposite
open CycleQ2CanonicalResidueSheaf (CanonicalForms)
open CycleQ2ProjectiveColumnFaces (pivot)
open CycleQ2LiteralMovingResidueFaces (OneForms frameEquation poleNumerator)
open CycleQ2LiteralMovingResiduePole (poleMap)
open CycleQ2CartierContractedEdges (withinPivot canonicalNumerator)
open CycleQ2LiteralMovingResidueCurve (pullbackForms pullbackForms_curveResidue)

local instance (W : Surface.Opens) : Module Γ(Surface,W) (CanonicalForms.val.obj (op W)) :=
  (CanonicalForms.val.obj (op W)).isModule

variable (α : Fin 3 → Index) {O : firstOrderSurface.Opens} (hO : IsAffineOpen O)
    (h : O ≤ overlap (fun l => (α l).1))
abbrev fiberOpen (O : firstOrderSurface.Opens) : Surface.Opens := signedInclusion ⁻¹ᵁ O
abbrev movingCharts (l : Fin 3) := (α l).1
variable (f : FrameData (fiberOpen O)) (a k : Fin 3)
    (ha : (fiberOpen O) ≤ closedOpen (α a)) (hk : (fiberOpen O) ≤ closedOpen (α k))

/-- The numerator of the actual divided moving pole, expressed in the native frame. -/
def nativeNumerator : CanonicalForms.val.obj (op (fiberOpen O)) :=
  (↑(CycleQ2CartierCommonCover.movingUnit t reg (hO.preimage signedInclusion) f (pivot (movingCharts α k))
    (withinPivot (movingCharts α) (signedInclusion.preimage_mono h) k))⁻¹ : Γ(Surface,fiberOpen O)) •
    canonicalNumerator (movingCharts α) hO h t a k

open HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2CartierAffineTime (signedBase nativeOne nativeRealize)
open CycleQ2CartierContractedEdges (affineEquation affineEdge affineNumerator)
open CycleQ2ThreefoldContractionAlongMap (along)

local instance (W : Surface.Opens) : Module (Sec signedBase W) (CanonicalForms.val.obj (op W)) :=
  (CanonicalForms.val.obj (op W)).isModule

/-- The local Cartan formula yields the residue of the actual pole. The
regular error is divided by the native Cartier equation after the frame
change, including the logarithmic derivative of its unit. -/
theorem poleOn_residue_of_lift (b : deRhamSec signedBase (fiberOpen O) 1)
    (z : deRhamSec signedBase (fiberOpen O) 2)
    (hb : let g := CycleQ2CartierAffineTime.reduction O (affineEquation (movingCharts α) h t k)
      affineNumerator (movingCharts α) hO h t a k - g • z =
        -(deRhamWedge ℂ _ 1 1 (CycleQ2ColumnCartierFaces.embedOne (D ℂ _ g)) b)) :
    app (residueComplex t).g (fiberOpen O) (poleOn (movingCharts α) hO h t reg f a k) =
      -app (curveResidue t reg) (fiberOpen O) (app (pullbackForms t) (fiberOpen O) (nativeOne _ b)) := by
  let W := fiberOpen O
  let U := CycleQ2CartierCommonCover.movingUnit t reg (hO.preimage signedInclusion) f (pivot (movingCharts α k))
    (withinPivot (movingCharts α) (signedInclusion.preimage_mono h) k)
  have he : CycleQ2CartierAffineTime.reduction O (affineEquation (movingCharts α) h t k) =
      (U : Γ(Surface,W)) * frameEquation t f := by
    rw [affineEquation, CycleQ2CartierAffineTime.reduce_res]
    exact (CycleQ2CartierContractedEdges.reduced_equation (movingCharts α) (signedInclusion.preimage_mono h) t k).trans
      (CycleQ2CartierCommonCover.movingUnit_eq t reg (hO.preimage signedInclusion) f _ _)
  let g := CycleQ2CartierAffineTime.reduction O (affineEquation (movingCharts α) h t k)
  let n := affineNumerator (movingCharts α) hO h t a k
  let L := nativeRealize W
  have hr : L n - g • L z = -CycleQ2GeometricExteriorSheaf.wedgeSection Surface.sheaf
      CycleQ2LiteralNativeDifferentialSections.DifferentialSheaf.val 2 W
      ![CycleQ2LiteralMovingResidueFaces.equationDifferential W g, nativeOne W b] := by
    refine (congrArg (fun y => L n - y) (L.map_smulₛₗ g z).symm).trans ?_
    refine (map_sub L n (g • z)).symm.trans ?_
    exact (congrArg L hb).trans ((map_neg L _).trans
      (congrArg Neg.neg (CycleQ2CartierAffineTime.nativeRealize_equationWedge W g b)))
  rw [show g = _ from he] at hr
  have hu := CycleQ2LiteralMovingResidueFaces.unit_numerator t f U (nativeOne W b)
  have hz := CycleQ2LiteralMovingResidueFaces.regular_part_in_frame U (frameEquation t f) _ _ _ _ _ hr hu
  let P := (app (residueComplex t).g W).comp (poleMap t reg f)
  let reference : CanonicalForms.val.obj (op W) := poleNumerator t f (nativeOne W b)
  have hzero : P (nativeNumerator t reg α hO h f a k + reference) = 0 :=
    (CycleQ2LiteralMovingResidueAdjunction.numerator_residue_zero_iff t reg f _).mpr ⟨_, hz⟩
  rw [P.map_add, add_eq_zero_iff_eq_neg] at hzero
  have adj := CycleQ2LiteralMovingResidueGluing.surfaceResidue_app t reg f (nativeOne W b)
  rw [← pullbackForms_curveResidue t reg] at adj
  exact hzero.trans (congrArg Neg.neg adj.symm)

include ht in
/-- Existence of a surface lift for the divided pole on an affine overlap.
Smoothness of the first-order curve provides a tangent for all edges on this open. -/
theorem poleOn_has_surface_lift :
    ∃ b : deRhamSec signedBase (fiberOpen O) 1,
      app (residueComplex t).g (fiberOpen O) (poleOn (movingCharts α) hO h t reg f a k) =
        -app (curveResidue t reg) (fiberOpen O) (app (pullbackForms t) (fiberOpen O) (nativeOne _ b)) := by
  obtain ⟨_, _, lifts⟩ := CycleQ2CartierCurvePoleLift.affine_residue_lifts t O ht hO
  obtain ⟨b, z, _, hz⟩ := lifts (movingCharts α) h a k
  exact ⟨b, poleOn_residue_of_lift t reg α hO h f a k b z hz⟩

/-- On every framed affine overlap, the actual moving residue is the
negative adjunction image of a surface lift. Its curve coefficient is
computed by the normalized velocity of the original first-order curve. -/
theorem poleOn_curve_coefficient :
    let p := nativeChart (α a)
    let w := CycleQ2CartierCurveVelocity.covector t O ht p (CycleQ2CartierCurveVelocity.on_coordinate t O (α a) ha)
    let π := CycleQ2CartierContractedEdges.toCurve t (fiberOpen O)
    ∃ b : deRhamSec signedBase (fiberOpen O) 1,
      CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap π 1 b =
        along 1 (π.comp (CycleQ2CartierAffineTime.reduction O)) w (affineEdge (movingCharts α) h a k) ∧
      app (residueComplex t).g (fiberOpen O) (poleOn (movingCharts α) hO h t reg f a k) =
        -app (curveResidue t reg) (fiberOpen O) (app (pullbackForms t) (fiberOpen O) (nativeOne _ b)) := by
  let hp := CycleQ2CartierCurveVelocity.on_coordinate t O (α a) ha
  let p := nativeChart (α a)
  obtain ⟨b, z, hb, hz⟩ := CycleQ2CartierCurveVelocity.affine_residue_coefficient t O ht p hp
    (movingCharts α) hO h a k
  exact ⟨b, hb, poleOn_residue_of_lift t reg α hO h f a k b z hz⟩

include ha in
/-- The quotient of the divided moving pole is the negative of adjunction
applied to the time evaluation of the pulled moving two-form. -/
theorem poleOn_evaluated_edge :
    app (residueComplex t).g (fiberOpen O) (poleOn (movingCharts α) hO h t reg f a k) =
      -app (curveResidue t reg) (fiberOpen O)
        (CycleQ2CartierCurveEvaluation.evaluatedOnCurve t O ht (affineEdge (movingCharts α) h a k)) := by
  let p := nativeChart (α a)
  have hp := CycleQ2CartierCurveVelocity.on_coordinate t O (α a) ha
  obtain ⟨b, z, hc, hn⟩ :=
    CycleQ2CartierCurveEvaluation.exists_evaluated_coefficient t O ht p hp (movingCharts α) hO h a k
  exact (poleOn_residue_of_lift t reg α hO h f a k b z hn).trans
    (congrArg (fun c => -app (curveResidue t reg) (fiberOpen O) c) hc)

end AffineNumerator
end CycleQ2CartierResidueComparison
end
#print axioms CycleQ2CartierResidueComparison.poleOn_residue_of_lift
#print axioms CycleQ2CartierResidueComparison.poleOn_has_surface_lift
#print axioms CycleQ2CartierResidueComparison.poleOn_curve_coefficient
#print axioms CycleQ2CartierResidueComparison.poleOn_evaluated_edge

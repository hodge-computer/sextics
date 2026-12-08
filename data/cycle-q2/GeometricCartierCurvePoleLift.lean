import Proposal.GeometricCartierClosedCover
import Proposal.GeometricCartierContractedEdges
import Proposal.GeometricLiteralAbelJacobiBertiniMinor
import Proposal.GeometricLiteralAbelJacobiSeedLiftDimension
import Proposal.GeometricLiteralAbelJacobiSeedLiftRegular

/-! Lift the affine numerator using a normalized tangent of the actual moving
curve. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section

namespace CycleQ2CartierCurvePoleLift

open CategoryTheory AlgebraicGeometry KaehlerDifferential HodgeComputer.CechDeRham
open CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveSeedFiber CycleQ2FirstOrderSurface
open CycleQ2ProjectiveCartierSpecialization (markedBase)
open CycleQ2LiteralIncidenceTimeCurve (structureDual)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2CartierEdgeDivisor (markedDivisor markedDivisor_inclusion)
open CycleQ2CartierCurveVelocity (germOpen closedOpenOnCurve closed_square)
open CycleQ2CartierContractedEdges (curveBase toCurve affineEdge affineEquation affineNumerator)
open CycleQ2GeometricAffineOverlap (differentialMap differentialMap_smul differentialMap_D)
open CycleQ2CartierAffineTime (signedBase reduction timeSection)
open scoped DualNumber

variable (t : Fin 3 → ℂ)
private abbrev germBase := firstOrderCurveToBase t ≫ structureDual
private abbrev seedBase := CycleQ2SpecializedProjectiveCurve.specializedCurveToBase
  (CycleQ2IncidencePolynomialJacobianBinding.seedPoint (57 : ℂ) Complex.I) t

private theorem germ_over : firstOrderCurveToSurface t ≫ markedBase = germBase t :=
  (Category.assoc _ _ _).symm

private theorem seed_over : seedCurveToFirstOrderCurve t ≫ germBase t = curveBase t := by
  rw [← germ_over, ← Category.assoc, ← markedDivisor_inclusion, Category.assoc]

private theorem curveBase_eq : curveBase t = seedBase t := by
  rw [← seed_over, germBase, ← Category.assoc, seedCurveToFirstOrderCurve_overBase, Category.assoc]
  have h : CycleQ2IncidenceFirstOrder.firstOrderClosedPoint ≫ structureDual = 𝟙 _ := by
    rw [CycleQ2IncidenceFirstOrder.firstOrderClosedPoint, structureDual, ← Spec.map_comp, ← Spec.map_id]
    rfl
  rw [h, Category.comp_id]

variable (O : firstOrderSurface.Opens)

private abbrev curvePull :=
  secPullback (f := firstOrderCurveToSurface t) (germ_over t) (U := O) le_rfl

private abbrev seedPull :=
  secPullback (f := seedCurveToFirstOrderCurve t) (seed_over t) (closed_square t O).le

private abbrev coefficient := (toCurve t (signedInclusion ⁻¹ᵁ O)).comp (reduction O)

private theorem pull_square (x : Sec markedBase O) : seedPull t O (curvePull t O x) = coefficient t O x := by
  change ((firstOrderCurveToSurface t).appLE _ _ le_rfl ≫
    (seedCurveToFirstOrderCurve t).appLE _ _ (closed_square t O).le).hom x =
    (signedInclusion.appLE _ _ le_rfl ≫ (markedDivisor t).appLE _ _ le_rfl).hom x
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun q : Γ(firstOrderSurface,O) ⟶ _ => q.hom x)
    (CycleQ2RelativeHodgePullback.appLE_of_eq (markedDivisor_inclusion t).symm _ _)

private theorem seed_scalar (c : ℂ[ε]) :
    seedPull t O (secStrHom (firstOrderCurveToBase t) (germOpen t O) c) =
      secStrHom (curveBase t) (closedOpenOnCurve t O) c.fst := by
  let f := secPullback (sX := seedCurveToFirstOrderCurve t ≫ firstOrderCurveToBase t)
    (sY := firstOrderCurveToBase t) (f := seedCurveToFirstOrderCurve t) rfl (closed_square t O).le
  have h := f.commutes c
  change _ = secStrHom (seedCurveToFirstOrderCurve t ≫ firstOrderCurveToBase t) (closedOpenOnCurve t O) c at h
  refine h.trans ?_
  rw [seedCurveToFirstOrderCurve_overBase, curveBase_eq]
  exact RingHom.congr_fun (CycleQ2RelativeCoefficientQuotient.section_scalars
    (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom (seedBase t) _) c

private theorem pull_time : curvePull t O (timeSection O) =
    secStrHom (firstOrderCurveToBase t) (germOpen t O) ε :=
  (secPullback (sX := firstOrderCurveToBase t) (sY := firstOrderSurfaceToBase)
    (f := firstOrderCurveToSurface t) rfl (U := O) le_rfl).commutes ε

private def pullTangent {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] (p : A →ₐ[ℂ] B) (q : B →ₐ[ℂ] C) (r : A →ₐ[ℂ] C)
    (hr : ∀ x, q (p x) = r x) (w : Ω[B⁄ℂ] →ₛₗ[q.toRingHom] C) : Ω[A⁄ℂ] →ₛₗ[r.toRingHom] C where
  toFun x := w (differentialMap p x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by
    rw [differentialMap_smul, w.map_smulₛₗ]
    exact congrArg (fun u : C => u • w (differentialMap p x)) (hr a)

/-- On each affine surface open, the actual thick curve has unit time speed.
Its tangent kills every local equation cutting out that curve. -/
theorem exists_curve_tangent (ht : AlgebraicIndependent ℚ t) (hO : IsAffineOpen O) :
    ∃ w : Ω[Sec markedBase O⁄ℂ] →ₛₗ[(coefficient t O).toRingHom] Sec (curveBase t) (closedOpenOnCurve t O),
      w (D ℂ _ (timeSection O)) = 1 ∧
      ∀ (α : Fin 3 → Fin CycleQ2ProjectiveColumnFaces.N) (h : O ≤ CycleQ2CartierFaceEvaluation.overlap α)
        (k : Fin 3), w (D ℂ _ (affineEquation α h t k)) = 0 := by
  let B := Sec (germBase t) (germOpen t O)
  let : Algebra ℂ[ε] B := Sec.algebra (firstOrderCurveToBase t) (germOpen t O)
  have hs := CycleQ2LiteralAbelJacobiSeedLiftDimension.smooth_seed_of_seedMinorCover t
    (CycleQ2LiteralAbelJacobiBertiniMinor.prime_minor_of_independent t ht)
  let := CycleQ2LiteralAbelJacobiSeedLiftRegular.firstOrderCurve_smooth_of_smooth_seed t hs
  let : Algebra.Smooth ℂ[ε] B := RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
    ((firstOrderCurveToBase t).smooth_appLE (isAffineOpen_top _) (hO.preimage (firstOrderCurveToSurface t)) _)
  obtain ⟨v, hv⟩ := CycleQ2CartierAffineTime.exists_covector (B := B)
    (CycleQ2RelativeCoefficientQuotient.section_scalars (algebraMap ℂ ℂ[ε]) (firstOrderCurveToBase t) _)
    (seedPull t O) (seed_scalar t O)
  refine ⟨pullTangent (curvePull t O) (seedPull t O) (coefficient t O) (pull_square t O) v, ?_, ?_⟩
  · change v (differentialMap (curvePull t O) (D ℂ _ (timeSection O))) = 1
    rw [differentialMap_D, pull_time]
    exact hv
  · intro α h k
    change v (differentialMap (curvePull t O) (D ℂ _ (affineEquation α h t k))) = 0
    rw [differentialMap_D]
    have he : curvePull t O (affineEquation α h t k) = 0 := by
      change ((firstOrderCurveToSurface t).appLE O _ le_rfl).hom _ = 0
      rw [Scheme.Hom.appLE_eq_app]
      exact CycleQ2CartierContractedEdges.affineEquation_on_curve α hO h t k
    rw [he, map_zero, map_zero]

/-- A single tangent on the actual curve gives a residue lift of every moving
edge supported on this affine open. The remainder is a multiple of the
terminal chart's Cartier equation. -/
theorem affine_residue_lifts (ht : AlgebraicIndependent ℚ t) (hO : IsAffineOpen O) :
    let W := signedInclusion ⁻¹ᵁ O
    let π := toCurve t W
    ∃ w : Ω[Sec markedBase O⁄ℂ] →ₛₗ[(coefficient t O).toRingHom] Sec (curveBase t) (closedOpenOnCurve t O),
      w (D ℂ _ (timeSection O)) = 1 ∧
      ∀ (α : Fin 3 → Fin CycleQ2ProjectiveColumnFaces.N) (h : O ≤ CycleQ2CartierFaceEvaluation.overlap α)
        (i j : Fin 3), let g := reduction O (affineEquation α h t j)
        ∃ (b : deRhamSec signedBase W 1) (z : deRhamSec signedBase W 2),
          CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap π 1 b =
            CycleQ2ThreefoldContractionAlongMap.along 1 (π.comp (reduction O)) w (affineEdge α h i j) ∧
          affineNumerator α hO h t i j - g • z =
            -(deRhamWedge ℂ _ 1 1 (CycleQ2ColumnCartierFaces.embedOne (D ℂ _ g)) b) := by
  obtain ⟨w, hw, hg⟩ := exists_curve_tangent t O ht hO
  exact ⟨w, hw, fun α h i j =>
    CycleQ2CartierContractedEdges.affineNumerator_residue_lift α hO h t i j w hw (hg α h j)⟩

end CycleQ2CartierCurvePoleLift
end

#print axioms CycleQ2CartierCurvePoleLift.exists_curve_tangent
#print axioms CycleQ2CartierCurvePoleLift.affine_residue_lifts

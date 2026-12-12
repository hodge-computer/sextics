import Proposal.GeometricLiteralNativeCupFrameGauge
import Proposal.GeometricLiteralCartierCupClass
import Proposal.GeometricLiteralCartierProjectedCup

/-!
# Restriction of the cone cup and its frame correction to the refined cover

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Naturality of the original frame-gauge comparison

The ordinary correction coefficients commute with the actual product
localization restrictions. Projection gives the native correction and
coordinate-error restriction laws. The original cone transitions,
frame gauge, both actual scalar cups, and the gauge coboundary are
compatible with those same genuine structure-sheaf restrictions.
-/

noncomputable section

namespace CycleQ2LiteralNativeGaugeNaturality

open HomogeneousLocalization CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionProjection CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2LiteralProjectiveIntersectionComplex
  CycleQ2LiteralConeIntersectionTransport CycleQ2LiteralIntersectionEpsilonTransport
  CycleQ2LiteralIntersectionSplittingTransport CycleQ2LiteralIntersectionCorrectionTransport
  CycleQ2LiteralNativeHomogeneousFractions CycleQ2LiteralNativeTransitionUnits
  CycleQ2LiteralNativeCartierTransitions CycleQ2LiteralNativeTransitionNaturality
  CycleQ2LiteralNativeFrameGauge CycleQ2LiteralNativeCupFrameGauge CycleQ2GeometricSquareZeroSplittings

attribute [local instance] CycleQ2LiteralIntersectionEpsilonTransport.ordinaryReductionAlgebra
  CycleQ2LiteralIntersectionSplittingTransport.ordinaryComplexReductionTower
  CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

def restrictConeUnit {s t : Finset Vertex} (hst : s ⊆ t) : (ThickCone s)ˣ →* (ThickCone t)ˣ :=
  Units.map (thickConeRestriction hst).toMonoidHom

theorem ordinary_reducedUnit_restrict {s t : Finset Vertex} (hst : s ⊆ t) (u : (ThickCone s)ˣ) :
    Units.map (closedConeRestriction hst).toMonoidHom (reducedUnit (C := ClosedCone s) u) =
      reducedUnit (C := ClosedCone t) (restrictConeUnit hst u) := by
  apply Units.ext
  exact (ordinaryReduction_restrict hst (u : ThickCone s)).symm

theorem ordinary_reducedUnit_inverse_restrict {s t : Finset Vertex} (hst : s ⊆ t) (u : (ThickCone s)ˣ) :
    closedConeRestriction hst (↑((reducedUnit (C := ClosedCone s) u)⁻¹) : ClosedCone s) =
      (↑((reducedUnit (C := ClosedCone t) (restrictConeUnit hst u))⁻¹) : ClosedCone t) :=
  congrArg (fun v : (ClosedCone t)ˣ => (↑(v⁻¹) : ClosedCone t)) (ordinary_reducedUnit_restrict hst u)

theorem ordinary_normalizedUnitValue_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (a : Fin 4) (ha : Admissible s a) (u : (ThickCone s)ˣ) :
    thickConeRestriction hst (normalizedUnitValue (ordinarySplittingAlgHom s a ha) u) =
      normalizedUnitValue (ordinarySplittingAlgHom t a (admissible_mono hst ha)) (restrictConeUnit hst u) := by
  unfold normalizedUnitValue
  rw [map_mul]
  change thickConeRestriction hst (u : ThickCone s) *
    thickConeRestriction hst (ordinarySplitting s a ha _) = _
  rw [ordinarySplitting_restrict, ordinary_reducedUnit_inverse_restrict]
  rfl

theorem ordinaryCorrection_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (a : Fin 4) (ha : Admissible s a) (u : (ThickCone s)ˣ) :
    closedConeRestriction hst (ordinaryCorrection s a ha u) =
      ordinaryCorrection t a (admissible_mono hst ha) (restrictConeUnit hst u) := by
  apply ordinaryCoefficient_injective t
  rw [← ordinaryCoefficient_restrict, ordinaryCorrection_epsilon, map_sub, map_one,
    ordinary_normalizedUnitValue_restrict, ordinaryCorrection_epsilon]

theorem projectedCorrection_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (a : Fin 4) (ha : Admissible s a) (u : (ThickCone s)ˣ) :
    closedRestriction hst (closedProjection s (ordinaryCorrection s a ha u)) =
      closedProjection t (ordinaryCorrection t a (admissible_mono hst ha) (restrictConeUnit hst u)) := by
  rw [← closedProjection_restrict, ordinaryCorrection_restrict]

theorem coordinateUnit_restrict {s t : Finset Vertex} (hst : s ⊆ t) (v : Vertex) (hv : v ∈ s) :
    restrictConeUnit hst (coordinateUnit s v hv) = coordinateUnit t v (hst hv) := by
  apply Units.ext
  change thickConeRestriction hst (coordinateUnit s v hv : ThickCone s) = (coordinateUnit t v (hst hv) : ThickCone t)
  rw [coordinateUnit_value, coordinateUnit_value]
  exact thickConeRestriction_base hst (coordinateElement v.2)

theorem valueUnit_restrict {s t : Finset Vertex} (hst : s ⊆ t) (u : (ThickRing s)ˣ) :
    restrictConeUnit hst (valueUnit s u) = valueUnit t (restrictThickUnit hst u) := by
  apply Units.ext
  exact (thickRestriction_val hst (u : ThickRing s)).symm

theorem nativeCorrection_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (a : Fin 4) (ha : Admissible s a) (u : (ThickRing s)ˣ) :
    closedRestriction hst (nativeCorrection s a ha u) =
      nativeCorrection t a (admissible_mono hst ha) (restrictThickUnit hst u) := by
  rw [nativeCorrection_projected, nativeCorrection_projected, projectedCorrection_restrict, valueUnit_restrict]

theorem coordinateError_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (a : Fin 4) (ha : Admissible s a) (v : Vertex) (hv : v ∈ s) :
    closedRestriction hst (coordinateError s a ha v hv) =
      coordinateError t a (admissible_mono hst ha) v (hst hv) := by
  change closedRestriction hst (closedProjection s (ordinaryCorrection s a ha (coordinateUnit s v hv))) = _
  rw [projectedCorrection_restrict, coordinateUnit_restrict]
  rfl

theorem coneTransition_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    restrictConeUnit hst (coneTransition s v w hv hw) = coneTransition t v w (hst hv) (hst hw) := by
  apply mul_left_injective (coordinateUnit t w (hst hw) ^ frameDegree w.1)
  have h := congrArg (restrictConeUnit hst) (nativeTransition_coordinate_formula s v w hv hw)
  rw [map_mul, map_mul, map_pow, map_pow, valueUnit_restrict,
    coordinateUnit_restrict, coordinateUnit_restrict, nativeTransition_restrict] at h
  exact h.symm.trans (nativeTransition_coordinate_formula t v w (hst hv) (hst hw))

theorem frameGauge_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    closedRestriction hst (frameGauge s v w hv hw) = frameGauge t v w (hst hv) (hst hw) := by
  change closedRestriction hst (frameDegree w.1 • coordinateError s v.1 ⟨v.2,hv⟩ w hw -
    frameDegree v.1 • coordinateError s v.1 ⟨v.2,hv⟩ v hv) = _
  rw [map_sub, map_nsmul, map_nsmul, coordinateError_restrict, coordinateError_restrict]
  rfl

theorem projectedConeCorrection_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    closedRestriction hst (projectedConeCorrection s v w hv hw) = projectedConeCorrection t v w (hst hv) (hst hw) := by
  change closedRestriction hst (closedProjection s (ordinaryCorrection s v.1 ⟨v.2,hv⟩ (coneTransition s v w hv hw))) = _
  rw [projectedCorrection_restrict, coneTransition_restrict]
  rfl

theorem nativeCup_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (u v w : Vertex) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    closedRestriction hst (nativeCup s u v w hu hv hw) = nativeCup t u v w (hst hu) (hst hv) (hst hw) := by
  rw [nativeCup_corrections, map_sub, nativeCorrection_restrict, nativeCorrection_restrict,
    nativeTransition_restrict, nativeCup_corrections]

theorem projectedConeCup_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (u v w : Vertex) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    closedRestriction hst (projectedConeCup s u v w hu hv hw) =
      projectedConeCup t u v w (hst hu) (hst hv) (hst hw) := by
  rw [projectedConeCup_corrections, map_sub, projectedCorrection_restrict, projectedCorrection_restrict,
    coneTransition_restrict, projectedConeCup_corrections]

theorem frameGaugeBoundary_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (u v w : Vertex) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    closedRestriction hst (frameGaugeBoundary s u v w hu hv hw) =
      frameGaugeBoundary t u v w (hst hu) (hst hv) (hst hw) := by
  change closedRestriction hst (frameGauge s v w hv hw - frameGauge s u w hu hw + frameGauge s u v hu hv) = _
  rw [map_add, map_sub, frameGauge_restrict, frameGauge_restrict, frameGauge_restrict]
  rfl

end CycleQ2LiteralNativeGaugeNaturality

end

/-!
## The original four cone cup faces under the actual intersection maps

The closed transport carries the existing original contractionOn to the
ordinary contraction with the transported original unit and the same
chosen splittings. On the actual refined 012 and 013 faces, the cone
cup in the frame-gauge identity is exactly the projection of those
original representatives. The original 023 and 123 entries remain zero.
All maps are the original coordinate-preserving localization maps.
-/

noncomputable section

namespace CycleQ2LiteralNativeCupOriginalFaces

open CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionProjection
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2LiteralConeIntersectionTransport
  CycleQ2LiteralIntersectionEpsilonTransport CycleQ2LiteralIntersectionSplittingTransport
  CycleQ2LiteralIntersectionCorrectionTransport CycleQ2LiteralNativeTransitionUnits
  CycleQ2LiteralNativeFrameGauge CycleQ2LiteralNativeCupFrameGauge
  CycleQ2LiteralCartierLiftedTransitions CycleQ2GeometricSquareZeroSplittings

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra
  CycleQ2LiteralIntersectionEpsilonTransport.ordinaryReductionAlgebra
  CycleQ2LiteralIntersectionSplittingTransport.ordinaryComplexReductionTower
  CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

theorem transported_contractionOn (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (a b : Fin 4) (ha : a ∈ t) (hb : b ∈ t) (u : (OldThick t)ˣ) :
    closedMap s t ht (CycleQ2LiteralCartierCupClass.contractionOn t a b ha hb u) =
      (ordinaryKodairaSpencer s a b (ht a ha) (ht b hb)).liftKaehlerDifferential
        (logDifferential (K := ℂ) (reducedUnit (C := ClosedCone s) (transportedUnit s t ht u))) := by
  have ho : CycleQ2LiteralCartierCupClass.contractionOn t a b ha hb u =
      unitCorrection (CycleQ2LiteralCartierSplittings.kernelEquiv t)
        (CycleQ2LiteralCartierKodairaSpencer.splittingOn a t ha)
        (CycleQ2LiteralCartierKodairaSpencer.splittingOn_reduction a t ha) u -
      unitCorrection (CycleQ2LiteralCartierSplittings.kernelEquiv t)
        (CycleQ2LiteralCartierKodairaSpencer.splittingOn b t hb)
        (CycleQ2LiteralCartierKodairaSpencer.splittingOn_reduction b t hb) u :=
    (unitCorrection_change (CycleQ2LiteralCartierSplittings.kernelEquiv t)
      (CycleQ2LiteralCartierKodairaSpencer.splittingOn a t ha)
      (CycleQ2LiteralCartierKodairaSpencer.splittingOn b t hb)
      (CycleQ2LiteralCartierKodairaSpencer.splittingOn_reduction a t ha)
      (CycleQ2LiteralCartierKodairaSpencer.splittingOn_reduction b t hb) u).symm
  rw [ho, map_sub, ordinaryCorrection_transport, ordinaryCorrection_transport]
  exact unitCorrection_change (ordinaryKernelEquiv s)
    (ordinarySplittingAlgHom s a (ht a ha)) (ordinarySplittingAlgHom s b (ht b hb))
    (ordinarySplittingAlgHom_reduction s a (ht a ha)) (ordinarySplittingAlgHom_reduction s b (ht b hb))
    (transportedUnit s t ht u)

theorem transportedUnit_restrict_source (s : Finset Vertex) {p t : Finset (Fin 4)}
    (hpt : p ⊆ t) (ht : Admits s t) (u : (OldThick p)ˣ) :
    transportedUnit s t ht (CycleQ2LiteralCartierCochainNaturality.restrictUnit hpt u) =
      transportedUnit s p (admits_subset hpt ht) u := by
  apply Units.ext
  exact thickMap_restrict_source s hpt ht (u : OldThick p)

theorem admits_triple (s : Finset Vertex) (u v w : Vertex) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    Admits s {u.1,v.1,w.1} := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨u.2,hu⟩
  · exact ⟨v.2,hv⟩
  · exact ⟨w.2,hw⟩

theorem projectedConeCup_original012 (s : Finset Vertex) (l m n : Fin 3)
    (hu : (0,l) ∈ s) (hv : (1,m) ∈ s) (hw : (2,n) ∈ s) :
    projectedConeCup s (0,l) (1,m) (2,n) hu hv hw =
      closedProjection s (closedMap s {0,1,2} (admits_triple s (0,l) (1,m) (2,n) hu hv hw)
        (CycleQ2LiteralCartierCupClass.contractionOn {0,1,2} 0 1 (by simp) (by simp)
          (CycleQ2LiteralCartierCochainNaturality.restrictUnit (s := {1,2}) (t := {0,1,2}) (by decide) lifted12))) := by
  rw [transported_contractionOn]
  rw [transportedUnit_restrict_source]
  rfl

theorem projectedConeCup_original013 (s : Finset Vertex) (l m n : Fin 3)
    (hu : (0,l) ∈ s) (hv : (1,m) ∈ s) (hw : (3,n) ∈ s) :
    projectedConeCup s (0,l) (1,m) (3,n) hu hv hw =
      closedProjection s (closedMap s {0,1,3} (admits_triple s (0,l) (1,m) (3,n) hu hv hw)
        (CycleQ2LiteralCartierCupClass.contractionOn {0,1,3} 0 1 (by simp) (by simp)
          (CycleQ2LiteralCartierCochainNaturality.restrictUnit (s := {1,3}) (t := {0,1,3}) (by decide) lifted13))) := by
  rw [transported_contractionOn]
  rw [transportedUnit_restrict_source]
  rfl

theorem coneTransition23 (s : Finset Vertex) (m n : Fin 3)
    (hv : (2,m) ∈ s) (hw : (3,n) ∈ s) : coneTransition s (2,m) (3,n) hv hw = 1 := by
  change Units.map (thickMap s {2,3} (admits_pair s (2,m) (3,n) hv hw)).toMonoidHom 1 = 1
  exact map_one _

theorem projectedConeCup_original023 (s : Finset Vertex) (l m n : Fin 3)
    (hu : (0,l) ∈ s) (hv : (2,m) ∈ s) (hw : (3,n) ∈ s) :
    projectedConeCup s (0,l) (2,m) (3,n) hu hv hw = 0 := by
  rw [projectedConeCup_corrections]
  have hz (a : Fin 4) (ha : Admissible s a) : ordinaryCorrection s a ha 1 = 0 :=
    unitCorrection_one (ordinaryKernelEquiv s) (ordinarySplittingAlgHom s a ha)
      (ordinarySplittingAlgHom_reduction s a ha)
  simp only [coneTransition23, hz, map_zero, sub_self]

theorem projectedConeCup_original123 (s : Finset Vertex) (l m n : Fin 3)
    (hu : (1,l) ∈ s) (hv : (2,m) ∈ s) (hw : (3,n) ∈ s) :
    projectedConeCup s (1,l) (2,m) (3,n) hu hv hw = 0 := by
  rw [projectedConeCup_corrections]
  have hz (a : Fin 4) (ha : Admissible s a) : ordinaryCorrection s a ha 1 = 0 :=
    unitCorrection_one (ordinaryKernelEquiv s) (ordinarySplittingAlgHom s a ha)
      (ordinarySplittingAlgHom_reduction s a ha)
  simp only [coneTransition23, hz, map_zero, sub_self]

end CycleQ2LiteralNativeCupOriginalFaces

end

/-!
## A genuine homogeneous complement for every admissible Cartier product

Choose one original coordinate chart for each source Cartier index.
Those vertices are distinct because their first coordinates differ.
Their actual denominator product is the original Cartier product times
the chosen coordinate product. The remaining intersection factors give
an explicit homogeneous complement; no denominator cancellation is used.
-/

noncomputable section

namespace CycleQ2LiteralCartierIntersectionFactor

open CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricCartierNormalLift
  CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralConeIntersectionTransport

def chosenCoordinate (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) (a : Fin 4) : Fin 3 :=
  if ha : a ∈ t then (ht a ha).choose else 0

def chosenVertex (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) (a : Fin 4) : Vertex :=
  (a,chosenCoordinate s t ht a)

theorem chosenVertex_mem (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) (a : Fin 4) (ha : a ∈ t) :
    chosenVertex s t ht a ∈ s := by
  simp only [chosenVertex, chosenCoordinate, dif_pos ha]
  exact (ht a ha).choose_spec

theorem chosenVertex_injective (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    Function.Injective (chosenVertex s t ht) := by
  intro a b hab
  exact congrArg Prod.fst hab

def chosenVertices (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) : Finset Vertex :=
  t.image (chosenVertex s t ht)

theorem chosenVertices_subset (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    chosenVertices s t ht ⊆ s := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
  exact chosenVertex_mem s t ht a ha

def coordinateProduct (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) : SurfaceRing 57 1 :=
  ∏ a ∈ t, CycleQ2GeometricSurfaceCoordinates.coordinateElement 57 1 (chosenCoordinate s t ht a)

theorem coordinateProduct_homogeneous (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    coordinateProduct s t ht ∈ surfaceGrade 57 1 t.card := by
  simpa only [coordinateProduct, Finset.sum_const, nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using
    SetLike.prod_mem_graded (surfaceGrade 57 1) (fun _ : Fin 4 => 1)
      (fun a => CycleQ2GeometricSurfaceCoordinates.coordinateElement 57 1 (chosenCoordinate s t ht a))
      (fun a _ => CycleQ2GradedCechProjection.coordinateElement_homogeneous 57 1 (chosenCoordinate s t ht a))

theorem chosenProduct_factor (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    closedProduct (chosenVertices s t ht) = coverProduct 57 1 t * coordinateProduct s t ht := by
  change (∏ v ∈ t.image (chosenVertex s t ht), refinedDenominator 57 1 v.1 v.2) = _
  rw [Finset.prod_image (fun a _ b _ h => chosenVertex_injective s t ht h)]
  change (∏ a ∈ t, coverElement 57 1 a *
    CycleQ2GeometricSurfaceCoordinates.coordinateElement 57 1 (chosenCoordinate s t ht a)) = _
  exact Finset.prod_mul_distrib

def complement (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) : SurfaceRing 57 1 :=
  coordinateProduct s t ht * closedProduct (s \ chosenVertices s t ht)

theorem complement_homogeneous (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    complement s t ht ∈ surfaceGrade 57 1 (t.card + productDegree (s \ chosenVertices s t ht)) :=
  SetLike.mul_mem_graded (coordinateProduct_homogeneous s t ht)
    (closedProduct_homogeneous (s \ chosenVertices s t ht))

theorem originalProduct_factor (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    closedProduct s = coverProduct 57 1 t * complement s t ht := by
  rw [closedProduct_factor (chosenVertices_subset s t ht), chosenProduct_factor]
  exact mul_assoc _ _ _

end CycleQ2LiteralCartierIntersectionFactor

end

/-!
## The two original projective section projections are the same restriction

The old polynomial-preserving closed-ring equivalence and the actual
intersection transport commute with the genuine ordinary localization
map. The explicit homogeneous complement identifies the native map.
Projection naturality and the actual Proj section restriction then bind
projection after closed transport to restriction of the earlier original
projectSection. No new cohomology model or trace is introduced.
-/

noncomputable section

namespace CycleQ2LiteralCartierProjectionBinding

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
  CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricCartierNormalLift
  CycleQ2CartierSurfaceGrading CycleQ2CartierHomogeneousCech CycleQ2CartierProjectiveCover
  CycleQ2GradedLocalizationProjection CycleQ2LiteralGradedReduction
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionProjection
  CycleQ2LiteralProjectiveIntersectionRestrictions CycleQ2LiteralConeIntersectionTransport
  CycleQ2LiteralCartierIntersectionFactor CycleQ2LiteralCartierTransitionBinding
  CycleQ2LiteralCartierOverlapSplittings

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

def originalConeMap (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    CoverLocal 57 1 t →ₐ[SurfaceRing 57 1] ClosedCone s :=
  CycleQ2GeometricKernelLocalization.thickRestriction (SurfaceRing 57 1)
    ⟨complement s t ht, originalProduct_factor s t ht⟩

theorem originalConeMap_closedRingEquiv (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (x : OldClosed t) :
    originalConeMap s t ht (CycleQ2LiteralCartierSplittings.closedRingEquiv t x) = closedMap s t ht x := by
  have he : (originalConeMap s t ht).toRingHom.comp
      (CycleQ2LiteralCartierSplittings.closedRingEquiv t).toRingHom = (closedMap s t ht).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (closedDenominator t))
    apply RingHom.ext
    intro z
    change originalConeMap s t ht (CycleQ2LiteralCartierSplittings.closedRingEquiv t _) = closedMap s t ht _
    rw [CycleQ2LiteralCartierCochainNaturality.closedRingEquiv_base,
      (originalConeMap s t ht).commutes, closedMap_base]
    rfl
  exact RingHom.congr_fun he x

def originalNativeMap (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    HomogeneousCoverLocal 57 1 t →+* ClosedRing s :=
  HomogeneousLocalization.awayMap (surfaceGrade 57 1) (complement_homogeneous s t ht) (originalProduct_factor s t ht)

theorem originalNativeMap_val (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (x : HomogeneousCoverLocal 57 1 t) :
    (originalNativeMap s t ht x).val = originalConeMap s t ht x.val :=
  homogeneousRestriction_val (surfaceGrade 57 1) (complement_homogeneous s t ht)
    (originalProduct_factor s t ht) (originalConeMap s t ht) x

theorem projection_closedMap (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (x : OldClosed t) :
    closedProjection s (closedMap s t ht x) = originalNativeMap s t ht
      (degreeZero (surfaceGrade 57 1) (coverProduct_mem_grade 57 1 t)
        (CycleQ2LiteralCartierSplittings.closedRingEquiv t x)) := by
  rw [← originalConeMap_closedRingEquiv]
  exact degreeZero_naturality (surfaceGrade 57 1) (coverProduct_mem_grade 57 1 t)
    (complement_homogeneous s t ht) (originalProduct_factor s t ht) (closedProduct_homogeneous s)
    (originalConeMap s t ht) _

theorem closedOpen_le_coverPatch (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    closedOpen s ≤ coverPatch 57 1 t :=
  Proj.basicOpen_mono (surfaceGrade 57 1) (coverProduct 57 1 t) (closedProduct s)
    ⟨complement s t ht, originalProduct_factor s t ht⟩

theorem originalNativeMap_sections (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (hs : s.Nonempty) (hnt : t.Nonempty) (x : HomogeneousCoverLocal 57 1 t) :
    (projectiveSurface 57 1).presheaf.map (homOfLE (closedOpen_le_coverPatch s t ht)).op
      (coverSectionsEquiv 57 1 t hnt x) = closedSectionsEquiv s hs (originalNativeMap s t ht x) :=
  congrArg (fun k => k x) (Proj.awayMap_awayToSection (surfaceGrade 57 1)
    (complement_homogeneous s t ht) (originalProduct_factor s t ht)).symm

theorem projectSection_closedMap (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (hs : s.Nonempty) (hnt : t.Nonempty) (x : OldClosed t) :
    closedSectionsEquiv s hs (closedProjection s (closedMap s t ht x)) =
      (projectiveSurface 57 1).presheaf.map (homOfLE (closedOpen_le_coverPatch s t ht)).op
        (CycleQ2LiteralCartierProjectedCup.projectSection t hnt
          (CycleQ2LiteralCartierSplittings.closedRingEquiv t x)) := by
  rw [projection_closedMap]
  exact (originalNativeMap_sections s t ht hs hnt _).symm

end CycleQ2LiteralCartierProjectionBinding

end

/-!
## The actual frame-gauge edge cochain on the twelve-open cover

The values are sections of the original additive structure sheaf,
obtained from the actual native intersection rings. The original
coordinate frame gauge is used on increasing lexicographic vertex
pairs and extended with alternating signs. Its actual Cech boundary is
normalized and closed in the existing finite-cover complex.
-/

noncomputable section

namespace CycleQ2LiteralNativeGaugeSections

open AlgebraicGeometry CategoryTheory TopologicalSpace
  CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech
  CycleQ2CartierProjectiveCover CycleQ2ProjectiveCartierIdeal
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralNativeFrameGauge

abbrev coefficientSheaf := CycleQ2ProjectiveCartierIntersections.additiveSheaf 57 1

def cover (v : Vertex) : Opens (projectiveSurface 57 1) := refinedOpen 57 1 v.1 v.2

theorem cover_covers : (⨆ v : Vertex, cover v) = ⊤ := by
  change (⨆ v : Vertex, refinedOpen 57 1 v.1 v.2) = ⊤
  rw [iSup_prod]
  exact literal_refinedOpen_cover

theorem cover_first (v : Vertex) : cover v ≤ coverFamily 57 1 v.1 := by
  rw [cover, refinedOpen_eq]
  exact inf_le_left

def rank (v : Vertex) : ℕ := 3 * v.1.val + v.2.val

theorem rank_injective : Function.Injective rank := by
  intro u v huv
  have hu := u.2.isLt
  have hv := v.2.isLt
  dsimp only [rank] at huv
  have hfirst : u.1.val = v.1.val := by omega
  apply Prod.ext
  · exact Fin.ext hfirst
  · apply Fin.ext
    omega

theorem rank_first_mono {u v : Vertex} (h : rank u ≤ rank v) : u.1 ≤ v.1 := by
  have hu := u.2.isLt
  have hv := v.2.isLt
  change u.1.val ≤ v.1.val
  dsimp only [rank] at h
  omega

theorem common_le_pair (u v : Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) : W ≤ closedOpen {u,v} := by
  rw [closedOpen_eq]
  refine le_iInf (fun x => le_iInf (fun hx => ?_))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu
  · exact hv

def rawGaugeValue (u v : Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) : Sections coefficientSheaf W :=
  res coefficientSheaf (common_le_pair u v W hu hv)
    (closedSectionsEquiv {u,v} (by simp) (frameGauge {u,v} u v (by simp) (by simp)))

theorem rawGaugeValue_restrict (u v : Vertex) {W V : Opens (projectiveSurface 57 1)}
    (hVW : V ≤ W) (hu : W ≤ cover u) (hv : W ≤ cover v) :
    res coefficientSheaf hVW (rawGaugeValue u v W hu hv) =
      rawGaugeValue u v V (hVW.trans hu) (hVW.trans hv) := res_comp coefficientSheaf _ _ _

def gaugeOne : One coefficientSheaf cover := fun u v =>
  if rank u < rank v then rawGaugeValue u v (cover u ⊓ cover v) inf_le_left inf_le_right
  else if rank v < rank u then -rawGaugeValue v u (cover u ⊓ cover v) inf_le_right inf_le_left
  else 0

theorem edgeValue_gaugeOne (u v : Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) :
    edgeValue coefficientSheaf cover gaugeOne u v W hu hv =
      if rank u < rank v then rawGaugeValue u v W hu hv
      else if rank v < rank u then -rawGaugeValue v u W hv hu else 0 := by
  unfold edgeValue gaugeOne
  split_ifs
  · exact rawGaugeValue_restrict u v (le_inf hu hv) inf_le_left inf_le_right
  · rw [map_neg, rawGaugeValue_restrict]
  · exact map_zero _

theorem edgeValue_gaugeOne_self (u : Vertex) (W : Opens (projectiveSurface 57 1)) (hu : W ≤ cover u) :
    edgeValue coefficientSheaf cover gaugeOne u u W hu hu = 0 := by
  rw [edgeValue_gaugeOne]
  simp only [lt_self_iff_false, if_false]

theorem edgeValue_gaugeOne_reverse (u v : Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) :
    edgeValue coefficientSheaf cover gaugeOne u v W hu hv =
      -edgeValue coefficientSheaf cover gaugeOne v u W hv hu := by
  rw [edgeValue_gaugeOne, edgeValue_gaugeOne]
  by_cases h : rank u < rank v
  · have hn : ¬ rank v < rank u := Nat.not_lt_of_ge (Nat.le_of_lt h)
    simp only [h, hn, if_true, if_false, neg_neg]
  · by_cases h' : rank v < rank u
    · simp only [h, h', if_true, if_false]
    · simp only [h, h', if_false, neg_zero]

def gaugeBoundary : Two coefficientSheaf cover := fun u v w =>
  boundaryValue coefficientSheaf cover gaugeOne u v w ((cover u ⊓ cover v) ⊓ cover w)
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right

theorem faceValue_gaugeBoundary (u v w : Vertex) (W : Opens (projectiveSurface 57 1))
    (hu : W ≤ cover u) (hv : W ≤ cover v) (hw : W ≤ cover w) :
    faceValue coefficientSheaf cover gaugeBoundary u v w W hu hv hw =
      boundaryValue coefficientSheaf cover gaugeOne u v w W hu hv hw := by
  unfold faceValue gaugeBoundary boundaryValue edgeValue
  simp only [map_add, map_sub, res_comp]

theorem gaugeBoundary_normalized : NormalizedTwo coefficientSheaf cover gaugeBoundary where
  repeat12 u w W hu hw := by
    rw [faceValue_gaugeBoundary]
    unfold boundaryValue
    rw [edgeValue_gaugeOne_self]
    abel
  repeat23 u v W hu hv := by
    rw [faceValue_gaugeBoundary]
    unfold boundaryValue
    rw [edgeValue_gaugeOne_self]
    abel
  swap12 u v w W hu hv hw := by
    rw [faceValue_gaugeBoundary, faceValue_gaugeBoundary]
    unfold boundaryValue
    rw [edgeValue_gaugeOne_reverse u v W hu hv]
    abel
  swap23 u v w W hu hv hw := by
    rw [faceValue_gaugeBoundary, faceValue_gaugeBoundary]
    unfold boundaryValue
    rw [edgeValue_gaugeOne_reverse v w W hv hw]
    abel

theorem gaugeBoundary_closed : IsTwoCocycle coefficientSheaf cover gaugeBoundary := by
  intro u v w z W hu hv hw hz
  simp only [faceValue_gaugeBoundary, boundaryValue]
  abel

end CycleQ2LiteralNativeGaugeSections

end

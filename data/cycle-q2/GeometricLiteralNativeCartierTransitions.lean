import Proposal.GeometricLiteralNativeHomogeneousFractions
import Proposal.GeometricLiteralCartierLiftedTransitions

/-!
# Cartier frames and transitions on projective intersections

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The six original lifted transitions as native projective units

The original cone units are transported through the fixed-coordinate
localization maps. The actual projective frames have degrees 2,2,0,0.
Their transition units include the original coordinate ratios, and the
identities below retain these factors in the ordinary localization.
The complementary quadratic units come from the original equation
F - epsilon B*, rather than a new invertibility hypothesis.
-/

noncomputable section

namespace CycleQ2LiteralNativeTransitionUnits

open HomogeneousLocalization CycleQ2CartierSurfaceGrading
  CycleQ2LiteralGradedDeformation CycleQ2LiteralProjectiveDeformation
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2LiteralConeIntersectionTransport
  CycleQ2LiteralNativeHomogeneousFractions CycleQ2LiteralCartierLiftedTransitions

def valueUnit (s : Finset Vertex) : (ThickRing s)ˣ →* (ThickCone s)ˣ :=
  Units.map (algebraMap (ThickRing s) (ThickCone s)).toMonoidHom

theorem valueUnit_value (s : Finset Vertex) (u : (ThickRing s)ˣ) :
    (valueUnit s u : ThickCone s) = (u : ThickRing s).val := rfl

theorem mapUnit_neg {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Rˣ) : Units.map f.toMonoidHom (-u) = -Units.map f.toMonoidHom u := by
  apply Units.ext
  exact map_neg f (u : R)

theorem valueUnit_neg (s : Finset Vertex) (u : (ThickRing s)ˣ) :
    valueUnit s (-u) = -valueUnit s u :=
  mapUnit_neg (algebraMap (ThickRing s) (ThickCone s)) u

def transportedUnit (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (u : (OldThick t)ˣ) : (ThickCone s)ˣ := Units.map (thickMap s t ht).toMonoidHom u

theorem transportedUnit_value (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (u : (OldThick t)ˣ) : (transportedUnit s t ht u : ThickCone s) = thickMap s t ht (u : OldThick t) := rfl

def cartierUnit (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) : (ThickCone s)ˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S := ThickCone s) (thickProduct s) (thickCartier_dvd ha)).unit

theorem cartierUnit_value (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    (cartierUnit s a ha : ThickCone s) = algebraMap GradedDeformation (ThickCone s) (cartierElement a) :=
  IsUnit.unit_spec _

theorem transported_covered (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t)
    (a : Fin 4) (ha : a ∈ t) :
    transportedUnit s t ht (coveredUnit t a ha) = cartierUnit s a (ht a ha) := by
  apply Units.ext
  rw [transportedUnit_value, coveredUnit_value, thickMap_polynomial, cartierUnit_value]
  rfl

def normalizedConeUnit (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    {k : ℕ} (p : GradedDeformation) (hp : p ∈ deformationGrade k)
    (u : (ThickCone s)ˣ) (hu : (u : ThickCone s) = algebraMap GradedDeformation (ThickCone s) p) :
    (ThickRing s)ˣ :=
  normalizedUnit s v hv p hp (hu ▸ u.isUnit)

theorem normalizedConeUnit_mul (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    {k : ℕ} (p : GradedDeformation) (hp : p ∈ deformationGrade k)
    (u : (ThickCone s)ˣ) (hu : (u : ThickCone s) = algebraMap GradedDeformation (ThickCone s) p) :
    valueUnit s (normalizedConeUnit s v hv p hp u hu) * coordinateUnit s v hv ^ k = u := by
  apply Units.ext
  change (normalizedConeUnit s v hv p hp u hu : ThickRing s).val *
      (coordinateUnit s v hv : ThickCone s) ^ k = (u : ThickCone s)
  rw [coordinateUnit_value]
  change (normalized s v hv p hp).val * coordinateValue s v ^ k = (u : ThickCone s)
  rw [normalized_val_mul, hu]

def coordinateRatio (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) : (ThickRing s)ˣ :=
  normalizedConeUnit s v hv (coordinateElement w.2) (coordinateElement_homogeneous w.2)
    (coordinateUnit s w hw) (coordinateUnit_value s w hw)

theorem coordinateRatio_mul (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    valueUnit s (coordinateRatio s v w hv hw) * coordinateUnit s v hv = coordinateUnit s w hw := by
  simpa only [coordinateRatio, pow_one] using normalizedConeUnit_mul s v hv
    (coordinateElement w.2) (coordinateElement_homogeneous w.2)
    (coordinateUnit s w hw) (coordinateUnit_value s w hw)

def normalizedCartierUnit (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    (a : Fin 4) (ha : Admissible s a) : (ThickRing s)ˣ :=
  normalizedConeUnit s v hv (cartierElement a) (cartierElement_homogeneous a)
    (cartierUnit s a ha) (cartierUnit_value s a ha)

theorem normalizedCartierUnit_mul (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    (a : Fin 4) (ha : Admissible s a) :
    valueUnit s (normalizedCartierUnit s v hv a ha) * coordinateUnit s v hv ^ coverDegree a =
      cartierUnit s a ha :=
  normalizedConeUnit_mul s v hv (cartierElement a) (cartierElement_homogeneous a)
    (cartierUnit s a ha) (cartierUnit_value s a ha)

def native01 (s : Finset Vertex) (l m : Fin 3) (hv : (0,l) ∈ s) (hw : (1,m) ∈ s) : (ThickRing s)ˣ :=
  -(normalizedCartierUnit s (0,l) hv 0 ⟨l,hv⟩) *
    (normalizedCartierUnit s (0,l) hv 1 ⟨m,hw⟩)⁻¹ *
    coordinateRatio s (0,l) (1,m) hv hw ^ 2

theorem transported_lifted01 (s : Finset Vertex) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (1,m) ∈ s) :
    transportedUnit s {0,1} (admits_pair s (0,l) (1,m) hv hw) lifted01 =
      -(cartierUnit s 0 ⟨l,hv⟩) * (cartierUnit s 1 ⟨m,hw⟩)⁻¹ := by
  unfold lifted01 CycleQ2GeometricCartierTransitionUnits.transition01 transportedUnit
  rw [map_mul, map_inv, mapUnit_neg]
  change -(transportedUnit s {0,1} _ (coveredUnit {0,1} 0 (by simp))) *
    (transportedUnit s {0,1} _ (coveredUnit {0,1} 1 (by simp)))⁻¹ = _
  rw [transported_covered, transported_covered]

theorem native01_mul (s : Finset Vertex) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (1,m) ∈ s) :
    valueUnit s (native01 s l m hv hw) * coordinateUnit s (0,l) hv ^ 2 =
      transportedUnit s {0,1} (admits_pair s (0,l) (1,m) hv hw) lifted01 *
        coordinateUnit s (1,m) hw ^ 2 := by
  have h0 := normalizedCartierUnit_mul s (0,l) hv 0 ⟨l,hv⟩
  have h1 := normalizedCartierUnit_mul s (0,l) hv 1 ⟨m,hw⟩
  change valueUnit s (normalizedCartierUnit s (0,l) hv 0 ⟨l,hv⟩) *
    coordinateUnit s (0,l) hv ^ 4 = _ at h0
  change valueUnit s (normalizedCartierUnit s (0,l) hv 1 ⟨m,hw⟩) *
    coordinateUnit s (0,l) hv ^ 4 = _ at h1
  have hratio : valueUnit s (normalizedCartierUnit s (0,l) hv 0 ⟨l,hv⟩) *
      (valueUnit s (normalizedCartierUnit s (0,l) hv 1 ⟨m,hw⟩))⁻¹ =
        cartierUnit s 0 ⟨l,hv⟩ * (cartierUnit s 1 ⟨m,hw⟩)⁻¹ := by
    rw [← h0, ← h1, mul_inv_rev]
    simp only [mul_assoc, mul_inv_cancel_left]
  have hsign : valueUnit s (-(normalizedCartierUnit s (0,l) hv 0 ⟨l,hv⟩) *
      (normalizedCartierUnit s (0,l) hv 1 ⟨m,hw⟩)⁻¹) =
        transportedUnit s {0,1} (admits_pair s (0,l) (1,m) hv hw) lifted01 := by
    rw [map_mul, map_inv, valueUnit_neg, neg_mul, hratio,
      transported_lifted01 s l m hv hw, neg_mul]
  change valueUnit s ((-(normalizedCartierUnit s (0,l) hv 0 ⟨l,hv⟩) *
    (normalizedCartierUnit s (0,l) hv 1 ⟨m,hw⟩)⁻¹ *
    coordinateRatio s (0,l) (1,m) hv hw ^ 2)) * coordinateUnit s (0,l) hv ^ 2 = _
  rw [map_mul, map_pow, hsign, mul_assoc, ← mul_pow, coordinateRatio_mul]

theorem transported_lifted02_value (s : Finset Vertex) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (2,m) ∈ s) :
    (transportedUnit s {0,2} (admits_pair s (0,l) (2,m) hv hw) lifted02 : ThickCone s) =
      algebraMap GradedDeformation (ThickCone s) (cartierElement 3) := by
  rw [transportedUnit_value, lifted02_value, thickMap_polynomial]
  rfl

theorem transported_lifted13_value (s : Finset Vertex) (l m : Fin 3)
    (hv : (1,l) ∈ s) (hw : (3,m) ∈ s) :
    (transportedUnit s {1,3} (admits_pair s (1,l) (3,m) hv hw) lifted13 : ThickCone s) =
      algebraMap GradedDeformation (ThickCone s) (cartierElement 2) := by
  rw [transportedUnit_value, lifted13_value, thickMap_polynomial]
  rfl

def native02 (s : Finset Vertex) (l m : Fin 3) (hv : (0,l) ∈ s) (hw : (2,m) ∈ s) : (ThickRing s)ˣ :=
  normalizedConeUnit s (0,l) hv (cartierElement 3) (cartierElement_homogeneous 3)
    (transportedUnit s {0,2} (admits_pair s (0,l) (2,m) hv hw) lifted02)
    (transported_lifted02_value s l m hv hw)

def native03 (s : Finset Vertex) (l m : Fin 3) (hv : (0,l) ∈ s) (hw : (3,m) ∈ s) : (ThickRing s)ˣ :=
  normalizedCartierUnit s (0,l) hv 3 ⟨m,hw⟩

def native12 (s : Finset Vertex) (l m : Fin 3) (hv : (1,l) ∈ s) (hw : (2,m) ∈ s) : (ThickRing s)ˣ :=
  normalizedCartierUnit s (1,l) hv 2 ⟨m,hw⟩

def native13 (s : Finset Vertex) (l m : Fin 3) (hv : (1,l) ∈ s) (hw : (3,m) ∈ s) : (ThickRing s)ˣ :=
  normalizedConeUnit s (1,l) hv (cartierElement 2) (cartierElement_homogeneous 2)
    (transportedUnit s {1,3} (admits_pair s (1,l) (3,m) hv hw) lifted13)
    (transported_lifted13_value s l m hv hw)

def native23 (s : Finset Vertex) : (ThickRing s)ˣ := 1

theorem native02_mul (s : Finset Vertex) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (2,m) ∈ s) :
    valueUnit s (native02 s l m hv hw) * coordinateUnit s (0,l) hv ^ 2 =
      transportedUnit s {0,2} (admits_pair s (0,l) (2,m) hv hw) lifted02 :=
  normalizedConeUnit_mul s (0,l) hv (cartierElement 3) (cartierElement_homogeneous 3)
    (transportedUnit s {0,2} (admits_pair s (0,l) (2,m) hv hw) lifted02)
    (transported_lifted02_value s l m hv hw)

theorem native03_mul (s : Finset Vertex) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (3,m) ∈ s) :
    valueUnit s (native03 s l m hv hw) * coordinateUnit s (0,l) hv ^ 2 =
      transportedUnit s {0,3} (admits_pair s (0,l) (3,m) hv hw) lifted03 := by
  exact (normalizedCartierUnit_mul s (0,l) hv 3 ⟨m,hw⟩).trans
    (transported_covered s {0,3} (admits_pair s (0,l) (3,m) hv hw) 3 (by simp)).symm

theorem native12_mul (s : Finset Vertex) (l m : Fin 3)
    (hv : (1,l) ∈ s) (hw : (2,m) ∈ s) :
    valueUnit s (native12 s l m hv hw) * coordinateUnit s (1,l) hv ^ 2 =
      transportedUnit s {1,2} (admits_pair s (1,l) (2,m) hv hw) lifted12 := by
  exact (normalizedCartierUnit_mul s (1,l) hv 2 ⟨m,hw⟩).trans
    (transported_covered s {1,2} (admits_pair s (1,l) (2,m) hv hw) 2 (by simp)).symm

theorem native13_mul (s : Finset Vertex) (l m : Fin 3)
    (hv : (1,l) ∈ s) (hw : (3,m) ∈ s) :
    valueUnit s (native13 s l m hv hw) * coordinateUnit s (1,l) hv ^ 2 =
      transportedUnit s {1,3} (admits_pair s (1,l) (3,m) hv hw) lifted13 :=
  normalizedConeUnit_mul s (1,l) hv (cartierElement 2) (cartierElement_homogeneous 2)
    (transportedUnit s {1,3} (admits_pair s (1,l) (3,m) hv hw) lifted13)
    (transported_lifted13_value s l m hv hw)

theorem native23_value (s : Finset Vertex) (l m : Fin 3)
    (hv : (2,l) ∈ s) (hw : (3,m) ∈ s) :
    valueUnit s (native23 s) = transportedUnit s {2,3} (admits_pair s (2,l) (3,m) hv hw) lifted23 := by
  exact (map_one _).trans (map_one _).symm

end CycleQ2LiteralNativeTransitionUnits

end

/-!
## The original Cartier generators on the native intersections

The generators are restrictions of the already constructed original
refined generators of the actual curve ideal. Their values are the
original f2/X_l^2 and f1/X_l^2, and their regularity is proved on each
actual product localization using the original cofactor torsion bounds.
Reduction of the corresponding native homogeneous fractions gives
precisely these original generators.
-/

noncomputable section

namespace CycleQ2LiteralNativeCartierFrames

open HomogeneousLocalization CycleQ2SeedTrace CycleQ2NormalConnecting
  CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricCartierNormalLift
  CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal
  CycleQ2LiteralGradedDeformation CycleQ2LiteralGradedReduction
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionProjection CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2LiteralProjectiveVertexRestrictions
  CycleQ2LiteralNativeHomogeneousFractions CycleQ2GradedLocalizationProjection

def closedCoordinateValue (s : Finset Vertex) (v : Vertex) : ClosedCone s :=
  algebraMap (SurfaceRing 57 1) (ClosedCone s)
    (CycleQ2GeometricSurfaceCoordinates.coordinateElement 57 1 v.2)

theorem reduction_coordinateValue (s : Finset Vertex) (v : Vertex) :
    ordinaryReduction s (coordinateValue s v) = closedCoordinateValue s v := by
  change ordinaryReduction s (algebraMap GradedDeformation (ThickCone s) (coordinateElement v.2)) = _
  rw [CycleQ2LiteralProjectiveIntersectionRestrictions.ordinaryReduction_base, reduction_coordinateElement]
  rfl

theorem closedCoordinateValue_isUnit (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    IsUnit (closedCoordinateValue s v) := by
  rw [← reduction_coordinateValue]
  exact (coordinateValue_isUnit s v hv).map (ordinaryReduction s)

def generator (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) : ClosedRing s :=
  closedVertexRestriction s v hv (refinedGenerator 57 1 v.1 v.2)

theorem generator_first_mul (s : Finset Vertex) (l : Fin 3) (hv : (0,l) ∈ s) :
    (generator s (0,l) hv).val * closedCoordinateValue s (0,l) ^ 2 =
      algebraMap (SurfaceRing 57 1) (ClosedCone s) (surfaceQuotient 57 1 originalF2) := by
  rw [generator, closedVertexRestriction_val]
  have h := congrArg (closedVertexConeRestriction s (0,l) hv)
    (refinedGenerator_first_val_mul 57 1 l)
  rw [map_mul, map_pow, (closedVertexConeRestriction s (0,l) hv).commutes,
    (closedVertexConeRestriction s (0,l) hv).commutes] at h
  exact h

theorem generator_second_mul (s : Finset Vertex) (l : Fin 3) (hv : (1,l) ∈ s) :
    (generator s (1,l) hv).val * closedCoordinateValue s (1,l) ^ 2 =
      algebraMap (SurfaceRing 57 1) (ClosedCone s) (surfaceQuotient 57 1 (originalF1 57)) := by
  rw [generator, closedVertexRestriction_val]
  have h := congrArg (closedVertexConeRestriction s (1,l) hv)
    (refinedGenerator_second_val_mul 57 1 l)
  rw [map_mul, map_pow, (closedVertexConeRestriction s (1,l) hv).commutes,
    (closedVertexConeRestriction s (1,l) hv).commutes] at h
  exact h

theorem generator_third (s : Finset Vertex) (l : Fin 3) (hv : (2,l) ∈ s) :
    generator s (2,l) hv = 1 := by
  change closedVertexRestriction s (2,l) hv 1 = 1
  exact map_one _

theorem generator_fourth (s : Finset Vertex) (l : Fin 3) (hv : (3,l) ∈ s) :
    generator s (3,l) hv = 1 := by
  change closedVertexRestriction s (3,l) hv 1 = 1
  exact map_one _

theorem first_polynomial_regular (s : Finset Vertex) (hv : Admissible s 0) :
    IsSMulRegular (ClosedCone s)
      (algebraMap (SurfaceRing 57 1) (ClosedCone s) (surfaceQuotient 57 1 originalF2)) := by
  apply regular_after_localizing
  intro x hx
  obtain ⟨q,hq⟩ := closedCartier_dvd hv
  change closedProduct s = surfaceQuotient 57 1 (originalG1 57) * q at hq
  rw [hq, mul_right_comm, first_generator_torsion 57 1 x hx, zero_mul]

theorem second_polynomial_regular (s : Finset Vertex) (hv : Admissible s 1) :
    IsSMulRegular (ClosedCone s)
      (algebraMap (SurfaceRing 57 1) (ClosedCone s) (surfaceQuotient 57 1 (originalF1 57))) := by
  apply regular_after_localizing
  intro x hx
  obtain ⟨q,hq⟩ := closedCartier_dvd hv
  change closedProduct s = surfaceQuotient 57 1 originalG2 * q at hq
  rw [hq, mul_right_comm, second_generator_torsion 57 1 x hx, zero_mul]

theorem generator_first_regular (s : Finset Vertex) (l : Fin 3) (hv : (0,l) ∈ s) :
    IsSMulRegular (ClosedRing s) (generator s (0,l) hv) := by
  apply isSMulRegular_of_val
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  apply (first_polynomial_regular s ⟨l,hv⟩).right_eq_zero_of_smul
  change algebraMap (SurfaceRing 57 1) (ClosedCone s) (surfaceQuotient 57 1 originalF2) * x = 0
  change (generator s (0,l) hv).val * x = 0 at hx
  rw [← generator_first_mul s l hv]
  calc
    ((generator s (0,l) hv).val * closedCoordinateValue s (0,l) ^ 2) * x =
        closedCoordinateValue s (0,l) ^ 2 * ((generator s (0,l) hv).val * x) := by ring
    _ = 0 := by rw [hx, mul_zero]

theorem generator_second_regular (s : Finset Vertex) (l : Fin 3) (hv : (1,l) ∈ s) :
    IsSMulRegular (ClosedRing s) (generator s (1,l) hv) := by
  apply isSMulRegular_of_val
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  apply (second_polynomial_regular s ⟨l,hv⟩).right_eq_zero_of_smul
  change algebraMap (SurfaceRing 57 1) (ClosedCone s) (surfaceQuotient 57 1 (originalF1 57)) * x = 0
  change (generator s (1,l) hv).val * x = 0 at hx
  rw [← generator_second_mul s l hv]
  calc
    ((generator s (1,l) hv).val * closedCoordinateValue s (1,l) ^ 2) * x =
        closedCoordinateValue s (1,l) ^ 2 * ((generator s (1,l) hv).val * x) := by ring
    _ = 0 := by rw [hx, mul_zero]

theorem generator_regular (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    IsSMulRegular (ClosedRing s) (generator s v hv) := by
  rcases v with ⟨a,l⟩
  fin_cases a
  · exact generator_first_regular s l hv
  · exact generator_second_regular s l hv
  · change IsSMulRegular (ClosedRing s) (generator s (2,l) hv)
    rw [generator_third s l hv]
    exact IsSMulRegular.one _
  · change IsSMulRegular (ClosedRing s) (generator s (3,l) hv)
    rw [generator_fourth s l hv]
    exact IsSMulRegular.one _

theorem reduction_normalized_mul (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    {k : ℕ} (p : GradedDeformation) (hp : p ∈ deformationGrade k) :
    (nativeReduction s (normalized s v hv p hp)).val * closedCoordinateValue s v ^ k =
      algebraMap (SurfaceRing 57 1) (ClosedCone s) (reduction p) := by
  have h := congrArg (ordinaryReduction s) (normalized_val_mul s v hv p hp)
  rw [map_mul, map_pow, ordinaryReduction_val, reduction_coordinateValue,
    CycleQ2LiteralProjectiveIntersectionRestrictions.ordinaryReduction_base] at h
  exact h

theorem reduced_normalized_first_generator (s : Finset Vertex) (l : Fin 3) (hv : (0,l) ∈ s) :
    nativeReduction s (normalized s (0,l) hv (cartierElement 3) (cartierElement_homogeneous 3)) =
      generator s (0,l) hv := by
  apply HomogeneousLocalization.val_injective
  apply ((closedCoordinateValue_isUnit s (0,l) hv).pow 2).mul_right_cancel
  rw [generator_first_mul]
  have h := reduction_normalized_mul s (0,l) hv (cartierElement 3) (cartierElement_homogeneous 3)
  rw [reduction_cartierElement] at h
  exact h

theorem reduced_normalized_second_generator (s : Finset Vertex) (l : Fin 3) (hv : (1,l) ∈ s) :
    nativeReduction s (normalized s (1,l) hv (cartierElement 2) (cartierElement_homogeneous 2)) =
      generator s (1,l) hv := by
  apply HomogeneousLocalization.val_injective
  apply ((closedCoordinateValue_isUnit s (1,l) hv).pow 2).mul_right_cancel
  rw [generator_second_mul]
  have h := reduction_normalized_mul s (1,l) hv (cartierElement 2) (cartierElement_homogeneous 2)
  rw [reduction_cartierElement] at h
  exact h

end CycleQ2LiteralNativeCartierFrames

end

/-!
## Native transitions of the original inverse Cartier ideal

All sixteen oriented pairs use the original six lifted units, their
inverses, or the original coordinate changes on a single Cartier open.
Their reductions carry the original restricted generator at the target
to the original restricted generator at the source. Regularity of those
same generators proves the multiplicative cocycle on every triple,
including repeated original Cartier indices.
-/

noncomputable section

namespace CycleQ2LiteralNativeCartierTransitions

open HomogeneousLocalization CycleQ2SeedTrace CycleQ2NormalConnecting
  CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricCartierNormalLift
  CycleQ2LiteralGradedDeformation CycleQ2LiteralGradedReduction
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionProjection CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2LiteralConeIntersectionTransport
  CycleQ2LiteralNativeHomogeneousFractions CycleQ2LiteralNativeTransitionUnits
  CycleQ2LiteralNativeCartierFrames CycleQ2LiteralCartierLiftedTransitions

def reduceUnit (s : Finset Vertex) : (ThickRing s)ˣ →* (ClosedRing s)ˣ :=
  Units.map (nativeReduction s).toMonoidHom

theorem reduceUnit_value (s : Finset Vertex) (u : (ThickRing s)ˣ) :
    (reduceUnit s u : ClosedRing s) = nativeReduction s (u : ThickRing s) := rfl

theorem normalizedConeUnit_value (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    {k : ℕ} (p : GradedDeformation) (hp : p ∈ deformationGrade k)
    (u : (ThickCone s)ˣ) (hu : (u : ThickCone s) = algebraMap GradedDeformation (ThickCone s) p) :
    (normalizedConeUnit s v hv p hp u hu : ThickRing s) = normalized s v hv p hp :=
  normalizedUnit_value s v hv p hp (hu ▸ u.isUnit)

def closedPolynomial (s : Finset Vertex) (p : WeightedPoly) : ClosedCone s :=
  algebraMap (SurfaceRing 57 1) (ClosedCone s) (surfaceQuotient 57 1 p)

theorem reduction_cartierUnit (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    ordinaryReduction s (cartierUnit s a ha : ThickCone s) =
      closedPolynomial s (CycleQ2LiteralCartierSplittings.coverPolynomial a) := by
  rw [cartierUnit_value, CycleQ2LiteralProjectiveIntersectionRestrictions.ordinaryReduction_base,
    reduction_cartierElement]
  fin_cases a <;> rfl

theorem closed_factorization (s : Finset Vertex) :
    closedPolynomial s (originalF1 57) * closedPolynomial s (originalG1 57) +
      closedPolynomial s originalF2 * closedPolynomial s originalG2 = 0 := by
  have h := congrArg (algebraMap (SurfaceRing 57 1) (ClosedCone s)) (surfaceQuotient_F 57 1)
  simpa only [actualSeedEquation, map_add, map_mul, surfaceQuotient_h, zero_mul,
    add_zero, map_zero, closedPolynomial] using h

theorem reduced_lifted01_generator (s : Finset Vertex) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (1,m) ∈ s) :
    ordinaryReduction s (transportedUnit s {0,1} (admits_pair s (0,l) (1,m) hv hw) lifted01 : ThickCone s) *
      closedPolynomial s (originalF1 57) = closedPolynomial s originalF2 := by
  have ht : transportedUnit s {0,1} (admits_pair s (0,l) (1,m) hv hw) lifted01 *
      cartierUnit s 1 ⟨m,hw⟩ = -cartierUnit s 0 ⟨l,hv⟩ := by
    rw [transported_lifted01 s l m hv hw, mul_assoc, inv_mul_cancel, mul_one]
  have h := congrArg (fun u : (ThickCone s)ˣ => ordinaryReduction s (u : ThickCone s)) ht
  simp only [Units.val_mul, Units.val_neg, map_mul, map_neg, reduction_cartierUnit] at h
  change ordinaryReduction s (transportedUnit s {0,1} (admits_pair s (0,l) (1,m) hv hw) lifted01 : ThickCone s) *
    closedPolynomial s originalG2 = -closedPolynomial s (originalG1 57) at h
  have hu : IsUnit (closedPolynomial s originalG2) := by
    have hunit := (cartierUnit s 1 ⟨m,hw⟩).isUnit.map (ordinaryReduction s)
    rw [reduction_cartierUnit] at hunit
    exact hunit
  apply hu.mul_right_cancel
  linear_combination closedPolynomial s (originalF1 57) * h - closed_factorization s

theorem native01_generator (s : Finset Vertex) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (1,m) ∈ s) :
    (reduceUnit s (native01 s l m hv hw) : ClosedRing s) * generator s (1,m) hw = generator s (0,l) hv := by
  apply HomogeneousLocalization.val_injective
  rw [val_mul]
  apply ((closedCoordinateValue_isUnit s (0,l) hv).pow 2).mul_right_cancel
  have hn := congrArg (fun u : (ThickCone s)ˣ => ordinaryReduction s (u : ThickCone s))
    (native01_mul s l m hv hw)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, valueUnit_value, coordinateUnit_value,
    map_mul, map_pow, ordinaryReduction_val, reduction_coordinateValue] at hn
  change (nativeReduction s (native01 s l m hv hw : ThickRing s)).val *
    (generator s (1,m) hw).val * closedCoordinateValue s (0,l) ^ 2 = _
  calc
    (nativeReduction s (native01 s l m hv hw : ThickRing s)).val *
        (generator s (1,m) hw).val * closedCoordinateValue s (0,l) ^ 2 =
      (generator s (1,m) hw).val *
        ((nativeReduction s (native01 s l m hv hw : ThickRing s)).val * closedCoordinateValue s (0,l) ^ 2) := by ring
    _ = (generator s (1,m) hw).val *
        (ordinaryReduction s (transportedUnit s {0,1} (admits_pair s (0,l) (1,m) hv hw) lifted01 : ThickCone s) * closedCoordinateValue s (1,m) ^ 2) := by rw [hn]
    _ = ordinaryReduction s (transportedUnit s {0,1} (admits_pair s (0,l) (1,m) hv hw) lifted01 : ThickCone s) *
        ((generator s (1,m) hw).val * closedCoordinateValue s (1,m) ^ 2) := by ring
    _ = ordinaryReduction s (transportedUnit s {0,1} (admits_pair s (0,l) (1,m) hv hw) lifted01 : ThickCone s) *
        closedPolynomial s (originalF1 57) := by
      rw [generator_second_mul]
      rfl
    _ = closedPolynomial s originalF2 := reduced_lifted01_generator s l m hv hw
    _ = (generator s (0,l) hv).val * closedCoordinateValue s (0,l) ^ 2 :=
      (generator_first_mul s l hv).symm

theorem native02_generator (s : Finset Vertex) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (2,m) ∈ s) :
    (reduceUnit s (native02 s l m hv hw) : ClosedRing s) * generator s (2,m) hw = generator s (0,l) hv := by
  rw [generator_third, mul_one]
  change nativeReduction s (normalizedConeUnit s (0,l) hv (cartierElement 3)
    (cartierElement_homogeneous 3) _ _ : ThickRing s) = _
  rw [normalizedConeUnit_value]
  exact reduced_normalized_first_generator s l hv

theorem native03_generator (s : Finset Vertex) (l m : Fin 3)
    (hv : (0,l) ∈ s) (hw : (3,m) ∈ s) :
    (reduceUnit s (native03 s l m hv hw) : ClosedRing s) * generator s (3,m) hw = generator s (0,l) hv := by
  rw [generator_fourth, mul_one]
  change nativeReduction s (normalizedConeUnit s (0,l) hv (cartierElement 3)
    (cartierElement_homogeneous 3) (cartierUnit s 3 ⟨m,hw⟩) (cartierUnit_value s 3 ⟨m,hw⟩) : ThickRing s) = _
  rw [normalizedConeUnit_value]
  exact reduced_normalized_first_generator s l hv

theorem native12_generator (s : Finset Vertex) (l m : Fin 3)
    (hv : (1,l) ∈ s) (hw : (2,m) ∈ s) :
    (reduceUnit s (native12 s l m hv hw) : ClosedRing s) * generator s (2,m) hw = generator s (1,l) hv := by
  rw [generator_third, mul_one]
  change nativeReduction s (normalizedConeUnit s (1,l) hv (cartierElement 2)
    (cartierElement_homogeneous 2) (cartierUnit s 2 ⟨m,hw⟩) (cartierUnit_value s 2 ⟨m,hw⟩) : ThickRing s) = _
  rw [normalizedConeUnit_value]
  exact reduced_normalized_second_generator s l hv

theorem native13_generator (s : Finset Vertex) (l m : Fin 3)
    (hv : (1,l) ∈ s) (hw : (3,m) ∈ s) :
    (reduceUnit s (native13 s l m hv hw) : ClosedRing s) * generator s (3,m) hw = generator s (1,l) hv := by
  rw [generator_fourth, mul_one]
  change nativeReduction s (normalizedConeUnit s (1,l) hv (cartierElement 2)
    (cartierElement_homogeneous 2) _ _ : ThickRing s) = _
  rw [normalizedConeUnit_value]
  exact reduced_normalized_second_generator s l hv

theorem native23_generator (s : Finset Vertex) (l m : Fin 3)
    (hv : (2,l) ∈ s) (hw : (3,m) ∈ s) :
    (reduceUnit s (native23 s) : ClosedRing s) * generator s (3,m) hw = generator s (2,l) hv := by
  rw [generator_fourth, generator_third]
  change nativeReduction s 1 * 1 = 1
  rw [map_one, one_mul]

theorem coordinate_change_generator (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s)
    (hg : (generator s w hw).val * closedCoordinateValue s w ^ 2 =
      (generator s v hv).val * closedCoordinateValue s v ^ 2) :
    (reduceUnit s (coordinateRatio s v w hv hw ^ 2) : ClosedRing s) * generator s w hw = generator s v hv := by
  apply HomogeneousLocalization.val_injective
  rw [val_mul]
  apply ((closedCoordinateValue_isUnit s v hv).pow 2).mul_right_cancel
  have hc := congrArg (fun u : (ThickCone s)ˣ => ordinaryReduction s (u : ThickCone s))
    (congrArg (fun u : (ThickCone s)ˣ => u ^ 2) (coordinateRatio_mul s v w hv hw))
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, valueUnit_value, coordinateUnit_value,
    map_pow, map_mul, ordinaryReduction_val, reduction_coordinateValue, mul_pow] at hc
  change (nativeReduction s (↑(coordinateRatio s v w hv hw ^ 2) : ThickRing s)).val *
    (generator s w hw).val * closedCoordinateValue s v ^ 2 = _
  have hp : (nativeReduction s (↑(coordinateRatio s v w hv hw ^ 2) : ThickRing s)).val *
      closedCoordinateValue s v ^ 2 = closedCoordinateValue s w ^ 2 := by
    simpa only [Units.val_pow_eq_pow_val, map_pow, val_pow] using hc
  calc
    (nativeReduction s (↑(coordinateRatio s v w hv hw ^ 2) : ThickRing s)).val *
        (generator s w hw).val * closedCoordinateValue s v ^ 2 =
      (generator s w hw).val * ((nativeReduction s
        (↑(coordinateRatio s v w hv hw ^ 2) : ThickRing s)).val * closedCoordinateValue s v ^ 2) := by ring
    _ = (generator s w hw).val * closedCoordinateValue s w ^ 2 := by rw [hp]
    _ = (generator s v hv).val * closedCoordinateValue s v ^ 2 := hg

def nativeTransition (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) : (ThickRing s)ˣ := by
  rcases v with ⟨a,l⟩
  rcases w with ⟨b,m⟩
  refine CycleQ2FourToFiniteCech.fourCases
    (P := fun a => ∀ b : Fin 4, (a,l) ∈ s → (b,m) ∈ s → (ThickRing s)ˣ)
    ?_ ?_ ?_ ?_ a b hv hw
  · intro b
    refine CycleQ2FourToFiniteCech.fourCases
      (P := fun b => (0,l) ∈ s → (b,m) ∈ s → (ThickRing s)ˣ) ?_ ?_ ?_ ?_ b
    · intro hv hw
      exact coordinateRatio s (0,l) (0,m) hv hw ^ 2
    · intro hv hw
      exact native01 s l m hv hw
    · intro hv hw
      exact native02 s l m hv hw
    · intro hv hw
      exact native03 s l m hv hw
  · intro b
    refine CycleQ2FourToFiniteCech.fourCases
      (P := fun b => (1,l) ∈ s → (b,m) ∈ s → (ThickRing s)ˣ) ?_ ?_ ?_ ?_ b
    · intro hv hw
      exact (native01 s m l hw hv)⁻¹
    · intro hv hw
      exact coordinateRatio s (1,l) (1,m) hv hw ^ 2
    · intro hv hw
      exact native12 s l m hv hw
    · intro hv hw
      exact native13 s l m hv hw
  · intro b
    refine CycleQ2FourToFiniteCech.fourCases
      (P := fun b => (2,l) ∈ s → (b,m) ∈ s → (ThickRing s)ˣ) ?_ ?_ ?_ ?_ b
    · intro hv hw
      exact (native02 s m l hw hv)⁻¹
    · intro hv hw
      exact (native12 s m l hw hv)⁻¹
    · intro hv hw
      exact 1
    · intro hv hw
      exact native23 s
  · intro b
    refine CycleQ2FourToFiniteCech.fourCases
      (P := fun b => (3,l) ∈ s → (b,m) ∈ s → (ThickRing s)ˣ) ?_ ?_ ?_ ?_ b
    · intro hv hw
      exact (native03 s m l hw hv)⁻¹
    · intro hv hw
      exact (native13 s m l hw hv)⁻¹
    · intro hv hw
      exact (native23 s)⁻¹
    · intro hv hw
      exact 1

def transition (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) : (ClosedRing s)ˣ :=
  reduceUnit s (nativeTransition s v w hv hw)

theorem inverse_generator {R : Type*} [CommRing R] (u : Rˣ) (p q : R) (h : (u : R) * p = q) :
    (↑(u⁻¹) : R) * q = p := by
  rw [← h, ← mul_assoc, Units.inv_mul, one_mul]

theorem transition_generator (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    (transition s v w hv hw : ClosedRing s) * generator s w hw = generator s v hv := by
  rcases v with ⟨a,l⟩
  rcases w with ⟨b,m⟩
  fin_cases a <;> fin_cases b
  · apply coordinate_change_generator s (0,l) (0,m) hv hw
    rw [generator_first_mul, generator_first_mul]
  · exact native01_generator s l m hv hw
  · exact native02_generator s l m hv hw
  · exact native03_generator s l m hv hw
  · change (reduceUnit s ((native01 s m l hw hv)⁻¹) : ClosedRing s) * _ = _
    rw [map_inv]
    exact inverse_generator _ _ _ (native01_generator s m l hw hv)
  · apply coordinate_change_generator s (1,l) (1,m) hv hw
    rw [generator_second_mul, generator_second_mul]
  · exact native12_generator s l m hv hw
  · exact native13_generator s l m hv hw
  · change (reduceUnit s ((native02 s m l hw hv)⁻¹) : ClosedRing s) * _ = _
    rw [map_inv]
    exact inverse_generator _ _ _ (native02_generator s m l hw hv)
  · change (reduceUnit s ((native12 s m l hw hv)⁻¹) : ClosedRing s) * _ = _
    rw [map_inv]
    exact inverse_generator _ _ _ (native12_generator s m l hw hv)
  · change (reduceUnit s 1 : ClosedRing s) * _ = _
    rw [map_one, Units.val_one, one_mul]
    change generator s (2,m) hw = generator s (2,l) hv
    rw [generator_third s m hw, generator_third s l hv]
  · exact native23_generator s l m hv hw
  · change (reduceUnit s ((native03 s m l hw hv)⁻¹) : ClosedRing s) * _ = _
    rw [map_inv]
    exact inverse_generator _ _ _ (native03_generator s m l hw hv)
  · change (reduceUnit s ((native13 s m l hw hv)⁻¹) : ClosedRing s) * _ = _
    rw [map_inv]
    exact inverse_generator _ _ _ (native13_generator s m l hw hv)
  · change (reduceUnit s ((native23 s)⁻¹) : ClosedRing s) * _ = _
    rw [map_inv]
    exact inverse_generator _ _ _ (native23_generator s m l hw hv)
  · change (reduceUnit s 1 : ClosedRing s) * _ = _
    rw [map_one, Units.val_one, one_mul]
    change generator s (3,m) hw = generator s (3,l) hv
    rw [generator_fourth s m hw, generator_fourth s l hv]

theorem transition_cocycle (s : Finset Vertex) (v w z : Vertex)
    (hv : v ∈ s) (hw : w ∈ s) (hz : z ∈ s) :
    transition s v w hv hw * transition s w z hw hz = transition s v z hv hz := by
  apply Units.ext
  apply generator_regular s z hz
  change generator s z hz * ((transition s v w hv hw : ClosedRing s) *
    (transition s w z hw hz : ClosedRing s)) = generator s z hz * (transition s v z hv hz : ClosedRing s)
  calc
    generator s z hz * ((transition s v w hv hw : ClosedRing s) *
        (transition s w z hw hz : ClosedRing s)) =
      (transition s v w hv hw : ClosedRing s) * ((transition s w z hw hz : ClosedRing s) * generator s z hz) := by ring
    _ = (transition s v w hv hw : ClosedRing s) * generator s w hw := by rw [transition_generator]
    _ = generator s v hv := transition_generator s v w hv hw
    _ = generator s z hz * (transition s v z hv hz : ClosedRing s) := by
      rw [mul_comm, transition_generator]

end CycleQ2LiteralNativeCartierTransitions

end

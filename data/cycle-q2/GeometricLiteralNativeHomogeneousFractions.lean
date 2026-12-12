import Proposal.GeometricLiteralProjectiveIntersectionSplittings
import Proposal.GeometricLiteralNativeKodairaSpencer

/-!
# Restriction of splittings and homogeneous fractions on projective intersections

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The original twelve chart splittings restrict to the common intersections

The source rings and splittings are exactly those already constructed
on the original twelve charts. Their actual restriction maps to a finite
intersection commute with reduction, epsilon coefficients, and projection.
The extended singleton splitting is the restriction of the original
projective splitting, using uniqueness of ordinary localization first.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveVertexRestrictions

open HomogeneousLocalization CycleQ2GeometricSeedNormalIdeals CycleQ2ProjectiveCartierIdeal
  CycleQ2CartierSurfaceGrading CycleQ2LiteralGradedDeformation
  CycleQ2LiteralGradedDeformationEquiv CycleQ2LiteralGradedReduction
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionProjection CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2GradedLocalizationProjection

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

theorem thickVertex_factor (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    thickProduct s = chartDenominator v.1 v.2 * thickProduct (s.erase v) :=
  (Finset.mul_prod_erase s (fun w : Vertex => chartDenominator w.1 w.2) hv).symm

theorem closedVertex_factor (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    closedProduct s = refinedDenominator 57 1 v.1 v.2 * closedProduct (s.erase v) :=
  (Finset.mul_prod_erase s (fun w : Vertex => refinedDenominator 57 1 w.1 w.2) hv).symm

def thickVertexConeRestriction (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    CycleQ2LiteralProjectiveProjection.OrdinaryThick v.1 v.2 →ₐ[GradedDeformation] ThickCone s :=
  CycleQ2GeometricKernelLocalization.thickRestriction GradedDeformation
    ⟨thickProduct (s.erase v),thickVertex_factor s v hv⟩

def closedVertexConeRestriction (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    CycleQ2LiteralProjectiveProjection.OrdinaryClosed v.1 v.2 →ₐ[SurfaceRing 57 1] ClosedCone s :=
  CycleQ2GeometricKernelLocalization.thickRestriction (SurfaceRing 57 1)
    ⟨closedProduct (s.erase v),closedVertex_factor s v hv⟩

def thickVertexRestriction (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    ChartRing v.1 v.2 →+* ThickRing s :=
  HomogeneousLocalization.awayMap deformationGrade (thickProduct_homogeneous (s.erase v)) (thickVertex_factor s v hv)

def closedVertexRestriction (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    RefinedRing 57 1 v.1 v.2 →+* ClosedRing s :=
  HomogeneousLocalization.awayMap (surfaceGrade 57 1) (closedProduct_homogeneous (s.erase v))
    (closedVertex_factor s v hv)

theorem thickVertexRestriction_val (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) (x : ChartRing v.1 v.2) :
    (thickVertexRestriction s v hv x).val = thickVertexConeRestriction s v hv x.val :=
  homogeneousRestriction_val deformationGrade (thickProduct_homogeneous (s.erase v))
    (thickVertex_factor s v hv) (thickVertexConeRestriction s v hv) x

theorem closedVertexRestriction_val (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) (x : RefinedRing 57 1 v.1 v.2) :
    (closedVertexRestriction s v hv x).val = closedVertexConeRestriction s v hv x.val :=
  homogeneousRestriction_val (surfaceGrade 57 1) (closedProduct_homogeneous (s.erase v))
    (closedVertex_factor s v hv) (closedVertexConeRestriction s v hv) x

theorem thickProjection_vertex (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    (x : CycleQ2LiteralProjectiveProjection.OrdinaryThick v.1 v.2) :
    thickProjection s (thickVertexConeRestriction s v hv x) =
      thickVertexRestriction s v hv (CycleQ2LiteralProjectiveProjection.thickProjection v.1 v.2 x) :=
  degreeZero_naturality deformationGrade (chartDenominator_homogeneous v.1 v.2)
    (thickProduct_homogeneous (s.erase v)) (thickVertex_factor s v hv)
    (thickProduct_homogeneous s) (thickVertexConeRestriction s v hv) x

theorem ordinaryReduction_vertex (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    (x : CycleQ2LiteralProjectiveProjection.OrdinaryThick v.1 v.2) :
    ordinaryReduction s (thickVertexConeRestriction s v hv x) =
      closedVertexConeRestriction s v hv (CycleQ2LiteralProjectiveProjection.ordinaryReduction v.1 v.2 x) := by
  have he : (ordinaryReduction s).comp (thickVertexConeRestriction s v hv).toRingHom =
      (closedVertexConeRestriction s v hv).toRingHom.comp
        (CycleQ2LiteralProjectiveProjection.ordinaryReduction v.1 v.2) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (chartDenominator v.1 v.2))
    apply RingHom.ext
    intro z
    change ordinaryReduction s (thickVertexConeRestriction s v hv _) = closedVertexConeRestriction s v hv _
    rw [(thickVertexConeRestriction s v hv).commutes,
      CycleQ2LiteralProjectiveIntersectionSplittings.ordinaryReduction_base,
      CycleQ2LiteralProjectiveSplittings.ordinaryReduction_base,
      (closedVertexConeRestriction s v hv).commutes]
  exact RingHom.congr_fun he x

theorem nativeReduction_vertex (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) (x : ChartRing v.1 v.2) :
    nativeReduction s (thickVertexRestriction s v hv x) = closedVertexRestriction s v hv (chartReduction v.1 v.2 x) := by
  apply HomogeneousLocalization.val_injective
  rw [← ordinaryReduction_val, thickVertexRestriction_val, ordinaryReduction_vertex,
    CycleQ2LiteralProjectiveProjection.ordinaryReduction_val, closedVertexRestriction_val]

theorem epsilon_vertex (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    thickVertexRestriction s v hv (CycleQ2LiteralProjectiveKernel.chartEpsilon v.1 v.2) =
      CycleQ2LiteralProjectiveIntersectionKernel.nativeEpsilon s :=
  HomogeneousLocalization.awayMap_fromZeroRingHom deformationGrade
    (thickProduct_homogeneous (s.erase v)) (thickVertex_factor s v hv) _

theorem epsilonCoefficient_vertex (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) (x : RefinedRing 57 1 v.1 v.2) :
    thickVertexRestriction s v hv (CycleQ2LiteralProjectiveKernel.epsilonCoefficient v.1 v.2 x) =
      CycleQ2LiteralProjectiveIntersectionKernel.epsilonCoefficient s (closedVertexRestriction s v hv x) := by
  obtain ⟨y,rfl⟩ := chartReduction_surjective v.1 v.2 x
  rw [CycleQ2LiteralProjectiveKernel.epsilonCoefficient_of_reduction, map_mul, epsilon_vertex,
    ← nativeReduction_vertex, CycleQ2LiteralProjectiveIntersectionKernel.epsilonCoefficient_of_reduction]

theorem originalThickMap_vertex (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    (x : CycleQ2LiteralCartierSplittings.Thick {v.1}) :
    thickVertexConeRestriction s v hv (CycleQ2LiteralProjectiveSplittings.originalThickMap v.1 v.2 x) =
      originalThickMap s v.1 ⟨v.2,hv⟩ x := by
  have he : (thickVertexConeRestriction s v hv).toRingHom.comp
      (CycleQ2LiteralProjectiveSplittings.originalThickMap v.1 v.2) = originalThickMap s v.1 ⟨v.2,hv⟩ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (CycleQ2LiteralCartierOverlapSplittings.thickDenominator {v.1}))
    apply RingHom.ext
    intro z
    change thickVertexConeRestriction s v hv (CycleQ2LiteralProjectiveSplittings.originalThickMap v.1 v.2 _) =
      originalThickMap s v.1 ⟨v.2,hv⟩ _
    rw [CycleQ2LiteralProjectiveSplittings.originalThickMap_base, originalThickMap_base]
    exact (thickVertexConeRestriction s v hv).commutes (fromOriginal z)
  exact RingHom.congr_fun he x

theorem splittingBase_vertex (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) (x : SurfaceRing 57 1) :
    thickVertexConeRestriction s v hv (CycleQ2LiteralProjectiveSplittings.splittingBase v.1 v.2 x) =
      splittingBase s v.1 ⟨v.2,hv⟩ x := originalThickMap_vertex s v hv _

theorem ordinarySplitting_vertex (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    (x : CycleQ2LiteralProjectiveProjection.OrdinaryClosed v.1 v.2) :
    thickVertexConeRestriction s v hv (CycleQ2LiteralProjectiveSplittings.ordinarySplitting v.1 v.2 x) =
      ordinarySplitting s v.1 ⟨v.2,hv⟩ (closedVertexConeRestriction s v hv x) := by
  have he : (thickVertexConeRestriction s v hv).toRingHom.comp
        (CycleQ2LiteralProjectiveSplittings.ordinarySplitting v.1 v.2) =
      (ordinarySplitting s v.1 ⟨v.2,hv⟩).comp (closedVertexConeRestriction s v hv).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (refinedDenominator 57 1 v.1 v.2))
    apply RingHom.ext
    intro z
    change thickVertexConeRestriction s v hv (CycleQ2LiteralProjectiveSplittings.ordinarySplitting v.1 v.2 _) =
      ordinarySplitting s v.1 ⟨v.2,hv⟩ (closedVertexConeRestriction s v hv _)
    rw [CycleQ2LiteralProjectiveSplittings.ordinarySplitting_base, (closedVertexConeRestriction s v hv).commutes,
      ordinarySplitting_base]
    exact splittingBase_vertex s v hv z
  exact RingHom.congr_fun he x

/-- This identifies the new common-intersection map with the actual
previously checked native chart splitting, retaining its original choice. -/
theorem projectiveSplitting_vertex (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) (x : RefinedRing 57 1 v.1 v.2) :
    thickVertexRestriction s v hv (CycleQ2LiteralProjectiveSplittings.projectiveSplitting v.1 v.2 x) =
      projectiveSplitting s v.1 ⟨v.2,hv⟩ (closedVertexRestriction s v hv x) := by
  change thickVertexRestriction s v hv (CycleQ2LiteralProjectiveProjection.thickProjection v.1 v.2
      (CycleQ2LiteralProjectiveSplittings.ordinarySplitting v.1 v.2 x.val)) =
    thickProjection s (ordinarySplitting s v.1 ⟨v.2,hv⟩ (closedVertexRestriction s v hv x).val)
  rw [← thickProjection_vertex, ordinarySplitting_vertex, ← closedVertexRestriction_val]

end CycleQ2LiteralProjectiveVertexRestrictions

end

/-!
## The original cone overlaps map to the actual projective intersections

Every original Cartier index in the source overlap is represented among
the actual intersection factors. Thus its original denominator becomes
a unit. The maps below extend the fixed-coordinate deformation and
closed-fibre comparisons by the genuine localization universal property.
Reduction and both source and target restrictions commute with them.
-/

noncomputable section

namespace CycleQ2LiteralConeIntersectionTransport

open CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2GeometricSeedNormalIdeals
  CycleQ2GeometricCartierNormalLift CycleQ2LiteralGradedDeformation
  CycleQ2LiteralGradedDeformationEquiv CycleQ2LiteralGradedReduction
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionProjection CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2LiteralCartierTransitionBinding
  CycleQ2LiteralCartierOverlapSplittings

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

abbrev OldThick (t : Finset (Fin 4)) := CycleQ2LiteralCartierSplittings.Thick t
abbrev OldClosed (t : Finset (Fin 4)) := CycleQ2LiteralCartierSplittings.ClosedRing t

def Admits (s : Finset Vertex) (t : Finset (Fin 4)) : Prop :=
  ∀ a ∈ t, Admissible s a

theorem admits_mono {s u : Finset Vertex} (hsu : s ⊆ u) {t : Finset (Fin 4)}
    (ht : Admits s t) : Admits u t := fun a ha => admissible_mono hsu (ht a ha)

theorem admits_subset {s : Finset Vertex} {t u : Finset (Fin 4)} (htu : t ⊆ u)
    (hu : Admits s u) : Admits s t := fun a ha => hu a (htu ha)

theorem admits_pair (s : Finset Vertex) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s) :
    Admits s {v.1,w.1} := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨v.2,hv⟩
  · exact ⟨w.2,hw⟩

def thickBaseMap (s : Finset Vertex) : ThickBase →ₐ[ℂ] ThickCone s :=
  (IsScalarTower.toAlgHom ℂ GradedDeformation (ThickCone s)).comp fromOriginal

def closedBaseMap (s : Finset Vertex) : ClosedBase →ₐ[ℂ] ClosedCone s :=
  (IsScalarTower.toAlgHom ℂ (SurfaceRing 57 1) (ClosedCone s)).comp closedAlgEquiv.toAlgHom

theorem thickBaseMap_denominator (s : Finset Vertex) (t : Finset (Fin 4)) :
    thickBaseMap s (thickDenominator t) =
      ∏ a ∈ t, algebraMap GradedDeformation (ThickCone s) (cartierElement a) := by
  change algebraMap GradedDeformation (ThickCone s)
    (fromOriginal (originalPolynomial (CycleQ2LiteralCartierSplittings.polynomialProduct t))) = _
  rw [fromOriginal_polynomial]
  change algebraMap GradedDeformation (ThickCone s)
    (polynomialInGraded (∏ a ∈ t, CycleQ2LiteralCartierSplittings.coverPolynomial a)) = _
  rw [map_prod, map_prod]
  rfl

theorem closedBaseMap_denominator (s : Finset Vertex) (t : Finset (Fin 4)) :
    closedBaseMap s (closedDenominator t) =
      ∏ a ∈ t, algebraMap (SurfaceRing 57 1) (ClosedCone s) (coverElement 57 1 a) := by
  change algebraMap (SurfaceRing 57 1) (ClosedCone s) (closedAlgEquiv (closedDenominator t)) = _
  have h : closedAlgEquiv (closedDenominator t) = coverProduct 57 1 t :=
    CycleQ2LiteralCartierSplittings.denominator_binding t
  rw [h]
  exact map_prod _ _ _

theorem thickBaseMap_denominator_unit (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    IsUnit (thickBaseMap s (thickDenominator t)) := by
  rw [thickBaseMap_denominator]
  exact IsUnit.prod_iff.mpr (fun a ha =>
    IsLocalization.Away.isUnit_of_dvd (thickProduct s) (thickCartier_dvd (ht a ha)))

theorem closedBaseMap_denominator_unit (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) :
    IsUnit (closedBaseMap s (closedDenominator t)) := by
  rw [closedBaseMap_denominator]
  exact IsUnit.prod_iff.mpr (fun a ha =>
    IsLocalization.Away.isUnit_of_dvd (closedProduct s) (closedCartier_dvd (ht a ha)))

def thickMap (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) : OldThick t →ₐ[ℂ] ThickCone s :=
  IsLocalization.Away.liftAlgHom (thickDenominator t) (f := thickBaseMap s)
    (thickBaseMap_denominator_unit s t ht)

def closedMap (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) : OldClosed t →ₐ[ℂ] ClosedCone s :=
  IsLocalization.Away.liftAlgHom (closedDenominator t) (f := closedBaseMap s)
    (closedBaseMap_denominator_unit s t ht)

theorem thickMap_base (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) (x : ThickBase) :
    thickMap s t ht (@Algebra.algebraMap ThickBase (OldThick t)
      (inferInstance : CommSemiring ThickBase) (inferInstance : Semiring (OldThick t)) inferInstance x) =
      thickBaseMap s x :=
  IsLocalization.Away.lift_eq (thickDenominator t) (thickBaseMap_denominator_unit s t ht) x

theorem closedMap_base (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) (x : ClosedBase) :
    closedMap s t ht (algebraMap ClosedBase (OldClosed t) x) = closedBaseMap s x :=
  IsLocalization.Away.lift_eq (closedDenominator t) (closedBaseMap_denominator_unit s t ht) x

theorem thickMap_polynomial (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) (p : WeightedPoly) :
    thickMap s t ht (CycleQ2LiteralCartierAtiyahFaces.polynomialMap t p) =
      algebraMap GradedDeformation (ThickCone s) (polynomialInGraded p) := by
  change thickMap s t ht (@Algebra.algebraMap ThickBase (OldThick t)
    (inferInstance : CommSemiring ThickBase) (inferInstance : Semiring (OldThick t)) inferInstance
      (originalPolynomial p)) = _
  rw [thickMap_base]
  change algebraMap GradedDeformation (ThickCone s) (fromOriginal (originalPolynomial p)) = _
  rw [fromOriginal_polynomial]

theorem reduction_thickMap (s : Finset Vertex) (t : Finset (Fin 4)) (ht : Admits s t) (x : OldThick t) :
    ordinaryReduction s (thickMap s t ht x) = closedMap s t ht (reductionMap t x) := by
  have he : (ordinaryReduction s).comp (thickMap s t ht).toRingHom =
      (closedMap s t ht).toRingHom.comp (reductionMap t).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (thickDenominator t))
    apply RingHom.ext
    intro z
    change ordinaryReduction s (thickMap s t ht _) = closedMap s t ht (reductionMap t _)
    rw [thickMap_base, reductionMap_base, closedMap_base]
    change ordinaryReduction s (algebraMap GradedDeformation (ThickCone s) (fromOriginal z)) =
      algebraMap (SurfaceRing 57 1) (ClosedCone s)
        (closedAlgEquiv (CycleQ2GeometricSurfaceFirstOrder.reduction equation perturbation z))
    rw [CycleQ2LiteralProjectiveIntersectionRestrictions.ordinaryReduction_base,
      reduction_eq_original, toOriginal_fromOriginal]
  exact RingHom.congr_fun he x

theorem thickMap_restrict_target {s u : Finset Vertex} (hsu : s ⊆ u)
    (t : Finset (Fin 4)) (ht : Admits s t) (x : OldThick t) :
    thickConeRestriction hsu (thickMap s t ht x) = thickMap u t (admits_mono hsu ht) x := by
  have he : (thickConeRestriction hsu).toRingHom.comp (thickMap s t ht).toRingHom =
      (thickMap u t (admits_mono hsu ht)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (thickDenominator t))
    apply RingHom.ext
    intro z
    change thickConeRestriction hsu (thickMap s t ht _) = thickMap u t (admits_mono hsu ht) _
    rw [thickMap_base, thickMap_base]
    exact thickConeRestriction_base hsu (fromOriginal z)
  exact RingHom.congr_fun he x

theorem closedMap_restrict_target {s u : Finset Vertex} (hsu : s ⊆ u)
    (t : Finset (Fin 4)) (ht : Admits s t) (x : OldClosed t) :
    closedConeRestriction hsu (closedMap s t ht x) = closedMap u t (admits_mono hsu ht) x := by
  have he : (closedConeRestriction hsu).toRingHom.comp (closedMap s t ht).toRingHom =
      (closedMap u t (admits_mono hsu ht)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (closedDenominator t))
    apply RingHom.ext
    intro z
    change closedConeRestriction hsu (closedMap s t ht _) = closedMap u t (admits_mono hsu ht) _
    rw [closedMap_base, closedMap_base]
    exact closedConeRestriction_base hsu (closedAlgEquiv z)
  exact RingHom.congr_fun he x

theorem thickMap_restrict_source (s : Finset Vertex) {t u : Finset (Fin 4)} (htu : t ⊆ u)
    (hu : Admits s u) (x : OldThick t) :
    thickMap s u hu (CycleQ2LiteralCartierOverlapSplittings.thickRestriction htu x) =
      thickMap s t (admits_subset htu hu) x := by
  have he : (thickMap s u hu).toRingHom.comp
      (CycleQ2LiteralCartierOverlapSplittings.thickRestriction htu).toRingHom =
      (thickMap s t (admits_subset htu hu)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (thickDenominator t))
    apply RingHom.ext
    intro z
    change thickMap s u hu (CycleQ2LiteralCartierOverlapSplittings.thickRestriction htu _) =
      thickMap s t (admits_subset htu hu) _
    rw [CycleQ2LiteralCartierOverlapSplittings.thickRestriction_base, thickMap_base, thickMap_base]
  exact RingHom.congr_fun he x

theorem closedMap_restrict_source (s : Finset Vertex) {t u : Finset (Fin 4)} (htu : t ⊆ u)
    (hu : Admits s u) (x : OldClosed t) :
    closedMap s u hu (CycleQ2LiteralCartierOverlapSplittings.closedRestriction htu x) =
      closedMap s t (admits_subset htu hu) x := by
  have he : (closedMap s u hu).toRingHom.comp
      (CycleQ2LiteralCartierOverlapSplittings.closedRestriction htu).toRingHom =
      (closedMap s t (admits_subset htu hu)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (closedDenominator t))
    apply RingHom.ext
    intro z
    change closedMap s u hu (CycleQ2LiteralCartierOverlapSplittings.closedRestriction htu _) =
      closedMap s t (admits_subset htu hu) _
    rw [CycleQ2LiteralCartierOverlapSplittings.closedRestriction_base, closedMap_base, closedMap_base]
  exact RingHom.congr_fun he x

end CycleQ2LiteralConeIntersectionTransport

end

/-!
## Native homogeneous fractions with the original coordinate denominators

On an actual finite intersection containing a vertex v, the original
weight-one coordinate X_v is invertible. The explicit product complement
constructs p / X_v^k as a genuine degree-zero homogeneous fraction when
p has its original degree k. Its value, restriction, and unit properties
are proved using the actual product localization, with no cancellation
of a polynomial denominator in the original ring.
-/

noncomputable section

namespace CycleQ2LiteralNativeHomogeneousFractions

open HomogeneousLocalization CycleQ2CartierSurfaceGrading
  CycleQ2LiteralGradedDeformation CycleQ2LiteralProjectiveDeformation
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveVertexRestrictions CycleQ2GradedLocalizationProjection

def coordinateComplement (s : Finset Vertex) (v : Vertex) : GradedDeformation :=
  cartierElement v.1 * thickProduct (s.erase v)

def complementDegree (s : Finset Vertex) (v : Vertex) : ℕ :=
  coverDegree v.1 + productDegree (s.erase v)

theorem coordinateComplement_homogeneous (s : Finset Vertex) (v : Vertex) :
    coordinateComplement s v ∈ deformationGrade (complementDegree s v) :=
  SetLike.mul_mem_graded (cartierElement_homogeneous v.1) (thickProduct_homogeneous (s.erase v))

theorem productDegree_coordinate (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    productDegree s = complementDegree s v + 1 := by
  have h := (Finset.add_sum_erase s (fun w : Vertex => coverDegree w.1 + 1) hv).symm
  simpa only [productDegree, complementDegree, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem thickProduct_coordinate (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    thickProduct s = coordinateComplement s v * coordinateElement v.2 := by
  rw [thickVertex_factor s v hv]
  change (cartierElement v.1 * coordinateElement v.2) * thickProduct (s.erase v) = _
  exact mul_right_comm _ _ _

def coordinateValue (s : Finset Vertex) (v : Vertex) : ThickCone s :=
  algebraMap GradedDeformation (ThickCone s) (coordinateElement v.2)

theorem coordinateValue_isUnit (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    IsUnit (coordinateValue s v) :=
  IsLocalization.Away.isUnit_of_dvd (thickProduct s)
    ⟨coordinateComplement s v, (thickProduct_coordinate s v hv).trans (mul_comm _ _)⟩

def coordinateUnit (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) : (ThickCone s)ˣ :=
  (coordinateValue_isUnit s v hv).unit

theorem coordinateUnit_value (s : Finset Vertex) (v : Vertex) (hv : v ∈ s) :
    (coordinateUnit s v hv : ThickCone s) = coordinateValue s v := IsUnit.unit_spec _

/-- The original fraction p / X_v^k, using only powers of the actual
homogeneous product denominator of this intersection. -/
def normalized (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    {k : ℕ} (p : GradedDeformation) (hp : p ∈ deformationGrade k) : ThickRing s :=
  Away.mk deformationGrade (thickProduct_homogeneous s) k (p * coordinateComplement s v ^ k) (by
    simpa only [productDegree_coordinate s v hv, nsmul_eq_mul, Nat.cast_id,
      Nat.mul_add, Nat.mul_one, Nat.add_comm] using
      SetLike.mul_mem_graded hp (SetLike.pow_mem_graded k (coordinateComplement_homogeneous s v)))

theorem normalized_val_mul (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    {k : ℕ} (p : GradedDeformation) (hp : p ∈ deformationGrade k) :
    (normalized s v hv p hp).val * coordinateValue s v ^ k =
      algebraMap GradedDeformation (ThickCone s) p := by
  have hu : IsUnit (algebraMap GradedDeformation (ThickCone s) (coordinateComplement s v)) :=
    IsLocalization.Away.isUnit_of_dvd (thickProduct s)
      ⟨coordinateElement v.2, thickProduct_coordinate s v hv⟩
  apply (hu.pow k).mul_right_cancel
  have hspec := IsLocalization.mk'_spec (ThickCone s) (p * coordinateComplement s v ^ k)
    (powerDenominator (thickProduct s) k)
  change fraction (thickProduct s) k (p * coordinateComplement s v ^ k) *
    algebraMap GradedDeformation (ThickCone s) (thickProduct s ^ k) = _ at hspec
  simp only [normalized, Away.val_mk, Localization.mk_eq_mk']
  change (fraction (thickProduct s) k (p * coordinateComplement s v ^ k) * coordinateValue s v ^ k) *
      algebraMap GradedDeformation (ThickCone s) (coordinateComplement s v) ^ k = _
  simpa only [thickProduct_coordinate s v hv, coordinateValue, map_mul, map_pow,
    mul_pow, mul_assoc, mul_comm, mul_left_comm] using hspec

theorem normalized_isUnit (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    {k : ℕ} (p : GradedDeformation) (hp : p ∈ deformationGrade k)
    (hu : IsUnit (algebraMap GradedDeformation (ThickCone s) p)) : IsUnit (normalized s v hv p hp) := by
  apply CycleQ2ProjectiveInverseIdeal.isUnit_of_isUnit_val deformationGrade (thickProduct_homogeneous s)
  have hprod : IsUnit ((normalized s v hv p hp).val * coordinateValue s v ^ k) := by
    rw [normalized_val_mul]
    exact hu
  exact isUnit_of_mul_isUnit_left hprod

def normalizedUnit (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    {k : ℕ} (p : GradedDeformation) (hp : p ∈ deformationGrade k)
    (hu : IsUnit (algebraMap GradedDeformation (ThickCone s) p)) : (ThickRing s)ˣ :=
  (normalized_isUnit s v hv p hp hu).unit

theorem normalizedUnit_value (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
    {k : ℕ} (p : GradedDeformation) (hp : p ∈ deformationGrade k)
    (hu : IsUnit (algebraMap GradedDeformation (ThickCone s) p)) :
    (normalizedUnit s v hv p hp hu : ThickRing s) = normalized s v hv p hp := IsUnit.unit_spec _

/-- Uniqueness after multiplication by the original invertible coordinate
proves compatibility with the actual native restriction. -/
theorem normalized_restrict {s t : Finset Vertex} (hst : s ⊆ t) (v : Vertex) (hv : v ∈ s)
    {k : ℕ} (p : GradedDeformation) (hp : p ∈ deformationGrade k) :
    thickRestriction hst (normalized s v hv p hp) = normalized t v (hst hv) p hp := by
  apply HomogeneousLocalization.val_injective
  apply ((coordinateValue_isUnit t v (hst hv)).pow k).mul_right_cancel
  rw [thickRestriction_val]
  have he : thickConeRestriction hst (coordinateValue s v) = coordinateValue t v :=
    thickConeRestriction_base hst (coordinateElement v.2)
  calc
    thickConeRestriction hst (normalized s v hv p hp).val * coordinateValue t v ^ k =
        thickConeRestriction hst ((normalized s v hv p hp).val * coordinateValue s v ^ k) := by
      rw [map_mul, map_pow, he]
    _ = algebraMap GradedDeformation (ThickCone t) p := by
      rw [normalized_val_mul, thickConeRestriction_base]
    _ = (normalized t v (hst hv) p hp).val * coordinateValue t v ^ k :=
      (normalized_val_mul t v (hst hv) p hp).symm

end CycleQ2LiteralNativeHomogeneousFractions

end

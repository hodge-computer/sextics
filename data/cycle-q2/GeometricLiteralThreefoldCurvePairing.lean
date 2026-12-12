import Proposal.GeometricLiteralThreefoldCurveJacobianCover
import Proposal.GeometricLiteralThreefoldVertexMotion
import Proposal.GeometricAffineCechGauge
import Proposal.GeometricThreefoldMixedTimeVelocity
import Proposal.GeometricLiteralAbelJacobiEvaluationFiberVelocity
import Proposal.GeometricLiteralAbelJacobiEvaluationNormalized
import Proposal.GeometricCurveContractionRestriction
import Proposal.GeometricLiteralThreefoldGermMotion
import Proposal.GeometricLiteralThreefoldPairMotion
import Proposal.GeometricLiteralAbelJacobiQPairSeedSections
import Proposal.GeometricLiteralThreefoldGermReduction
import Proposal.GeometricLiteralThreefoldNormalizedEdge
import Proposal.GeometricLiteralThreefoldCurveAdaptedValue
import Proposal.GeometricLiteralThreefoldCurveEvaluationRefinement
import Proposal.GeometricLiteralAbelJacobiQNativeSeedRefinement
import Proposal.GeometricLiteralThreefoldCurveAdjunction
import Proposal.GeometricLiteralThreefoldCurveVertexCochain
import Proposal.GeometricFiniteCechOneAdditivity
import Proposal.GeometricLiteralMovingCurveDifferentialNonzero

/-!
# The signed comparison of the ambient and intrinsic curve classes

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## A common affine refinement of the true first-order family and surface

Every point of a native curve pair admits a neighborhood coming from
one affine of the first-order curve, contained in both original moving
charts. Its central fiber lies in one of the actual surface Jacobian
opens of the second vertex. Both speed comparison and the cubic
contraction can be tested on these same neighborhoods.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2LiteralThreefoldCurveGermCover

open AlgebraicGeometry CategoryTheory TopologicalSpace CycleQ2GeometricSheafLocalIso
  CycleQ2InjectiveCech CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent CycleQ2LiteralAbelJacobiEvaluationFiber
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts CycleQ2FirstOrderCurveSeedFiber
  CycleQ2LiteralThreefoldCurveJacobianCover CycleQ2LiteralThreefoldCurveTestSections
  CycleQ2LiteralThreefoldVertexMotion
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralMovingResidueAdjunction.AffineFrame
  CycleQ2SeedSectionSheafCurveBinding

variable (t : Fin 3 → ℂ)

private def germOpen (W : (Curve t).Opens) : (firstOrderCurve t).Opens :=
  ⟨(seedCurveToFirstOrderCurve t) '' (W : Set (Curve t)), (seed_germ_homeomorph t).isOpenMap _ W.isOpen⟩

private theorem germOpen_pre (W : (Curve t).Opens) :
    seedCurveToFirstOrderCurve t ⁻¹ᵁ germOpen t W = W :=
  TopologicalSpace.Opens.ext (Set.preimage_image_eq _ (seed_germ_homeomorph t).bijective.injective)

private theorem vertex_in_germChart (v : Vertex) : vertexOpen t v ≤
    seedCurveToFirstOrderCurve t ⁻¹ᵁ firstOrderCurveCoordinateOpen t v.2.succ := by
  rw [germ_preimage_coordinate]
  exact vertexWithin t v

theorem common_affine_neighborhood (u v : Vertex) (W : (Curve t).Opens)
    (hu : W ≤ vertexOpen t u) (hv : W ≤ vertexOpen t v) (x : Curve t) (hx : x ∈ W) :
    ∃ (a b : Fin 4) (G : (firstOrderCurve t).Opens), IsAffineOpen G ∧
      G ≤ firstOrderCurveCoordinateOpen t u.2.succ ∧ G ≤ firstOrderCurveCoordinateOpen t v.2.succ ∧
      x ∈ seedCurveToFirstOrderCurve t ⁻¹ᵁ G ∧ seedCurveToFirstOrderCurve t ⁻¹ᵁ G ≤ W ∧
      seedCurveToFirstOrderCurve t ⁻¹ᵁ G ≤ (curveToSurface t) ⁻¹ᵁ jacobianOpen v.2 a b := by
  obtain ⟨a,b,Z,_,hxZ,hZW,hZJ⟩ := affine_jacobian_neighborhood t v W hv x hx
  let i := seedCurveToFirstOrderCurve t
  let O := (germOpen t Z ⊓ firstOrderCurveCoordinateOpen t u.2.succ) ⊓ firstOrderCurveCoordinateOpen t v.2.succ
  have hxO : i x ∈ O := ⟨⟨⟨x,hxZ,rfl⟩,vertex_in_germChart t u (hu hx)⟩,vertex_in_germChart t v (hv hx)⟩
  obtain ⟨G,hG,hxG,hGO⟩ := Opens.isBasis_iff_nbhd.mp (firstOrderCurve t).isBasis_affineOpens hxO
  have hGZ : i ⁻¹ᵁ G ≤ Z := by
    rw [← germOpen_pre t Z]
    exact i.preimage_mono (hGO.trans (inf_le_left.trans inf_le_left))
  exact ⟨a,b,G,hG,hGO.trans (inf_le_left.trans inf_le_right),hGO.trans inf_le_right,hxG,
    hGZ.trans hZW,hGZ.trans hZJ⟩

/-- A signed vertex correction can be checked in affine first-order
coordinates for the two vertices and in the simultaneous surface Jacobian
coordinates before taking its global curve class. -/
theorem signed_edges_on_germ (F : AbSheaf (Curve t)) (c b : One F (vertexOpen t))
    (p : Zero F (vertexOpen t)) (u v : Vertex)
    (h : ∀ (m n : Fin 4) (G : (firstOrderCurve t).Opens), IsAffineOpen G →
      G ≤ firstOrderCurveCoordinateOpen t u.2.succ → G ≤ firstOrderCurveCoordinateOpen t v.2.succ →
      ∀ (hu : seedCurveToFirstOrderCurve t ⁻¹ᵁ G ≤ vertexOpen t u)
        (hv : seedCurveToFirstOrderCurve t ⁻¹ᵁ G ≤ vertexOpen t v),
        seedCurveToFirstOrderCurve t ⁻¹ᵁ G ≤ (curveToSurface t) ⁻¹ᵁ jacobianOpen v.2 m n →
        edgeValue F (vertexOpen t) c u v _ hu hv + res F hv (p v) =
          res F hu (p u) - edgeValue F (vertexOpen t) b u v _ hu hv)
    (W : (Curve t).Opens) (hu : W ≤ vertexOpen t u) (hv : W ≤ vertexOpen t v) :
    edgeValue F (vertexOpen t) c u v W hu hv + res F hv (p v) =
      res F hu (p u) - edgeValue F (vertexOpen t) b u v W hu hv := by
  apply TopCat.Presheaf.IsSheaf.section_ext F.property
  intro x hx
  obtain ⟨m,n,G,hG,hGu,hGv,hxG,hGW,hGJ⟩ := common_affine_neighborhood t u v W hu hv x hx
  refine ⟨_, hGW, hxG, ?_⟩
  change res F hGW (_ + _) = res F hGW (_ - _)
  rw [map_add, map_sub]
  unfold edgeValue
  simp only [res_comp]
  exact h m n G hG hGu hGv (hGW.trans hu) (hGW.trans hv) hGJ

end CycleQ2LiteralThreefoldCurveGermCover
end

end

/-!
## Changing the ambient velocity on a common projective affine curve open

The mixed one-form of an ambient test vector along the central curve is
independent of the normalized velocity chosen in either original projective
chart. The equality takes place in the differentials of the actual seed
sections over the common affine open.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace CycleQ2LiteralThreefoldCommonSpeed

open CategoryTheory AlgebraicGeometry CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveSeedFiber
  CycleQ2FirstOrderCurveCharts CycleQ2SpecializedProjectiveCurve CycleQ2SeedConeSection
  CycleQ2LiteralAbelJacobiEvaluationVelocity CycleQ2LiteralAbelJacobiEvaluationFiberSections
  CycleQ2LiteralAbelJacobiEvaluationFiberSectionsContraction CycleQ2LiteralAbelJacobiEvaluationSeedForms
  CycleQ2LiteralAbelJacobiEvaluationChart CycleQ2ThreefoldMixedTimeVelocity
  CycleQ2ThreefoldMixedCurveForm CycleQ2ThreefoldContractionAlongMap

attribute [local instance] germAlgebra seedSectionAlgebra reductionOn
  CycleQ2LiteralAbelJacobiEvaluationFiberVelocity.sectionTower

variable (t : Fin 3 → ℂ) (W : (firstOrderCurve t).Opens)

private theorem seedAlgebra_eq : targetComplexAlgebra t W = seedSectionAlgebra t W := by
  apply Algebra.algebra_ext
  intro c
  change seedCoefficient t W c = CycleQ2GeometricDifferentialSheaf.coefficientOn
    (specializedCurve seed t).sheaf
    (CycleQ2LiteralMovingResidueAdjunction.AffineFrame.curveCoefficient t)
    (seedCurveToFirstOrderCurve t ⁻¹ᵁ W) c
  rw [CycleQ2LiteralMovingResidueAdjunction.AffineFrame.curveCoefficient, curve_structure]
  rfl

private theorem affine_sections_smooth {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ))
    [Smooth p] (V : X.Opens) (hV : IsAffineOpen V) :
    letI := (baseCoefficient p V).toAlgebra
    Algebra.Smooth ℂ Γ(X,V) := by
  let := (baseCoefficient p V).toAlgebra
  have h : Smooth (hV.fromSpec ≫ p) := inferInstance
  rw [fromSpec_baseCoefficient p hV] at h
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)

/-- Smoothness for precisely the complex section algebra used by the velocity. -/
theorem seedSections_smooth (hW : IsAffineOpen W) (ht : AlgebraicIndependent ℚ t) :
    Algebra.Smooth ℂ (SeedRing t W) := by
  rw [← seedAlgebra_eq t W]
  let p := specializedCurveToBase seed t
  have : SmoothOfRelativeDimension 1 p :=
    CycleQ2LiteralAbelJacobiSeedLiftDimension.smooth_seed_of_seedMinorCover t
      (CycleQ2LiteralAbelJacobiBertiniMinor.prime_minor_of_independent t ht)
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  exact affine_sections_smooth p (seedCurveToFirstOrderCurve t ⁻¹ᵁ W)
    (hW.preimage (seedCurveToFirstOrderCurve t))

/-- The actual affine seed section algebra has vanishing exterior square. -/
theorem seedSections_exteriorTwo (hW : IsAffineOpen W) (ht : AlgebraicIndependent ℚ t) :
    Subsingleton (Forms (SeedRing t W) 2) := by
  change Subsingleton (⋀[SeedRing t W]^2 (KaehlerDifferential ℂ (SeedRing t W)))
  rw [← seedAlgebra_eq t W]
  exact seed_sections_exterior_two t W hW ht

variable {T : Type} [CommRing T] [Algebra ℂ T] [Algebra T (GermRing t W)] [Algebra T (SeedRing t W)]
  [IsScalarTower ℂ T (GermRing t W)] [IsScalarTower ℂ T (SeedRing t W)]
  [IsScalarTower T (GermRing t W) (SeedRing t W)]

/-- Change of speed on the first-order open for an arbitrary test tangent
along its closed curve and an arbitrary ambient three-form. -/
theorem common_speed (hW : IsAffineOpen W) (ht : AlgebraicIndependent ℚ t)
    (κ : Derivation ℂ T (SeedRing t W)) (v w : Derivation ℂ (GermRing t W) (SeedRing t W))
    (hvw : v (epsilonSection t W) = w (epsilonSection t W)) (ω : Forms T 3) :
    mixed κ (v.compAlgebraMap T) ω = mixed κ (w.compAlgebraMap T) ω := by
  have := seedSections_smooth t W hW ht
  have := seedSections_exteriorTwo t W hW ht
  exact mixed_eq_of_speed (epsilonSection t W) (restriction_surjective t W hW)
    (restriction_kernel t W hW) κ v w hvw ω

/-- The two original chart velocities induce the same form when the ambient
three-form and the test tangent are expressed on the common affine open. -/
theorem common_normalized (hW : IsAffineOpen W) (ht : AlgebraicIndependent ℚ t)
    (i j : Fin 4) (hi : W ≤ firstOrderCurveCoordinateOpen t i) (hj : W ≤ firstOrderCurveCoordinateOpen t j)
    (κ : Derivation ℂ T (SeedRing t W)) (ω : Forms T 3) :
    mixed κ ((onOpen t i (normalizedVelocity t i ht) W hi).compAlgebraMap T) ω =
      mixed κ ((onOpen t j (normalizedVelocity t j ht) W hj).compAlgebraMap T) ω := by
  apply common_speed t W hW ht
  exact (onOpen_epsilon t i _ (normalizedVelocity_epsilon t i ht) W hi).trans
    (onOpen_epsilon t j _ (normalizedVelocity_epsilon t j ht) W hj).symm

end CycleQ2LiteralThreefoldCommonSpeed
end

end

/-!
## Restricting the ordinary pair evaluation to the original curve vertex

On every smaller central-curve open, the one-form realized in the native
pair ring is the intrinsic realization of the ambient contraction there.
The point and its velocity are compared using only original chart functions.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldPairOne

open AlgebraicGeometry CategoryTheory CycleQ2CurveContractionRestriction
  CycleQ2LiteralThreefoldPairMotion CycleQ2LiteralThreefoldGermMotion CycleQ2LiteralThreefoldVertexMotion
  CycleQ2LiteralAbelJacobiQPairCharts CycleQ2LiteralAbelJacobiQPairSeed CycleQ2LiteralAbelJacobiQPairSeedSections
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralMovingResidueAdjunction.AffineFrame
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralProjectiveIntersections CycleQ2GeometricSectionDifferentials
  CycleQ2ActualCubicAdjunctionBinding CycleQ2LiteralThreefoldTestEdges

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower familyReductionTower
  reductionPairAlgebra reductionPairTower baseAlgebra baseTower baseATower baseBTower
  ambientThickAlgebra ambientThickTower ambientClosedAlgebra ambientClosedTower ambientPairTower
  sourceFixedAlgebra sourceFixedTower sourceFixedLocalization curveComplexOn

attribute [local instance 2000] Algebra.toSMul Algebra.toModule

variable (t : Fin 3 → ℂ) (p : Vertex) (k : Fin 3) (W : (Curve t).Opens)
private abbrev i := p.2.succ
private abbrev U := FixedOverlap (i p) k
private abbrev P := BPair t (i p) k
private abbrev Q := APair t (i p) k
private abbrev C := CurveRingOn t W

variable (hW : W ≤ vertexOpen t p) (hpair : W ≤ (pairToSeed t (i p) k).opensRange)

private abbrev pairPoint := seedPointAlg t (i p) k W hpair

private theorem pairPoint_source (a : A t (i p)) :
    pairPoint t p k W hpair (algebraMap (A t (i p)) (Q t p k) a) = seedSections t p W hW a :=
  seedRing_base t (i p) k W hpair a

variable [Algebra (U p k) (C t W)] [IsScalarTower ℂ (U p k) (C t W)]
variable (hp : ∀ r : T (i p), algebraMap (U p k) (C t W) (sourceMap (i p) k r) = ambientPoint t p W hW r)
  (v : Derivation ℂ (B t (i p)) (A t (i p))) (w : Derivation ℂ (P t p k) (Q t p k))
  (hw : ∀ b : B t (i p), w (algebraMap (B t (i p)) (P t p k) b) =
    algebraMap (A t (i p)) (Q t p k) (v b))

include hp in
private theorem pairPoint_position (z : U p k) :
    pairPoint t p k W hpair (algebraMap (U p k) (Q t p k) z) = algebraMap (U p k) (C t W) z := by
  have h : (pairPoint t p k W hpair).toRingHom.comp (algebraMap (U p k) (Q t p k)) =
      algebraMap (U p k) (C t W) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (q (i p) (MvPolynomial.X (some k))))
    apply RingHom.ext
    intro r
    change pairPoint t p k W hpair (pairMap (i p) k (toCurve t (i p)) (sourceMap (i p) k r)) = _
    rw [pairMap_source, pairPoint_source t p k W hW hpair]
    exact (hp r).symm
  exact RingHom.congr_fun h z

variable (ν : Derivation ℂ (U p k) (C t W))
  (hν : ∀ r : T (i p), ν (sourceMap (i p) k r) = ambientMotion t p W hW v r)

include hp hw hν in
/-- The localized pair-ring expression and the full ambient contraction agree
in the original differential sheaf, for every ambient two-form. -/
theorem pairOne_of_source (ω : ⋀[U p k]^2 (KaehlerDifferential ℂ (U p k))) :
    seedOne t (i p) k W hpair (contractRestrict (w.compAlgebraMap (U p k)) ω) =
      toSheaf (Curve t).sheaf (curveCoefficient t) W (contractRestrict ν ω) := by
  let f := pairPoint t p k W hpair
  have hf := pairPoint_position t p k W hW hpair hp
  have hz (a : T (i p)) : f ((w.compAlgebraMap (U p k)) (sourceMap (i p) k a)) = ν (sourceMap (i p) k a) := by
    rw [pair_velocity_source t (i p) k v w hw, hν a, ambientMotion_apply]
    exact pairPoint_source t p k W hW hpair _
  have hv := velocity_ext f hf (w.compAlgebraMap (U p k)) ν
    (Submonoid.powers (q (i p) (MvPolynomial.X (some k)))) hz
  exact (seedOne_toSheaf t (i p) k W hpair _).trans
    (congrArg (toSheaf (Curve t).sheaf (curveCoefficient t) W) (contract_natural f hf _ ν hv ω))

section Germ

open CycleQ2LiteralAbelJacobiEvaluationVelocity CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts
  CycleQ2FirstOrderCurveSeedFiber CycleQ2GeometricAffineDifferentialSheaf
attribute [local instance] germAlgebra reductionOn CycleQ2LiteralAbelJacobiEvaluationFiberVelocity.sectionTower

variable (G : (firstOrderCurve t).Opens)
private abbrev seedOpen := seedCurveToFirstOrderCurve t ⁻¹ᵁ G
variable (hG : G ≤ firstOrderCurveCoordinateOpen t (i p)) (hV : seedOpen t G ≤ vertexOpen t p)
  (hpV : seedOpen t G ≤ (pairToSeed t (i p) k).opensRange)
  [Algebra (U p k) (GermRing t G)] [Algebra (U p k) (SeedRing t G)]
  [IsScalarTower ℂ (U p k) (GermRing t G)] [IsScalarTower ℂ (U p k) (SeedRing t G)]
  [IsScalarTower (U p k) (GermRing t G) (SeedRing t G)]

include hw in
/-- On the genuine first-order chart this formula uses its original
normalized derivation, acting on the common-open coordinate functions. -/
theorem pairOne_onOpen
    (hpoint : ∀ r : T (i p), algebraMap (U p k) (SeedRing t G) (sourceMap (i p) k r) =
      ambientPoint t p (seedOpen t G) hV r)
    (hgerm : ∀ r : T (i p), (firstOrderChartToCurve t (i p)).app G
      (algebraMap (U p k) (GermRing t G) (sourceMap (i p) k r)) = algebraMap (B t (i p))
        (AffineSections (B t (i p)) ((firstOrderChartToCurve t (i p)) ⁻¹ᵁ G)) (toFamily t (i p) r))
    (ω : ⋀[U p k]^2 (KaehlerDifferential ℂ (U p k))) :
    seedOne t (i p) k (seedOpen t G) hpV (contractRestrict (w.compAlgebraMap (U p k)) ω) =
      toSheaf (Curve t).sheaf (curveCoefficient t) (seedOpen t G)
        (contractRestrict ((onOpen t (i p) v G hG).compAlgebraMap (U p k)) ω) := by
  exact pairOne_of_source t p k (seedOpen t G) hV hpV hpoint v w hw _
    (fun r => onOpen_eq_ambient t p G hG hV v r _ (hgerm r)) ω

end Germ
end CycleQ2LiteralThreefoldPairOne
end

end

/-!
## The corrected ambient edge on a genuine affine of the infinitesimal curve

The two independent original chart speeds both send the parameter section
to one. The normalized mixed-edge identity therefore uses the actual
vertex one-forms of the curve and its actual adapted Kodaira–Spencer edge.
-/

section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2LiteralThreefoldCurveGermEdge

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
  CycleQ2LiteralThreefoldGermCoordinates CycleQ2LiteralThreefoldGermReduction CycleQ2LiteralThreefoldGermMotion
  CycleQ2LiteralThreefoldCurveAdaptedValue CycleQ2LiteralThreefoldCurveVertexLifts CycleQ2LiteralThreefoldCurveVertexCochain
  CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralThreefoldVertexMotion CycleQ2LiteralThreefoldVertexPointBinding
  CycleQ2LiteralThreefoldSurfaceTestLifts CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldTestEdges
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiEvaluationVelocity CycleQ2LiteralAbelJacobiEvaluationChart
  CycleQ2LiteralAbelJacobiEvaluationFiberSections CycleQ2LiteralThreefoldCommonSpeed CycleQ2ThreefoldContractionAlongMap
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralNativeGaugeSections CycleQ2LiteralProjectiveIntersections
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveSeedFiber CycleQ2FirstOrderCurveCharts
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover CycleQ2SeedSectionSheafCurveBinding
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2GeometricAffineDifferentialSheaf

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower familyReductionTower
  curveComplexOn closedComplexAlgebra sourceFixedAlgebra sourceFixedTower germAlgebra seedSectionAlgebra reductionOn
  CycleQ2LiteralAbelJacobiEvaluationFiberVelocity.sectionTower

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
 (s : Finset Vertex) (u v : Vertex) (hu : u ∈ s) (hv : v ∈ s)
 (G : (firstOrderCurve t).Opens) (huG : G ≤ firstOrderCurveCoordinateOpen t (chartIndex u))
 (hvG : G ≤ firstOrderCurveCoordinateOpen t (chartIndex v))
 (k : Fin 3) (h : (chartIndex u).succAbove k = chartIndex v)

abbrev seedOpen := seedCurveToFirstOrderCurve t ⁻¹ᵁ G
variable (hW : seedOpen t G ≤ (curveToSurface t) ⁻¹ᵁ closedOpen s)

private abbrev within (p : Vertex) (hp : p ∈ s) :=
  withinVertex t s p hp (seedOpen t G) hW

private abbrev g := overlapHom t V hV (chartIndex u) k G huG (h.symm ▸ hvG)
private abbrev ρ := (IsScalarTower.toAlgHom ℂ (GermRing t G) (SeedRing t G)).comp (g t V hV u v G huG hvG k h)

private abbrev velocity (p : Vertex) (hp : G ≤ firstOrderCurveCoordinateOpen t (chartIndex p)) :=
  onOpen t (chartIndex p) (normalizedVelocity t (chartIndex p) ht) G hp

def testContraction : KaehlerDifferential ℂ (SeedRing t G) := by
  let d := g t V hV u v G huG hvG k h
  let f := ρ t V hV u v G huG hvG k h
  letI := d.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom d
  letI := f.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI : IsScalarTower (FixedOverlap (chartIndex u) k) (GermRing t G) (SeedRing t G) := IsScalarTower.of_algebraMap_eq' rfl
  exact contractRestrict ((velocity t ht G u huG).compAlgebraMap (FixedOverlap (chartIndex u) k)) (nativeEdge (chartIndex u) k)

theorem source_position (r : T (chartIndex u)) :
    ρ t V hV u v G huG hvG k h (sourceMap (chartIndex u) k r) =
      ambientPoint t u (seedOpen t G) (within t s G hW u hu) r := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact source_chart t V hV _ k G huG (h.symm ▸ hvG) u rfl _ z

theorem source_speed (r : T (chartIndex u)) :
    velocity t ht G u huG (g t V hV u v G huG hvG k h (sourceMap (chartIndex u) k r)) =
      ambientMotion t u (seedOpen t G) (within t s G hW u hu) (normalizedVelocity t (chartIndex u) ht) r :=
  onOpen_eq_ambient t u G huG _ _ r _ (CycleQ2LiteralThreefoldGermCoordinates.source t V hV _ k G huG _ r)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem target_speed_reindex {i j : Fin 4} (ij : i = j) (x : GermRing t G)
    (p : MvPolynomial (Option (Fin 3)) ℂ)
    (hx : (firstOrderChartToCurve t i).app G x = algebraMap (B t i) (AffineSections (B t i)
      ((firstOrderChartToCurve t i) ⁻¹ᵁ G)) (toFamily t i (q i p))) :
    (firstOrderChartToCurve t j).app G x = algebraMap (B t j) (AffineSections (B t j)
      ((firstOrderChartToCurve t j) ⁻¹ᵁ G)) (toFamily t j (q j p)) := by subst j; exact hx

theorem target_speed (p : MvPolynomial (Option (Fin 3)) ℂ) :
    velocity t ht G v hvG (g t V hV u v G huG hvG k h (fixedTargetMap (chartIndex u) k (q _ p))) =
      ambientMotion t v (seedOpen t G) (within t s G hW v hv) (normalizedVelocity t (chartIndex v) ht) (q _ p) :=
  onOpen_eq_ambient t v G hvG _ _ (q _ p) _ (target_speed_reindex t G h _ p
    (CycleQ2LiteralThreefoldGermCoordinates.target t V hV _ k G huG _ (q _ p)))

theorem corrected_on_germ (ha : IsAffineOpen G) :
    testContraction t ht V hV u v G huG hvG k h + rawVertex t ht s v hv (seedOpen t G) hW =
      rawVertex t ht s u hu (seedOpen t G) hW + adapted t ht s u v hu hv (seedOpen t G) hW := by
  let W := seedOpen t G
  let f := ambientPoint t u W (within t s G hW u hu)
  let f' := ambientPoint t v W (within t s G hW v hv)
  let d := g t V hV u v G huG hvG k h
  let x := curveLift t s u hu W hW u.1 ⟨u.2,hu⟩
  let y := curveLift t s v hv W hW u.1 ⟨u.2,hu⟩
  let z := curveLift t s v hv W hW v.1 ⟨v.2,hv⟩
  have lx : LiesOver x f := by
    rw [show f = _ from (ambientPoint_eq_native t s ⟨u,hu⟩ u hu W hW).symm]
    exact curveLift_over t s u hu W hW u.1 ⟨u.2,hu⟩
  have ly : LiesOver y f' := by
    rw [show f' = _ from (ambientPoint_eq_native t s ⟨v,hv⟩ v hv W hW).symm]
    exact curveLift_over t s v hv W hW u.1 ⟨u.2,hu⟩
  have lz : LiesOver z f' := by
    rw [show f' = _ from (ambientPoint_eq_native t s ⟨v,hv⟩ v hv W hW).symm]
    exact curveLift_over t s v hv W hW v.1 ⟨v.2,hv⟩
  haveI := seedSections_smooth t G ha ht
  haveI := seedSections_exteriorTwo t G ha ht
  apply CycleQ2LiteralThreefoldNormalizedEdge.corrected (chartIndex u) (chartIndex v) k d f f' h
    (AlgHom.ext (source_position t V hV s u v hu G huG hvG k h hW))
    (fun p => target_chart t V hV _ k G huG (h.symm ▸ hvG) v h (within t s G hW v hv) p) x y z
    (curveLift_normalizes t s v hv W hW u hu u.1 ⟨u.2,hu⟩) lx ly lz (epsilonSection t G)
    (restriction_surjective t G ha) (restriction_kernel t G ha) (velocity t ht G u huG) (velocity t ht G v hvG)
    ((onOpen_epsilon t _ _ (normalizedVelocity_epsilon t _ ht) G huG).trans
      (onOpen_epsilon t _ _ (normalizedVelocity_epsilon t _ ht) G hvG).symm)
  · exact source_speed t ht V hV s u v hu G huG hvG k h hW
  · exact target_speed t ht V hV s u v hv G huG hvG k h hW

end CycleQ2LiteralThreefoldCurveGermEdge
end

end

/-!
## Evaluation of the actual pulled-back Hodge edge on a common germ open

The derived time evaluation on the original curve cover is the sheaf image
of the ordinary contraction on the common first-order section ring.
-/

section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2LiteralThreefoldCurveGermEvaluation

open CategoryTheory AlgebraicGeometry TopologicalSpace
  CycleQ2LiteralThreefoldCurveGermEdge CycleQ2LiteralThreefoldGermCoordinates
  CycleQ2LiteralThreefoldCurveEvaluationRefinement CycleQ2LiteralThreefoldCurveTestSections
  CycleQ2LiteralThreefoldVertexMotion CycleQ2LiteralThreefoldVertexPointBinding
  CycleQ2LiteralThreefoldSurfaceTestLifts CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldTestEdges
  CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralAbelJacobiQNativeSeedEvaluation
  CycleQ2LiteralAbelJacobiQEvaluatedCocycle CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2LiteralCylinderEvaluation CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiQPullback
  CycleQ2LiteralAbelJacobiEvaluationVelocity CycleQ2LiteralAbelJacobiEvaluationChart CycleQ2LiteralAbelJacobiEvaluationDerived
  CycleQ2LiteralAbelJacobiQPairCharts CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveSeedFiber CycleQ2FirstOrderCurveCharts
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralNativeGaugeSections CycleQ2LiteralProjectiveIntersections
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover CycleQ2SeedSectionSheafCurveBinding
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2LiteralMovingResidueCurve CycleQ2GeometricSectionDifferentials
  CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower familyReductionTower
  curveComplexOn germAlgebra seedSectionAlgebra reductionOn
  CycleQ2LiteralAbelJacobiEvaluationFiberVelocity.sectionTower

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  (s : Finset Vertex) (u v : Vertex) (hu : u ∈ s) (hv : v ∈ s) (huv : chartIndex u < chartIndex v)
  (G : (firstOrderCurve t).Opens) (huG : G ≤ firstOrderCurveCoordinateOpen t (chartIndex u))
  (hvG : G ≤ firstOrderCurveCoordinateOpen t (chartIndex v))
  (hW : seedOpen t G ≤ (curveToSurface t) ⁻¹ᵁ closedOpen s)

theorem evaluated_edge :
    edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) u v (seedOpen t G)
      (withinVertex t s u hu (seedOpen t G) hW) (withinVertex t s v hv (seedOpen t G) hW) =
    (toSheaf (Curve t).sheaf (curveCoefficient t) (seedOpen t G)).toFun
      (testContraction t ht V hV u v G huG hvG (slot _ _ huv) (succAbove_slot _ _ huv)) := by
  let i := chartIndex u
  let j := chartIndex v
  let k := slot i j huv
  let h : i.succAbove k = j := succAbove_slot i j huv
  let d := overlapHom t V hV i k G huG (h.symm ▸ hvG)
  let f := (IsScalarTower.toAlgHom ℂ (GermRing t G) (SeedRing t G)).comp d
  letI := d.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom d
  letI := f.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI : IsScalarTower (FixedOverlap i k) (GermRing t G) (SeedRing t G) := IsScalarTower.of_algebraMap_eq' rfl
  let v₀ := normalizedVelocity t i ht
  let ν := (onOpen t i v₀ G huG).compAlgebraMap (FixedOverlap i k)
  let W := seedOpen t G
  let huW := withinVertex t s u hu W hW
  let hp := CycleQ2LiteralAbelJacobiQNativeSeedRefinement.onPair V t hV s ⟨u,hu⟩ u v hu hv huv W hW
  refine (CycleQ2LiteralAbelJacobiQNativeSeedRefinement.nativeTest_seedOne V t hV s ⟨u,hu⟩ u v hu hv huv W hW ht).trans ?_
  exact CycleQ2LiteralThreefoldPairOne.pairOne_of_source t u k W huW hp
    (source_position t V hV s u v hu G huG hvG k h hW) v₀ (pairVelocity t ht i k)
    (pairVelocity_original t ht i k) ν (source_speed t ht V hV s u v hu G huG hvG k h hW) (nativeEdge i k)

end CycleQ2LiteralThreefoldCurveGermEvaluation
end

end

/-!
## The signed Čech coboundary on the original twelve curve vertices

The actual evaluated threefold edge plus the terminal correction equals
the initial correction minus the pulled cubic contraction. This includes
the pairs of native vertices having the same ambient chart.
-/

section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2LiteralThreefoldCurveSignedEdges

open CategoryTheory AlgebraicGeometry TopologicalSpace
  CycleQ2GeometricSheafLocalIso CycleQ2FiniteCechDescent CycleQ2FiniteInjectiveCech CycleQ2FiniteCechRefinement
  CycleQ2LiteralThreefoldCurveGermCover CycleQ2LiteralThreefoldCurveGermEvaluation CycleQ2LiteralThreefoldCurveGermEdge
  CycleQ2LiteralThreefoldCurveAdjunction CycleQ2LiteralThreefoldCurveAdaptedValue CycleQ2LiteralThreefoldCurveVertexCochain
  CycleQ2LiteralThreefoldCurveEvaluationRefinement CycleQ2LiteralThreefoldCurveClassRepresentative
  CycleQ2LiteralThreefoldVertexPointBinding CycleQ2LiteralThreefoldSurfaceTestLifts CycleQ2LiteralThreefoldHodgeCech
  CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralMovingResidueCurve CycleQ2LiteralNativeGaugeSections
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralProjectiveIntersections
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover CycleQ2SeedSectionSheafCurveBinding
  CycleQ2GeometricSectionDifferentials CycleQ2LiteralThreefoldCurveTestSections

attribute [local instance] CycleQ2LiteralThreefoldCurveTestSections.curveComplexOn
  CycleQ2LiteralThreefoldCurveTestSections.curveSectionComplexOn

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  (u v : Vertex)

private theorem same_index {i j : Fin 4} (h : i = j) (W : (Curve t).Opens)
    (hi : W ≤ testCover t V hV i) (hj : W ≤ testCover t V hV j) :
    edgeValue (curveForms t) (testCover t V hV) (evaluatedTest t ht V hV) i j W hi hj = 0 := by
  subst j
  exact oneCocycle_diagonal _ (evaluatedTest_closed t ht V hV) i W hi

theorem signed_edges (huv : chartIndex u ≤ chartIndex v) (W : (Curve t).Opens)
    (huW : W ≤ vertexOpen t u) (hvW : W ≤ vertexOpen t v) :
    edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) u v W huW hvW +
      res (curveForms t) hvW (corrections t ht v) =
    res (curveForms t) huW (corrections t ht u) -
      edgeValue (curveForms t) (vertexOpen t) (beta t) u v W huW hvW := by
  apply signed_edges_on_germ
  intro m n G ha huG hvG huZ hvZ hJ
  let Z := seedOpen t G
  let s : Finset Vertex := {u,v}
  have hu : u ∈ s := by simp [s]
  have hv : v ∈ s := by simp [s]
  have es : closedOpen s = cover u ⊓ cover v := by
    rw [closedOpen_eq]
    apply le_antisymm
    · exact le_inf (iInf₂_le u hu) (iInf₂_le v hv)
    · refine le_iInf fun w => le_iInf fun hw => ?_
      have hmem : w = u ∨ w = v := by
        simpa only [s, Finset.mem_insert, Finset.mem_singleton] using hw
      rcases hmem with rfl | rfl
      · exact inf_le_left
      · exact inf_le_right
  have hZ : Z ≤ (curveToSurface t) ⁻¹ᵁ closedOpen s := by
    rw [es, Scheme.Hom.preimage_inf]
    exact le_inf huZ hvZ
  let τ : SectionForms (Curve t).sheaf (curveCoefficient t) Z →+
      CycleQ2InjectiveCech.Sections (curveForms t) Z :=
    (toSheaf (Curve t).sheaf (curveCoefficient t) Z).toAddMonoidHom
  have hA := adapted_below_jacobian t ht s u v hu hv m n Z hZ hJ
  have xu := corrections_on_intersection t ht s u hu Z hZ
  have xv := corrections_on_intersection t ht s v hv Z hZ
  rw [xu,xv]
  let ru := rawVertex t ht s u hu Z hZ
  let rv := rawVertex t ht s v hv Z hZ
  let av := adapted t ht s u v hu hv Z hZ
  have hA' : τ av = -edgeValue (curveForms t) (vertexOpen t) (beta t) u v Z huZ hvZ := hA
  have hend : τ ru + τ av =
      τ ru - edgeValue (curveForms t) (vertexOpen t) (beta t) u v Z huZ hvZ :=
    (congrArg (τ ru + ·) hA').trans (sub_eq_add_neg _ _).symm
  rcases huv.lt_or_eq with lt | eq
  · let α := testContraction t ht V hV u v G huG hvG
      (slot (chartIndex u) (chartIndex v) lt) (succAbove_slot _ _ lt)
    have h₁ := evaluated_edge t ht V hV s u v hu hv lt G huG hvG hZ
    have h₂ : τ (α + rv) = τ (ru + av) :=
      congrArg τ (corrected_on_germ t ht V hV s u v hu hv G huG hvG
        (slot _ _ lt) (succAbove_slot _ _ lt) hZ ha)
    have hsum := (τ.map_add α rv).symm.trans (h₂.trans (τ.map_add ru av))
    exact (congrArg (· + τ rv) h₁).trans (hsum.trans hend)
  · have h₁ := (nativeTest_edge t V hV ht u v Z huZ hvZ).trans (same_index t ht V hV eq Z _ _)
    have h₂ : τ rv = τ (ru + av) := congrArg τ (same_chart t ht s u v hu hv Z hZ eq)
    exact (congrArg (· + τ rv) h₁).trans
      ((zero_add (τ rv)).trans ((h₂.trans (τ.map_add ru av)).trans hend))

end CycleQ2LiteralThreefoldCurveSignedEdges
end

end

/-!
## Signed comparison on the central curve from its vertex corrections

The correction at each native vertex uses the genuine normalized
velocity. Checking the curve forms on the ordered weight charts identifies
the two derived classes, including their sign.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldCurvePairing

open CycleQ2GeometricSheafLocalIso CategoryTheory AlgebraicGeometry TopologicalSpace
  CycleQ2InjectiveCech CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent CycleQ2FiniteCechHOne
  CycleQ2FiniteCechOneAdditivity CycleQ2LiteralThreefoldCurveEvaluationRefinement
  CycleQ2LiteralThreefoldCurveVertexCochain CycleQ2LiteralThreefoldCurveTestSections
  CycleQ2LiteralThreefoldCurveClassRepresentative CycleQ2LiteralThreefoldSurfaceTestLifts
  CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiQPullbackDerived
  CycleQ2LiteralThreefoldTestClass CycleQ2LiteralMovingResidueCurve CycleQ2LiteralMovingCurveDifferentialNonzero
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralProjectiveIntersections

local instance (Z : Scheme.{0}) : HasExt.{1} (AbSheaf Z) := HasExt.standard _

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

theorem signed_class_of_native_edges
    (h : ∀ u v, chartIndex u ≤ chartIndex v → ∀ (W : (Curve t).Opens) (hu : W ≤ vertexOpen t u)
      (hv : W ≤ vertexOpen t v), IsAffineOpen W →
      edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) u v W hu hv +
        res (curveForms t) hv (corrections t ht v) =
      res (curveForms t) hu (corrections t ht u) - edgeValue (curveForms t) (vertexOpen t) (beta t) u v W hu hv) :
    timeHodge t ht V hV (qHodge V t ambientTestClass) = -curveClass t := by
  let F := curveForms t
  let U := vertexOpen t
  let b := beta t
  let c := nativeTest t V hV ht
  let hb := beta_closed t
  let hc := nativeTest_closed t V hV ht
  have H (u v : Vertex) (huv : chartIndex u ≤ chartIndex v) :=
    CycleQ2AffineCechGauge.signed_edges_on_affines F U c b (corrections t ht) u v (h u v huv)
  have hz : cechOneClass U (vertexOpen_cover t) (c+b) ((oneCocycles U).add_mem hc hb) = 0 := by
    apply cechOneClass_eq_zero_of_primitive U (vertexOpen_cover t) _ _ (-corrections t ht)
    intro u v W hu hv
    change _ = res F (le_inf hu hv) (c u v + b u v)
    rw [map_add]
    change res F hv (-(corrections t ht v)) - res F hu (-(corrections t ht u)) =
      edgeValue F U c u v W hu hv + edgeValue F U b u v W hu hv
    rw [map_neg, map_neg]
    rcases le_total (chartIndex u) (chartIndex v) with huv | hvu
    · linear_combination (norm := abel) -(H u v huv W hu hv)
    · have h₁ := hc u v u W hu hv hu
      have h₂ := hb u v u W hu hv hu
      rw [oneCocycle_diagonal c hc u W hu] at h₁
      rw [oneCocycle_diagonal b hb u W hu] at h₂
      change 0 = edgeValue F U c u v W hu hv + edgeValue F U c v u W hv hu at h₁
      change 0 = edgeValue F U b u v W hu hv + edgeValue F U b v u W hv hu at h₂
      linear_combination (norm := abel) (H v u hvu W hv hu) + h₁ + h₂
  rw [cechOneClass_add U (vertexOpen_cover t) c b hc hb] at hz
  rw [evaluated_class_native, curveClass_eq_beta]
  exact eq_neg_of_add_eq_zero_left hz

/-- Time evaluation of the pulled-back fixed threefold class is the signed
moving cubic class in ordinary projective curve cohomology. -/
theorem signed_class : timeHodge t ht V hV (qHodge V t ambientTestClass) = -curveClass t :=
  signed_class_of_native_edges t ht V hV (fun u v huv W hu hv _ =>
    CycleQ2LiteralThreefoldCurveSignedEdges.signed_edges t ht V hV u v huv W hu hv)

/-- The comparison gives the actual signed complex trace computed by the
Cartier residue on the central curve. -/
theorem trace_of_signed_class (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i)
    (hs : timeHodge t ht V hV (qHodge V t ambientTestClass) = -curveClass t) :
    differentialTrace t hreg (timeHodge t ht V hV (qHodge V t ambientTestClass)) =
      -differentialTrace t hreg (curveClass t) ∧
    differentialTrace t hreg (timeHodge t ht V hV (qHodge V t ambientTestClass)) ≠ 0 := by
  rw [hs, map_neg]
  exact ⟨rfl, neg_ne_zero.mpr (differentialTrace_curveClass_ne_zero t hreg)⟩

end CycleQ2LiteralThreefoldCurvePairing
end

end

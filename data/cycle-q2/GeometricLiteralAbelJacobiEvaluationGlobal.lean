import Proposal.GeometricExteriorLocalFrames
import Proposal.GeometricIntrinsicNormal
import Proposal.GeometricAffineOpenOrdinaryDifferentials
import Proposal.GeometricLiteralAbelJacobiEvaluationChartTransport
import Proposal.GeometricLiteralAbelJacobiEvaluationWedge
import Proposal.GeometricLiteralAbelJacobiEvaluationChart
import Proposal.GeometricLiteralAbelJacobiEvaluationVelocity
import Proposal.GeometricLiteralAbelJacobiEvaluationFiberVelocity

/-!
# Tangent evaluation of two-forms on the moving curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Detecting maps from an exterior sheaf on affine wedges

The canonical exterior presentation stays locally bijective after restriction to
an open. A basis of subopens therefore detects morphisms out of the sheafified
exterior power by evaluating them on wedges of local sections.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralAbelJacobiEvaluationExt

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricExteriorSheaf
  CycleQ2GeometricIntrinsicNormal CycleQ2GeometricExteriorLocalFrames
  CycleQ2LocalSheafificationFrame

variable {X : Scheme.{0}} (M N : X.Modules) (n : ℕ) (U : X.Opens)

private abbrev E := exteriorSheaf X.sheaf M.val n
private abbrev raw := exteriorPresheaf X.sheaf.obj M.val n
private abbrev presentation := @overPresentation (show TopCat from X)
  (ringSheaf X.sheaf) (raw M n) U (E M n) (toExteriorSheaf X.sheaf M.val n)

private def evaluateRaw (f : LocalLinearHom X.sheaf (E M n) N U) (W : Over U) :
    (⋀[Γ(X,W.left)]^n (M.val.obj (op W.left))) →ₗ[Γ(X,W.left)] N.val.obj (op W.left) :=
  (((localLinearHomEquiv X.sheaf (E M n) N U f).val.app (op W)).hom).comp
    (exteriorSection X.sheaf M.val n W.left)

/-- Agreement on pure wedges on members of a basis detects the entire
restricted morphism, including its action on sheafified sections. -/
theorem localLinearHom_ext_of_basis (S : Set X.Opens) (hS : Opens.IsBasis S)
    (f g : LocalLinearHom X.sheaf (exteriorSheaf X.sheaf M.val n) N U)
    (hfg : ∀ (W : X.Opens) (h : W ≤ U), W ∈ S → ∀ a : Fin n → M.val.obj (op W),
      f.val.app (op (Over.mk (homOfLE h))) (wedgeSection X.sheaf M.val n W a) =
        g.val.app (op (Over.mk (homOfLE h))) (wedgeSection X.sheaf M.val n W a)) : f = g := by
  let := @overPresentation_locallyInjective (show TopCat from X) (ringSheaf X.sheaf)
    (raw M n) U (E M n) (toExteriorSheaf X.sheaf M.val n)
    (exteriorPresentation_locallyInjective X.sheaf M.val n)
  let := @overPresentation_locallySurjective (show TopCat from X) (ringSheaf X.sheaf)
    (raw M n) U (E M n) (toExteriorSheaf X.sheaf M.val n)
    (exteriorPresentation_locallySurjective X.sheaf M.val n)
  have hraw (W : X.Opens) (h : W ≤ U) (hW : W ∈ S) :
      evaluateRaw M N n U f (Over.mk (homOfLE h)) =
        evaluateRaw M N n U g (Over.mk (homOfLE h)) := by
    apply exteriorPower.linearMap_ext
    exact AlternatingMap.ext (hfg W h hW)
  apply (localLinearHomEquiv X.sheaf (E M n) N U).injective
  apply SheafOfModules.hom_ext
  apply (PresheafOfModules.homEquivOfIsLocallyBijective
    (presentation M n U) (N.over U).isSheaf).injective
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  let z := exteriorSection X.sheaf M.val n V.unop.left x
  change f.val.app V z = g.val.app V z
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro y hy
  obtain ⟨W,hWS,hyW,hWV⟩ := Opens.isBasis_iff_nbhd.mp hS hy
  have hWU := hWV.trans V.unop.hom.le
  let k : Over.mk (homOfLE hWU) ⟶ V.unop := Over.homMk (homOfLE hWV)
  refine ⟨W,hWV,hyW,?_⟩
  have hr := exteriorSection_restrict X.sheaf M.val n (homOfLE hWV) x
  have ha := LinearMap.congr_fun (hraw W hWU hWS)
    (exteriorMap (X.presheaf.map (homOfLE hWV).op).hom (M.val.restrictₛₗ (homOfLE hWV).op) n x)
  refine (ConcreteCategory.congr_hom (f.val.naturality k.op) z).symm.trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (g.val.naturality k.op) z)
  change f.val.app (op (Over.mk (homOfLE hWU))) ((exteriorSheaf X.sheaf M.val n).val.map (homOfLE hWV).op z) =
    g.val.app (op (Over.mk (homOfLE hWU))) ((exteriorSheaf X.sheaf M.val n).val.map (homOfLE hWV).op z)
  rw [show (exteriorSheaf X.sheaf M.val n).val.map (homOfLE hWV).op z = _ from hr]
  exact ha

/-- Every affine subopen may be tested using arbitrary wedges of its module sections. -/
theorem localLinearHom_ext_affine
    (f g : LocalLinearHom X.sheaf (exteriorSheaf X.sheaf M.val n) N U)
    (hfg : ∀ (W : X.Opens) (h : W ≤ U), IsAffineOpen W → ∀ a : Fin n → M.val.obj (op W),
      f.val.app (op (Over.mk (homOfLE h))) (wedgeSection X.sheaf M.val n W a) =
        g.val.app (op (Over.mk (homOfLE h))) (wedgeSection X.sheaf M.val n W a)) : f = g :=
  localLinearHom_ext_of_basis M N n U _ X.isBasis_affineOpens f g hfg

open CycleQ2GeometricSectionDifferentials CycleQ2AffineOpenOrdinaryDifferentials

private theorem affine_exact_span (c : ℂ →+* Γ(X,⊤)) (W : X.Opens) (hW : IsAffineOpen W) :
    Submodule.span Γ(X,W) (Set.range ((universalDifferential X.sheaf c).d (X := op W))) = ⊤ := by
  let R := SectionRing X.sheaf W
  let : Algebra ℂ R := sectionAlgebra X.sheaf c W
  let F := toSheaf X.sheaf c W
  change Submodule.span R (Set.range (F ∘ (KaehlerDifferential.D ℂ R))) = ⊤
  rw [Set.range_comp]
  refine (Submodule.map_span F (Set.range (KaehlerDifferential.D ℂ R))).symm.trans ?_
  refine (congrArg (Submodule.map F) (KaehlerDifferential.span_range_derivation ℂ R)).trans ?_
  exact (Submodule.map_top F).trans (LinearMap.range_eq_top.mpr
    (toSheaf_bijective_of_isAffineOpen c W hW).surjective)

/-- For differentials it suffices to evaluate wedges of exact forms from
the affine coordinate ring, in any exterior degree. -/
theorem localLinearHom_ext_affine_exact (c : ℂ →+* Γ(X,⊤))
    (f g : LocalLinearHom X.sheaf (exteriorSheaf X.sheaf (differentialSheaf X.sheaf c).val n) N U)
    (hfg : ∀ (W : X.Opens) (h : W ≤ U), IsAffineOpen W → ∀ r : Fin n → Γ(X,W),
      f.val.app (op (Over.mk (homOfLE h)))
        (wedgeSection X.sheaf (differentialSheaf X.sheaf c).val n W
          (fun j => (universalDifferential X.sheaf c).d (X := op W) (r j))) =
      g.val.app (op (Over.mk (homOfLE h)))
        (wedgeSection X.sheaf (differentialSheaf X.sheaf c).val n W
          (fun j => (universalDifferential X.sheaf c).d (X := op W) (r j)))) : f = g := by
  apply localLinearHom_ext_affine (differentialSheaf X.sheaf c) N n U f g
  intro W h hW a
  let M := differentialSheaf X.sheaf c
  have he : evaluateRaw M N n U f (Over.mk (homOfLE h)) =
      evaluateRaw M N n U g (Over.mk (homOfLE h)) := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span_of_span Γ(X,W) n (M.val.obj (op W))
      (affine_exact_span c W hW))
    rintro _ ⟨b, hb, rfl⟩
    have hex (i : Fin n) : ∃ r : Γ(X,W), (universalDifferential X.sheaf c).d (X := op W) r = b i :=
      hb (Set.mem_range_self i)
    choose r hr using hex
    rw [← funext hr]
    exact hfg W h hW r
  exact LinearMap.congr_fun he (exteriorPower.ιMulti Γ(X,W) n a)

/-- In degree two the tests are exactly the ordered pairs of regular functions. -/
theorem localLinearHom_ext_affine_exact_pair (c : ℂ →+* Γ(X,⊤))
    (f g : LocalLinearHom X.sheaf (exteriorSheaf X.sheaf (differentialSheaf X.sheaf c).val 2) N U)
    (hfg : ∀ (W : X.Opens) (h : W ≤ U), IsAffineOpen W → ∀ a b : Γ(X,W),
      let d := (universalDifferential X.sheaf c).d (X := op W)
      let ω := wedgeSection X.sheaf (differentialSheaf X.sheaf c).val 2 W ![d a, d b]
      f.val.app (op (Over.mk (homOfLE h))) ω = g.val.app (op (Over.mk (homOfLE h))) ω) : f = g := by
  apply localLinearHom_ext_affine_exact N 2 U c f g
  intro W h hW r
  let d := (universalDifferential X.sheaf c).d (X := op W)
  have hr : (fun j => d (r j)) = ![d (r 0),d (r 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [hr]
  exact hfg W h hW (r 0) (r 1)

end CycleQ2LiteralAbelJacobiEvaluationExt

end

end

/-!
## Coordinates of tangent evaluation on a commutative chart square

The time derivative on an affine thick chart evaluates the pullback
of each exact wedge. Transport through the reduction square identifies
the two residual functions with restrictions on the original curve.
-/

section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2LiteralAbelJacobiEvaluationSquareWedge

open CategoryTheory Opposite AlgebraicGeometry CycleQ2GeometricDifferentialSheaf
  CycleQ2GeometricAffineDifferentialSheaf CycleQ2LiteralAbelJacobiEvaluationAffine
  CycleQ2LiteralAbelJacobiEvaluationWedge CycleQ2LiteralAbelJacobiEvaluationChartTransport
  CycleQ2ExteriorPullComposition

variable {X Y : Scheme.{0}} {B A : Type} [CommRing B] [CommRing A]
  [Algebra ℂ B] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
  (j : Spec (CommRingCat.of B) ⟶ Y) (k : Spec (CommRingCat.of A) ⟶ X) (r : X ⟶ Y)
  (e : k ≫ r = reduction B A ≫ j) (c : ℂ →+* Γ(Y,⊤)) (hc : compatible j (affineCoefficient B) c)
  (v : Derivation ℂ B A) (W : Y.Opens)

local instance affineSectionModule (O : (Spec (CommRingCat.of A)).Opens) :
    Module Γ(Spec (CommRingCat.of A),O) ((affineDifferentialSheaf A).val.obj (op O)) :=
  ((affineDifferentialSheaf A).val.obj (op O)).isModule

private abbrev timesD (O : (Spec (CommRingCat.of A)).Opens)
    (a b : Γ(Spec (CommRingCat.of A),O)) : (affineDifferentialSheaf A).val.obj (op O) :=
  @SMul.smul _ _ (affineSectionModule (A := A) O).toSMul a
    ((affineUniversalDifferential A).d (X := op O) b)

abbrev coefficient (x : Γ(Y,W)) :=
  (Spec (CommRingCat.of A)).presheaf.map (eqToHom (square_preimage e W)).op (velocityOn v (j ⁻¹ᵁ W) (j.app W x))

abbrev seedValue (x : Γ(Y,W)) := k.app (r ⁻¹ᵁ W) (r.app W x)

theorem square_wedge (a : Fin 2 → Γ(Y,W)) :
    ((Scheme.Modules.pushforwardCongr e.symm).hom.app (affineDifferentialSheaf A)).val.app (op W)
      ((evaluation v).val.app (op (j ⁻¹ᵁ W))
        ((schemeExteriorPull j (affineCoefficient B) c hc 2).val.app (op W) (exactWedge Y c W a))) =
      timesD (k ⁻¹ᵁ r ⁻¹ᵁ W) (coefficient j k r e v W (a 0)) (seedValue k r W (a 1)) -
      timesD (k ⁻¹ᵁ r ⁻¹ᵁ W) (coefficient j k r e v W (a 1)) (seedValue k r W (a 0)) := by
  let u := square_preimage e W
  let m := (affineDifferentialSheaf A).val.map (eqToHom u).op
  refine (pushforwardCongr_apply e.symm W (affineDifferentialSheaf A) _).trans ?_
  refine (congrArg (fun ω => m ((evaluation v).val.app (op (j ⁻¹ᵁ W)) ω))
    (pull_exactWedge j (affineCoefficient B) c hc W a)).trans ?_
  refine (congrArg m (evaluation_exactWedge v (j ⁻¹ᵁ W) (fun p => j.app W (a p)))).trans ?_
  refine (differential_expression (X := Spec (CommRingCat.of A)) u (affineCoefficient A) _ _ _ _).trans ?_
  rw [square_app e W (a 0), square_app e W (a 1)]
  rfl

end CycleQ2LiteralAbelJacobiEvaluationSquareWedge
end

end

/-!
## The mixed evaluation formula on subopens of the projective curve germ

On each chart, the two coefficients multiplying the ordinary curve
differentials are the actual time derivatives of the original regular
functions. All coordinates are restricted through the Cartesian seed
chart.
-/

section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2LiteralAbelJacobiEvaluationChartFormula

open CategoryTheory Opposite AlgebraicGeometry CycleQ2GeometricDifferentialSheaf
  CycleQ2LiteralAbelJacobiEvaluationAffine CycleQ2LiteralAbelJacobiEvaluationChart
  CycleQ2LiteralAbelJacobiEvaluationChartTransport CycleQ2LiteralAbelJacobiEvaluationWedge
  CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiEvaluationGerm
  CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts CycleQ2FirstOrderCurveSeedFiber
  CycleQ2GeometricAffineDifferentialSheaf

attribute [local instance] CycleQ2LiteralAbelJacobiEvaluationChart.curveSectionModule
  CycleQ2LiteralAbelJacobiEvaluationChart.affineImageSectionModule
  CycleQ2LiteralCylinderEvaluation.familyRing CycleQ2LiteralCylinderEvaluation.closedRing
  CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  CycleQ2CurveParameterTangent.chartComplexAlgebra
  CycleQ2LiteralCylinderEvaluation.familyComplexSMul
  CycleQ2LiteralCylinderEvaluation.familyComplexModule
  CycleQ2LiteralCylinderEvaluation.reductionAlgebra
  CycleQ2LiteralCylinderEvaluation.familyReductionTower

variable (t : Fin 3 → ℂ) (i : Fin 4) (v : Derivation ℂ (B t i) (A t i))
  (W : (firstOrderCurve t).Opens)

/-- Computing in the seed chart gives the two normalized coefficients times the
corresponding differentials of the residual functions. -/
abbrev rawEvaluation_exact (a : Fin 2 → Γ(firstOrderCurve t,W)) :=
  (rawEvaluation_apply t i v W (exactWedge (firstOrderCurve t) (germCoefficient t) W a)).trans
    (CycleQ2LiteralAbelJacobiEvaluationSquareWedge.square_wedge (firstOrderChartToCurve t i) (seedChart t i)
      (seedCurveToFirstOrderCurve t) (seedChart_to_germ t i) (germCoefficient t) (germChart_compatible t i) v W a)

end CycleQ2LiteralAbelJacobiEvaluationChartFormula
end

end

/-!
## Agreement on actual affine open sections in two original charts

Each chart's sheaf velocity restricts to a derivation of the same ring
of sections of the infinitesimal germ, with values in the same ring of
sections of its closed curve. Their contractions agree on every two-form
on each affine open contained in both chart ranges.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralAbelJacobiEvaluationOverlapSections

open CategoryTheory Opposite AlgebraicGeometry
open scoped DualNumber
open CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts CycleQ2FirstOrderCurveSeedFiber
  CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralAbelJacobiEvaluationOverlap CycleQ2LiteralAbelJacobiEvaluationVelocity
  CycleQ2LiteralAbelJacobiEvaluationFiberSections CycleQ2LiteralAbelJacobiEvaluationFiberSectionsContraction

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  CycleQ2LiteralCylinderEvaluation.familyRing
  CycleQ2LiteralCylinderEvaluation.closedRing
  CycleQ2CurveParameterTangent.chartComplexAlgebra
  CycleQ2LiteralCylinderEvaluation.familyComplexSMul
  CycleQ2LiteralCylinderEvaluation.familyComplexModule
  CycleQ2LiteralCylinderEvaluation.reductionAlgebra
  CycleQ2LiteralCylinderEvaluation.familyReductionTower
  CycleQ2LiteralAbelJacobiEvaluationVelocity.chartReductionModule
  CycleQ2LiteralAbelJacobiEvaluationVelocity.germAlgebra
  CycleQ2LiteralAbelJacobiEvaluationVelocity.seedSectionAlgebra
  CycleQ2LiteralAbelJacobiEvaluationVelocity.reductionOn
  CycleQ2LiteralAbelJacobiEvaluationFiberVelocity.sectionTower

variable (t : Fin 3 → ℂ) (W : (firstOrderCurve t).Opens)

/-- The two actual restricted velocities give the same map on all two-forms of every affine overlap open. -/
theorem onOpen_pair (ht : AlgebraicIndependent ℚ t) (hW : IsAffineOpen W) (i j : Fin 4)
    (hi : W ≤ firstOrderCurveCoordinateOpen t i) (hj : W ≤ firstOrderCurveCoordinateOpen t j)
    (v : Derivation ℂ (B t i) (A t i)) (w : Derivation ℂ (B t j) (A t j))
    (hv : v (algebraMap ℂ[ε] (B t i) ε) = 1) (hw : w (algebraMap ℂ[ε] (B t j) ε) = 1) :
    contractRestrict (onOpen t i v W hi) = contractRestrict (onOpen t j w W hj) :=
  CycleQ2LiteralAbelJacobiEvaluationFiberVelocity.contraction_unique t W hW ht _ _
    (onOpen_epsilon t i v hv W hi) (onOpen_epsilon t j w hw W hj)

open CycleQ2GeometricDifferentialSheaf CycleQ2GeometricSectionDifferentials
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2SpecializedProjectiveCurve

/-- The universal projective curve differential of the restriction of a germ function. -/
abbrev seedDifferential (a : GermRing t W) :=
  (universalDifferential (specializedCurve CycleQ2SeedConeSection.seed t).sheaf (curveCoefficient t)).d
    (X := op (seedCurveToFirstOrderCurve t ⁻¹ᵁ W)) ((seedCurveToFirstOrderCurve t).app W a)

/-- Cartan evaluation of two exact germ forms agrees in the native differential sheaf
of the original seed curve, for every affine open contained in both chart ranges. -/
theorem onOpen_cartan (ht : AlgebraicIndependent ℚ t) (hW : IsAffineOpen W) (i j : Fin 4)
    (hi : W ≤ firstOrderCurveCoordinateOpen t i) (hj : W ≤ firstOrderCurveCoordinateOpen t j)
    (v : Derivation ℂ (B t i) (A t i)) (w : Derivation ℂ (B t j) (A t j))
    (hv : v (algebraMap ℂ[ε] (B t i) ε) = 1) (hw : w (algebraMap ℂ[ε] (B t j) ε) = 1)
    (a b : GermRing t W) :
    onOpen t i v W hi a • seedDifferential t W b - onOpen t i v W hi b • seedDifferential t W a =
      onOpen t j w W hj a • seedDifferential t W b - onOpen t j w W hj b • seedDifferential t W a := by
  have h := LinearMap.congr_fun (onOpen_pair t W ht hW i j hi hj v w hv hw)
    (exteriorPower.ιMulti (GermRing t W) 2
      ![KaehlerDifferential.D ℂ (GermRing t W) a, KaehlerDifferential.D ℂ (GermRing t W) b])
  simp only [contractRestrict_wedge, Derivation.liftKaehlerDifferential_comp_D, KaehlerDifferential.map_D] at h
  have he := congrArg (toSheaf (specializedCurve CycleQ2SeedConeSection.seed t).sheaf (curveCoefficient t)
    (seedCurveToFirstOrderCurve t ⁻¹ᵁ W)) h
  have hD (x : GermRing t W) :
      toSheaf (specializedCurve CycleQ2SeedConeSection.seed t).sheaf (curveCoefficient t)
          (seedCurveToFirstOrderCurve t ⁻¹ᵁ W)
          (KaehlerDifferential.D ℂ (SeedRing t W) (algebraMap (GermRing t W) (SeedRing t W) x)) =
        seedDifferential t W x :=
    toSheaf_D (specializedCurve CycleQ2SeedConeSection.seed t).sheaf (curveCoefficient t)
      (seedCurveToFirstOrderCurve t ⁻¹ᵁ W) ((seedCurveToFirstOrderCurve t).app W x)
  simpa only [map_sub, map_smul, hD] using he

end CycleQ2LiteralAbelJacobiEvaluationOverlapSections
end

end

/-!
## The tangent evaluation of an exact wedge on the original seed curve

After computing on an affine chart, the one-form on the curve is the
alternating contraction by the time derivative on the actual section
rings. This formula holds on every subopen of that chart.
-/

section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2LiteralAbelJacobiEvaluationFormula

open CategoryTheory Opposite AlgebraicGeometry CycleQ2GeometricDifferentialSheaf
  CycleQ2LiteralAbelJacobiEvaluationChart CycleQ2LiteralAbelJacobiEvaluationChartFormula
  CycleQ2LiteralAbelJacobiEvaluationVelocity CycleQ2LiteralAbelJacobiEvaluationWedge
  CycleQ2LiteralAbelJacobiEvaluationGerm CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts CycleQ2FirstOrderCurveSeedFiber
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame

attribute [local instance] CycleQ2LiteralAbelJacobiEvaluationChart.curveSectionModule
  CycleQ2LiteralAbelJacobiEvaluationChart.affineImageSectionModule
  CycleQ2LiteralCylinderEvaluation.familyRing CycleQ2LiteralCylinderEvaluation.closedRing
  CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  CycleQ2CurveParameterTangent.chartComplexAlgebra
  CycleQ2LiteralCylinderEvaluation.familyComplexSMul
  CycleQ2LiteralCylinderEvaluation.familyComplexModule
  CycleQ2LiteralCylinderEvaluation.reductionAlgebra
  CycleQ2LiteralCylinderEvaluation.familyReductionTower

variable (t : Fin 3 → ℂ) (i : Fin 4) (v : Derivation ℂ (B t i) (A t i))

private abbrev alternatingContraction (W : (firstOrderCurve t).Opens)
    (hW : W ≤ firstOrderCurveCoordinateOpen t i) (a : Fin 2 → Γ(firstOrderCurve t,W)) :=
  recoverSeedAlternating t i v W hW (exactWedge _ (germCoefficient t) W a)
    (onOpen t i v W hW (a 0)) (onOpen t i v W hW (a 1))
    ((seedCurveToFirstOrderCurve t).app W (a 0)) ((seedCurveToFirstOrderCurve t).app W (a 1))
    (seedChart_app_onOpen t i v W hW (a 0)) (seedChart_app_onOpen t i v W hW (a 1))
    (rawEvaluation_exact t i v W a)

/-- The chart evaluation on an exact wedge is the alternating contraction of
the two pulled-back functions with the actual time velocity on this open. -/
theorem evaluation_exact (W : (firstOrderCurve t).Opens) (hW : W ≤ firstOrderCurveCoordinateOpen t i)
    (a : Fin 2 → Γ(firstOrderCurve t,W)) : type_of% (alternatingContraction t i v W hW a) :=
  alternatingContraction t i v W hW a

end CycleQ2LiteralAbelJacobiEvaluationFormula
end

end

/-!
## The global tangent evaluation on the original curve family

The normalized time velocities on the four projective charts all give
the same evaluation on their intersections. They glue in the internal
Hom sheaf on the original first-order family. Restriction from the smooth
time family then gives an intrinsic map into the ordinary one-forms of
the embedded projective seed curve.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2LiteralAbelJacobiEvaluationGlobal

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2LiteralAbelJacobiEvaluationFormula CycleQ2LiteralAbelJacobiEvaluationLocal
  CycleQ2LiteralAbelJacobiEvaluationChart CycleQ2LiteralAbelJacobiEvaluationFiber
  CycleQ2LiteralAbelJacobiEvaluationGerm CycleQ2LiteralAbelJacobiEvaluationWedge
  CycleQ2LiteralAbelJacobiEvaluationExt CycleQ2LiteralAbelJacobiEvaluationOverlapSections
  CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralAbelJacobiTimeFamily
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceChartFiberScheme CycleQ2IncidenceSeedFiberCover
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts CycleQ2FirstOrderCurveSeedFiber
  CycleQ2GeometricIntrinsicNormal CycleQ2GeometricModuleLocalIso CycleQ2LiteralMovingResidueCurve

attribute [local instance] CycleQ2GeometricIntrinsicNormal.overHomCommModuleMk
  CycleQ2GeometricIntrinsicNormal.localLinearRingModule CycleQ2GeometricIntrinsicNormal.moduleHomObjModule

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
abbrev germTarget := target (seedCurveToFirstOrderCurve t) (curveDifferentials t)
abbrev homSheaf := addSheaf (moduleHomSheaf (firstOrderCurve t).sheaf (germTwoForms t) (germTarget t))
def onChart (i : Fin 4) :
    LocalLinearHom (firstOrderCurve t).sheaf (germTwoForms t) (germTarget t)
      (firstOrderCurveCoordinateOpen t i) :=
  evaluationOn t i (normalizedVelocity t i ht)

private theorem compatible_of_exact {X : Scheme.{0}} {I : Type} (c : ℂ →+* Γ(X,⊤))
    (N : X.Modules) (U : I → X.Opens)
    (L : ∀ i, LocalLinearHom X.sheaf (CycleQ2ExteriorPullComposition.forms X c 2) N (U i))
    (agree : ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j), IsAffineOpen W →
      ∀ a : Fin 2 → Γ(X,W), (L i).val.app (op (Over.mk (homOfLE hi))) (exactWedge X c W a) =
        (L j).val.app (op (Over.mk (homOfLE hj))) (exactWedge X c W a)) :
    TopCat.Presheaf.IsCompatible
      (addSheaf (moduleHomSheaf X.sheaf (CycleQ2ExteriorPullComposition.forms X c 2) N)).obj U L := by
  intro i j
  let M := CycleQ2ExteriorPullComposition.forms X c 2
  exact localLinearHom_ext_affine_exact (X := X) N 2 (U i ⊓ U j) c
    (restrictLocalLinearHom X.sheaf M N (homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)).op (L i))
    (restrictLocalLinearHom X.sheaf M N (homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)).op (L j))
    (fun W hW hA a => agree i j W (hW.trans inf_le_left) (hW.trans inf_le_right) hA a)

private def evaluateExact {X : Scheme.{0}} (c : ℂ →+* Γ(X,⊤)) (N : X.Modules)
    (U : X.Opens) (L : LocalLinearHom X.sheaf (CycleQ2ExteriorPullComposition.forms X c 2) N U)
    (W : X.Opens) (h : W ≤ U) (a : Fin 2 → Γ(X,W)) : N.val.obj (op W) :=
  L.val.app (op (Over.mk (homOfLE h))) (exactWedge X c W a)

private abbrev chartCoefficient (i : Fin 4) (W : (firstOrderCurve t).Opens)
    (hi : W ≤ firstOrderCurveCoordinateOpen t i) (a b : Γ(firstOrderCurve t,W)) :=
  timesDifferential (CycleQ2LiteralMovingResidueAdjunction.AffineFrame.curveCoefficient t)
    ((seedCurveToFirstOrderCurve t) ⁻¹ᵁ W)
    (CycleQ2LiteralAbelJacobiEvaluationVelocity.onOpen t i (normalizedVelocity t i ht) W hi a)
    ((seedCurveToFirstOrderCurve t).app W b)

private theorem chartCoefficients_agree (i j : Fin 4) (W : (firstOrderCurve t).Opens)
    (hi : W ≤ firstOrderCurveCoordinateOpen t i) (hj : W ≤ firstOrderCurveCoordinateOpen t j)
    (hA : IsAffineOpen W) (a b : Γ(firstOrderCurve t,W)) :
    chartCoefficient t ht i W hi a b - chartCoefficient t ht i W hi b a =
      chartCoefficient t ht j W hj a b - chartCoefficient t ht j W hj b a :=
  onOpen_cartan t W ht hA i j hi hj (normalizedVelocity t i ht) (normalizedVelocity t j ht)
    (normalizedVelocity_epsilon t i ht) (normalizedVelocity_epsilon t j ht) a b

private theorem chartOnExact (i : Fin 4) (W : (firstOrderCurve t).Opens)
    (hi : W ≤ firstOrderCurveCoordinateOpen t i) (a : Fin 2 → Γ(firstOrderCurve t,W)) :
    evaluateExact (germCoefficient t) (germTarget t) _ (onChart t ht i) W hi a =
      chartCoefficient t ht i W hi (a 0) (a 1) - chartCoefficient t ht i W hi (a 1) (a 0) :=
  evaluation_exact t i (normalizedVelocity t i ht) W hi a

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem agree_on_exact (i j : Fin 4) (W : (firstOrderCurve t).Opens)
    (hi : W ≤ firstOrderCurveCoordinateOpen t i) (hj : W ≤ firstOrderCurveCoordinateOpen t j)
    (hA : IsAffineOpen W) (a : Fin 2 → Γ(firstOrderCurve t,W)) :
    evaluateExact (germCoefficient t) (germTarget t) _ (onChart t ht i) W hi a =
      evaluateExact (germCoefficient t) (germTarget t) _ (onChart t ht j) W hj a := by
  exact (chartOnExact t ht i W hi a).trans
    ((chartCoefficients_agree t ht i j W hi hj hA (a 0) (a 1)).trans (chartOnExact t ht j W hj a).symm)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
abbrev compatible :=
  compatible_of_exact (X := firstOrderCurve t) (germCoefficient t) (germTarget t)
    (firstOrderCurveCoordinateOpen t) (onChart t ht) (agree_on_exact t ht)

private theorem existsUnique_evaluation :
    ∃! e : (homSheaf t).obj.obj (op ⊤), ∀ i,
      (homSheaf t).obj.map (homOfLE (show firstOrderCurveCoordinateOpen t i ≤ ⊤ from le_top)).op e =
        onChart t ht i :=
  (homSheaf t).existsUnique_gluing' (firstOrderCurveCoordinateOpen t) ⊤ (fun _ => homOfLE le_top)
    (iSup_firstOrderCurveCoordinateOpen t).ge (onChart t ht) (compatible t ht)

def germEvaluation : germTwoForms t ⟶ germTarget t :=
  localLinearHomTopEquiv _ _ _ (Classical.choose (existsUnique_evaluation t ht))

theorem germEvaluation_on (i : Fin 4) (W : (firstOrderCurve t).Opens)
    (hW : W ≤ firstOrderCurveCoordinateOpen t i) (ω : (germTwoForms t).val.obj (op W)) :
    (germEvaluation t ht).val.app (op W) ω =
      (onChart t ht i).val.app (op (Over.mk (homOfLE hW))) ω := by
  exact congrArg (fun f : LocalLinearHom _ (germTwoForms t) (germTarget t) (firstOrderCurveCoordinateOpen t i) =>
    f.val.app (op (Over.mk (homOfLE hW))) ω) ((Classical.choose_spec (existsUnique_evaluation t ht)).1 i)

variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

/-- Evaluate absolute two-forms of the smooth time family against its original time tangent. -/
def timeEvaluation :
    familyTwoForms V t ⟶ (Scheme.Modules.pushforward (seedToTime t V hV)).obj (curveDifferentials t) :=
  toGerm t V hV ≫ (Scheme.Modules.pushforward (germToTime t V hV)).map (germEvaluation t ht) ≫
    (Scheme.Modules.pushforwardComp (seedCurveToFirstOrderCurve t) (germToTime t V hV)).hom.app _ ≫
    (Scheme.Modules.pushforwardCongr (seed_germ_to_time t V hV)).hom.app _

end CycleQ2LiteralAbelJacobiEvaluationGlobal
end

end

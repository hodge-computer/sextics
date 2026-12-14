import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import Proposal.GeometricFirstOrderCurveCharts
import Proposal.GeometricLiteralAbelJacobiMovingNormal
import Proposal.GeometricAffineDifferentialSheaf
import Proposal.GeometricLiteralAbelJacobiEvaluationAffine
import Proposal.GeometricLiteralAbelJacobiEvaluationGerm
import Proposal.GeometricMarkedChartDifferentials

/-!
# Time velocities on the first-order curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Transporting a velocity to a derivation

Restrict a velocity along a ring map and identify its values through a ring
isomorphism. Compatibility of the scalar actions and vanishing on complex
constants give a complex-linear derivation on the source ring.
-/

section

namespace CycleQ2LiteralAbelJacobiEvaluationVelocityAlgebra

variable {S C B A : Type*} [CommRing S] [CommRing C] [CommRing B] [CommRing A]
  [Algebra ℂ S] [Algebra ℂ C] [Algebra S C]
  (j : S →+* B) (s : B →+* A) (e : C ≃+* A) (d : B →+ A)
  (hcomp : ∀ x, e (algebraMap S C x) = s (j x))
  (hscalar : ∀ z, algebraMap S C (algebraMap ℂ S z) = algebraMap ℂ C z)
  (hleib : ∀ x y, d (x * y) = s x * d y + s y * d x)
  (hconst : ∀ z, d (j (algebraMap ℂ S z)) = 0)

/-- Descend a Leibniz velocity using the chosen scalar action of the source on its values. -/
def descend : Derivation ℂ S C where
  toFun x := e.symm (d (j x))
  map_add' x y := by simp
  map_smul' z x := by
    change e.symm (d (j (z • x))) = z • e.symm (d (j x))
    apply e.injective
    simp only [Algebra.smul_def, RingEquiv.apply_symm_apply, map_mul, hleib, hconst,
      mul_zero, add_zero, ← hscalar, hcomp]
  map_one_eq_zero' := by
    change e.symm (d (j 1)) = 0
    simpa only [map_one, map_zero] using congrArg e.symm (hconst 1)
  leibniz' x y := by
    change e.symm (d (j (x * y))) = x • e.symm (d (j y)) + y • e.symm (d (j x))
    apply e.injective
    simp only [Algebra.smul_def, map_add, map_mul, RingEquiv.apply_symm_apply, hleib, hcomp]

/-- Evaluation through the comparison isomorphism recovers the given velocity. -/
@[simp] theorem descend_apply (x : S) :
    e (descend j s e d hcomp hscalar hleib hconst x) = d (j x) :=
  e.apply_symm_apply _

end CycleQ2LiteralAbelJacobiEvaluationVelocityAlgebra

end

/-!
## Section rings on corresponding opens of a commutative square

An open immersion identifies sections on every open contained in its
image. A commutative square identifies the inverse image of that open
with the iterated inverse image on the other side. The resulting ring
equivalence preserves pullback from the base and restriction to subopens.
-/

noncomputable section

namespace CycleQ2LiteralAbelJacobiEvaluationVelocitySquare

open CategoryTheory AlgebraicGeometry

variable {S T Y Z : Scheme}
variable (k : S ⟶ Z) (r : Z ⟶ Y) (s : S ⟶ T) (j : T ⟶ Y)
variable (e : k ≫ r = s ≫ j)

theorem square_preimage (e : k ≫ r = s ≫ j) (W : Y.Opens) :
    k ⁻¹ᵁ r ⁻¹ᵁ W = s ⁻¹ᵁ j ⁻¹ᵁ W :=
  congrArg (fun f : S ⟶ Y => f ⁻¹ᵁ W) e

variable [IsOpenImmersion k]

def closedRestriction (e : k ≫ r = s ≫ j) (W : Y.Opens) (h : r ⁻¹ᵁ W ≤ k.opensRange) :
    Γ(Z, r ⁻¹ᵁ W) ≃+* Γ(S, s ⁻¹ᵁ j ⁻¹ᵁ W) :=
  letI := k.isIso_app (r ⁻¹ᵁ W) h
  (asIso (k.app (r ⁻¹ᵁ W)) ≪≫
    S.presheaf.mapIso (eqToIso (square_preimage k r s j e W).symm).op).commRingCatIsoToRingEquiv

theorem closedRestriction_apply (W : Y.Opens) (h : r ⁻¹ᵁ W ≤ k.opensRange)
    (a : Γ(Z, r ⁻¹ᵁ W)) :
    closedRestriction k r s j e W h a =
      k.appLE (r ⁻¹ᵁ W) (s ⁻¹ᵁ j ⁻¹ᵁ W) (square_preimage k r s j e W).ge a := rfl

private theorem appLE_of_eq {X Y : Scheme} {f g : X ⟶ Y} (he : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

theorem closedRestriction_app (W : Y.Opens) (h : r ⁻¹ᵁ W ≤ k.opensRange)
    (a : Γ(Y, W)) :
    closedRestriction k r s j e W h (r.app W a) = s.app (j ⁻¹ᵁ W) (j.app W a) := by
  rw [closedRestriction_apply]
  refine ConcreteCategory.congr_hom (f := r.app W ≫ k.appLE _ _ (square_preimage k r s j e W).ge)
    (g := j.app W ≫ s.app (j ⁻¹ᵁ W)) ?_ a
  exact (Scheme.Hom.comp_appLE k r W (s ⁻¹ᵁ j ⁻¹ᵁ W)
    (square_preimage k r s j e W).ge).symm.trans
      ((appLE_of_eq e W (s ⁻¹ᵁ j ⁻¹ᵁ W) _ le_rfl).trans
        ((s ≫ j).appLE_eq_app (U := W)))

theorem closedRestriction_restrict {W V : Y.Opens} (hWV : W ≤ V)
    (hV : r ⁻¹ᵁ V ≤ k.opensRange) (a : Γ(Z, r ⁻¹ᵁ V)) :
    closedRestriction k r s j e W ((r.preimage_mono hWV).trans hV)
        (Z.presheaf.map (homOfLE (r.preimage_mono hWV)).op a) =
      S.presheaf.map (homOfLE (s.preimage_mono (j.preimage_mono hWV))).op
        (closedRestriction k r s j e V hV a) := by
  rw [closedRestriction_apply, closedRestriction_apply]
  refine ConcreteCategory.congr_hom
    (f := Z.presheaf.map (homOfLE (r.preimage_mono hWV)).op ≫
      k.appLE _ _ (square_preimage k r s j e W).ge)
    (g := k.appLE _ _ (square_preimage k r s j e V).ge ≫
      S.presheaf.map (homOfLE (s.preimage_mono (j.preimage_mono hWV))).op) ?_ a
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem closedRestriction_symm_restrict {W V : Y.Opens} (hWV : W ≤ V)
    (hV : r ⁻¹ᵁ V ≤ k.opensRange) (b : Γ(S, s ⁻¹ᵁ j ⁻¹ᵁ V)) :
    (closedRestriction k r s j e W ((r.preimage_mono hWV).trans hV)).symm
        (S.presheaf.map (homOfLE (s.preimage_mono (j.preimage_mono hWV))).op b) =
      Z.presheaf.map (homOfLE (r.preimage_mono hWV)).op
        ((closedRestriction k r s j e V hV).symm b) := by
  apply (closedRestriction k r s j e W ((r.preimage_mono hWV).trans hV)).injective
  rw [RingEquiv.apply_symm_apply, closedRestriction_restrict k r s j e hWV hV,
    RingEquiv.apply_symm_apply]

end CycleQ2LiteralAbelJacobiEvaluationVelocitySquare

end

/-!
## The epsilon function on the first-order curve and its affine charts

The parameter epsilon of the dual-number base gives a regular function on
every open of the first-order curve. Its restriction to each tensor chart
is the image of the same parameter under the chart's coefficient map.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralAbelJacobiEvaluationVelocityEpsilon

open CategoryTheory Opposite AlgebraicGeometry
open CycleQ2GeometricAffineDifferentialSheaf CycleQ2FirstOrderCurve
  CycleQ2FirstOrderCurveCharts CycleQ2LiteralAbelJacobiMovingNormal
open scoped DualNumber

variable {K : Type} [CommRing K] {X Y : Scheme.{0}}

/-- Pull a coefficient from an affine base to a section on a source open. -/
def coefficientSection (p : X ⟶ Spec (CommRingCat.of K)) (W : X.Opens) (c : K) : Γ(X, W) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫
    X.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op) c

theorem coefficientSection_restrict (p : X ⟶ Spec (CommRingCat.of K))
    (W U : X.Opens) (h : U ≤ W) (c : K) :
    X.presheaf.map (homOfLE h).op (coefficientSection p W c) = coefficientSection p U c := by
  let a := p.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)
  change X.presheaf.map (homOfLE h).op
    (X.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op a) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  all_goals rfl

theorem coefficientSection_app (j : Y ⟶ X) (p : X ⟶ Spec (CommRingCat.of K))
    (W : X.Opens) (c : K) :
    j.app W (coefficientSection p W c) = coefficientSection (j ≫ p) (j ⁻¹ᵁ W) c := by
  let a := p.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)
  exact congrArg (fun g => g a) (j.naturality (homOfLE (show W ≤ ⊤ from le_top)).op)

theorem coefficientSection_chart {A : Type} [CommRing A] (j : Spec (CommRingCat.of A) ⟶ X)
    (p : X ⟶ Spec (CommRingCat.of K)) (f : K →+* A) (hj : j ≫ p = Spec.map (CommRingCat.ofHom f))
    (W : X.Opens) (c : K) :
    j.app W (coefficientSection p W c) =
      algebraMap A (AffineSections A (j ⁻¹ᵁ W)) (f c) := by
  rw [coefficientSection_app, hj]
  unfold coefficientSection
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  all_goals rfl

attribute [local instance] CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul

abbrev epsilonSection (t : Fin 3 → ℂ) (W : (firstOrderCurve t).Opens) : Γ(firstOrderCurve t, W) :=
  coefficientSection (firstOrderCurveToBase t) W (ε : ℂ[ε])

/-- The same epsilon generator on any two nested opens of the germ. -/
theorem epsilonSection_restrict (t : Fin 3 → ℂ) (W U : (firstOrderCurve t).Opens) (h : U ≤ W) :
    (firstOrderCurve t).presheaf.map (homOfLE h).op (epsilonSection t W) = epsilonSection t U :=
  coefficientSection_restrict (firstOrderCurveToBase t) W U h ε

private abbrev affineScalar (R : Type) [CommRing R] (U : (Spec (CommRingCat.of R)).Opens) :
    R →+* AffineSections R U :=
  algebraMap R (AffineSections R U)

private abbrev baseToChart (t : Fin 3 → ℂ) (i : Fin 4) : ℂ[ε] →+* B t i :=
  algebraMap (DualNumber ℂ) (CycleQ2FirstOrderChartReduction.FirstOrderCurveChart t i)

/-- On every subopen of any chart, pullback of the parameter function is
the restriction of the tensor algebra's actual dual-number coefficient. -/
theorem epsilonSection_chart (t : Fin 3 → ℂ) (i : Fin 4) (W : (firstOrderCurve t).Opens) :
    (firstOrderChartToCurve t i).app W (epsilonSection t W) =
      affineScalar (B t i) ((firstOrderChartToCurve t i) ⁻¹ᵁ W)
        (baseToChart t i ε) :=
  coefficientSection_chart (A := B t i) (K := ℂ[ε]) (firstOrderChartToCurve t i)
    (firstOrderCurveToBase t) (baseToChart t i) (firstOrderChartToCurve_overBase t i) W ε

end CycleQ2LiteralAbelJacobiEvaluationVelocityEpsilon
end

end

/-!
## Time velocities on opens of the first-order moving curve

Each affine time velocity defines a complex derivation on every subopen of
its projective chart. Its values belong to the structure sheaf of the given
seed curve. Restricting an open preserves the derivation and its normalization
on the actual dual-number parameter.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2LiteralAbelJacobiEvaluationVelocity

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveSeedFiber CycleQ2FirstOrderCurveCharts
  CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2LiteralAbelJacobiEvaluationAffine CycleQ2LiteralAbelJacobiEvaluationFiber
  CycleQ2LiteralAbelJacobiEvaluationGerm CycleQ2LiteralAbelJacobiEvaluationSeedForms
  CycleQ2LiteralAbelJacobiEvaluationVelocityEpsilon CycleQ2LiteralIncidenceTimeCurve
  CycleQ2GeometricAffineDifferentialSheaf CycleQ2GeometricDifferentialSheaf
  CycleQ2GeometricSectionDifferentials CycleQ2ExteriorPullComposition
  CycleQ2SeedSectionCurveRows CycleQ2SeedSectionSheafCurveBinding CycleQ2SpecializedProjectiveCurve
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame
open scoped DualNumber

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

variable (t : Fin 3 → ℂ)

abbrev GermRing (W : (firstOrderCurve t).Opens) := Γ(firstOrderCurve t, W)
abbrev SeedRing (W : (firstOrderCurve t).Opens) :=
  Γ(specializedCurve seed t, seedCurveToFirstOrderCurve t ⁻¹ᵁ W)

local instance germAlgebra (W : (firstOrderCurve t).Opens) : Algebra ℂ (GermRing t W) :=
  sectionAlgebra (firstOrderCurve t).sheaf (germCoefficient t) W

local instance seedSectionAlgebra (W : (firstOrderCurve t).Opens) : Algebra ℂ (SeedRing t W) :=
  sectionAlgebra (specializedCurve seed t).sheaf (curveCoefficient t) _

local instance reductionOn (W : (firstOrderCurve t).Opens) : Algebra (GermRing t W) (SeedRing t W) :=
  ((seedCurveToFirstOrderCurve t).app W).hom.toAlgebra

theorem reduction_compatible :
    compatible (seedCurveToFirstOrderCurve t) (curveCoefficient t) (germCoefficient t) := by
  apply compatible_over
  rw [curve_structure, germStructure, ← Category.assoc, seedCurveToFirstOrderCurve_overBase,
    Category.assoc]
  have hc : CycleQ2IncidenceFirstOrder.firstOrderClosedPoint ≫ structureDual = 𝟙 _ := by
    rw [CycleQ2IncidenceFirstOrder.firstOrderClosedPoint, structureDual, ← Spec.map_comp, ← Spec.map_id]
    rfl
  rw [hc, Category.comp_id]

variable (i : Fin 4)

local instance chartReductionModule : Module (B t i) (A t i) :=
  (CycleQ2LiteralCylinderEvaluation.reductionAlgebra t i).toModule

private theorem velocityOn_constant (v : Derivation ℂ (B t i) (A t i))
    (W : (firstOrderCurve t).Opens) (c : ℂ) :
    velocityOn v ((firstOrderChartToCurve t i) ⁻¹ᵁ W)
      ((firstOrderChartToCurve t i).app W
        (coefficientOn (firstOrderCurve t).sheaf (germCoefficient t) W c)) = 0 := by
  rw [germChart_compatible t i W c]
  exact (velocity v).d_app (X := op ((firstOrderChartToCurve t i) ⁻¹ᵁ W)) c

private theorem affine_normalized {B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B]
    [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
    (v : Derivation ℂ B A) (a : B) (hv : v a = 1) (U : (Spec (CommRingCat.of B)).Opens) :
    velocityOn v U (algebraMap B (AffineSections B U) a) = 1 := by
  have h := velocityOn_restrict v (homOfLE (show U ≤ ⊤ from le_top))
    (algebraMap B (AffineSections B ⊤) a)
  rw [velocityOn_top, hv, map_one, map_one] at h
  exact h

private theorem velocityOn_epsilon (v : Derivation ℂ (B t i) (A t i))
    (hv : v (algebraMap ℂ[ε] (B t i) ε) = 1) (W : (firstOrderCurve t).Opens) :
    velocityOn v ((firstOrderChartToCurve t i) ⁻¹ᵁ W)
      ((firstOrderChartToCurve t i).app W (epsilonSection t W)) = 1 := by
  exact (congrArg (velocityOn v ((firstOrderChartToCurve t i) ⁻¹ᵁ W))
    (epsilonSection_chart t i W)).trans (affine_normalized v _ hv _)

private theorem withinChart {W : (firstOrderCurve t).Opens} (hW : W ≤ firstOrderCurveCoordinateOpen t i) :
    seedCurveToFirstOrderCurve t ⁻¹ᵁ W ≤ (seedChart t i).opensRange :=
  ((seedCurveToFirstOrderCurve t).preimage_mono hW).trans
    ((germ_preimage_coordinate t i).trans (seedChart_opensRange t i).symm).le

abbrev closedRestriction (W : (firstOrderCurve t).Opens) (hW : W ≤ firstOrderCurveCoordinateOpen t i) :=
  CycleQ2LiteralAbelJacobiEvaluationVelocitySquare.closedRestriction
    (seedChart t i) (seedCurveToFirstOrderCurve t) (reduction (B t i) (A t i))
    (firstOrderChartToCurve t i) (seedChart_to_germ t i) W (withinChart t i hW)

variable (v : Derivation ℂ (B t i) (A t i))

/-- The chart velocity acts on actual sections of the projective thickening
and takes values in actual sections of its seed. -/
def onOpen (W : (firstOrderCurve t).Opens) (hW : W ≤ firstOrderCurveCoordinateOpen t i) :
    Derivation ℂ (GermRing t W) (SeedRing t W) := by
  let j := firstOrderChartToCurve t i
  let s := reduction (B t i) (A t i)
  let d : Γ(Spec (CommRingCat.of (B t i)), j ⁻¹ᵁ W) →+
      Γ(Spec (CommRingCat.of (A t i)), s ⁻¹ᵁ j ⁻¹ᵁ W) := (velocity v).d (X := op (j ⁻¹ᵁ W))
  refine CycleQ2LiteralAbelJacobiEvaluationVelocityAlgebra.descend (j.app W).hom
    (s.app (j ⁻¹ᵁ W)).hom (closedRestriction t i W hW) d ?_ ?_ ?_ ?_
  · exact CycleQ2LiteralAbelJacobiEvaluationVelocitySquare.closedRestriction_app _ _ _ _ _ W _
  · exact reduction_compatible t W
  · intro x y
    exact (velocity v).d_mul x y
  · exact velocityOn_constant t i v W

theorem closedRestriction_onOpen (W : (firstOrderCurve t).Opens) (hW : W ≤ firstOrderCurveCoordinateOpen t i)
    (x : GermRing t W) :
    closedRestriction t i W hW (onOpen t i v W hW x) =
      velocityOn v ((firstOrderChartToCurve t i) ⁻¹ᵁ W) ((firstOrderChartToCurve t i).app W x) :=
  (closedRestriction t i W hW).apply_symm_apply _

theorem chartPreimage (W : (firstOrderCurve t).Opens) :
    (seedChart t i) ⁻¹ᵁ (seedCurveToFirstOrderCurve t) ⁻¹ᵁ W =
      (reduction (B t i) (A t i)) ⁻¹ᵁ (firstOrderChartToCurve t i) ⁻¹ᵁ W :=
  CycleQ2LiteralAbelJacobiEvaluationVelocitySquare.square_preimage _ _ _ _ (seedChart_to_germ t i) W

theorem seedChart_app_onOpen (W : (firstOrderCurve t).Opens) (hW : W ≤ firstOrderCurveCoordinateOpen t i)
    (x : GermRing t W) :
    (seedChart t i).app ((seedCurveToFirstOrderCurve t) ⁻¹ᵁ W) (onOpen t i v W hW x) =
      (Spec (CommRingCat.of (A t i))).presheaf.map (eqToHom (chartPreimage t i W)).op
        (velocityOn v ((firstOrderChartToCurve t i) ⁻¹ᵁ W) ((firstOrderChartToCurve t i).app W x)) := by
  let f := (Spec (CommRingCat.of (A t i))).presheaf.mapIso (eqToIso (chartPreimage t i W).symm).op
  have ha : f.hom ((seedChart t i).app _ (onOpen t i v W hW x)) = _ :=
    closedRestriction_onOpen t i v W hW x
  rw [← ha]
  exact (Iso.hom_inv_id_apply f _).symm

theorem onOpen_restrict {W V : (firstOrderCurve t).Opens} (hWV : W ≤ V)
    (hV : V ≤ firstOrderCurveCoordinateOpen t i) (x : GermRing t V) :
    onOpen t i v W (hWV.trans hV) ((firstOrderCurve t).presheaf.map (homOfLE hWV).op x) =
      (specializedCurve seed t).presheaf.map
        ((Opens.map (seedCurveToFirstOrderCurve t).base).map (homOfLE hWV)).op (onOpen t i v V hV x) := by
  apply (closedRestriction t i W (hWV.trans hV)).injective
  have hr := CycleQ2LiteralAbelJacobiEvaluationVelocitySquare.closedRestriction_restrict
    (seedChart t i) (seedCurveToFirstOrderCurve t) (reduction (B t i) (A t i))
    (firstOrderChartToCurve t i) (seedChart_to_germ t i) hWV (withinChart t i hV) (onOpen t i v V hV x)
  let j := firstOrderChartToCurve t i
  let s := reduction (B t i) (A t i)
  have hx : j.app W ((firstOrderCurve t).presheaf.map (homOfLE hWV).op x) =
      (Spec (CommRingCat.of (B t i))).presheaf.map
        ((Opens.map j.base).map (homOfLE hWV)).op (j.app V x) :=
    ConcreteCategory.congr_hom (j.naturality (homOfLE hWV).op) x
  refine (closedRestriction_onOpen t i v W _ _).trans
    (((congrArg (velocityOn v (j ⁻¹ᵁ W)) hx).trans
      (velocityOn_restrict v ((Opens.map j.base).map (homOfLE hWV)) (j.app V x))).trans ?_)
  exact (congrArg ((Spec (CommRingCat.of (A t i))).presheaf.map
    (homOfLE (s.preimage_mono (j.preimage_mono hWV))).op)
    (closedRestriction_onOpen t i v V hV x).symm).trans hr.symm

theorem onOpen_epsilon (hv : v (algebraMap ℂ[ε] (B t i) ε) = 1)
    (W : (firstOrderCurve t).Opens) (hW : W ≤ firstOrderCurveCoordinateOpen t i) :
    onOpen t i v W hW (epsilonSection t W) = 1 := by
  apply (closedRestriction t i W hW).injective
  rw [closedRestriction_onOpen, map_one]
  exact velocityOn_epsilon t i v hv W

end CycleQ2LiteralAbelJacobiEvaluationVelocity

namespace CycleQ2LiteralAbelJacobiEvaluationFiberVelocity
open AlgebraicGeometry CycleQ2FirstOrderCurve CycleQ2LiteralAbelJacobiEvaluationVelocity
attribute [local instance] germAlgebra seedSectionAlgebra reductionOn
variable (t : Fin 3 → ℂ) (W : (firstOrderCurve t).Opens)
local instance sectionTower : IsScalarTower ℂ (GermRing t W) (SeedRing t W) :=
  IsScalarTower.of_algebraMap_eq (R := ℂ) (S := GermRing t W) (A := SeedRing t W)
    fun c => (reduction_compatible t W c).symm

end CycleQ2LiteralAbelJacobiEvaluationFiberVelocity
end

end

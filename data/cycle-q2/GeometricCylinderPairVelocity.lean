import Proposal.GeometricLiteralCylinderEvaluation
import Proposal.GeometricLiteralThreefoldLiftTransition
import Mathlib.RingTheory.Etale.Kaehler

/-! The native fixed, first-order and closed pair rings with their reduction
and localized velocity. These constructions precede taking projective sections. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2LiteralAbelJacobiQPairCharts
open MvPolynomial CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition
attribute [local instance] sourceFixedAlgebra sourceFixedTower

section Pair
variable (i : Fin 4) (k : Fin 3) {S : Type} [CommRing S] [Algebra ℂ S] (f : T i →ₐ[ℂ] S)

abbrev ratio := CycleQ2LiteralThreefoldChartLift.q i (X (some k))
abbrev PairRing := Localization.Away (f (ratio i k))

private abbrev localMap : T i →ₐ[ℂ] PairRing i k f := (IsScalarTower.toAlgHom ℂ S _).comp f

/-- The affine map from the native pair ring, with the exact original denominator. -/
def pairMap : FixedOverlap i k →ₐ[ℂ] PairRing i k f :=
  overlapLift i k (localMap i k f) (IsLocalization.Away.algebraMap_isUnit (f (ratio i k)))

@[simp] theorem pairMap_source (a : T i) :
    pairMap i k f (sourceMap i k a) = algebraMap S (PairRing i k f) (f a) :=
  overlapLift_source i k (localMap i k f) _ a

end Pair

open CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower

variable (t : Fin 3 → ℂ) (i : Fin 4) (k : Fin 3)
abbrev movingMap : T i →ₐ[ℂ] B t i := IsScalarTower.toAlgHom ℂ _ _
abbrev BPair := PairRing i k (movingMap t i)
abbrev APair := PairRing i k (toCurve t i)

end CycleQ2LiteralAbelJacobiQPairCharts

namespace CycleQ2LiteralAbelJacobiQPairReduction

open CategoryTheory AlgebraicGeometry CycleQ2LiteralAbelJacobiQPairCharts CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2ExteriorSectionNaturality

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower familyReductionTower
  sourceFixedAlgebra sourceFixedTower sourceFixedLocalization

variable (t : Fin 3 → ℂ) (i : Fin 4) (k : Fin 3)

private abbrev beforeLocalization : B t i →ₐ[ℂ] APair t i k :=
  (IsScalarTower.toAlgHom ℂ (A t i) (APair t i k)).comp (IsScalarTower.toAlgHom ℂ (B t i) (A t i))

private theorem reduction_on_fixed (x : T i) : toClosed t i (movingMap t i x) = toCurve t i x :=
  (IsScalarTower.algebraMap_apply (T i) (B t i) (A t i) x).symm

private theorem reducedDenominator_unit :
    IsUnit (beforeLocalization t i k (movingMap t i (ratio i k))) := by
  change IsUnit (algebraMap (A t i) (APair t i k) (toClosed t i (movingMap t i (ratio i k))))
  rw [reduction_on_fixed]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- Reduction modulo the original dual-number parameter on the full pair. -/
def reduce : BPair t i k →ₐ[ℂ] APair t i k :=
  IsLocalization.Away.liftAlgHom (movingMap t i (ratio i k))
    (f := beforeLocalization t i k) (reducedDenominator_unit t i k)

@[simp] theorem reduce_localize (b : B t i) :
    reduce t i k (algebraMap (B t i) (BPair t i k) b) =
      algebraMap (A t i) (APair t i k) (toClosed t i b) :=
  IsLocalization.Away.lift_eq (S := BPair t i k) (g := (beforeLocalization t i k).toRingHom) _ (reducedDenominator_unit t i k) b

/-- Both routes from the threefold overlap agree on its full ring, including the inverse ratio. -/
theorem reduce_pairMap :
    (reduce t i k).comp (pairMap i k (movingMap t i)) = pairMap i k (toCurve t i) := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (ratio i k))
  apply RingHom.ext
  intro x
  change reduce t i k (pairMap i k (movingMap t i) (sourceMap i k x)) =
    pairMap i k (toCurve t i) (sourceMap i k x)
  rw [pairMap_source, pairMap_source, reduce_localize, reduction_on_fixed]

end CycleQ2LiteralAbelJacobiQPairReduction

namespace CycleQ2LiteralThreefoldMixedChartChange
variable {R U C : Type} [CommRing R] [CommRing U] [CommRing C]
  [Algebra ℂ R] [Algebra ℂ U] [Algebra ℂ C] [Algebra R U] [Algebra R C] [Algebra U C]
  [IsScalarTower ℂ R U] [IsScalarTower ℂ R C] [IsScalarTower ℂ U C] [IsScalarTower R U C]

/-- Scalar-valued derivations with values on any further curve ring extend
uniquely across a localization of the ambient coordinate ring. -/
theorem existsUnique_localized_vector (m : Submonoid R) [IsLocalization m U] (v : Derivation ℂ R C) :
    ∃! u : Derivation ℂ U C, u.compAlgebraMap R = v := by
  let := Algebra.FormallyEtale.of_isLocalization (Rₘ := U) m
  let l := (v.liftKaehlerDifferential.liftBaseChange U).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ R U).symm.toLinearMap
  let u := l.compDer (KaehlerDifferential.D ℂ U)
  have hu : u.compAlgebraMap R = v := by
    ext r
    change v.liftKaehlerDifferential.liftBaseChange U
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ R U).symm
        (KaehlerDifferential.D ℂ U (algebraMap R U r))) = v r
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  refine ⟨u, hu, fun u' hu' => ?_⟩
  have he : u'.liftKaehlerDifferential = u.liftKaehlerDifferential := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_map_derivation_of_isLocalization ℂ R U m)
    intro r
    change u'.liftKaehlerDifferential (KaehlerDifferential.map ℂ ℂ R U (KaehlerDifferential.D ℂ R r)) =
      u.liftKaehlerDifferential (KaehlerDifferential.map ℂ ℂ R U (KaehlerDifferential.D ℂ R r))
    rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact congrArg (fun d : Derivation ℂ R C => d r) (hu'.trans hu.symm)
  exact (KaehlerDifferential.linearMapEquivDerivation ℂ U (M := C)).symm.injective he

end CycleQ2LiteralThreefoldMixedChartChange

namespace CycleQ2LiteralThreefoldPairMotion
open MvPolynomial CycleQ2LiteralAbelJacobiQPairCharts CycleQ2LiteralAbelJacobiQPairReduction
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldMixedChartChange

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower familyReductionTower

attribute [local instance 2000] Algebra.toSMul Algebra.toModule

variable (t : Fin 3 → ℂ) (i : Fin 4) (k : Fin 3)

private abbrev b := B t i
private abbrev a := A t i
private abbrev u := FixedOverlap i k
private abbrev bp := BPair t i k
private abbrev ap := APair t i k
private abbrev locA := IsScalarTower.toAlgHom ℂ (a t i) (ap t i k)
private abbrev locB := IsScalarTower.toAlgHom ℂ (b t i) (bp t i k)
private abbrev closedPoint := pairMap i k (toCurve t i)
private abbrev thickPoint := pairMap i k (movingMap t i)

local instance reductionPairAlgebra : Algebra (bp t i k) (ap t i k) := (reduce t i k).toRingHom.toAlgebra
local instance reductionPairTower : IsScalarTower ℂ (bp t i k) (ap t i k) := IsScalarTower.of_algHom (reduce t i k)
private abbrev baseReduction := (locA t i k).comp (IsScalarTower.toAlgHom ℂ (b t i) (a t i))
local instance baseAlgebra : Algebra (b t i) (ap t i k) := (baseReduction t i k).toRingHom.toAlgebra
local instance baseTower : IsScalarTower ℂ (b t i) (ap t i k) := IsScalarTower.of_algHom (baseReduction t i k)
local instance baseATower : IsScalarTower (b t i) (a t i) (ap t i k) := IsScalarTower.of_algebraMap_eq' rfl
local instance baseBTower : IsScalarTower (b t i) (bp t i k) (ap t i k) :=
  IsScalarTower.of_algebraMap_eq fun r => (reduce_localize t i k r).symm

local instance ambientThickAlgebra : Algebra (u i k) (bp t i k) := (thickPoint t i k).toRingHom.toAlgebra
local instance ambientThickTower : IsScalarTower ℂ (u i k) (bp t i k) := IsScalarTower.of_algHom (thickPoint t i k)
local instance ambientClosedAlgebra : Algebra (u i k) (ap t i k) := (closedPoint t i k).toRingHom.toAlgebra
local instance ambientClosedTower : IsScalarTower ℂ (u i k) (ap t i k) := IsScalarTower.of_algHom (closedPoint t i k)
local instance ambientPairTower : IsScalarTower (u i k) (bp t i k) (ap t i k) :=
  IsScalarTower.of_algebraMap_eq fun r => (AlgHom.congr_fun (reduce_pairMap t i k) r).symm

private def localizedValues (v : Derivation ℂ (b t i) (a t i)) : Derivation ℂ (b t i) (ap t i k) :=
  ((Algebra.linearMap (a t i) (ap t i k)).restrictScalars (b t i)).compDer v

/-- The affine velocity has a unique extension to the actual moving pair. -/
theorem existsUnique_pair_velocity (v : Derivation ℂ (b t i) (a t i)) :
    ∃! w : Derivation ℂ (bp t i k) (ap t i k), ∀ r : b t i, w (locB t i k r) = locA t i k (v r) := by
  obtain ⟨w,hw,uniq⟩ := existsUnique_localized_vector (U := bp t i k)
    (Submonoid.powers (movingMap t i (ratio i k))) (localizedValues t i k v)
  refine ⟨w,fun r => congrArg (fun d : Derivation ℂ (b t i) (ap t i k) => d r) hw,fun z hz => uniq z ?_⟩
  ext r
  exact hz r

/-- The induced ambient vector on the pair recovers the original normal on
all functions of the source chart, including the transverse cubic. -/
theorem pair_velocity_source (v : Derivation ℂ (b t i) (a t i))
    (w : Derivation ℂ (bp t i k) (ap t i k))
    (hw : ∀ r : b t i, w (locB t i k r) = locA t i k (v r)) (r : T i) :
    (w.compAlgebraMap (u i k)) (sourceMap i k r) = locA t i k (v (toFamily t i r)) := by
  change w (pairMap i k (movingMap t i) (sourceMap i k r)) = _
  rw [pairMap_source]
  exact hw _

end CycleQ2LiteralThreefoldPairMotion
end
#print axioms CycleQ2LiteralThreefoldPairMotion.existsUnique_pair_velocity
#print axioms CycleQ2LiteralThreefoldPairMotion.pair_velocity_source

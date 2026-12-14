import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
import Mathlib.RingTheory.Kaehler.TensorProduct
import Proposal.GeometricExteriorInterior
import Proposal.GeometricContractionAlong
import Proposal.GeometricUniversalWeightedDeRham
import Proposal.GeometricMarkedTimeEdge
import Proposal.GeometricMarkedPairVelocity
import Proposal.GeometricMarkedSeedCover
import Proposal.GeometricMarkedSeedTest

/-!
# The signed coefficient cochain of the marked graph

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-! The ambient coefficient of a two-form and its projection to the curve
differential. Prepared for fqlx with OpenAI ChatGPT assistance. -/
noncomputable section
namespace CycleQ2MarkedGysinNumerator.ProjectiveEdge
open Module KaehlerDifferential
open CycleQ2LiteralThreefoldResidueContraction (interior interior_wedge)
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_wedge)
open CycleQ2LiteralAbelJacobiContraction (contractRestrict contractRestrict_wedge)
open CycleQ2WeightedCoordinateExterior (Form)
open scoped TensorProduct

section Normal
variable {R C : Type} [CommRing R] [CommRing C] [Algebra ℂ R] [Algebra ℂ C]
    [Algebra R C] [IsScalarTower ℂ R C]

abbrev Ambient (R C : Type) [CommRing R] [CommRing C] [Algebra ℂ R] [Algebra R C] :=
  C ⊗[R] Ω[R⁄ℂ]

/-- Keep ambient covectors after restricting scalars to the curve. -/
def alongCurve : Ω[R⁄ℂ] →ₛₗ[algebraMap R C] Ambient R C where
  toFun x := 1 ⊗ₜ[R] x
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' r x := by
    change 1 ⊗ₜ[R] (r • x) = (algebraMap R C r) • (1 ⊗ₜ[R] x)
    rw [TensorProduct.tmul_smul]
    exact (IsScalarTower.algebraMap_smul C r _).symm

def ambientVelocity (v : Derivation ℂ R C) : Ambient R C →ₗ[C] C :=
  v.liftKaehlerDifferential.liftBaseChange C

def toCurveForm : Ambient R C →ₗ[C] Ω[C⁄ℂ] :=
  (KaehlerDifferential.map ℂ ℂ R C).liftBaseChange C

theorem velocity_d (v : Derivation ℂ R C) (f : R) :
    ambientVelocity v (alongCurve (C := C) (D ℂ R f)) = v f := by
  change v.liftKaehlerDifferential.liftBaseChange C (1 ⊗ₜ[R] D ℂ R f) = _
  rw [LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D]

def curveCoefficient (v : Derivation ℂ R C) (ω : Form ℂ R 2) : Ambient R C :=
  exteriorPower.oneEquiv C _ (interior 1 (ambientVelocity v)
    (exteriorMap (algebraMap R C) alongCurve 2 ω))

theorem coefficient_projects (v : Derivation ℂ R C) (ω : Form ℂ R 2) :
    toCurveForm (curveCoefficient v ω) = contractRestrict v ω := by
  have h : ω ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R 2)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [curveCoefficient,exteriorMap_wedge,interior_wedge,Fin.sum_univ_two]
    rw [show a = ![a 0, a 1] from (List.ofFn_inj.mp (by simp [List.ofFn_succ]))]
    rw [contractRestrict_wedge]
    simp [ambientVelocity,alongCurve,toCurveForm,exteriorPower.oneEquiv_ιMulti,
      Fin.removeNth_apply,Fin.tail,sub_eq_add_neg]
  | zero => simp [curveCoefficient]
  | add x y _ _ hx hy =>
    change toCurveForm _ = _ at hx hy ⊢
    simpa [curveCoefficient, map_add] using congrArg₂ (· + ·) hx hy
  | smul a x _ hx =>
    unfold curveCoefficient
    rw [map_smulₛₗ,map_smul,map_smul,map_smul,map_smul,IsScalarTower.algebraMap_smul]
    exact congrArg (a • ·) hx

end Normal
end CycleQ2MarkedGysinNumerator.ProjectiveEdge
end

/-! The ordinary curve coefficient of the actual moving sextic edge,
after evaluation in the marked dual-number overlap.
-/
noncomputable section
namespace CycleQ2MarkedGysinNumerator.ProjectiveEdge

open Module KaehlerDifferential
open CycleQ2LiteralAbelJacobiContraction (contractRestrict)
open scoped TensorProduct DualNumber

open CycleQ2LiteralAbelJacobiMovingNormal (A B)
open CycleQ2LiteralAbelJacobiQPairCharts (BPair APair pairMap movingMap)
open CycleQ2LiteralAbelJacobiQPairReduction (reduce)
open CycleQ2LiteralThreefoldTestEdges (nativeEdge nativeEdge_restrict)
open CycleQ2LiteralThreefoldResidueCoordinates
open CycleQ2LiteralThreefoldPairMotion
open CycleQ2LiteralCylinderEvaluation
open CycleQ2LiteralAbelJacobiQNativeSeedEvaluation (pairVelocity)
open CycleQ2CurveCylinderPullback (pullTwo contract_pullTwo)
open CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
open CycleQ2GeometricSurfaceFirstOrder (dualMap)

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower CycleQ2LiteralAbelJacobiContraction.fixedAlgebra
  CycleQ2LiteralAbelJacobiContraction.fixedTower reductionAlgebra fixedCurveTower familyReductionTower
  reductionPairAlgebra reductionPairTower baseAlgebra baseTower baseATower baseBTower
  ambientThickAlgebra ambientThickTower ambientClosedAlgebra ambientClosedTower ambientPairTower
attribute [local instance 2000] Algebra.toSMul Algebra.toModule

def specializeDual {U E : Type} [CommRing U] [CommRing E] [Algebra ℂ U] [Algebra ℂ E]
    (f : U →ₐ[ℂ] E) (e : E) (he : e * e = 0) : DualNumber U →ₐ[ℂ] E :=
  DualNumber.lift ⟨(f,e),he,fun _ => Commute.all _ _⟩

variable (t : Fin 3 → ℂ) (i : Fin 4) (k : Fin 3)

abbrev eB := algebraMap ℂ[ε] (B t i) ε
theorem eB_square : eB t i * eB t i = 0 := by
  rw [eB,← map_mul,DualNumber.eps_mul_eps,map_zero]
abbrev Pair := FixedOverlap i k
abbrev DualPair := DualNumber (Pair i k)
abbrev thickPoint := pairMap i k (movingMap t i)
abbrev epsPair := algebraMap (B t i) (BPair t i k) (eB t i)
theorem epsPair_square : epsPair t i k * epsPair t i k = 0 := by
  rw [epsPair,←map_mul,eB_square,map_zero]
def thickEvaluation := specializeDual (thickPoint t i k) (epsPair t i k) (epsPair_square t i k)

local instance thickAlgebra : Algebra (DualPair i k) (BPair t i k) :=
  (thickEvaluation t i k).toRingHom.toAlgebra
local instance thickTower : IsScalarTower ℂ (DualPair i k) (BPair t i k) :=
  IsScalarTower.of_algHom (thickEvaluation t i k)
local instance curveAlgebra : Algebra (DualPair i k) (APair t i k) :=
  ((reduce t i k).comp (thickEvaluation t i k)).toRingHom.toAlgebra
local instance curveTower : IsScalarTower ℂ (DualPair i k) (APair t i k) :=
  IsScalarTower.of_algHom ((reduce t i k).comp (thickEvaluation t i k))
local instance reductionTower : IsScalarTower (DualPair i k) (BPair t i k) (APair t i k) :=
  IsScalarTower.of_algebraMap_eq' rfl
local instance fixedThick : IsScalarTower (Pair i k) (DualPair i k) (BPair t i k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change thickPoint t i k x = thickEvaluation t i k (TrivSqZeroExt.inl x)
    rw [thickEvaluation,specializeDual,DualNumber.lift_apply_inl]
local instance fixedCurve : IsScalarTower (Pair i k) (DualPair i k) (APair t i k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply (Pair i k) (BPair t i k) (APair t i k),
      IsScalarTower.algebraMap_apply (DualPair i k) (BPair t i k) (APair t i k),
      ← IsScalarTower.algebraMap_apply (Pair i k) (DualPair i k) (BPair t i k)]

abbrev testEdge := pullTwo (Pair i k) (DualPair i k) (nativeEdge i k)
abbrev velocity (ht : AlgebraicIndependent ℚ t) :=
  (pairVelocity t ht i k).compAlgebraMap (DualPair i k)

def nativeCoefficient (ht : AlgebraicIndependent ℚ t) := curveCoefficient (velocity t i k ht) (testEdge i k)

theorem edge_coefficient (ht : AlgebraicIndependent ℚ t) :
    toCurveForm (nativeCoefficient t i k ht) =
      contractRestrict ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k)) (nativeEdge i k) := by
  refine (coefficient_projects _ _).trans ((contract_pullTwo _ _).trans ?_)
  apply congrArg (fun v => contractRestrict v (nativeEdge i k))
  ext x
  change pairVelocity t ht i k (algebraMap (DualPair i k) (BPair t i k) (algebraMap (Pair i k) (DualPair i k) x)) =
    pairVelocity t ht i k (algebraMap (Pair i k) (BPair t i k) x)
  rw [← IsScalarTower.algebraMap_apply]

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- Extend the original scalar map on both coordinates of a dual number. -/
def timeScalar : ℂ[ε] →ₐ[ℂ] DualNumber A where
  toRingHom := dualMap (algebraMap ℂ A)
  commutes' r := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact map_zero (algebraMap ℂ A)

abbrev overlapTimeScalar := timeScalar (Pair i k)

abbrev fixedToDual := IsScalarTower.toAlgHom ℂ (Pair i k) (DualPair i k)

/-- The edge on the incidence base relative to sextic coefficients pulls
directly to the two-form used on the first-order ambient overlap. -/
theorem sexticEdge_dualPair :
    timeForms (overlapTimeScalar i k) i k (fixedToDual i k) 2 (sexticEdge i k) = testEdge i k :=
  (sexticEdge_time (overlapTimeScalar i k) i k (fixedToDual i k)).trans
    ((nativeEdge_restrict i k (fixedToDual i k)).symm.trans
      (DFunLike.congr_fun (CycleQ2LiteralThreefoldPairMotion.exterior_pullTwo
        (R := Pair i k) (S := DualPair i k)) (nativeEdge i k)))

/-- Mixed curve coefficient obtained directly on the moving time overlap. -/
def movingCoefficient (ht : AlgebraicIndependent ℚ t) :=
  curveCoefficient (velocity t i k ht)
    (timeForms (overlapTimeScalar i k) i k (fixedToDual i k) 2 (sexticEdge i k))

theorem movingCoefficient_eq (ht : AlgebraicIndependent ℚ t) :
    movingCoefficient t i k ht = nativeCoefficient t i k ht :=
  congrArg (curveCoefficient (velocity t i k ht)) (sexticEdge_dualPair i k)

/-- The marked graph coefficient projected to ordinary curve differentials. -/
abbrev projectedMovingCoefficient (ht : AlgebraicIndependent ℚ t) :=
  toCurveForm (movingCoefficient t i k ht)

theorem projectedMovingCoefficient_eq (ht : AlgebraicIndependent ℚ t) :
    projectedMovingCoefficient t i k ht =
      contractRestrict ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k)) (nativeEdge i k) :=
  (congrArg (toCurveForm (R := DualPair i k) (C := APair t i k)) (movingCoefficient_eq t i k ht)).trans (edge_coefficient t i k ht)

end CycleQ2MarkedGysinNumerator.ProjectiveEdge
end

/-! The signed cochain of the actual marked graph coefficients on its twelve
projective vertex opens. Prepared for fqlx with OpenAI ChatGPT assistance. -/
noncomputable section
namespace CycleQ2MarkedGysinNumerator.ProjectiveEdge
open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralThreefoldVertexMotion
open CycleQ2LiteralThreefoldCurveEvaluationRefinement CycleQ2LiteralThreefoldSurfaceTestLifts
open CycleQ2LiteralAbelJacobiQNativeSeedEvaluation CycleQ2LiteralAbelJacobiQPairSeedSections
open CycleQ2LiteralAbelJacobiEvaluationChart CycleQ2LiteralAbelJacobiEvaluationFiber
open CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
open CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiQPullback
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2LiteralMovingResidueCurve CycleQ2LiteralMovingResidueAdjunction.AffineFrame
open CycleQ2LiteralProjectiveIntersections CycleQ2LiteralNativeGaugeSections
open CycleQ2FiniteInjectiveCech CycleQ2GeometricSheafLocalIso
open CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralAbelJacobiQPairCharts
open CycleQ2LiteralAbelJacobiQEvaluatedCocycle
variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

theorem over_chart (u v : Vertex) (W : (Curve t).Opens) (hu : W ≤ vertexOpen t u)
    (hv : W ≤ vertexOpen t v) :
    W ≤ (seedToTime t V hV ≫ toThreefold V t) ⁻¹ᵁ (fixedOpen (chartIndex u) ⊓ fixedOpen (chartIndex v)) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (hu.trans (vertex_le_test t V hV u)) (hv.trans (vertex_le_test t V hV v))

theorem on_chart (u : Vertex) (W : (Curve t).Opens) (hu : W ≤ vertexOpen t u) :
    W ≤ (seedChart t (chartIndex u)).opensRange :=
  hu.trans ((vertexWithin t u).trans (seedChart_opensRange t (chartIndex u)).ge)

variable (ht : AlgebraicIndependent ℚ t)
def coefficientOn (u v : Vertex) (h : chartIndex u < chartIndex v) (W : (Curve t).Opens)
    (hu : W ≤ vertexOpen t u) (hv : W ≤ vertexOpen t v) :=
  let i := chartIndex u
  let j := chartIndex v
  let U := fixedOpen i ⊓ fixedOpen j
  let k := slot i j h
  seedOne t i k W (withinNativePair t i V hV j h U inf_le_right W
    (over_chart t V hV u v W hu hv) (on_chart t u W hu))
    (projectedMovingCoefficient t i k ht)

theorem on_increasing_edge (u v : Vertex) (h : chartIndex u < chartIndex v) (W : (Curve t).Opens)
    (hu : W ≤ vertexOpen t u) (hv : W ≤ vertexOpen t v) :
    edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) u v W hu hv =
      coefficientOn t V hV ht u v h W hu hv := by
  let i := chartIndex u
  let j := chartIndex v
  let k := slot i j h
  let U := fixedOpen i ⊓ fixedOpen j
  let hW := over_chart t V hV u v W hu hv
  let hY := on_chart t u W hu
  unfold coefficientOn
  exact (nativeTest_edge t V hV ht u v W hu hv).trans
    ((evaluatedTest_native t ht i V hV j h U inf_le_left inf_le_right W hW hY).trans
      (congrArg (seedOne t i k W (withinNativePair t i V hV j h U inf_le_right W hW hY))
        (projectedMovingCoefficient_eq t i k ht).symm))

/-- The ordinary curve coefficient of the marked numerators, with signs on
reversed pairs of the twelve projective vertex opens. -/
def numeratorCochain : One (curveForms t) (vertexOpen t) := fun u v =>
  let W := vertexOpen t u ⊓ vertexOpen t v
  if h : chartIndex u < chartIndex v then coefficientOn t V hV ht u v h W inf_le_left inf_le_right
  else if h : chartIndex v < chartIndex u then -coefficientOn t V hV ht v u h W inf_le_right inf_le_left
  else 0

theorem numerator_cochain_eq : numeratorCochain t V hV ht = nativeTest t V hV ht := by
  funext u v
  let W := vertexOpen t u ⊓ vertexOpen t v
  let F := curveForms t
  let U := vertexOpen t
  let c := nativeTest t V hV ht
  have hu : W ≤ U u := inf_le_left
  have hv : W ≤ U v := inf_le_right
  have he : edgeValue F U c u v W hu hv = c u v := res_self F W _
  change _ = c u v
  rw [← he]
  dsimp only [numeratorCochain]
  by_cases h : chartIndex u < chartIndex v
  · exact (dif_pos h).trans (on_increasing_edge t V hV ht u v h W hu hv).symm
  · refine (dif_neg h).trans ?_
    by_cases h' : chartIndex v < chartIndex u
    · refine (dif_pos h').trans ?_
      have hz := oneCocycle_diagonal c (nativeTest_closed t V hV ht) u W hu
      have hs := nativeTest_closed t V hV ht u v u W hu hv hu
      change edgeValue F U c u u W hu hu = edgeValue F U c u v W hu hv + edgeValue F U c v u W hv hu at hs
      change edgeValue F U c u u W hu hu = 0 at hz
      exact (congrArg Neg.neg (on_increasing_edge t V hV ht v u h' W hv hu).symm).trans
        (eq_neg_of_add_eq_zero_left (hs.symm.trans hz)).symm
    · refine (dif_neg h').trans (Eq.trans ?_ (nativeTest_edge t V hV ht u v W hu hv).symm)
      have diagonal (a b : Fin 4) (e : a = b) (ha : W ≤ testCover t V hV a) (hb : W ≤ testCover t V hV b) :
          0 = edgeValue F (testCover t V hV) (evaluatedTest t ht V hV) a b W ha hb := by
        subst b
        exact (oneCocycle_diagonal (evaluatedTest t ht V hV) (evaluatedTest_closed t ht V hV) a W ha).symm
      exact diagonal _ _ (le_antisymm (le_of_not_gt h') (le_of_not_gt h)) _ _

end CycleQ2MarkedGysinNumerator.ProjectiveEdge
end

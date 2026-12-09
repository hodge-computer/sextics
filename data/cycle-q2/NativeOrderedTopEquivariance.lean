import Proposal.NativeConormalEquivariance
import Proposal.NativeConormalCechInjection
import Proposal.NativeOrderedTopComparison
import Proposal.NativeSixTwistPairingEquivariance

/-!
# The actual conormal comparison intertwines the original top-quotient action

The top cochain comparison is evaluation on the original ordered full
overlap. Its restriction square is the actual twist restriction square.
Together with naturality of delta2 this gives an injective equivariant map
from the original one-form H² to the original negative-sixth top quotient.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeOrderedTopEquivariance

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeTwistAnchor (torus torus_le)
open CycleQ2NativeConormalCech
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2NativeOrderedTopComparison
open CycleQ2NativeTwistCechAction (twistCochain twistChain tupleSet tupleSet_first transported_restrict)
open CycleQ2NativeSixTwistPairingEquivariance (negativeLinear negativeQuotientPull negativeQuotientPull_mk)
open CycleQ2NativeConormalEquivariance (oneChain delta2_equivariant)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)

omit [CharZero K] in
/-- The full ordered top evaluation commutes with the original negative-sixth action. -/
theorem topEvaluation_twist (c : moduleCochains φ (twist φ (-6)) 3) :
    topEvaluation φ (-6) (twistCochain φ z hz (-6) 3 c) =
      negativeLinear φ z hz (topEvaluation φ (-6) c) := by
  let α : Fin 4 → Fin 4 := ![0,1,2,3]
  have ht := transported_restrict φ z hz (-6) (tupleSet α) Finset.univ
    (Finset.subset_univ _) (α 0) 0 (tupleSet_first α) (Finset.mem_univ 0)
    (opensInter (coordinateOpen φ) α) (torus φ)
    (CycleQ2NativeTwistCechAction.tupleOpen_eq_face φ α) rfl
    (show torus φ ≤ opensInter (coordinateOpen φ) α from
      le_iInf fun j => torus_le φ (α j)) (c α)
  exact ht.trans (CycleQ2NativeSixTwistAction.twistPull_neg_six φ z hz
    Finset.univ 0 (Finset.mem_univ 0) _)

omit [CharZero K] in
/-- The comparison on actual H³ has the same action as the original four-face quotient. -/
theorem topCohomology_equivariant (x : (negativeComplex φ).H 3) :
    topCohomology φ h (-6) ((twistChain φ z hz (-6)).mapH 3 x) =
      negativeQuotientPull φ z hz h (topCohomology φ h (-6) x) := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : (negativeComplex φ).d 3 c.val = 0 := c.property
    change topCohomology φ h (-6)
        ((twistChain φ z hz (-6)).mapH 3 ((negativeComplex φ).mkH 3 c.val hc)) = _
    refine (congrArg (topCohomology φ h (-6))
      (KChainMap.mapH_mkH (twistChain φ z hz (-6)) 3 c.val hc)).trans ?_
    have hc' : moduleDiff φ (twist φ (-6)) 3
        ((twistChain φ z hz (-6)).f 3 c.val) = 0 :=
      ((twistChain φ z hz (-6)).comm_apply 3 c.val).trans
        ((congrArg ((twistChain φ z hz (-6)).f (3 + 1)) hc).trans
          ((twistChain φ z hz (-6)).f (3 + 1)).map_zero)
    refine (topCohomology_mkH φ h (-6) ((twistChain φ z hz (-6)).f 3 c.val) hc').trans ?_
    change (nativeBoundarySubmodule φ h (-6)).mkQ
        (topEvaluation φ (-6) (twistCochain φ z hz (-6) 3 c.val)) =
      negativeQuotientPull φ z hz h
        ((nativeBoundarySubmodule φ h (-6)).mkQ (topEvaluation φ (-6) c.val))
    exact (congrArg (nativeBoundarySubmodule φ h (-6)).mkQ
      (topEvaluation_twist φ z hz c.val)).trans
        (negativeQuotientPull_mk φ z hz h (topEvaluation φ (-6) c.val)).symm

variable
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- The original injective conormal-to-native comparison. -/
def conormalToNative : (oneFormComplex φ).H 2 →ₗ[K] NativeTopLinearQuotient φ h (-6) :=
  (topCohomology φ h (-6)).comp (CycleQ2SmoothConormalCech.delta2 φ hg)

theorem conormalToNative_injective : Function.Injective (conormalToNative φ h hg) :=
  (topCohomology_injective φ h (-6)).comp
    (CycleQ2SmoothConormalCech.delta2_injective φ hg h)

/-- Equivariance is a theorem about the original public one-form column action. -/
theorem conormalToNative_equivariant (x : (oneFormComplex φ).H 2) :
    conormalToNative φ h hg ((oneChain φ h z hz).mapH 2 x) =
      negativeQuotientPull φ z hz h (conormalToNative φ h hg x) := by
  change topCohomology φ h (-6)
      (CycleQ2SmoothConormalCech.delta2 φ hg ((oneChain φ h z hz).mapH 2 x)) = _
  rw [delta2_equivariant, topCohomology_equivariant]
  rfl

theorem conormalToNative_fixed (x : (oneFormComplex φ).H 2)
    (hx : (oneChain φ h z hz).mapH 2 x = x) :
    negativeQuotientPull φ z hz h (conormalToNative φ h hg x) =
      conormalToNative φ h hg x := by
  rw [← conormalToNative_equivariant, hx]

end CycleQ2NativeOrderedTopEquivariance

#print axioms CycleQ2NativeOrderedTopEquivariance.topCohomology_equivariant
#print axioms CycleQ2NativeOrderedTopEquivariance.conormalToNative_injective
#print axioms CycleQ2NativeOrderedTopEquivariance.conormalToNative_equivariant

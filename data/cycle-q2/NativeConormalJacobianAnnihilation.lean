import Proposal.NativeConormalCechConnecting
import Proposal.NativeOrderedTopComparison
import Proposal.NativeNegativeTwistPairing
import Proposal.NativeNegativeGradientAdjointness
import Proposal.KComplexClassFormulas

/-!
# The actual conormal image annihilates the degree-six Jacobian generators

SOURCE-ONLY: elaboration and independent kernel replay are pending.

The polynomial, negative twist, conormal connecting map, ordered Čech row,
four-face quotient, and trace are the original ones. The proof evaluates an
actual ordered cocycle representing delta2, uses the proved gradient boundary,
and applies the proved equality of the two genuine sheaf multiplication
maps. No adjointness, pairing, or cohomology correspondence is an input.

This supplies annihilation of the homogeneous Jacobian generators. The
subsequent descent to the actual graded Jacobian quotient, equivariance,
injectivity, and numerical dimension bound are separate obligations.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeConormalJacobianAnnihilation

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold
  (threefold vertexCoefficient equation equation_homogeneous quotient quotient_mem_grade)
open CycleQ2HodgeThreefoldTwist (twist chartFrame multiply multiply_frame)
open CycleQ2HodgeTwistRatios (normalized)
open CycleQ2HodgeTwistAnchor (torus torus_le)
open CycleQ2HodgeEulerSheaf (partialValue partial_mem)
open CycleQ2HodgeCotangentEulerSheaf (normalComponent)
open CycleQ2NativeConormalCech
open CycleQ2SmoothConormalCech (delta2 gradient_after_delta2)
open CycleQ2NativeOrderedTopComparison
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2NativeNegativeTwistPairing

variable {K : Type} [Field K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient))

theorem partial_homogeneous (j : Fin 5) :
    (pderiv j (equation φ)).IsWeightedHomogeneous geometricWeight
      (6 - geometricWeight j) :=
  (equation_homogeneous φ).pderiv
    (Nat.sub_add_cancel (by fin_cases j <;> decide))

/-- The multiplier has the actual complementary weighted degree. -/
theorem jacobianProduct_homogeneous (j : Fin 5)
    (P : MvPolynomial (Fin 5) K) (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j)) :
    (P * pderiv j (equation φ)).IsWeightedHomogeneous geometricWeight 6 := by
  have hdeg : geometricWeight j + (6 - geometricWeight j) = 6 := by
    fin_cases j <;> decide
  simpa only [hdeg] using hP.mul (partial_homogeneous φ j)

/-- Adjointness for the original trace, obtained by applying it to the
proved equality of the original sheaf multiplication maps. -/
theorem pairedNativeSection_gradient (j : Fin 5)
    (P : MvPolynomial (Fin 5) K) (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j))
    (s : Γ(twist φ (-6), torus φ)) :
    pairedNativeSection φ h (quotient φ (P * pderiv j (equation φ)))
        (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP)) s =
      pairedNativeSection φ h (quotient φ P) (quotient_mem_grade φ P hP)
        ((normalComponent φ j).app (torus φ) s) := by
  exact congrArg (nativeTraceLinear φ h)
    (CycleQ2NativeNegativeGradientAdjointness.multiply_jacobianProduct_apply
      φ (torus φ) j P hP s)

variable [CharZero K]
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- Every degree-six homogeneous Jacobian generator pairs to zero with
the original native class of the actual conormal connecting image. -/
theorem nativePairing_jacobianProduct_delta2 (j : Fin 5)
    (P : MvPolynomial (Fin 5) K) (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j))
    (x : (oneFormComplex φ).H 2) :
    nativeNegativeTwistPairing φ h (quotient φ (P * pderiv j (equation φ)))
        (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))
        (topCohomology φ h (-6) ((delta2 φ hg) x)) = 0 := by
  obtain ⟨c, hc⟩ := ((negativeComplex φ).boundariesInCycles 3).mkQ_surjective
    ((delta2 φ hg) x)
  have hcc : (negativeComplex φ).d 3 c.val = 0 := c.property
  have hc' : (negativeComplex φ).mkH 3 c.val hcc = (delta2 φ hg) x := hc
  have hclosed : moduleDiff φ (twist φ (-(geometricWeight j : ℤ))) 3
      (moduleHomCochain φ (normalComponent φ j) 3 c.val) = 0 :=
    ((moduleHomChain φ (normalComponent φ j)).comm_apply 3 c.val).trans
      ((congrArg ((moduleHomChain φ (normalComponent φ j)).f (3 + 1)) hcc).trans
        ((moduleHomChain φ (normalComponent φ j)).f (3 + 1)).map_zero)
  have hmap := CycleQ2KComplexClassFormulas.mapH_mkH_of_eq
    (moduleHomChain φ (normalComponent φ j)) 3 c.val hcc
    (moduleHomCochain φ (normalComponent φ j) 3 c.val) hclosed rfl
  have hg0' : (moduleComplex φ (twist φ (-(geometricWeight j : ℤ)))).mkH 3
      (moduleHomCochain φ (normalComponent φ j) 3 c.val) hclosed = 0 :=
    hmap.symm.trans ((congrArg ((moduleHomChain φ (normalComponent φ j)).mapH 3) hc').trans
      (gradient_after_delta2 φ hg j x))
  have ht := congrArg (topCohomology φ h (-(geometricWeight j : ℤ))) hg0'
  have hq : (nativeBoundarySubmodule φ h (-(geometricWeight j : ℤ))).mkQ
      (topEvaluation φ (-(geometricWeight j : ℤ))
        (moduleHomCochain φ (normalComponent φ j) 3 c.val)) = 0 :=
    (topCohomology_mkH φ h (-(geometricWeight j : ℤ))
      (moduleHomCochain φ (normalComponent φ j) 3 c.val) hclosed).symm.trans
        (ht.trans (topCohomology φ h (-(geometricWeight j : ℤ))).map_zero)
  have hq' : (nativeBoundarySubmodule φ h (-(geometricWeight j : ℤ))).mkQ
      ((normalComponent φ j).app (torus φ) (topEvaluation φ (-6) c.val)) = 0 :=
    (congrArg (nativeBoundarySubmodule φ h (-(geometricWeight j : ℤ))).mkQ
      (topEvaluation_moduleHom φ (-6) (normalComponent φ j) c.val)).symm.trans hq
  have hb : (normalComponent φ j).app (torus φ) (topEvaluation φ (-6) c.val) ∈
      nativeBoundarySubmodule φ h (-(geometricWeight j : ℤ)) :=
    (Submodule.Quotient.mk_eq_zero _).mp hq'
  have heval : topCohomology φ h (-6) ((delta2 φ hg) x) =
      (nativeBoundarySubmodule φ h (-6)).mkQ (topEvaluation φ (-6) c.val) :=
    (congrArg (topCohomology φ h (-6)) hc'.symm).trans
      (topCohomology_mkH φ h (-6) c.val hcc)
  refine (congrArg (nativeNegativeTwistPairing φ h
    (quotient φ (P * pderiv j (equation φ)))
    (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))) heval).trans ?_
  change pairedNativeSection φ h (quotient φ (P * pderiv j (equation φ)))
      (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))
      (topEvaluation φ (-6) c.val) = 0
  exact (pairedNativeSection_gradient φ h j P hP (topEvaluation φ (-6) c.val)).trans
    (pairedNativeSection_boundary φ h (quotient φ P)
      (quotient_mem_grade φ P hP) _ hb)

/-- The same annihilation, expressed in the actual bilinear homogeneous
pairing used for descent to the degree-six Jacobian quotient. -/
theorem homogeneousPairing_jacobianProduct_delta2 (j : Fin 5)
    (P : MvPolynomial (Fin 5) K) (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j))
    (x : (oneFormComplex φ).H 2) :
    homogeneousPairing φ h 6
        ⟨P * pderiv j (equation φ), jacobianProduct_homogeneous φ j P hP⟩
        (topCohomology φ h (-6) ((delta2 φ hg) x)) = 0 :=
  nativePairing_jacobianProduct_delta2 φ h hg j P hP x

end CycleQ2NativeConormalJacobianAnnihilation

#print axioms CycleQ2NativeConormalJacobianAnnihilation.pairedNativeSection_gradient
#print axioms CycleQ2NativeConormalJacobianAnnihilation.nativePairing_jacobianProduct_delta2
#print axioms CycleQ2NativeConormalJacobianAnnihilation.homogeneousPairing_jacobianProduct_delta2

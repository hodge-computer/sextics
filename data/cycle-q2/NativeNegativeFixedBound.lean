import Proposal.NativeOrderedTopEquivariance
import Proposal.NativeConormalJacobianAnnihilation
import Proposal.NativeGlobalTwistMonomials
import Proposal.GenericCharacterDualRestriction

/-!
# Thirty-three coordinates for the actual fixed one-form H² column

The original conormal boundary injects into the actual negative-sixth top
quotient. Its genuine trace pairing separates classes and has the proved
character covariance. Restriction to the original character-one polynomial
space stays injective, while the original gradient products vanish. The
original universal frame then gives the thirty-three scalar coordinates.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeNegativeFixedBound

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)
open CycleQ2GeometricIncidenceProj (geometricWeight homogeneous_of_character)
open CycleQ2IncidenceNormalForm (fullGrading)
open CycleQ2NativeHomogeneousSectionLinear (PolynomialSpace)
open CycleQ2NativeTwistPolynomialAction (polynomialLinear)
open CycleQ2NativeFixedDeRham (FixedColumn)
open CycleQ2NativeConormalEquivariance (oneChain)
open CycleQ2NativeOrderedTopEquivariance
  (conormalToNative conormalToNative_injective conormalToNative_fixed)
open CycleQ2NativeNegativeTwistPairing (pairingIntoHomogeneousDual)
open CycleQ2NativeGlobalTwistMonomials (pairingIntoHomogeneousDual_injective)
open CycleQ2NativeSixTwistPairingEquivariance (homogeneousPairing_fixed_covariant)
open CycleQ2GenericCharacterDualRestriction (restrictPairing restrictPairing_injective)
open CycleQ2GenericFixedPolynomialImage (characterInclusion)
open CycleQ2GenericJacobianFrameImage
  (Source gradientPolynomial framePolynomial framePolynomial_nonstandard)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- The literal fixed column maps by its actual conormal boundary and trace. -/
def fixedPairing : FixedColumn φ h z hz 1 2 →ₗ[K]
    Module.Dual K (PolynomialSpace (K := K) 6) :=
  (pairingIntoHomogeneousDual φ h 6).comp
    ((conormalToNative φ h hg).comp (FixedColumn φ h z hz 1 2).subtype)

theorem fixedPairing_injective : Function.Injective (fixedPairing φ h z hz hg) :=
  (pairingIntoHomogeneousDual_injective φ h 6).comp
    ((conormalToNative_injective φ h hg).comp Subtype.val_injective)

/-- Covariance is inherited from the original one-form action and original trace. -/
theorem fixedPairing_covariant (x : FixedColumn φ h z hz 1 2)
    (p : PolynomialSpace (K := K) 6) :
    fixedPairing φ h z hz hg x (polynomialLinear z 6 p) =
      z • fixedPairing φ h z hz hg x p := by
  apply homogeneousPairing_fixed_covariant φ z hz h p (conormalToNative φ h hg x.val)
  apply conormalToNative_fixed φ h z hz hg x.val
  have hx : (oneChain φ h z hz).mapH 2 x.val - x.val = 0 := x.property
  exact sub_eq_zero.mp hx

/-- The original homogeneous gradient products vanish in this actual pairing. -/
theorem fixedPairing_gradient (x : FixedColumn φ h z hz 1 2) (j : Fin 5)
    (P : MvPolynomial (Fin 5) K)
    (hP : P.IsWeightedHomogeneous fullGrading
      ((fullGrading j).1, (1 : ZMod 3) + (fullGrading j).2)) :
    fixedPairing φ h z hz hg x (characterInclusion (gradientPolynomial φ j P hP)) = 0 := by
  have hw : (fullGrading j).1 = geometricWeight j := by fin_cases j <;> rfl
  have hP' : P.IsWeightedHomogeneous geometricWeight (geometricWeight j) := by
    simpa only [hw] using homogeneous_of_character hP
  exact CycleQ2NativeConormalJacobianAnnihilation.homogeneousPairing_jacobianProduct_delta2
    φ h hg j P hP' x.val

/-- The same actual trace functional restricted to the original character-one submodule. -/
def characterPairing : FixedColumn φ h z hz 1 2 →ₗ[K] Module.Dual K (Source (K := K)) :=
  restrictPairing (fixedPairing φ h z hz hg)

theorem characterPairing_injective (hz1 : z ≠ 1) :
    Function.Injective (characterPairing φ h z hz hg) :=
  restrictPairing_injective z hz hz1 (fixedPairing φ h z hz hg)
    (fixedPairing_covariant φ h z hz hg) (fixedPairing_injective φ h z hz hg)

/-- The literal fixed one-form column has at most the thirty-three actual
standard-monomial trace coordinates whenever the original frame is invertible. -/
theorem finite_finrank_le (hz1 : z ≠ 1)
    (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1))) :
    Module.Finite K (FixedColumn φ h z hz 1 2) ∧
      Module.finrank K (FixedColumn φ h z hz 1 2) ≤ 33 := by
  apply CycleQ2GenericJacobianFrameImage.dual_finite_finrank_le
    φ hd (characterPairing φ h z hz hg)
  · intro x e he
    change fixedPairing φ h z hz hg x (characterInclusion (framePolynomial φ e)) = 0
    rw [framePolynomial_nonstandard φ e he]
    exact fixedPairing_gradient φ h z hz hg x _ _ _
  · exact characterPairing_injective φ h z hz hg hz1

end CycleQ2NativeNegativeFixedBound

#print axioms CycleQ2NativeNegativeFixedBound.fixedPairing_injective
#print axioms CycleQ2NativeNegativeFixedBound.fixedPairing_covariant
#print axioms CycleQ2NativeNegativeFixedBound.characterPairing_injective
#print axioms CycleQ2NativeNegativeFixedBound.finite_finrank_le

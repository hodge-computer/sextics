import Proposal.NativePositiveEulerAction
import Proposal.NativePositiveNormalConnecting
import Proposal.KComplexConnectingNaturality
import Proposal.NativeCanonicalTwoHOne
import Proposal.NativeModuleGlobalSections
import Proposal.NativePositiveHomogeneousNormal
import Proposal.NativeHomogeneousSectionLinear
import Proposal.NativeGlobalPolynomialSections
import Proposal.NativeCanonicalTwoAction
import Proposal.NativeTwistPolynomialAction

/-!
# Cyclic covariance of polynomial classes in the first cohomology of two-forms

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-! Naturality of the actual positive normal boundary for the original
cyclic action, using the proved radial/normal action squares. -/
noncomputable section
namespace CycleQ2NativePositiveConnectingAction

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2NativePositiveNormalConnecting
open CycleQ2NativePositiveEulerAction
open CycleQ2NativeTwistCechAction
open CycleQ2NativeTwistProductAction

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (z : K) (hz : z ^ 3 = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
    CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- The specified actual normal connecting map is equivariant. -/
theorem delta0_equivariant (x : (positiveComplex φ).H 0) :
    delta0 φ hg ((twistChain φ z hz 6).mapH 0 x) =
      (normalKernelChain φ z hz).mapH 1 (delta0 φ hg x) :=
  CycleQ2KComplexNormalConnecting.connecting_natural
    (inclusionChain φ) (normalChain φ)
    (inclusionChain_injective φ) (normalChain_surjective φ hg) (chain_exact φ)
    (inclusionChain φ) (normalChain φ)
    (inclusionChain_injective φ) (normalChain_surjective φ hg) (chain_exact φ)
    (normalKernelChain φ z hz) (positiveRawChain φ z hz) (twistChain φ z hz 6)
    (normal_inclusion_square φ z hz) (normal_chain_square φ z hz) x

end CycleQ2NativePositiveConnectingAction

end

/-!
## Original global polynomial sections in the two-form H¹ column

The actual global-section augmentation is composed with the actual positive
normal boundary and ordinary volume contraction. Original Jacobian products
vanish by their concrete homogeneous positive-normal lifts.
-/
noncomputable section

namespace CycleQ2NativeCanonicalPolynomialClass

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold
  (threefold coordinateOpen vertexCoefficient equation quotient quotient_mem_grade)
open CycleQ2HodgeThreefoldTwist (twist homogeneousSection)
open CycleQ2HodgeEulerSheaf (raw normalMap)
open CycleQ2NativeCanonicalTwoCech (twoFormComplex)
open CycleQ2NativeModuleGlobalSections (globalClass globalClass_surjective globalClass_natural)
open CycleQ2NativePositiveHomogeneousNormal
  (homogeneousSlot normalMap_homogeneousSlot jacobianProduct_homogeneous)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- Actual global O(6) sections map to the actual ordered two-form H¹. -/
def fromGlobal : Γ(twist φ 6,⊤) →ₗ[K] (twoFormComplex φ).H 1 :=
  (CycleQ2NativeCanonicalTwoHOne.fromPositive φ hg).comp
    (globalClass φ (twist φ 6))

theorem fromGlobal_surjective (h : IsUnit (φ vertexCoefficient)) :
    Function.Surjective (fromGlobal φ hg) :=
  (CycleQ2NativeCanonicalTwoHOne.fromPositive_surjective φ hg h).comp
    (globalClass_surjective φ (twist φ 6)
      (CycleQ2GeometricHodgeThreefold.coordinateOpens_cover φ h))

theorem fromGlobal_normal_image (s : Γ(raw φ,⊤)) :
    fromGlobal φ hg ((normalMap φ).app ⊤ s) = 0 := by
  exact (congrArg (CycleQ2NativeCanonicalTwoHOne.fromPositive φ hg)
    (globalClass_natural φ (raw φ) (normalMap φ) s).symm).trans
      (CycleQ2NativeCanonicalTwoHOne.fromPositive_normal_image φ hg
        (globalClass φ (raw φ) s))

/-- The class of the exact original degree-six homogeneous polynomial. -/
def polynomialClass (p : MvPolynomial (Fin 5) K)
    (hp : p.IsWeightedHomogeneous geometricWeight 6) : (twoFormComplex φ).H 1 :=
  fromGlobal φ hg (homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) ⊤)

/-- Every original gradient product has its concrete normal lift and hence
vanishes under this actual geometric class map. -/
theorem polynomialClass_jacobianProduct (j : Fin 5) (P : MvPolynomial (Fin 5) K)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j)) :
    polynomialClass φ hg (P * pderiv j (equation φ))
      (jacobianProduct_homogeneous φ j P hP) = 0 := by
  exact (congrArg (fromGlobal φ hg)
    (normalMap_homogeneousSlot φ ⊤ j P hP).symm).trans
      (fromGlobal_normal_image φ hg (homogeneousSlot φ ⊤ j P hP))

end CycleQ2NativeCanonicalPolynomialClass

end

/-!
## A genuine polynomial surjection onto the actual two-form H¹ column

Homogeneous polynomial sections have their original structural-field
linearity. Actual global Laurent coordinates give their surjectivity.
The concrete positive normal map kills every original Jacobian product.
This module does not assert automorphism equivariance or a fixed-space bound.
-/
noncomputable section

namespace CycleQ2NativeCanonicalPolynomialLinear
open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient equation)
open CycleQ2NativeCanonicalTwoCech (twoFormComplex)
open CycleQ2NativeHomogeneousSectionLinear (PolynomialSpace sectionLinear)
open CycleQ2NativeCanonicalPolynomialClass (fromGlobal fromGlobal_surjective polynomialClass)
open CycleQ2NativePositiveHomogeneousNormal (jacobianProduct_homogeneous)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- The original degree-six homogeneous polynomial maps to its actual
normal-boundary/contraction class in the ordinary two-form column. -/
def classMap : PolynomialSpace (K := K) 6 →ₗ[K] (twoFormComplex φ).H 1 :=
  (fromGlobal φ hg).comp (sectionLinear φ 6 ⊤)

@[simp] theorem classMap_apply (p : PolynomialSpace (K := K) 6) :
    classMap φ hg p = polynomialClass φ hg p.val p.property := rfl

theorem classMap_surjective (h : IsUnit (φ vertexCoefficient)) :
    Function.Surjective (classMap φ hg) := by
  intro x
  obtain ⟨s, hs⟩ := fromGlobal_surjective φ hg h x
  obtain ⟨p, hp, ep⟩ :=
    CycleQ2NativeGlobalTwistMonomials.homogeneousSection_surjective φ h 6 s
  refine ⟨⟨p,hp⟩, ?_⟩
  exact (congrArg (fromGlobal φ hg) ep).trans hs

theorem classMap_jacobianProduct (j : Fin 5) (P : MvPolynomial (Fin 5) K)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j)) :
    classMap φ hg ⟨P * pderiv j (equation φ),
      jacobianProduct_homogeneous φ j P hP⟩ = 0 :=
  CycleQ2NativeCanonicalPolynomialClass.polynomialClass_jacobianProduct φ hg j P hP

end CycleQ2NativeCanonicalPolynomialLinear

end

/-!
## The actual polynomial class map has the required twisted cyclic covariance

Original homogeneous sections intertwine the original twist action.
The actual normal connecting map is natural, and actual residue contraction
contributes precisely z². Thus the genuine surjective polynomial class map
lands in the fixed ordinary H¹ column on character-one polynomials.
-/
noncomputable section
namespace CycleQ2NativeCanonicalPolynomialAction

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen vertexCoefficient quotient quotient_mem_grade)
open CycleQ2HodgeThreefoldTwist (twist homogeneousSection_restrict)
open CycleQ2NativeConormalCech (moduleComplex)
open CycleQ2NativeHomogeneousSectionLinear (PolynomialSpace sectionLinear)
open CycleQ2NativeModuleGlobalSections (globalClass globalCochain globalCochain_closed)
open CycleQ2NativeTwistPolynomialAction (polynomialLinear tupleLinear_section_action)
open CycleQ2NativeTwistCechAction (twistChain tupleLinear)
open CycleQ2NativeCanonicalPolynomialLinear (classMap)
open CycleQ2NativeCanonicalTwoHOne (normalGradient contractionHOne)
open CycleQ2NativeCanonicalTwoAction (twoAction toTwoH_pull)
open CycleQ2NativePositiveNormalConnecting (delta0)
open CycleQ2NativePositiveConnectingAction (delta0_equivariant)
open CycleQ2SeedSectionSheafLocal (moduleRes)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K) (z : K) (hz : z ^ 3 = 1)

omit [CharZero K] in
private theorem sectionLinear_restrict (n : ℕ) {V W : (threefold φ).Opens} (hWV : W ≤ V)
    (p : PolynomialSpace (K := K) n) :
    moduleRes (twist φ (n : ℤ)) hWV (sectionLinear φ n V p) = sectionLinear φ n W p :=
  homogeneousSection_restrict φ (quotient φ p.val) (quotient_mem_grade φ p.val p.property) hWV

/-- The actual global-section class of the original polynomial intertwines
its original diagonal substitution and the original ordered twist chain. -/
theorem polynomial_globalClass_pull (n : ℕ) (p : PolynomialSpace (K := K) n) :
    (twistChain φ z hz n).mapH 0 (globalClass φ (twist φ n) (sectionLinear φ n ⊤ p)) =
      globalClass φ (twist φ n) (sectionLinear φ n ⊤ (polynomialLinear z n p)) := by
  change (twistChain φ z hz n).mapH 0
    ((moduleComplex φ (twist φ n)).mkH 0
      (globalCochain φ (twist φ n) (sectionLinear φ n ⊤ p))
      (globalCochain_closed φ (twist φ n) _)) = _
  refine (KChainMap.mapH_mkH (twistChain φ z hz n) 0 _ _).trans ?_
  apply congrArg ((moduleComplex φ (twist φ n)).boundariesInCycles 0).mkQ
  apply Subtype.ext
  funext α
  change tupleLinear φ z hz n α
    (moduleRes (twist φ n) (show opensInter (coordinateOpen φ) α ≤ ⊤ from le_top)
      (sectionLinear φ n ⊤ p)) =
    moduleRes (twist φ n) (show opensInter (coordinateOpen φ) α ≤ ⊤ from le_top)
      (sectionLinear φ n ⊤ (polynomialLinear z n p))
  exact (congrArg (tupleLinear φ z hz n α) (sectionLinear_restrict φ n le_top p)).trans
    ((tupleLinear_section_action φ z hz n α p).trans
      (sectionLinear_restrict φ n le_top (polynomialLinear z n p)).symm)

variable
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
    CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)
  (h : IsUnit (φ vertexCoefficient))

/-- This is the required square for the genuine, already surjective class
map, and for the exact ordinary column action of the public fixed bound. -/
theorem classMap_pull (p : PolynomialSpace (K := K) 6) :
    (twoAction φ z hz h).mapH 1 (classMap φ hg p) =
      z ^ 2 • classMap φ hg (polynomialLinear z 6 p) := by
  let x := globalClass φ (twist φ 6) (sectionLinear φ 6 ⊤ p)
  exact (toTwoH_pull φ z hz (normalGradient φ hg) h 1 (delta0 φ hg x)).trans
    (congrArg (fun y => z ^ 2 • contractionHOne φ hg y)
      ((delta0_equivariant φ z hz hg x).symm.trans
        (congrArg (delta0 φ hg) (polynomial_globalClass_pull φ z hz 6 p))))

end CycleQ2NativeCanonicalPolynomialAction

end

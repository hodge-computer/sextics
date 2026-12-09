import Proposal.NativeCanonicalTwoAction
import Proposal.NativeCanonicalPolynomialLinear
import Proposal.NativePositiveConnectingAction
import Proposal.NativeTwistPolynomialAction

/-!
# The actual polynomial class map has the required twisted cyclic covariance

Original homogeneous sections intertwine the original twist action.
The actual normal connecting map is natural, and actual residue contraction
contributes precisely z². Thus the genuine surjective polynomial class map
lands in the fixed ordinary H¹ column on character-one polynomials.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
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

#print axioms CycleQ2NativeCanonicalPolynomialAction.polynomial_globalClass_pull
#print axioms CycleQ2NativeCanonicalPolynomialAction.classMap_pull

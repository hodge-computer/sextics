import Proposal.NativeTwistCechAction
import Proposal.NativeHomogeneousSectionLinear

/-!
# The actual polynomial action and original homogeneous twist sections

The action on each weighted homogeneous polynomial space is the original
diagonal polynomial substitution. Its homogeneous sections intertwine the
actual ordered twist action. Monomial eigencharacters prove the identity
before passage to global sections, cocycles, or cohomology.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeTwistPolynomialAction

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2NativeHomogeneousSectionLinear (PolynomialSpace sectionLinear)
open CycleQ2NativeTwistCechAction
open CycleQ2NativeSixTwistAction (Face)
open CycleQ2SeedCyclicAction (polynomialAction characterExponent polynomialAction_monomial)


attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] (φ : CoeffRing →+* K) (z : K) (hz : z ^ 3 = 1)

theorem faceLinear_homogeneous_eigen (n : ℕ)
    (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (p : MvPolynomial (Fin 5) K) (hp : p.IsWeightedHomogeneous geometricWeight n)
    (c : K) (hc : polynomialAction z p = C c * p) :
    faceLinear φ z hz n S i hi (sectionLinear φ n (Face φ S) ⟨p,hp⟩) =
      c • sectionLinear φ n (Face φ S) ⟨p,hp⟩ :=
  CycleQ2NativeSixTwistAction.twistPull_homogeneous_eigen φ z hz n p hp c hc S i hi

/-- The actual all-polynomial covariance, proved by homogeneous induction. -/
theorem faceLinear_section_action (n : ℕ)
    (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (p : MvPolynomial (Fin 5) K) (hp : p.IsWeightedHomogeneous geometricWeight n) :
    faceLinear φ z hz n S i hi (sectionLinear φ n (Face φ S) ⟨p,hp⟩) =
      sectionLinear φ n (Face φ S) (polynomialLinear z n ⟨p,hp⟩) := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero =>
    change faceLinear φ z hz n S i hi (sectionLinear φ n (Face φ S) 0) =
      sectionLinear φ n (Face φ S) (polynomialLinear z n 0)
    rw [map_zero, map_zero, map_zero, map_zero]
  | add p q hp hq ep eq =>
    change faceLinear φ z hz n S i hi
        (sectionLinear φ n (Face φ S) (⟨p,hp⟩ + ⟨q,hq⟩)) =
      sectionLinear φ n (Face φ S) (polynomialLinear z n (⟨p,hp⟩ + ⟨q,hq⟩))
    rw [map_add, map_add, map_add, map_add, ep, eq]
  | monomial d c hd =>
    let p : PolynomialSpace (K := K) n :=
      ⟨monomial d c, isWeightedHomogeneous_monomial geometricWeight d c hd⟩
    have he : polynomialLinear z n p = z ^ characterExponent d • p := by
      apply Subtype.ext
      change polynomialAction z (monomial d c) = z ^ characterExponent d • monomial d c
      rw [polynomialAction_monomial, smul_eq_C_mul]
    change faceLinear φ z hz n S i hi (sectionLinear φ n (Face φ S) p) =
      sectionLinear φ n (Face φ S) (polynomialLinear z n p)
    rw [he, map_smul]
    exact faceLinear_homogeneous_eigen φ z hz n S i hi (monomial d c) p.property
      (z ^ characterExponent d) (polynomialAction_monomial z d c)

theorem transported_section_action (n : ℕ)
    (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (W : (threefold φ).Opens) (e : W = Face φ S)
    (p : PolynomialSpace (K := K) n) :
    transported φ z hz n S i hi W e (sectionLinear φ n W p) =
      sectionLinear φ n W (polynomialLinear z n p) := by
  subst W
  exact faceLinear_section_action φ z hz n S i hi p.val p.property

/-- Polynomial covariance on every actual ordered tuple, with repetitions allowed. -/
theorem tupleLinear_section_action (n : ℕ) {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (p : PolynomialSpace (K := K) n) :
    tupleLinear φ z hz n α (sectionLinear φ n (opensInter (coordinateOpen φ) α) p) =
      sectionLinear φ n (opensInter (coordinateOpen φ) α) (polynomialLinear z n p) :=
  transported_section_action φ z hz n (tupleSet α) (α 0) (tupleSet_first α)
    (opensInter (coordinateOpen φ) α) (tupleOpen_eq_face φ α) p

end CycleQ2NativeTwistPolynomialAction

#print axioms CycleQ2NativeTwistPolynomialAction.polynomialLinear_cube
#print axioms CycleQ2NativeTwistPolynomialAction.tupleLinear_section_action

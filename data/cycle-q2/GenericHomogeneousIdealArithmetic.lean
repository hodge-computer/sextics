import Proposal.GenericInvariantPolynomial
import Proposal.GeometricSurfaceCoordinates
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The original finite homogeneous multiplication open

Exact generic sections extracted from the pinned aa6b96f source. The
homogeneous coefficient matrix, homogeneous projection proof, and chosen
surjectivity open retain their original declarations and definitions.
The arithmetic Gaussian specialization and incidence calculations remain
in their original wrapper modules. No new vanishing or smoothness premise
is introduced. Provenance is recorded in continuation-evidence.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceEquations
open MvPolynomial CycleQ2IncidenceNormalForm
variable {R : Type*} [CommRing R]

abbrev Grade := ℕ × ZMod 3
abbrev HG (p : Poly R) (d : Grade) := p.IsWeightedHomogeneous fullGrading d

end CycleQ2IncidenceEquations

namespace CycleQ2WeightedComponent

open MvPolynomial

variable {σ R M : Type*} [CommSemiring R] [AddCancelCommMonoid M]

theorem component_mul (w : σ → M) (p q : MvPolynomial σ R)
    (d e : M) (hq : q.IsWeightedHomogeneous w e) :
    weightedHomogeneousComponent w (d+e) (p*q) =
      weightedHomogeneousComponent w d p*q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have hm : (monomial a c : MvPolynomial σ R).IsWeightedHomogeneous w (Finsupp.weight w a) :=
      isWeightedHomogeneous_monomial w a c rfl
    rw [weightedHomogeneousComponent_of_mem (hm.mul hq),
      weightedHomogeneousComponent_of_mem hm]
    simp only [add_left_inj]
    split_ifs <;> simp_all
  | add p s hp hs =>
    simp only [add_mul, map_add, hp, hs]

theorem component_mul_left (w : σ → M) (p q : MvPolynomial σ R)
    (d e : M) (hp : p.IsWeightedHomogeneous w d) :
    weightedHomogeneousComponent w (d+e) (p*q) =
      p*weightedHomogeneousComponent w e q := by
  rw [mul_comm p q, add_comm d e, component_mul w q p e d hp, mul_comm]

end CycleQ2WeightedComponent

namespace CycleQ2HomogeneousIdealArithmetic

open MvPolynomial Matrix CycleQ2IncidenceNormalForm CycleQ2IncidenceEquations
open scoped BigOperators

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

abbrev Column (N : ℕ) (degree : ι → ℕ) := (j : ι) × FullInvariantIndex (N-degree j)

def generatorIdeal (g : ι → Poly R) : Ideal (Poly R) := Ideal.span (Set.range g)

theorem homogeneous_map {S : Type*} [CommRing S] (φ : R →+* S)
    {p : Poly R} {d : Grade} (hp : HG p d) : HG (MvPolynomial.map φ p) d := by
  intro e he
  apply hp
  intro hz
  exact he (by rw [coeff_map, hz, map_zero])

theorem homogeneous_membership (g : ι → Poly R) (degree : ι → ℕ)
    (hgen : ∀ j, HG (g j) (degree j,0)) (N : ℕ) (hle : ∀ j, degree j ≤ N)
    (p : Poly R) (hp : HG p (N,0)) (hmem : p ∈ generatorIdeal g) :
    ∃ u : ι → Poly R, (∀ j, HG (u j) (N-degree j,0)) ∧
      p = ∑ j, g j*u j := by
  classical
  obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  let v : ι → Poly R := fun j => weightedHomogeneousComponent fullGrading (N-degree j,0) (u j)
  refine ⟨v, fun j => weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  have hh := congrArg (weightedHomogeneousComponent fullGrading (N,0)) hu
  rw [hp.weightedHomogeneousComponent_same, map_sum] at hh
  have hc (j : ι) : weightedHomogeneousComponent fullGrading (N,0) (u j*g j) = g j*v j := by
    have hd : (N, (0 : ZMod 3)) = (N-degree j,0)+(degree j,0) := by
      apply Prod.ext <;> simp [Nat.sub_add_cancel (hle j)]
    rw [hd, CycleQ2WeightedComponent.component_mul _ _ _ _ _ (hgen j)]
    exact mul_comm _ _
  simpa only [hc] using hh.symm

def multiplicationMatrix (g : ι → Poly R) (degree : ι → ℕ) (N : ℕ) :
    Matrix (FullInvariantIndex N) (Column N degree) R :=
  Matrix.of fun e q => (g q.1 * monomial (fullExponentOf q.2.val) 1).coeff
    (fullExponentOf e.val)

def multiplierPolynomial (g : ι → Poly R) (degree : ι → ℕ) (N : ℕ)
    (c : Column N degree → R) : Poly R :=
  ∑ j, g j * fullInvariantPolynomial (N-degree j) (fun e => c ⟨j,e⟩)

theorem coeff_mul_monomial_scalar (p : Poly R) (a e : FullExponent) (c : R) :
    (p*monomial a c).coeff e = (p*monomial a 1).coeff e*c := by
  have hm : (monomial a c : Poly R) = C c * monomial a 1 := by
    simp only [C_mul_monomial, mul_one]
  rw [hm, ← mul_assoc, mul_comm p (C c), mul_assoc, coeff_C_mul]
  exact mul_comm _ _

theorem multiplicationMatrix_mulVec (g : ι → Poly R) (degree : ι → ℕ) (N : ℕ)
    (c : Column N degree → R) (e : FullInvariantIndex N) :
    (multiplicationMatrix g degree N *ᵥ c) e =
      (multiplierPolynomial g degree N c).coeff (fullExponentOf e.val) := by
  classical
  simp only [Matrix.mulVec, dotProduct, multiplicationMatrix, Matrix.of_apply,
    Fintype.sum_sigma, multiplierPolynomial, coeff_sum, fullInvariantPolynomial,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  exact (coeff_mul_monomial_scalar _ _ _ _).symm

theorem multiplierPolynomial_homogeneous (g : ι → Poly R) (degree : ι → ℕ)
    (hgen : ∀ j, HG (g j) (degree j,0)) (N : ℕ) (hle : ∀ j, degree j ≤ N)
    (c : Column N degree → R) : HG (multiplierPolynomial g degree N c) (N,0) := by
  apply (weightedHomogeneousSubmodule R fullGrading (N,0)).sum_mem
  intro j _
  change HG (g j * fullInvariantPolynomial (N-degree j) (fun e => c ⟨j,e⟩)) (N,0)
  have h := (hgen j).mul (fullInvariantPolynomial_homogeneous (N-degree j) (fun e => c ⟨j,e⟩))
  simpa only [Prod.mk_add_mk, add_zero, Nat.add_sub_of_le (hle j)] using h

theorem multiplication_surjective_of_membership (g : ι → Poly R) (degree : ι → ℕ)
    (hgen : ∀ j, HG (g j) (degree j,0)) (N : ℕ) (hle : ∀ j, degree j ≤ N)
    (hmem : ∀ p : Poly R, HG p (N,0) → p ∈ generatorIdeal g) :
    Function.Surjective (multiplicationMatrix g degree N).mulVec := by
  classical
  intro b
  let p := fullInvariantPolynomial N b
  have hp := fullInvariantPolynomial_homogeneous N b
  obtain ⟨u, hu, heq⟩ := homogeneous_membership g degree hgen N hle p hp (hmem p hp)
  let c : Column N degree → R := fun q => (u q.1).coeff (fullExponentOf q.2.val)
  have hc : multiplierPolynomial g degree N c = p := by
    rw [heq]
    apply Finset.sum_congr rfl
    intro j _
    rw [fullInvariantPolynomial_of_homogeneous (hu j)]
  refine ⟨c, ?_⟩
  funext e
  rw [multiplicationMatrix_mulVec, hc]
  exact fullInvariantPolynomial_coeff N b e

theorem membership_of_multiplication_surjective (g : ι → Poly R) (degree : ι → ℕ)
    (hgen : ∀ j, HG (g j) (degree j,0)) (N : ℕ) (hle : ∀ j, degree j ≤ N)
    (hs : Function.Surjective (multiplicationMatrix g degree N).mulVec)
    (p : Poly R) (hp : HG p (N,0)) : p ∈ generatorIdeal g := by
  classical
  obtain ⟨c, hc⟩ := hs (fun e => p.coeff (fullExponentOf e.val))
  have heq : multiplierPolynomial g degree N c = p := by
    rw [← fullInvariantPolynomial_of_homogeneous
      (multiplierPolynomial_homogeneous g degree hgen N hle c),
      ← fullInvariantPolynomial_of_homogeneous hp]
    congr 1
    funext e
    rw [← multiplicationMatrix_mulVec]
    exact congrFun hc e
  rw [← heq]
  apply Ideal.sum_mem
  intro j _
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j))

theorem multiplicationMatrix_map {S : Type*} [CommRing S] (φ : R →+* S)
    (g : ι → Poly R) (degree : ι → ℕ) (N : ℕ) :
    (multiplicationMatrix g degree N).map φ =
      multiplicationMatrix (fun j => MvPolynomial.map φ (g j)) degree N := by
  ext e q
  simp only [multiplicationMatrix, Matrix.map_apply, Matrix.of_apply,
    ← coeff_map, map_mul, map_monomial, map_one]

end CycleQ2HomogeneousIdealArithmetic

namespace CycleQ2PolynomialSurjectivityOpen
open Matrix

variable {R K : Type*} [CommRing R] [CommRing K]
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- A surjective seed matrix remains surjective after any coefficient map
on which the chosen determinant is a unit. This holds over arbitrary
commutative target rings, including actual coordinate localizations. -/
theorem exists_surjectivity_open (f : R →+* K) (c : K →+* R)
    (hfc : ∀ x, f (c x) = x) (A : Matrix m n R)
    (hA : Function.Surjective (A.map f).mulVec) :
    ∃ (B : Matrix n m R) (s : R),
      s = (A * B).det ∧ f s = 1 ∧
      ∀ (S : Type*) [CommRing S] (g : R →+* S), IsUnit (g s) →
        Function.Surjective (A.map g).mulVec := by
  classical
  obtain ⟨B, hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp hA
  let B₀ : Matrix n m R := B.map c
  have hmap : B₀.map f = B := by
    ext i j
    exact hfc (B i j)
  have hproduct : f.mapMatrix (A * B₀) = 1 := by
    change (A * B₀).map f = 1
    rw [Matrix.map_mul, hmap]
    exact hB
  refine ⟨B₀, (A * B₀).det, rfl, ?_, ?_⟩
  · rw [f.map_det, hproduct, Matrix.det_one]
  · intro S _ g hs
    have hdet : IsUnit (g.mapMatrix (A * B₀)).det := by
      rwa [← g.map_det]
    have hu : IsUnit (g.mapMatrix (A * B₀)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    have hsurj := mulVec_surjective_iff_isUnit.mpr hu
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    refine ⟨B₀.map g *ᵥ x, ?_⟩
    rw [mulVec_mulVec]
    simpa only [RingHom.mapMatrix_apply, Matrix.map_mul] using hx

end CycleQ2PolynomialSurjectivityOpen

namespace CycleQ2HomogeneousIdealOpen

open MvPolynomial Matrix CycleQ2IncidenceNormalForm CycleQ2IncidenceEquations
  CycleQ2HomogeneousIdealArithmetic

variable {R K : Type*} [CommRing R] [CommRing K]
  {ι : Type*} [Fintype ι]

theorem exists_multiplication_open (f : R →+* K) (c : K →+* R)
    (hfc : ∀ x, f (c x)=x) (g : ι → Poly R) (degree : ι → ℕ)
    (hgen : ∀ j, HG (g j) (degree j,0)) (N : ℕ) (hle : ∀ j, degree j≤N)
    (hseed : ∀ p : Poly K, HG p (N,0) →
      p∈generatorIdeal (fun j => map f (g j))) :
    ∃ s : R, f s=1 ∧
      ∀ (S : Type*) [CommRing S] (φ : R →+* S), IsUnit (φ s) →
        Function.Surjective ((multiplicationMatrix g degree N).map φ).mulVec := by
  classical
  have hA : Function.Surjective ((multiplicationMatrix g degree N).map f).mulVec := by
    rw [multiplicationMatrix_map]
    exact multiplication_surjective_of_membership (fun j => map f (g j)) degree
      (fun j => homogeneous_map f (hgen j)) N hle hseed
  obtain ⟨B,s,hsdet,hsseed,hs⟩ :=
    CycleQ2PolynomialSurjectivityOpen.exists_surjectivity_open
      (m:=FullInvariantIndex N) (n:=Column N degree) f c hfc
      (multiplicationMatrix g degree N) hA
  exact ⟨s,hsseed,hs⟩

theorem exists_homogeneous_open (f : R →+* K) (c : K →+* R)
    (hfc : ∀ x, f (c x)=x) (g : ι → Poly R) (degree : ι → ℕ)
    (hgen : ∀ j, HG (g j) (degree j,0)) (N : ℕ) (hle : ∀ j, degree j≤N)
    (hseed : ∀ p : Poly K, HG p (N,0) →
      p∈generatorIdeal (fun j => map f (g j))) :
    ∃ s : R, f s=1 ∧
      ∀ (S : Type*) [CommRing S] (φ : R →+* S), IsUnit (φ s) →
        ∀ p : Poly S, HG p (N,0) → p∈generatorIdeal (fun j => map φ (g j)) := by
  obtain ⟨s,hsseed,hs⟩ := exists_multiplication_open f c hfc g degree hgen N hle hseed
  refine ⟨s,hsseed,?_⟩
  intro S _ φ hφ p hp
  have hsurj := hs S φ hφ
  rw [multiplicationMatrix_map] at hsurj
  exact membership_of_multiplication_surjective (fun j => map φ (g j)) degree
    (fun j => homogeneous_map φ (hgen j)) N hle hsurj p hp

end CycleQ2HomogeneousIdealOpen
end

#print axioms CycleQ2HomogeneousIdealOpen.exists_multiplication_open

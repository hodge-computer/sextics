import Proposal.GenericIncidenceParameterDefinitions
import Proposal.GenericHomogeneousIdealArithmetic
import Proposal.FermatJacobianHiggsForms

/-!
# The original generic sextic gradient-open certificate

Exact extraction of the original generic namespace from
IncidenceBasepointCharts at pinned aa6b96f. In particular, gradientOpen is
still the original Classical.choose of exists_gradient_open. Its seed
normalization and coordinate-power ideal membership are retained.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2GenericSexticGradient
open MvPolynomial Matrix CycleQ2IncidenceNormalForm CycleQ2IncidenceMonomials
  CycleQ2IncidenceEquations CycleQ2HomogeneousIdealArithmetic

def generators : Fin 5 → Poly CoeffRing := fun j => X j * pderiv j universalF
def degree : Fin 5 → ℕ := fun _ => 6
def purePower : Fin 5 → ℕ := ![6,6,6,6,3]
def coordinatePower : Fin 5 → ℕ := ![30,30,30,30,15]

theorem euler_homogeneous {R : Type*} [CommRing R] {p : Poly R}
    {d : Grade} (hp : HG p d) (j : Fin 5) : HG (X j * pderiv j p) d := by
  classical
  rw [p.as_sum]
  simp only [map_sum,Finset.mul_sum,X_mul_pderiv_monomial]
  apply (weightedHomogeneousSubmodule R fullGrading d).sum_mem
  intro e he
  apply (weightedHomogeneousSubmodule R fullGrading d).nsmul_mem
  exact isWeightedHomogeneous_monomial fullGrading _ _ (hp (mem_support_iff.mp he))

theorem generators_homogeneous (j : Fin 5) : HG (generators j) (degree j,0) :=
  euler_homogeneous (fullInvariantPolynomial_homogeneous 6 X) j

theorem purePower_homogeneous (j : Fin 5) :
    HG ((X j : Poly ℂ)^purePower j) (6,0) := by
  rw [X_pow_eq_monomial]
  apply isWeightedHomogeneous_monomial
  rw [Finsupp.weight_single]
  fin_cases j <;> decide

theorem fermat_homogeneous : HG CycleQ2FermatJacobian.fermat (6,0) :=
  ((((purePower_homogeneous 0).add (purePower_homogeneous 1)).add
    (purePower_homogeneous 2)).add (purePower_homogeneous 3)).add
    (purePower_homogeneous 4)

def fermatCoefficients : FullInvariantIndex 6 → ℂ :=
  fun e => CycleQ2FermatJacobian.fermat.coeff (fullExponentOf e.val)
def seedEvaluation : CoeffRing →+* ℂ := eval fermatCoefficients

theorem universalF_seed : MvPolynomial.map seedEvaluation universalF =
    CycleQ2FermatJacobian.fermat := by
  rw [universalF,map_fullInvariantPolynomial]
  have h : seedEvaluation ∘ (X : FullInvariantIndex 6 → CoeffRing)=fermatCoefficients := by
    funext e
    simp only [Function.comp_apply,seedEvaluation,eval_X]
  rw [h]
  exact fullInvariantPolynomial_of_homogeneous fermat_homogeneous

theorem generators_seed (j : Fin 5) :
    MvPolynomial.map seedEvaluation (generators j) =
      C (CycleQ2FermatJacobian.derivativeScalar j) * X j ^ purePower j := by
  rw [generators,map_mul,map_X,←pderiv_map,universalF_seed,
    CycleQ2FermatJacobian.derivative_eq]
  have hp : purePower j=CycleQ2FermatJacobian.cutoff j+1 := by
    fin_cases j <;> rfl
  rw [hp,pow_succ]
  unfold CycleQ2FermatJacobian.generator
  ring

theorem purePower_seed_mem (j : Fin 5) :
    (X j : Poly ℂ)^purePower j ∈
      generatorIdeal (fun j => MvPolynomial.map seedEvaluation (generators j)) := by
  have h := Ideal.subset_span (Set.mem_range_self
    (f := fun j => MvPolynomial.map seedEvaluation (generators j)) j)
  change MvPolynomial.map seedEvaluation (generators j) ∈
    generatorIdeal (fun j => MvPolynomial.map seedEvaluation (generators j)) at h
  have hh := Ideal.mul_mem_left _ (C ((CycleQ2FermatJacobian.derivativeScalar j)⁻¹)) h
  rwa [generators_seed,←mul_assoc,←map_mul,
    inv_mul_cancel₀ (CycleQ2FermatJacobian.derivativeScalar_ne_zero j),map_one,one_mul] at hh

theorem degree30_divisible (e : FullInvariantIndex 30) :
    ∃ j : Fin 5, purePower j ≤ fullExponentOf e.val j := by
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have hd := e.property.1
  rw [fullExponentOf_apply,show purePower 0=6 by decide] at h0
  rw [fullExponentOf_apply,show purePower 1=6 by decide] at h1
  rw [fullExponentOf_apply,show purePower 2=6 by decide] at h2
  rw [fullExponentOf_apply,show purePower 3=6 by decide] at h3
  rw [fullExponentOf_apply,show purePower 4=3 by decide] at h4
  simp only [fullDegree] at hd
  omega

theorem seed_monomial_mem (e : FullInvariantIndex 30) :
    (monomial (fullExponentOf e.val) 1 : Poly ℂ) ∈
      generatorIdeal (fun j => MvPolynomial.map seedEvaluation (generators j)) := by
  obtain ⟨j,hj⟩ := degree30_divisible e
  have he : Finsupp.single j (purePower j) ≤ fullExponentOf e.val :=
    Finsupp.single_le_iff.mpr hj
  have hm : (monomial (fullExponentOf e.val) 1 : Poly ℂ) =
      X j^purePower j * monomial (fullExponentOf e.val-Finsupp.single j (purePower j)) 1 := by
    rw [X_pow_eq_monomial,monomial_mul,one_mul,add_tsub_cancel_of_le he]
  rw [hm]
  exact Ideal.mul_mem_right _ _ (purePower_seed_mem j)

theorem seed_homogeneous_mem (p : Poly ℂ) (hp : HG p (30,0)) :
    p ∈ generatorIdeal (fun j => MvPolynomial.map seedEvaluation (generators j)) := by
  rw [←fullInvariantPolynomial_of_homogeneous hp]
  apply Ideal.sum_mem
  intro e _
  simpa only [C_mul_monomial,mul_one] using
    Ideal.mul_mem_left (generatorIdeal (fun j => MvPolynomial.map seedEvaluation (generators j)))
      (C (p.coeff (fullExponentOf e.val))) (seed_monomial_mem e)

theorem degree_le (j : Fin 5) : degree j ≤ 30 := by
  change 6≤30
  decide

def coefficientMatrix : Matrix (FullInvariantIndex 30) (Column 30 degree) CoeffRing :=
  multiplicationMatrix generators degree 30

theorem seed_surjective : Function.Surjective (coefficientMatrix.map seedEvaluation).mulVec := by
  rw [coefficientMatrix,multiplicationMatrix_map]
  exact multiplication_surjective_of_membership _ degree
    (fun j => homogeneous_map _ (generators_homogeneous j)) 30 degree_le seed_homogeneous_mem

theorem exists_gradient_open : ∃ s : CoeffRing, seedEvaluation s=1 ∧
    ∀ (S : Type) [CommRing S] (φ : CoeffRing →+* S), IsUnit (φ s) →
      Function.Surjective (coefficientMatrix.map φ).mulVec := by
  exact CycleQ2HomogeneousIdealOpen.exists_multiplication_open seedEvaluation
    (C : ℂ →+* CoeffRing) (fun x => by simp only [seedEvaluation,eval_C]) generators degree
    generators_homogeneous 30 degree_le seed_homogeneous_mem

def gradientOpen : CoeffRing := Classical.choose exists_gradient_open

theorem gradientOpen_seed : seedEvaluation gradientOpen=1 :=
  (Classical.choose_spec exists_gradient_open).1

theorem gradientOpen_ne_zero : gradientOpen ≠ 0 := by
  intro hz
  have h := gradientOpen_seed
  rw [hz,map_zero] at h
  exact zero_ne_one h

theorem homogeneous_mem_of_open {S : Type} [CommRing S]
    (φ : CoeffRing →+* S) (hs : IsUnit (φ gradientOpen))
    (p : Poly S) (hp : HG p (30,0)) :
    p ∈ generatorIdeal (fun j => MvPolynomial.map φ (generators j)) := by
  have h := (Classical.choose_spec exists_gradient_open).2 S φ hs
  rw [coefficientMatrix,multiplicationMatrix_map] at h
  exact membership_of_multiplication_surjective _ degree
    (fun j => homogeneous_map _ (generators_homogeneous j)) 30 degree_le h p hp

theorem coordinatePower_homogeneous {S : Type*} [CommRing S] (j : Fin 5) :
    HG ((X j : Poly S)^coordinatePower j) (30,0) := by
  rw [X_pow_eq_monomial]
  apply isWeightedHomogeneous_monomial
  rw [Finsupp.weight_single]
  fin_cases j <;> decide

theorem coordinate_power_mem {S : Type} [CommRing S]
    (φ : CoeffRing →+* S) (hs : IsUnit (φ gradientOpen)) (j : Fin 5) :
    (X j : Poly S)^coordinatePower j ∈
      generatorIdeal (fun j => MvPolynomial.map φ (generators j)) :=
  homogeneous_mem_of_open φ hs _ (coordinatePower_homogeneous j)

/-- Every faithful coefficient specialization, including the actual generic
field and its field extensions, has no nonzero common zero of all five
partial derivatives. The polynomial is the complete invariant sextic. -/
theorem nonzero_gradient_of_injective {K : Type} [Field K]
    (φ : CoeffRing →+* K) (hφ : Function.Injective φ) (x : Fin 5 → K)
    (hx : ∃ j, x j ≠ 0) :
    ∃ j, eval x (pderiv j (MvPolynomial.map φ universalF)) ≠ 0 := by
  have hs : IsUnit (φ gradientOpen) := isUnit_iff_ne_zero.mpr
    (fun hz => gradientOpen_ne_zero (hφ (hz.trans (map_zero φ).symm)))
  by_contra! hzero
  have hle : generatorIdeal (fun j => MvPolynomial.map φ (generators j)) ≤
      RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change eval x (MvPolynomial.map φ (generators j))=0
    rw [generators,map_mul,map_X,←pderiv_map,map_mul,eval_X,hzero j,mul_zero]
  obtain ⟨j,hj⟩ := hx
  have hz := hle (coordinate_power_mem φ hs j)
  change eval x ((X j)^coordinatePower j)=0 at hz
  rw [map_pow,eval_X] at hz
  exact (pow_ne_zero _ hj) hz

/-- The preceding condition holds over every field extension of the actual
independent-coefficient fraction field. In particular, passing to a finite
field that carries an incidence solution introduces no new smoothness
assumption about the sextic. -/
theorem nonzero_gradient_over_fraction_extension {K : Type} [Field K]
    [Algebra (FractionRing CoeffRing) K] (x : Fin 5 → K)
    (hx : ∃ j, x j ≠ 0) :
    ∃ j, eval x (pderiv j (MvPolynomial.map
      ((algebraMap (FractionRing CoeffRing) K).comp
        (algebraMap CoeffRing (FractionRing CoeffRing))) universalF)) ≠ 0 :=
  nonzero_gradient_of_injective _
    ((algebraMap (FractionRing CoeffRing) K).injective.comp
      (IsFractionRing.injective CoeffRing (FractionRing CoeffRing))) x hx

end CycleQ2GenericSexticGradient
end

#print axioms CycleQ2GenericSexticGradient.gradientOpen_seed
#print axioms CycleQ2GenericSexticGradient.coordinate_power_mem

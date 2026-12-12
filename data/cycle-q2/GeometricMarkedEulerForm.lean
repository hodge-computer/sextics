import Proposal.IncidenceGradedNormalForms
import Proposal.GeometricCartierOrbit
import Proposal.GeometricMarkedDoublePole
import HodgeComputer.Constructions.CechDeRham.KunnethPushforward
import Mathlib.RingTheory.Localization.FractionRing

/-! # Invariance of the marked rational form before taking the weighted residue -/

noncomputable section

namespace CycleQ2MarkedEulerForm
open MvPolynomial HodgeComputer.CechDeRham CycleQ2SeedCyclicAction CycleQ2IncidenceNormalForm
open CycleQ2GeometricIncidenceProj (geometricWeight)

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

private def eulerCoefficients (K : Type) [Field K] (i : Fin 5) : K :=
  (-1)^i.val * (geometricWeight i : K)

/-- Contraction of the five-coordinate volume with the weighted Euler vector field. -/
def eulerForm (x : Fin 5 → A) : deRhamModule K A 4 :=
  ∑ i, (eulerCoefficients K i • x i) •
    exteriorPower.ιMulti A 4 (KaehlerDifferential.D K A ∘ x ∘ i.succAbove)

private theorem exact_four (σ : A →ₐ[K] A) (a : Fin 4 → A) :
    deRhamMap σ 4 (exteriorPower.ιMulti A 4 (KaehlerDifferential.D K A ∘ a)) =
      exteriorPower.ιMulti A 4 (KaehlerDifferential.D K A ∘ (σ ∘ a)) := by
  apply Subtype.ext
  change deRhamAlgMap σ (ExteriorAlgebra.ιMulti A 4 (KaehlerDifferential.D K A ∘ a)) =
    ExteriorAlgebra.ιMulti A 4 (KaehlerDifferential.D K A ∘ (σ ∘ a))
  simp [ExteriorAlgebra.ιMulti_apply, Function.comp_def, Matrix.vecTail, kaehlerMap_D]

private theorem eulerForm_character (σ : A →ₐ[K] A) (x : Fin 5 → A) (u : Fin 5 → K)
    (hx : ∀ i, σ (x i) = u i • x i) :
    deRhamMap σ 4 (eulerForm x) = (algebraMap K A (∏ i, u i)) • eulerForm x := by
  rw [eulerForm, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let D := KaehlerDifferential.D K A
  have hg : D ∘ (σ ∘ (x ∘ i.succAbove)) =
      fun j => algebraMap K A (u (i.succAbove j)) • (D ∘ x ∘ i.succAbove) j := by
    funext j
    change D (σ (x (i.succAbove j))) = _
    rw [hx, Derivation.map_smul, IsScalarTower.algebraMap_smul]
    rfl
  rw [deRhamMap_smul, exact_four, hg, AlternatingMap.map_smul_univ, smul_smul,
    smul_smul, map_smul, hx, Fin.prod_univ_succAbove u i, map_mul, map_prod]
  simp only [Algebra.smul_def]
  congr 1
  ring

abbrev PolynomialRing (K : Type) [Field K] := MvPolynomial (Fin 5) K
abbrev Ambient (K : Type) [Field K] := FractionRing (PolynomialRing K)
private abbrev v := algebraMap (PolynomialRing K) (Ambient K)
private abbrev x (i : Fin 5) : Ambient K := v (X i)

private theorem inverse (z : K) (hz : z^3 = 1) :
    (polynomialAction (z^2)).comp (polynomialAction z) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  have hz' : C z ^ 3 = (1 : PolynomialRing K) := by rw [← map_pow, hz, map_one]
  have hz6 : C z ^ 6 = (1 : PolynomialRing K) := by
    rw [show 6 = 3*2 by decide, pow_mul, hz', one_pow]
  fin_cases i <;> norm_num [polynomialAction, actionValues] <;> ring_nf <;> simp [hz', hz6]

private def diagonal (z : K) (hz : z^3 = 1) : PolynomialRing K ≃ₐ[K] PolynomialRing K :=
  AlgEquiv.ofAlgHom (polynomialAction z) (polynomialAction (z^2)) (by
    have h := inverse (z^2) (by rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow])
    have hr : (z^2)^2 = z := by rw [← pow_mul, show 2*2=3+1 by decide, pow_succ, hz, one_mul]
    simpa only [hr] using h) (inverse z hz)

/-- Pullback by the physical diagonal automorphism on rational functions on the cone. -/
def action (z : K) (hz : z^3=1) : Ambient K ≃ₐ[K] Ambient K :=
  IsFractionRing.algEquivOfAlgEquiv (diagonal z hz)

private theorem action_value (z : K) (hz : z^3=1) (p : PolynomialRing K) :
    action z hz (v p) = v (polynomialAction z p) := by
  apply IsFractionRing.algEquivOfAlgEquiv_algebraMap

/-- The monic term in the weight-two variable keeps the pole equation nonzero. -/
theorem pole_equation_ne_zero (c : FullSexticTailIndex → K) : v (normalizedFullSextic c) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (PolynomialRing K) (Ambient K))).mpr
    (normalizedFullSextic_leading_data c).2.ne_zero

/-- The homogeneous rational four-form for the first upper column of the matrix enumeration. -/
def markedForm (c : FullSexticTailIndex → K) : deRhamModule K (Ambient K) 4 :=
  let P := weightedHomogeneousComponent ![1, 1, 1, 1, 2] 6
    (monomial (CycleQ2FermatJacobian.exponent (CycleQ2FermatHiggs.basisMonomial 0)) (1 : K))
  (v P / v (normalizedFullSextic c)^2) • eulerForm x

/-- Invariance holds in the ambient de Rham complex before applying a residue map. -/
theorem markedForm_fixed (z : K) (hz : z^3=1) (c : FullSexticTailIndex → K) :
    deRhamMap (action z hz).toAlgHom 4 (markedForm c) = markedForm c := by
  let u : Fin 5 → K := ![z^2,z^2,z,1,1]
  have hx (i : Fin 5) : (action z hz).toAlgHom (x i) = u i • x i := by
    change action z hz (v (X i)) = _
    rw [action_value, polynomialAction_X, Algebra.smul_def]
    have hbase (k : K) : v (C k) = algebraMap K (Ambient K) k :=
      (IsScalarTower.algebraMap_apply K (PolynomialRing K) (Ambient K) k).symm
    fin_cases i <;> simp [actionValues, u, x, map_mul, hbase]
  have hf : polynomialAction z (normalizedFullSextic c) = normalizedFullSextic c := by
    simpa using polynomialAction_homogeneous z hz _ 6 0 (normalizedFullSextic_homogeneous c)
  have hP : polynomialAction z (X 2 * X 3^3 * X 4) = C z * (X 2 * X 3^3 * X 4) := by
    simp [polynomialAction, actionValues, mul_assoc]
  have hscalar : algebraMap K (Ambient K) z * algebraMap K (Ambient K) (∏ i, u i) = 1 := by
    rw [← map_mul]
    have h : z * ∏ i, u i = 1 := by
      rw [show (∏ i, u i) = z^2*z^2*z by simp [u, Fin.prod_univ_succ, mul_assoc]]
      calc
        _ = (z^3)^2 := by ring
        _ = 1 := by rw [hz, one_pow]
    rw [h, map_one]
  rw [markedForm, CycleQ2MarkedDoublePole.first_monomial, deRhamMap_smul, eulerForm_character (action z hz).toAlgHom x u hx, smul_smul]
  congr 1
  change (action z hz) (v (X 2 * X 3^3 * X 4) / v (normalizedFullSextic c)^2) * _ = _
  rw [map_div₀, map_pow, action_value, action_value, hf, hP, map_mul]
  have hbase : v (C z) = algebraMap K (Ambient K) z :=
    (IsScalarTower.algebraMap_apply K (PolynomialRing K) (Ambient K) z).symm
  rw [hbase, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (norm := ring) (v (X 2 * X 3^3 * X 4) * (v (normalizedFullSextic c)^2)⁻¹) * hscalar

end CycleQ2MarkedEulerForm
end

#print axioms CycleQ2MarkedEulerForm.markedForm_fixed

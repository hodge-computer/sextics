import Proposal.GenericCyclicPolynomialAction

/-!
# The required character is the actual polynomial eigenspace

For an order-three root different from one, a weighted homogeneous
polynomial has full character one exactly when its original diagonal
substitution multiplies it by that root. This supplies the algebraic
identification required by the concrete 33-monomial frame theorem.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2GenericCharacterOnePolynomial
open MvPolynomial
open CycleQ2IncidenceNormalForm
open CycleQ2GeometricIncidenceProj
open CycleQ2SeedCyclicAction

variable {K : Type*} [Field K] (z : K)

theorem action_coeff (p : MvPolynomial (Fin 5) K) (e : FullExponent) :
    (polynomialAction z p).coeff e = z ^ characterExponent e * p.coeff e := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [polynomialAction_monomial, coeff_C_mul]
    by_cases h : d = e
    · subst d
      rfl
    · simp [coeff_monomial, h]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add, mul_add]

variable (hz : z ^ 3 = 1) (hz1 : z ≠ 1)

include hz hz1 in
private theorem square_ne : z ^ 2 ≠ z := by
  intro h
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hz
    exact zero_ne_one hz
  have he : z * z = z * 1 := by simpa only [pow_two, mul_one] using h
  exact hz1 (mul_left_cancel₀ hz0 he)

include hz hz1 in
theorem character_one_of_eigen {n : ℕ} {p : MvPolynomial (Fin 5) K}
    (hp : p.IsWeightedHomogeneous geometricWeight n)
    (he : polynomialAction z p = C z * p) :
    p.IsWeightedHomogeneous fullGrading (n,1) := by
  intro e hec
  have hc := congrArg (fun P : MvPolynomial (Fin 5) K => P.coeff e) he
  rw [action_coeff, coeff_C_mul] at hc
  have hc' : z ^ characterExponent e = z := mul_right_cancel₀ hec hc
  rw [pow_eq_mod_three z hz] at hc'
  have hmod : characterExponent e % 3 = 1 := by
    have hb : characterExponent e % 3 < 3 := Nat.mod_lt _ (by decide)
    have hc : characterExponent e % 3 = 0 ∨ characterExponent e % 3 = 1 ∨
        characterExponent e % 3 = 2 := by omega
    rcases hc with hc | hc | hc
    · rw [hc, pow_zero] at hc'
      exact False.elim (hz1 hc'.symm)
    · exact hc
    · rw [hc] at hc'
      exact False.elim (square_ne z hz hz1 hc')
  rw [fullGrading_weight]
  apply Prod.ext
  · have hd := hp hec
    simpa only [geometricWeight_weight] using hd
  · apply ZMod.val_injective 3
    simpa only [ZMod.val_natCast, ZMod.val_one, characterExponent] using hmod

include hz in
theorem eigen_of_character_one {n : ℕ} {p : MvPolynomial (Fin 5) K}
    (hp : p.IsWeightedHomogeneous fullGrading (n,1)) :
    polynomialAction z p = C z * p := by
  simpa only [ZMod.val_one, pow_one] using polynomialAction_homogeneous z hz p n 1 hp

include hz hz1 in
theorem character_one_iff_eigen {n : ℕ} {p : MvPolynomial (Fin 5) K}
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    p.IsWeightedHomogeneous fullGrading (n,1) ↔ polynomialAction z p = C z * p :=
  ⟨eigen_of_character_one z hz, character_one_of_eigen z hz hz1 hp⟩

end CycleQ2GenericCharacterOnePolynomial

#print axioms CycleQ2GenericCharacterOnePolynomial.character_one_iff_eigen

import HodgeComputer.Constructions.EllipticPoints.CyclicProduct

/-!
# Descent along the degree-six projection

On the cyclic product use a = 1 and v⁶ = -G. Substituting -G in place
of v⁶ can only decrease the total degree.
-/

noncomputable section
namespace EllipticPoints.Explicit.Cyclic
open MvPolynomial EllipticPoints.Projective EllipticPoints.Affine CyclicCover.Skew

theorem degree_g : g.totalDegree ≤ 6 := by
  have h : ((MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2 : Poly)).totalDegree ≤ 2 := by
    apply (totalDegree_sub _ _).trans
    simp
  have h₁ : ((MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : Poly)).totalDegree ≤ 3 := by
    apply (totalDegree_mul _ _).trans
    simp
  have h₂ : ((MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 : Poly)).totalDegree ≤ 3 := by
    apply (totalDegree_mul _ _).trans
    apply (Nat.add_le_add_right (totalDegree_mul _ _) _).trans
    simp
  unfold g
  apply (totalDegree_add _ _).trans
  apply max_le
  · repeat' first | apply (totalDegree_add _ _).trans | apply max_le | solve | simp
  · apply (totalDegree_mul _ _).trans
    refine Nat.add_le_add h₂ (show _ ≤ 3 from ?_)
    apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      exact max_le (by simp) h₁
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      exact h.trans (by decide)

abbrev Exponent := Index →₀ ℕ

def term (m : Exponent) (a : ℂ) : Poly :=
  C a * (MvPolynomial.X 0 ^ m 1 * MvPolynomial.X 1 ^ m 2 *
    MvPolynomial.X 2 ^ m 3 * MvPolynomial.X 3 ^ m 4) * (-g)^(m 5 / 6)

def descend (p : P) : Poly := ∑ m ∈ p.support, term m (p.coeff m)

theorem term_degree (m : Exponent) (a : ℂ) : (term m a).totalDegree ≤ m.degree := by
  have hp : ((-g)^(m 5 / 6)).totalDegree ≤ m 5 := by
    apply (totalDegree_pow _ _).trans
    rw [totalDegree_neg]
    exact (Nat.mul_le_mul_left _ degree_g).trans (Nat.div_mul_le_self _ _)
  rw [Finsupp.degree_eq_sum]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change _ ≤ m 0 + (m 1 + (m 2 + (m 3 + (m 4 + m 5))))
  unfold term
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (totalDegree_mul _ _) hp).trans
  rw [totalDegree_C,zero_add]
  apply (Nat.add_le_add_right (totalDegree_mul _ _) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right (totalDegree_mul _ _) _) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (totalDegree_mul _ _) _) _) _).trans
  simp only [totalDegree_X_pow]
  omega

theorem degree_descend {p : P} {d : ℕ} (hp : p.IsHomogeneous d) :
    (descend p).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro m hm
  apply (term_degree _ _).trans
  rw [Finsupp.degree_eq_weight_one]
  exact (hp (mem_support_iff.mp hm)).le

variable (χ : ℂ) (hχ : χ^6 = -1)

include hχ in
theorem sixth : (chartCoord χ 5)^6 = polyMap (-g) := by
  change (algebraMap ℂ U χ * j W)^6 = polyMap (-g)
  rw [mul_pow,← map_pow,hχ,map_neg,map_one,neg_one_mul,← map_pow,W_six,map_neg]
  rfl

include hχ in
theorem eval_term (m : Exponent) (a : ℂ) (hm : 6 ∣ m 5) :
    polyMap (term m a) = aeval (chartCoord χ) (monomial m a) := by
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hf (i : Fin 4) : polyMap (MvPolynomial.X i) = coord i := rfl
  have hc : polyMap (C a) = algebraMap ℂ U a := polyMap.commutes a
  simp only [term,map_mul,map_pow,hf,hc,← sixth χ hχ,← pow_mul,Nat.mul_div_cancel' hm,
    Fin.prod_univ_succ, Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  simp [chartCoord,atOne]
  ring

include hχ in
theorem eval_product {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 6) (p : P) :
    polyMap (descend (product ζ p)) = aeval (chartCoord χ) (product ζ p) := by
  rw [descend,map_sum]
  conv_rhs => rw [← (product ζ p).support_sum_monomial_coeff,map_sum]
  exact Finset.sum_congr rfl fun _ hm => eval_term χ hχ _ _ (multiple hζ hm)

end EllipticPoints.Explicit.Cyclic

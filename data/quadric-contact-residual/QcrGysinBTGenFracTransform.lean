import Proposal.QcrGysinBTMonicFractions

/-!
# Finite denominator transformation algebra

Appendix E is reproduced verbatim. The six-coordinate block matrix, its relation
and determinant, the homogeneous geometric multipliers with their leading terms,
and the exact coefficient theorem of blueprint §5.1 are proved below.

The arbitrary-matrix map on the full principal-localization quotient is not
constructed here. `matrixTopKoszulToFraction` only descends through the
first-power Koszul relations. Extending it compatibly through denominator
powers and identifying the resulting colimit with `GenFrac` remain necessary
before the block relation can be used as a generalized-fraction transformation.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace QcrGysinBTGenFracTransform

def geometricQuotient {R : Type*} [CommRing R] (u v : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, u ^ i * (-v) ^ (n - 1 - i)

theorem power_reduction {R : Type*} [CommRing R] (u v : R) (n : ℕ) :
    u ^ n = geometricQuotient u v n * (u + v) + (-v) ^ n := by
  simpa only [geometricQuotient, sub_neg_eq_add] using
    (eq_sub_iff_add_eq.mp (geom_sum₂_mul u (-v) n)).symm
theorem linear_combination_power_mem {R : Type*} [CommRing R]
    (I : Ideal R) (x y a b : R) (m n : ℕ)
    (hx : x ^ m ∈ I) (hy : y ^ n ∈ I) :
    (a * x + b * y) ^ (m + n - 1) ∈ I := by
  exact I.add_pow_add_pred_mem_of_pow_mem
    (by simpa only [mul_pow] using I.mul_mem_left (a ^ m) hx)
    (by simpa only [mul_pow] using I.mul_mem_left (b ^ n) hy)

theorem power_mem_of_relation {R : Type*} [CommRing R]
    (I : Ideal R) (u v : R) (n : ℕ)
    (hG : u + v ∈ I) (hv : (-v) ^ n ∈ I) :
    u ^ n ∈ I := by
  rw [power_reduction u v n]
  exact I.add_mem (I.mul_mem_left _ hG) hv

section BlockMatrix

variable {R : Type*} [CommRing R]

/-- Two distinguished denominators followed by four ordered normal denominators. -/
def sixTuple (x z : R) (G : Fin 4 → R) : Fin 6 → R :=
  Sum.elim ![x, z] G ∘ (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm

omit [CommRing R] in
theorem sixTuple_eq_vec (x z : R) (G : Fin 4 → R) :
    sixTuple x z G = ![x, z, G 0, G 1, G 2, G 3] := by
  funext i
  fin_cases i <;> rfl

/-- The explicit lower block triangular transformation matrix. -/
def blockTransformMatrix (U V Q : Fin 4 → R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0
      (Matrix.of (fun k j ↦ if j = 0 then U k else V k)) (Matrix.diagonal Q))

theorem blockTransformMatrix_det (U V Q : Fin 4 → R) :
    (blockTransformMatrix U V Q).det = ∏ k, Q k := by
  rw [blockTransformMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_diagonal, one_mul]

theorem blockTransformMatrix_mulVec (x z : R) (G U V Q : Fin 4 → R) :
    (blockTransformMatrix U V Q).mulVec (sixTuple x z G) =
      sixTuple x z (fun k ↦ U k * x + V k * z + Q k * G k) := by
  funext j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).surjective j
  simp only [blockTransformMatrix, sixTuple, Matrix.mulVec, dotProduct,
    Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply]
  rw [← (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).sum_comp]
  simp only [Equiv.symm_apply_apply]
  change (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0
    (Matrix.of (fun k j ↦ if j = 0 then U k else V k))
    (Matrix.diagonal Q)).mulVec (Sum.elim ![x, z] G) i = _
  rw [Matrix.fromBlocks_mulVec]
  cases i with
  | inl i => simp
  | inr k =>
    change (∑ j : Fin 2, (if j = 0 then U k else V k) * (![x, z] j)) +
      (Matrix.diagonal Q).mulVec G k = _
    rw [Fin.sum_univ_two, Matrix.mulVec_diagonal]
    simp

end BlockMatrix

section CoordinatePowers

variable {R : Type*} [CommRing R]

theorem neg_power_mem_coordinate_powers (x z H : R) (a b : ℕ)
    (hH : H ∈ Ideal.span {x, z}) :
    (-H) ^ (a + b - 1) ∈ Ideal.span {x ^ a, z ^ b} := by
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp ((Ideal.span {x, z}).neg_mem hH)
  rw [← huv]
  apply linear_combination_power_mem
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)

/-- The two coefficients of the finite coordinate-power remainder. -/
def coordinatePowerCoeffs (x z H : R) (a b : ℕ)
    (hH : H ∈ Ideal.span {x, z}) : Fin 2 → R :=
  let h := Ideal.mem_span_pair.mp (neg_power_mem_coordinate_powers x z H a b hH)
  ![h.choose, h.choose_spec.choose]

theorem coordinatePowerCoeffs_relation (x z H : R) (a b : ℕ)
    (hH : H ∈ Ideal.span {x, z}) :
    coordinatePowerCoeffs x z H a b hH 0 * x ^ a +
      coordinatePowerCoeffs x z H a b hH 1 * z ^ b = (-H) ^ (a + b - 1) :=
  (Ideal.mem_span_pair.mp
    (neg_power_mem_coordinate_powers x z H a b hH)).choose_spec.choose_spec

/-- Six-variable homogeneous coordinate ring. -/
abbrev S₆ (L : Type*) [CommRing L] := MvPolynomial (Fin 6) L

variable {L : Type*} [CommRing L]

/-- The normal coordinate, after the two distinguished coordinates. -/
def Y (k : Fin 4) : S₆ L := MvPolynomial.X (Fin.natAdd 2 k)

/-- The finite geometric multiplier in the coordinate-power transformation. -/
def coordinateQuotient (H : Fin 4 → S₆ L) (d : Fin 4 → ℕ) (a b : ℕ)
    (k : Fin 4) : S₆ L :=
  geometricQuotient (Y k ^ d k) (H k) (a + b - 1)

/-- The ordered six-denominator block transformation. -/
def T_mat (H : Fin 4 → S₆ L) (d : Fin 4 → ℕ) (a b : ℕ)
    (hH : ∀ k, H k ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}) :
    Matrix (Fin 6) (Fin 6) (S₆ L) :=
  blockTransformMatrix
    (fun k ↦ coordinatePowerCoeffs _ _ (H k) a b (hH k) 0)
    (fun k ↦ coordinatePowerCoeffs _ _ (H k) a b (hH k) 1)
    (coordinateQuotient H d a b)

theorem T_mat_det (H : Fin 4 → S₆ L) (d : Fin 4 → ℕ) (a b : ℕ)
    (hH : ∀ k, H k ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}) :
    (T_mat H d a b hH).det = ∏ k, coordinateQuotient H d a b k :=
  blockTransformMatrix_det _ _ _

theorem T_mat_mulVec (G H : Fin 4 → S₆ L) (d : Fin 4 → ℕ) (a b : ℕ)
    (hH : ∀ k, H k ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1})
    (hG : ∀ k, G k = Y k ^ d k + H k) :
    (T_mat H d a b hH).mulVec
        (sixTuple (MvPolynomial.X 0 ^ a) (MvPolynomial.X 1 ^ b) G) =
      sixTuple (MvPolynomial.X 0 ^ a) (MvPolynomial.X 1 ^ b)
        (fun k ↦ Y k ^ (d k * (a + b - 1))) := by
  rw [T_mat, blockTransformMatrix_mulVec]
  congr 1
  funext k
  rw [coordinatePowerCoeffs_relation, hG, coordinateQuotient, pow_mul]
  exact (add_comm _ _).trans (power_reduction (Y k ^ d k) (H k) (a + b - 1)).symm

end CoordinatePowers

section LeadingTerms

open MvPolynomial
variable {L σ : Type*} [CommRing L]

theorem geometricQuotient_homogeneous (u v : MvPolynomial σ L) (d n : ℕ)
    (hu : u.IsHomogeneous d) (hv : v.IsHomogeneous d) :
    (geometricQuotient u v n).IsHomogeneous (d * (n - 1)) := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
  convert (hu.pow i).mul (hv.neg.pow (n - 1 - i)) using 1
  rw [← Nat.mul_add, Nat.add_sub_of_le hi']

theorem geometricQuotient_term_degree (j : σ) (H : MvPolynomial σ L) (d N i : ℕ) :
    (((X j ^ d) ^ i) * (-H) ^ (N - 1 - i)).degreeOf j ≤
      d * i + H.degreeOf j * (N - 1 - i) := by
  rcases subsingleton_or_nontrivial L with h | h
  · rw [Subsingleton.elim ((X j ^ d) ^ i * (-H) ^ (N - 1 - i)) 0, degreeOf_zero]
    exact Nat.zero_le _
  refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ?_ ?_)
  · simpa [pow_mul, Nat.mul_comm] using
      (degreeOf_pow_le j (X j : MvPolynomial σ L) (d * i))
  · simpa [degreeOf_neg, Nat.mul_comm] using (degreeOf_pow_le j (-H) (N - 1 - i))

theorem geometricQuotient_degree_le (j : σ) (H : MvPolynomial σ L) (d N : ℕ)
    (hH : H.degreeOf j < d) :
    (geometricQuotient (X j ^ d) H N).degreeOf j ≤ d * (N - 1) := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro i hi
  have hi' : i ≤ N - 1 := by have := Finset.mem_range.mp hi; omega
  have hsub := Nat.sub_add_cancel hi'
  have hdeg := geometricQuotient_term_degree j H d N i
  nlinarith

/-- At or above its top normal degree the finite quotient is exactly its leading monomial. -/
theorem geometricQuotient_coeff_top (j : σ) (H : MvPolynomial σ L) (d N : ℕ)
    (hH : H.degreeOf j < d) (hN : 0 < N) (m : σ →₀ ℕ)
    (hm : d * (N - 1) ≤ m j) :
    (geometricQuotient (X j ^ d) H N).coeff m =
      (X j ^ (d * (N - 1)) : MvPolynomial σ L).coeff m := by
  rw [geometricQuotient, coeff_sum]
  trans (((X j ^ d) ^ (N - 1)) * (-H) ^ (N - 1 - (N - 1))).coeff m
  · apply Finset.sum_eq_single (N - 1)
    · intro i hi hne
      have hi' : i < N - 1 := by have := Finset.mem_range.mp hi; omega
      have hsub : N - 1 - i + i = N - 1 := Nat.sub_add_cancel (by omega)
      have hdeg := geometricQuotient_term_degree j H d N i
      apply notMem_support_iff.mp
      apply notMem_support_of_degreeOf_lt j
      nlinarith
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · simp [pow_mul]

theorem geometricQuotient_leading_coeff (j : σ) (H : MvPolynomial σ L) (d N : ℕ)
    (hH : H.degreeOf j < d) (hN : 0 < N) :
    (geometricQuotient (X j ^ d) H N).coeff (Finsupp.single j (d * (N - 1))) = 1 := by
  classical
  rw [geometricQuotient_coeff_top j H d N hH hN _ (by simp), coeff_X_pow]
  simp

theorem geometricQuotient_other_support_lt (j : σ) (H : MvPolynomial σ L) (d N : ℕ)
    (hH : H.degreeOf j < d) (hN : 0 < N) (m : σ →₀ ℕ)
    (hm : m ∈ (geometricQuotient (X j ^ d) H N).support)
    (hne : m ≠ Finsupp.single j (d * (N - 1))) : m j < d * (N - 1) := by
  classical
  by_contra hlt
  have hc := geometricQuotient_coeff_top j H d N hH hN m (by omega)
  rw [coeff_X_pow, ite_eq_right (Ne.symm hne)] at hc
  exact mem_support_iff.mp hm hc

theorem geometricQuotient_degree_zero (i j : σ) (H : MvPolynomial σ L) (d N : ℕ)
    (hij : i ≠ j) (hH : H.degreeOf i = 0) :
    (geometricQuotient (X j ^ d) H N).degreeOf i = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro r _
  apply (degreeOf_mul_le _ _ _).trans
  have hx := degreeOf_pow_le i (X j ^ d : MvPolynomial σ L) r
  have hh := degreeOf_pow_le i (-H) (N - 1 - r)
  simp only [degreeOf_X_pow_of_ne d hij, mul_zero] at hx
  simp only [degreeOf_neg, hH, mul_zero] at hh
  omega

end LeadingTerms

section CoefficientProducts

open MvPolynomial
variable {L σ : Type*} [CommRing L]

/-- Multiplication only samples coefficients above the complementary degree bound. -/
theorem coeff_mul_congr_above (p q q' : MvPolynomial σ L) (j : σ) (b t : ℕ)
    (hp : p.degreeOf j ≤ b) (m : σ →₀ ℕ) (hm : b + t ≤ m j)
    (hq : ∀ u : σ →₀ ℕ, t ≤ u j → q.coeff u = q'.coeff u) :
    (p * q).coeff m = (p * q').coeff m := by
  classical
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hpu : p.coeff u.1 = 0
  · simp [hpu]
  have hdeg := (le_degreeOf_of_mem_support j (mem_support_iff.mpr hpu)).trans hp
  have hsum := congrArg (fun x : σ →₀ ℕ ↦ x j)
    (Finset.HasAntidiagonal.mem_antidiagonal.mp hu)
  rw [Finsupp.add_apply] at hsum
  rw [hq u.2 (by omega)]

theorem coeff_prod_congr_above {ι : Type*} (s : Finset ι) (v : ι → σ)
    (q q' : ι → MvPolynomial σ L) (b t : ι → ℕ) (m : σ →₀ ℕ)
    (hm : ∀ i ∈ s, b i + t i ≤ m (v i))
    (hq : ∀ i ∈ s, ∀ u : σ →₀ ℕ, t i ≤ u (v i) → (q i).coeff u = (q' i).coeff u)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (q j).degreeOf (v i) = 0 ∧ (q' j).degreeOf (v i) = 0)
    (p : MvPolynomial σ L) (hp : ∀ i ∈ s, p.degreeOf (v i) ≤ b i) :
    (p * ∏ i ∈ s, q i).coeff m = (p * ∏ i ∈ s, q' i).coeff m := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    have hpq : (p * ∏ i ∈ s, q i).degreeOf (v k) ≤ b k := by
      apply (degreeOf_mul_le _ _ _).trans
      have hz : (∏ i ∈ s, q i).degreeOf (v k) = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc
          _ ≤ ∑ i ∈ s, (q i).degreeOf (v k) := degreeOf_prod_le _ _ _
          _ = 0 := Finset.sum_eq_zero (fun i hi ↦
            (hc k (by simp) i (by simp [hi]) (by aesop)).1)
      simpa [hz] using hp k (by simp)
    have step := coeff_mul_congr_above (p * ∏ i ∈ s, q i) (q k) (q' k)
      (v k) (b k) (t k) hpq m (hm k (by simp)) (hq k (by simp))
    have step' := ih (fun i hi ↦ hm i (by simp [hi]))
      (fun i hi ↦ hq i (by simp [hi]))
      (fun i hi j hj hij ↦ hc i (by simp [hi]) j (by simp [hj]) hij)
      (p * q' k) (by
        intro i hi
        apply (degreeOf_mul_le _ _ _).trans
        simpa [(hc i (by simp [hi]) k (by simp) (by aesop)).2]
          using hp i (by simp [hi]))
    calc
      _ = ((p * ∏ i ∈ s, q i) * q k).coeff m := by rw [mul_comm (q k), ← mul_assoc]
      _ = ((p * ∏ i ∈ s, q i) * q' k).coeff m := step
      _ = ((p * q' k) * ∏ i ∈ s, q i).coeff m := by rw [mul_right_comm]
      _ = ((p * q' k) * ∏ i ∈ s, q' i).coeff m := step'
      _ = _ := by rw [mul_assoc]

end CoefficientProducts

section SixVariableMonomials

open MvPolynomial

theorem normalIndex_ne_zero (k : Fin 4) : Fin.natAdd 2 k ≠ (0 : Fin 6) := by
  intro h
  have := congrArg Fin.val h
  simp at this

theorem normalIndex_ne_one (k : Fin 4) : Fin.natAdd 2 k ≠ (1 : Fin 6) := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

/-- Exponent vector of a monomial in the ordered six coordinates. -/
def sixExponents (A B : ℕ) (e : Fin 4 → ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.single 0 A + Finsupp.single 1 B + ∑ k, Finsupp.single (Fin.natAdd 2 k) (e k)

theorem sixExponents_normal (A B : ℕ) (e : Fin 4 → ℕ) (k : Fin 4) :
    sixExponents A B e (Fin.natAdd 2 k) = e k := by
  simp only [sixExponents, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.single_apply, Ne.symm (normalIndex_ne_zero k), Ne.symm (normalIndex_ne_one k),
    ↓reduceIte, zero_add, Fin.natAdd_inj 2]
  simp

theorem sixExponents_zero (A B : ℕ) (e : Fin 4 → ℕ) : sixExponents A B e 0 = A := by
  simp [sixExponents, normalIndex_ne_zero]

theorem sixExponents_one (A B : ℕ) (e : Fin 4 → ℕ) : sixExponents A B e 1 = B := by
  simp [sixExponents, normalIndex_ne_one]

theorem sixExponents_eq_iff (A B A' B' : ℕ) (e e' : Fin 4 → ℕ) :
    sixExponents A B e = sixExponents A' B' e' ↔ A = A' ∧ B = B' ∧ e = e' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa only [sixExponents_zero] using congrArg (fun u ↦ u 0) h
    · simpa only [sixExponents_one] using congrArg (fun u ↦ u 1) h
    · funext k
      simpa only [sixExponents_normal] using congrArg (fun u ↦ u (Fin.natAdd 2 k)) h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

variable {L σ ι : Type*} [CommRing L]

theorem prod_X_powers (s : Finset ι) (v : ι → σ) (e : ι → ℕ) :
    (∏ i ∈ s, X (v i) ^ e i : MvPolynomial σ L) =
      monomial (∑ i ∈ s, Finsupp.single (v i) (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]

theorem sixMonomial_eq (c : L) (A B : ℕ) (e : Fin 4 → ℕ) :
    C c * X 0 ^ A * X 1 ^ B * (∏ k, Y k ^ e k) =
      monomial (sixExponents A B e) c := by
  rw [show (∏ k, Y k ^ e k) = (∏ k, X (Fin.natAdd 2 k) ^ e k : S₆ L) from rfl,
    prod_X_powers]
  simp only [X_pow_eq_monomial, C_apply, monomial_mul_monomial, mul_one,
    zero_add, sixExponents]

theorem sixMonomial_normal_degree_le (c : L) (A B : ℕ) (e : Fin 4 → ℕ) (k : Fin 4) :
    (C c * X 0 ^ A * X 1 ^ B * (∏ j, Y j ^ e j)).degreeOf (Fin.natAdd 2 k) ≤ e k := by
  rw [sixMonomial_eq]
  by_cases hc : c = 0
  · simp [hc]
  · rw [degreeOf_monomial_eq _ _ hc, sixExponents_normal]

end SixVariableMonomials

section CoordinateCoefficients

open MvPolynomial
variable {L : Type*} [CommRing L]

theorem normal_degree_zero_of_vars (H : Fin 4 → S₆ L)
    (hvars : ∀ k, (H k).vars ⊆ {0, 1, Fin.natAdd 2 k})
    (i j : Fin 4) (hij : i ≠ j) : (H j).degreeOf (Fin.natAdd 2 i) = 0 := by
  by_contra hdeg
  have hmem := hvars j (mem_vars_iff_degreeOf_ne_zero.mpr hdeg)
  simp [normalIndex_ne_zero, normalIndex_ne_one, Fin.natAdd_inj 2, hij] at hmem

theorem coordinateQuotient_homogeneous (H : Fin 4 → S₆ L) (d : Fin 4 → ℕ)
    (a b : ℕ) (hH : ∀ k, (H k).IsHomogeneous (d k)) (k : Fin 4) :
    (coordinateQuotient H d a b k).IsHomogeneous (d k * (a + b - 1 - 1)) := by
  apply geometricQuotient_homogeneous
  · simpa only [Y, one_mul] using (isHomogeneous_X L (Fin.natAdd 2 k)).pow (d k)
  · exact hH k

theorem coordinateQuotient_homogeneous_of_G (G H : Fin 4 → S₆ L) (d : Fin 4 → ℕ)
    (a b : ℕ) (hG : ∀ k, G k = Y k ^ d k + H k)
    (hhom : ∀ k, (G k).IsHomogeneous (d k)) (k : Fin 4) :
    (coordinateQuotient H d a b k).IsHomogeneous (d k * (a + b - 1 - 1)) := by
  apply coordinateQuotient_homogeneous
  intro j
  have hH : H j = G j - Y j ^ d j := by rw [hG]; ring
  rw [hH]
  apply (hhom j).sub
  simpa only [Y, one_mul] using (isHomogeneous_X L (Fin.natAdd 2 j)).pow (d j)

theorem coordinateQuotient_leading_coeff (H : Fin 4 → S₆ L) (d : Fin 4 → ℕ)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hdeg : ∀ k, (H k).degreeOf (Fin.natAdd 2 k) < d k) (k : Fin 4) :
    (coordinateQuotient H d a b k).coeff
      (Finsupp.single (Fin.natAdd 2 k) (d k * (a + b - 1 - 1))) = 1 :=
  geometricQuotient_leading_coeff _ _ _ _ (hdeg k) (by omega)

theorem coordinateQuotient_other_support_lt (H : Fin 4 → S₆ L) (d : Fin 4 → ℕ)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hdeg : ∀ k, (H k).degreeOf (Fin.natAdd 2 k) < d k) (k : Fin 4)
    (m : Fin 6 →₀ ℕ) (hm : m ∈ (coordinateQuotient H d a b k).support)
    (hne : m ≠ Finsupp.single (Fin.natAdd 2 k) (d k * (a + b - 1 - 1))) :
    m (Fin.natAdd 2 k) < d k * (a + b - 1 - 1) :=
  geometricQuotient_other_support_lt _ _ _ _ (hdeg k) (by omega) m hm hne

theorem coordinateQuotient_coeff_reduce (H : Fin 4 → S₆ L) (d e : Fin 4 → ℕ)
    (a b A B : ℕ) (c : L) (ha : 0 < a) (hb : 0 < b) (he : ∀ k, e k < d k)
    (hdeg : ∀ k, (H k).degreeOf (Fin.natAdd 2 k) < d k)
    (hvars : ∀ k, (H k).vars ⊆ {0, 1, Fin.natAdd 2 k}) :
    (C c * X 0 ^ A * X 1 ^ B *
      (∏ k, Y k ^ e k * coordinateQuotient H d a b k)).coeff
        (sixExponents (a - 1) (b - 1) (fun k ↦ d k * (a + b - 1) - 1)) =
    (C c * X 0 ^ A * X 1 ^ B *
      (∏ k, Y k ^ (e k + d k * (a + b - 1 - 1)))).coeff
        (sixExponents (a - 1) (b - 1) (fun k ↦ d k * (a + b - 1) - 1)) := by
  have hN : 0 < a + b - 1 := by omega
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [← mul_assoc]
  apply coeff_prod_congr_above (L := L) (σ := Fin 6) (Finset.univ : Finset (Fin 4))
    (Fin.natAdd 2 : Fin 4 → Fin 6) _ _ e (fun k ↦ d k * (a + b - 1 - 1))
  · intro k _
    rw [sixExponents_normal]
    have hmul : d k * (a + b - 1) = d k * (a + b - 1 - 1) + d k := by
      conv_lhs => rw [show a + b - 1 = (a + b - 1 - 1) + 1 by omega]
      ring
    have := he k
    omega
  · intro k _ u hu
    exact geometricQuotient_coeff_top _ _ _ _ (hdeg k) hN u hu
  · intro i _ j _ hij
    have hne : Fin.natAdd 2 i ≠ Fin.natAdd 2 j := fun h ↦ hij ((Fin.natAdd_inj 2).mp h)
    exact ⟨geometricQuotient_degree_zero _ _ _ _ _ hne
      (normal_degree_zero_of_vars H hvars i j hij), degreeOf_X_pow_of_ne _ hne⟩
  · intro k _
    exact sixMonomial_normal_degree_le c A B e k

end CoordinateCoefficients

theorem coefficient_exponents_eq_iff (d e : Fin 4 → ℕ) (a b : ℕ) (n : ℤ)
    (ha : 0 < a) (hb : 0 < b) (he : ∀ k, e k < d k)
    (hA : 0 ≤ (a : ℤ) + (∑ k, d k : ℕ) - 6 - n - (∑ k, e k : ℕ))
    (hB : 0 ≤ (b : ℤ) + n) :
    sixExponents (((a : ℤ) + (∑ k, d k : ℕ) - 6 - n - (∑ k, e k : ℕ)).toNat)
      (((b : ℤ) + n).toNat) (fun k ↦ e k + d k * (a + b - 1 - 1)) =
      sixExponents (a - 1) (b - 1) (fun k ↦ d k * (a + b - 1) - 1) ↔
      (∀ k, e k = d k - 1) ∧ n = -1 := by
  rw [sixExponents_eq_iff]
  have heq : (fun k ↦ e k + d k * (a + b - 1 - 1)) =
      (fun k ↦ d k * (a + b - 1) - 1) ↔ ∀ k, e k = d k - 1 := by
    rw [funext_iff]
    apply forall_congr'
    intro k
    have hmul : d k * (a + b - 1) = d k * (a + b - 1 - 1) + d k := by
      conv_lhs => rw [show a + b - 1 = (a + b - 1 - 1) + 1 by omega]
      ring
    have := he k
    omega
  rw [heq]
  constructor
  · rintro ⟨_, hbn, he'⟩
    exact ⟨he', by omega⟩
  · rintro ⟨he', hn⟩
    have hsum : (∑ k, e k) + 4 = ∑ k, d k := by
      have h : (∑ k : Fin 4, (e k + 1)) = ∑ k : Fin 4, d k :=
        Finset.sum_congr rfl (fun k _ ↦ by have := he k; have := he' k; omega)
      rw [Finset.sum_add_distrib] at h
      simpa using h
    exact ⟨by omega, by omega, he'⟩

section MonomialCoefficient

open MvPolynomial
variable {L : Type*} [CommRing L]

/-- The exact monomial coefficient of blueprint §5.1 over any commutative ring. -/
theorem monomial_coefficient (H : Fin 4 → S₆ L) (d e : Fin 4 → ℕ)
    (a b : ℕ) (c : L) (n : ℤ) (ha : 0 < a) (hb : 0 < b) (he : ∀ k, e k < d k)
    (hdeg : ∀ k, (H k).degreeOf (Fin.natAdd 2 k) < d k)
    (hvars : ∀ k, (H k).vars ⊆ {0, 1, Fin.natAdd 2 k})
    (hA : 0 ≤ (a : ℤ) + (∑ k, d k : ℕ) - 6 - n - (∑ k, e k : ℕ))
    (hB : 0 ≤ (b : ℤ) + n) :
    (C c * X 0 ^ (((a : ℤ) + (∑ k, d k : ℕ) - 6 - n - (∑ k, e k : ℕ)).toNat) *
      X 1 ^ (((b : ℤ) + n).toNat) *
      (∏ k, Y k ^ e k * coordinateQuotient H d a b k)).coeff
        (sixExponents (a - 1) (b - 1) (fun k ↦ d k * (a + b - 1) - 1)) =
      if (∀ k, e k = d k - 1) ∧ n = -1 then c else 0 := by
  classical
  rw [coordinateQuotient_coeff_reduce H d e a b _ _ c ha hb he hdeg hvars,
    sixMonomial_eq, coeff_monomial]
  simp only [coefficient_exponents_eq_iff d e a b n ha hb he hA hB]

end MonomialCoefficient

section TopKoszul

open QcrGysinBTMonicFractions
variable {A T : Type*} [CommRing A] [AddCommGroup T] [Module A T] {n : ℕ}

/-- The top boundaries of the first-power Koszul cochain complex. -/
def topKoszulBoundaries (f : Fin n → A) : Submodule A T :=
  ⨆ i, LinearMap.range (f i • (LinearMap.id : T →ₗ[A] T))

/-- The determinant numerator descends through the first-power Koszul relations.
This domain is the top Koszul quotient, not the full generalized-fraction module. -/
def matrixTopKoszulToFraction {f g : Fin n → A} (M : Matrix (Fin n) (Fin n) A)
    (hM : M.mulVec f = g) : (T ⧸ topKoszulBoundaries (T := T) f) →ₗ[A] GenFrac T g :=
  (topKoszulBoundaries (T := T) f).liftQ
    ((genFracLinear g).comp (M.det • LinearMap.id)) (by
      apply iSup_le
      intro i ω hω
      obtain ⟨v, rfl⟩ := hω
      change genFrac (M.det • (f i • v)) g = 0
      rw [← mul_smul]
      exact genFrac_smul_mem_ideal g (M.det * f i)
        (determinant_annihilates_quotient (Ideal.span (Set.range g)) M f g hM
          (fun j ↦ Ideal.subset_span ⟨j, rfl⟩) i) v)

theorem matrixTopKoszulToFraction_mk {f g : Fin n → A}
    (M : Matrix (Fin n) (Fin n) A) (hM : M.mulVec f = g) (ω : T) :
    matrixTopKoszulToFraction M hM ((topKoszulBoundaries (T := T) f).mkQ ω) =
      genFrac (M.det • ω) g := rfl

end TopKoszul

end QcrGysinBTGenFracTransform

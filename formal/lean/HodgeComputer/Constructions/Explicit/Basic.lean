import HodgeComputer.Verify
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
Assembly of explicit polynomial witnesses. The early catalogue solves supply
normalized directional and divergence identities, homogeneous degree checks,
and a univariate specialization proving denominator legality. These lemmas
collect their common assembly without imposing a zero quotient or a degree bound.
-/
noncomputable section
namespace HodgeComputer
open MvPolynomial HodgeTestbed
open scoped BigOperators

/-- Build a certificate from normalized identities and natural-degree witnesses.
The balance equality is in the integers; a negative required degree cannot be
silently replaced by zero. For negative numerator degrees use `Verify` directly. -/
theorem Verify.of_normalized {n d q δ ν : ℕ} {F A D Q : AmbientPoly n}
    {N : Fin (n + 1) → AmbientPoly n}
    (hF : F ≠ 0) (hFd : F.IsHomogeneous d)
    (hA : Homogeneous A ((d : ℤ) * (q + 1) - (n + 1)))
    (hD : D ≠ 0) (hDδ : D.IsHomogeneous δ)
    (hN : ∀ i, (N i).IsHomogeneous ν)
    (hν : (ν : ℤ) = δ + (d : ℤ) * q - n)
    (hlegal : IsRelPrime F D)
    (h1 : (q : AmbientPoly n) * directional F N = A * D)
    (h2 : divergenceNumerator D N = F^q * Q) : Verify F A d q D N Q where
  hypersurface_ne_zero := hF
  hypersurface_homogeneous := hFd
  source_homogeneous := hA
  denominator_ne_zero := hD
  denominator_homogeneous := by rw [hDδ.totalDegree hD]; exact hDδ
  numerator_homogeneous := by
    intro i
    rw [hDδ.totalDegree hD, ← hν]
    exact Homogeneous.of_isHomogeneous (hN i)
  denominator_legal := hlegal
  identity := normalized_identity h1 h2

/-- A legal denominator can be certified in a univariate chart and then on one
fiber. The hypersurface must have unit leading coefficient before specialization;
no such restriction is imposed on the denominator. -/
theorem relPrime_of_chart_specialization {R S T : Type*}
    [CommRing R] [CommRing S] [IsDomain S] [CommRing T] [IsDomain T]
    (chart : R →+* Polynomial S) (back : Polynomial S →+* R)
    (retract : back.comp chart = RingHom.id R) (fiber : S →+* T)
    {F D : R} (hmonic : IsUnit (chart F).leadingCoeff)
    (hcoprime : IsCoprime ((chart F).map fiber) ((chart D).map fiber)) :
    IsRelPrime F D :=
  relPrime_of_retract chart back retract
    (relPrime_of_specialization fiber (chart F) (chart D) hmonic hcoprime.isRelPrime)

/-- A complex polynomial is nonzero once it takes a nonzero value at one point. -/
theorem ne_zero_of_eval_ne_zero {σ : Type*} {P : MvPolynomial σ ℂ} (x : σ → ℂ)
    (h : MvPolynomial.eval x P ≠ 0) : P ≠ 0 :=
  fun h0 => h (by simp [h0])

private lemma coeff_finset_sum {ι S : Type*} [CommRing S]
    (s : Finset ι) (f : ι → Polynomial S) (k : ℕ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  simp

private lemma sum_eq_of_weight_one {σ : Type*} {m : σ →₀ ℕ} {d : ℕ}
    (h : Finsupp.weight (1 : σ → ℕ) m = d) : ∑ i ∈ m.support, m i = d := by
  simpa [Finsupp.weight_apply, Finsupp.sum] using h

/-- Over `ℂ`, homogeneity of degree `d` is equivalent to the scaling law
`P(t • x) = t^d * P(x)` at every point `x` and scalar `t`. -/
theorem isHomogeneous_of_eval_scale {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℂ} {d : ℕ}
    (h : ∀ (t : ℂ) (x : σ → ℂ),
      MvPolynomial.eval (fun i => t * x i) P = t ^ d * MvPolynomial.eval x P) :
    P.IsHomogeneous d := by
  let scalePoly (x : σ → ℂ) : MvPolynomial σ ℂ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X)
  have hscale_eval (x : σ → ℂ) (t : ℂ) (Q : MvPolynomial σ ℂ) :
      (scalePoly x Q).eval t = MvPolynomial.eval (fun i => t * x i) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [scalePoly]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [scalePoly, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hp ⊢
      rw [hp]
      ring
  have hscale_hom (x : σ → ℂ) (k : ℕ) (Q : MvPolynomial σ ℂ) (hQ : Q.IsHomogeneous k) :
      scalePoly x Q = Polynomial.C (MvPolynomial.eval x Q) * Polynomial.X ^ k := by
    conv_lhs => rw [Q.as_sum]
    conv_rhs => rw [Q.as_sum]
    simp only [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    have hmk : ∑ i ∈ m.support, m i = k :=
      sum_eq_of_weight_one (hQ (MvPolynomial.mem_support_iff.mp hm))
    rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hmk,
      map_mul, map_prod, map_pow]
    ring
  have hscale_coeff (x : σ → ℂ) (k : ℕ) :
      (scalePoly x P).coeff k = MvPolynomial.eval x (homogeneousComponent k P) := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, coeff_finset_sum]
    by_cases hk : k < P.totalDegree + 1
    · rw [Finset.sum_eq_single k]
      · rw [hscale_hom x k _ (homogeneousComponent_isHomogeneous k P),
          Polynomial.coeff_C_mul_X_pow]
        simp
      · intro j _ hjk
        rw [hscale_hom x j _ (homogeneousComponent_isHomogeneous j P),
          Polynomial.coeff_C_mul_X_pow]
        simp [Ne.symm hjk]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hk) hmem
    · rw [homogeneousComponent_eq_zero k P (by omega : P.totalDegree < k), map_zero]
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : k ≠ j := by
        have := Finset.mem_range.mp hj
        omega
      rw [hscale_hom x j _ (homogeneousComponent_isHomogeneous j P),
        Polynomial.coeff_C_mul_X_pow]
      simp [hjk]
  have hcomp_zero : ∀ k ≠ d, homogeneousComponent k P = 0 := by
    intro k hk
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← hscale_coeff]
    have hpoly : scalePoly x P = Polynomial.C (MvPolynomial.eval x P) * Polynomial.X ^ d := by
      apply Polynomial.funext
      intro t
      rw [hscale_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm, h t x]
    rw [hpoly, Polynomial.coeff_C_mul_X_pow]
    simp [hk]
  have hP : P = homogeneousComponent d P := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    by_cases hd : d < P.totalDegree + 1
    · rw [Finset.sum_eq_single d]
      · intro k _ hkd
        exact hcomp_zero k hkd
      · intro hmem
        exact absurd (Finset.mem_range.mpr hd) hmem
    · rw [homogeneousComponent_eq_zero d P (by omega : P.totalDegree < d)]
      apply Finset.sum_eq_zero
      intro k hk
      have := Finset.mem_range.mp hk
      exact hcomp_zero k (by omega)
  rw [hP]
  exact homogeneousComponent_isHomogeneous d P

/-- Specialization of a multivariate polynomial along the affine line `t ↦ p + t • v`. -/
def lineEval {n : ℕ} (p v : Fin (n + 1) → ℂ) : AmbientPoly n →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X)

private lemma coeff_lineChart_monomial_top {n : ℕ} {S : Type*} [CommRing S]
    (u v : Fin (n + 1) → S) (m : Fin (n + 1) →₀ ℕ) (a : S) :
    let φ : MvPolynomial (Fin (n + 1)) S →+* Polynomial S :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X)
    (∀ k > ∑ i ∈ m.support, m i, (φ (MvPolynomial.monomial m a)).coeff k = 0) ∧
    (φ (MvPolynomial.monomial m a)).coeff (∑ i ∈ m.support, m i) = a * ∏ i ∈ m.support, v i ^ m i := by
  intro φ
  have hstep : ∀ (s : Finset (Fin (n + 1))),
      (∀ k > ∑ i ∈ s, m i, (∏ i ∈ s, (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) ^ m i).coeff k = 0) ∧
      (∏ i ∈ s, (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) ^ m i).coeff (∑ i ∈ s, m i) =
        ∏ i ∈ s, v i ^ m i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun k hk => ?_, by simp⟩
      simp only [Finset.sum_empty] at hk
      simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
      have hlin : ∀ r : ℕ,
          (∀ k > r, ((Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X) ^ r).coeff k = 0) ∧
          ((Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X) ^ r).coeff r = v j ^ r := by
        intro r
        induction r with
        | zero =>
          refine ⟨fun k hk => ?_, by simp⟩
          simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
        | succ r ihr =>
          rw [pow_succ, pow_succ]
          refine ⟨fun k hk => ?_, ?_⟩
          · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
              Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
            simp [ihr.1 (k' + 1) (by omega), ihr.1 k' (by omega)]
          · rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
              Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
            simp [ihr.1 (r + 1) (by omega), ihr.2]
      have hmul_top : ∀ {P Q : Polynomial S} {d1 d2 : ℕ},
          (∀ k > d1, P.coeff k = 0) → (∀ k > d2, Q.coeff k = 0) →
          (∀ k > d1 + d2, (P * Q).coeff k = 0) ∧
          (P * Q).coeff (d1 + d2) = P.coeff d1 * Q.coeff d2 := by
        intro P Q d1 d2 hP hQ
        refine ⟨fun k hk => ?_, ?_⟩
        · rw [Polynomial.coeff_mul]
          apply Finset.sum_eq_zero
          intro x hx
          have hxsum := Finset.mem_antidiagonal.mp hx
          by_cases h1 : x.1 > d1
          · simp [hP x.1 h1]
          · simp [hQ x.2 (by omega)]
        · rw [Polynomial.coeff_mul, Finset.sum_eq_single (d1, d2)]
          · intro x hx hne
            have hxsum := Finset.mem_antidiagonal.mp hx
            by_cases h1 : x.1 > d1
            · simp [hP x.1 h1]
            · by_cases h2 : x.2 > d2
              · simp [hQ x.2 h2]
              · exact absurd (Prod.ext (by omega) (by omega)) hne
          · intro hmem
            exact absurd (Finset.mem_antidiagonal.mpr (by rfl : (d1, d2).1 + (d1, d2).2 = d1 + d2)) hmem
      have hres := hmul_top (hlin (m j)).1 ih.1
      exact ⟨hres.1, by rw [hres.2, (hlin (m j)).2, ih.2]⟩
  have hprod := hstep m.support
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, hprod.1 k hk, mul_zero]
  · rw [Polynomial.coeff_C_mul, hprod.2]

/-- If `F` is homogeneous of degree `d`, `v k = 1`, `F(v) ≠ 0`, and the restrictions
of `F` and `D` to the affine line `t ↦ p + t • v` are coprime in `ℂ[t]`, then
`F` and `D` are relatively prime. -/
theorem relPrime_of_line_specialization {n d : ℕ} {F D : AmbientPoly n}
    (k : Fin (n + 1)) (p v : Fin (n + 1) → ℂ)
    (hF : F.IsHomogeneous d) (hvk : v k = 1)
    (hFv : MvPolynomial.eval v F ≠ 0)
    (hcoprime : IsCoprime (lineEval p v F) (lineEval p v D)) :
    IsRelPrime F D := by
  let u' : Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
    k.insertNth (MvPolynomial.C (p k)) (fun j => MvPolynomial.X j)
  let chart : AmbientPoly n →+* Polynomial (MvPolynomial (Fin n) ℂ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun i => Polynomial.C (u' i) + Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X)
  let back : Polynomial (MvPolynomial (Fin n) ℂ) →+* AmbientPoly n :=
    Polynomial.eval₂RingHom
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j => MvPolynomial.X (k.succAbove j) -
          MvPolynomial.C (v (k.succAbove j)) * (MvPolynomial.X k - MvPolynomial.C (p k))))
      (MvPolynomial.X k - MvPolynomial.C (p k))
  have hretract : back.comp chart = RingHom.id (AmbientPoly n) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [chart, back]
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply, chart, MvPolynomial.eval₂Hom_X',
        map_add, map_mul, back, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      refine Fin.succAboveCases k ?_ ?_ i
      · simp [u', hvk]
      · intro j
        simp [u', Fin.insertNth_apply_succAbove]
  let fiber : MvPolynomial (Fin n) ℂ →+* ℂ := MvPolynomial.eval (fun j => p (k.succAbove j))
  have hfiber_map (P : AmbientPoly n) : (chart P).map fiber = lineEval p v P := by
    have hcomp : (Polynomial.mapRingHom fiber).comp chart = lineEval p v := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [chart, lineEval, fiber]
      · intro i
        simp only [RingHom.comp_apply, chart, lineEval, Polynomial.coe_mapRingHom,
          MvPolynomial.eval₂Hom_X', Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_X]
        refine Fin.succAboveCases k ?_ ?_ i
        · simp [u', fiber]
        · intro j
          simp [u', fiber, Fin.insertNth_apply_succAbove]
    exact RingHom.congr_fun hcomp P
  have htop : (∀ r > d, (chart F).coeff r = 0) ∧
      (chart F).coeff d = MvPolynomial.C (MvPolynomial.eval v F) := by
    have hchart_eq : chart = (MvPolynomial.eval₂Hom Polynomial.C
        (fun i => Polynomial.C (u' i) + Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X)).comp
        (MvPolynomial.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [chart]
      · intro i; simp [chart]
    have heval_sum : MvPolynomial.eval v F =
        ∑ m ∈ F.support, F.coeff m * ∏ i ∈ m.support, v i ^ m i := by
      conv_lhs => rw [F.as_sum]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
    have hcoeff_sum (r : ℕ) : (chart F).coeff r =
        ∑ m ∈ F.support,
          ((MvPolynomial.eval₂Hom Polynomial.C
            (fun i => Polynomial.C (u' i) + Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X))
            (MvPolynomial.monomial m (MvPolynomial.C (F.coeff m)))).coeff r := by
      conv_lhs => rw [F.as_sum, map_sum, coeff_finset_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [hchart_eq, RingHom.comp_apply, MvPolynomial.map_monomial]
    refine ⟨fun r hr => ?_, ?_⟩
    · rw [hcoeff_sum r]
      apply Finset.sum_eq_zero
      intro m hm
      have hmd : ∑ i ∈ m.support, m i = d :=
        sum_eq_of_weight_one (hF (MvPolynomial.mem_support_iff.mp hm))
      exact (coeff_lineChart_monomial_top u' (fun i => MvPolynomial.C (v i)) m
        (MvPolynomial.C (F.coeff m))).1 r (hmd ▸ hr)
    · rw [hcoeff_sum d, heval_sum, map_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hmd : ∑ i ∈ m.support, m i = d :=
        sum_eq_of_weight_one (hF (MvPolynomial.mem_support_iff.mp hm))
      have hcm := (coeff_lineChart_monomial_top u' (fun i => MvPolynomial.C (v i)) m
        (MvPolynomial.C (F.coeff m))).2
      rw [hmd] at hcm
      rw [hcm]
      simp [map_mul, map_prod, map_pow]
  have hmonic : IsUnit (chart F).leadingCoeff := by
    have hcoeff_ne : (chart F).coeff d ≠ 0 := by
      rw [htop.2]
      exact fun h0 => hFv (MvPolynomial.C_injective _ _ (h0.trans (map_zero _).symm))
    have hdeg : (chart F).natDegree = d := by
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr htop.1
      · exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    rw [Polynomial.leadingCoeff, hdeg, htop.2]
    exact (isUnit_iff_ne_zero.mpr hFv).map MvPolynomial.C
  apply relPrime_of_chart_specialization chart back hretract fiber hmonic
  rw [hfiber_map F, hfiber_map D]
  exact hcoprime

/-- Expanded six-variable directional derivative for explicit sextic checks. -/
theorem directional_fin6 {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 6) R) (N : Fin 6 → MvPolynomial (Fin 6) R) :
    directional F N =
      pderiv 0 F * N 0 + pderiv 1 F * N 1 + pderiv 2 F * N 2 +
      pderiv 3 F * N 3 + pderiv 4 F * N 4 + pderiv 5 F * N 5 := by
  simp [directional, Fin.sum_univ_six, add_assoc]

/-- Expanded six-variable divergence numerator for explicit sextic checks. -/
theorem divergenceNumerator_fin6 {R : Type*} [CommRing R]
    (D : MvPolynomial (Fin 6) R) (N : Fin 6 → MvPolynomial (Fin 6) R) :
    divergenceNumerator D N =
      D * (pderiv 0 (N 0) + pderiv 1 (N 1) + pderiv 2 (N 2) +
           pderiv 3 (N 3) + pderiv 4 (N 4) + pderiv 5 (N 5)) -
      (pderiv 0 D * N 0 + pderiv 1 D * N 1 + pderiv 2 D * N 2 +
       pderiv 3 D * N 3 + pderiv 4 D * N 4 + pderiv 5 D * N 5) := by
  simp [divergenceNumerator, divergence, directional_fin6, Fin.sum_univ_six, add_assoc]

@[simp] theorem pderiv_ofNat {σ R : Type*} [CommRing R] (i : σ) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat n) : MvPolynomial σ R) = 0 := by
  rw [← map_ofNat (MvPolynomial.C : R →+* MvPolynomial σ R), pderiv_C]

end HodgeComputer

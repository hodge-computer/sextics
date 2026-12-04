import HodgeComputer.CertificateOperations
import HodgeComputer.CoordinateChanges
import HodgeComputer.Constructions.HoldoutCover.HomogeneousCertificate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Proposal.TargetGeometry

/-!
Symmetry averaging, reflection-quotient parity decomposition, twisted
(`1/sqrt(u)`) quotient transfer, and the `E_1` Jacobian-membership condition
for `reflection-coupled-residual`.

This module proves (with zero `sorry`):
1. Sign-involution certificate averaging: every certificate for an
   eigen-target can be symmetrized to have an invariant denominator and
   equivariant numerators.
2. Exact parity characterization of `Y2`-even and `Y2`-odd polynomials in terms
   of the reflection-quotient embedding `u = Y2^2` (`squareLast`), together
   with a direct proof that the companion Fano lift (`X5 * squareLast B`) can
   never produce `HodgeSubmission.A = X0^3 * Y0^3`.
3. Exact if-and-only-if equivalence between certificates for `(F, 1, A)` and the
   branch-ramified (`1/sqrt(u)`) twisted quotient operators on `H(x, u) = 0`,
   including automatic homogenization via
   `HoldoutConstruction.hasCertificate_of_normalized`.
4. The `E_1` necessary condition `A * D ∈ J(F)` for every unrestricted
   pole-order-one certificate on a degree-6 homogeneous hypersurface.
-/

set_option autoImplicit false
noncomputable section

namespace ReflectionCoupledResidual

open MvPolynomial HodgeComputer HodgeTestbed
open scoped BigOperators

section CertificateSymmetrization

variable {n : ℕ}

theorem directional_C_mul (c : ℂ) (p : AmbientPoly n) (N : Fin (n + 1) → AmbientPoly n) :
    directional p (fun i => C c * N i) = C c * directional p N := by
  simp only [directional, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem divergence_C_mul (c : ℂ) (N : Fin (n + 1) → AmbientPoly n) :
    divergence (fun i => C c * N i) = C c * divergence N := by
  simp only [divergence, pderiv_C_mul, Finset.mul_sum]

theorem divergenceNumerator_C_mul (c : ℂ) (D : AmbientPoly n)
    (N : Fin (n + 1) → AmbientPoly n) :
    divergenceNumerator D (fun i => C c * N i) = C c * divergenceNumerator D N := by
  simp only [divergenceNumerator, divergence_C_mul, directional_C_mul]
  ring

theorem defect_C_mul (c : ℂ) (F A D : AmbientPoly n) (q : ℕ)
    (N : Fin (n + 1) → AmbientPoly n) :
    defect F (C c * A) D q (fun i => C c * N i) = C c * defect F A D q N := by
  simp only [defect, directional_C_mul, divergenceNumerator_C_mul]
  ring

/-- Scalar multiplication of a certificate target, numerators, and quotient. -/
theorem verify_smul (c : ℂ) {F A D Q : AmbientPoly n} {d q : ℕ}
    {N : Fin (n + 1) → AmbientPoly n} (h : Verify F A d q D N Q) :
    Verify F (C c * A) d q D (fun i => C c * N i) (C c * Q) where
  hypersurface_ne_zero := h.hypersurface_ne_zero
  hypersurface_homogeneous := h.hypersurface_homogeneous
  source_homogeneous := h.source_homogeneous.C_mul c
  denominator_ne_zero := h.denominator_ne_zero
  denominator_homogeneous := h.denominator_homogeneous
  numerator_homogeneous := fun i => (h.numerator_homogeneous i).C_mul c
  denominator_legal := h.denominator_legal
  identity := by
    rw [defect_C_mul, h.identity]
    ring

/-- Averaging a certificate over a diagonal sign involution `s` fixing `F` and acting
on `A` by eigenvalue `ε ∈ {±1}` produces a certificate with `s`-invariant denominator
`D * s(D)` and `s`-equivariant numerator field and quotient. -/
theorem verify_sign_average (s : Fin (n + 1) → ℂ) (hs : ∀ i, s i * s i = 1)
    {F A D Q : AmbientPoly n} {d q : ℕ} {N : Fin (n + 1) → AmbientPoly n}
    (ε : ℂ) (hε : ε * ε = 1)
    (hF : signChange s F = F) (hA : signChange s A = C ε * A)
    (h : Verify F A d q D N Q) :
    ∃ (D' : AmbientPoly n) (N' : Fin (n + 1) → AmbientPoly n) (Q' : AmbientPoly n),
      Verify F A d q D' N' Q' ∧
      signChange s D' = D' ∧
      (∀ i, signField s N' i = C ε * N' i) ∧
      signChange s Q' = C ε * Q' := by
  have h1 : Verify F (C ε * A) d q (signChange s D) (signField s N) (signChange s Q) := by
    rw [← hF, ← hA]
    exact h.sign_change s hs
  have h2 : Verify F A d q (signChange s D)
      (fun i => C ε * signField s N i) (C ε * signChange s Q) := by
    have hsm := verify_smul ε h1
    have hεA : C ε * (C ε * A) = A := by
      rw [← mul_assoc, ← map_mul, hε, map_one, one_mul]
    simpa only [hεA] using hsm
  have hadd := h.add h2
  have hhalf := verify_smul ((2 : ℂ)⁻¹) hadd
  have hhalfA : C ((2 : ℂ)⁻¹) * (A + A) = A := by
    have h2 : (C ((2 : ℂ)⁻¹) : AmbientPoly n) * 2 = 1 := by
      have hc := congrArg (C (σ := Fin (n + 1))) (show (2 : ℂ)⁻¹ * 2 = 1 by norm_num)
      simpa only [map_mul, map_ofNat, map_one] using hc
    calc
      C ((2 : ℂ)⁻¹) * (A + A) = (C ((2 : ℂ)⁻¹) * 2) * A := by ring
      _ = A := by rw [h2, one_mul]
  rw [hhalfA] at hhalf
  have hCε : (C ε : AmbientPoly n) * C ε = 1 := by rw [← map_mul, hε, map_one]
  refine ⟨D * signChange s D,
    fun i => C ((2 : ℂ)⁻¹) * (signChange s D * N i + D * (C ε * signField s N i)),
    C ((2 : ℂ)⁻¹) * (signChange s D ^ 2 * Q + D ^ 2 * (C ε * signChange s Q)),
    hhalf, ?_, ?_, ?_⟩
  · simp only [map_mul, signChange_twice s hs]
    ring
  · intro i
    have hsi : (C (s i) : AmbientPoly n) * C (s i) = 1 := by rw [← map_mul, hs i, map_one]
    simp only [signField, map_mul, map_add, signChange_C, signChange_twice s hs]
    linear_combination
      (C ((2 : ℂ)⁻¹) * signChange s D * N i) * (C ε * hsi) -
      (C ((2 : ℂ)⁻¹) * D * (C (s i) * signChange s (N i))) * hCε
  · simp only [map_mul, map_add, map_pow, signChange_C, signChange_twice s hs]
    linear_combination -(C ((2 : ℂ)⁻¹) * D ^ 2 * signChange s Q) * hCε

/-- Every certificate for `reflection-coupled-residual` can be averaged into a
`Y2`-reflection-equivariant certificate (`D` and `Q` even in `Y2`, `N_0..N_4`
even in `Y2`, and `N_5` odd in `Y2`). -/
theorem exists_refl_equivariant_certificate
    (h : HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A) :
    ∃ (D : AmbientPoly 5) (N : Fin 6 → AmbientPoly 5) (Q : AmbientPoly 5),
      Verify HodgeSubmission.F HodgeSubmission.A 6 1 D N Q ∧
      signChange reflSign D = D ∧
      (∀ i : Fin 6, i ≠ 5 → signChange reflSign (N i) = N i) ∧
      signChange reflSign (N 5) = -N 5 ∧
      signChange reflSign Q = Q := by
  rw [HasCertificate, protected_F_totalDegree, protected_q] at h
  obtain ⟨D, N, Q, hV⟩ := h
  obtain ⟨D', N', Q', hV', hD', hN', hQ'⟩ :=
    verify_sign_average reflSign reflSign_sq 1 (by norm_num) signChange_refl_F
      (by simpa using signChange_refl_A) hV
  refine ⟨D', N', Q', hV', hD', ?_, ?_, by simpa using hQ'⟩
  · intro i hi
    have hNi := hN' i
    have hsi : reflSign i = 1 := by
      fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact (hi rfl).elim
    simpa [signField, hsi] using hNi
  · have hN5 := hN' 5
    have hs5 : reflSign 5 = -1 := rfl
    simp only [signField, hs5, map_neg, map_one, neg_mul, one_mul] at hN5
    linear_combination -hN5

end CertificateSymmetrization

section SquareVariableQuotient

/-- The reflection-quotient polynomial substitution `u ↦ Y2^2`, fixing `X0..Y1`. -/
def squareLast : HodgeComputer.Sextic.Poly →+* HodgeComputer.Sextic.Poly :=
  eval₂Hom C (fun i => if i = 5 then X 5 ^ 2 else X i)

@[simp] theorem squareLast_X (i : Fin 6) :
    squareLast (X i) = if i = 5 then X 5 ^ 2 else X i := by
  simp [squareLast]

@[simp] theorem squareLast_C (c : ℂ) : squareLast (C c) = C c := by
  simp [squareLast]

theorem squareLast_pderiv (i : Fin 6) (p : HodgeComputer.Sextic.Poly) :
    pderiv i (squareLast p) = (if i = 5 then 2 * X 5 else 1) * squareLast (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p k hp =>
    simp only [map_mul, pderiv_mul, map_add, hp, squareLast_X, pderiv_X]
    by_cases hik : i = k
    · subst hik
      by_cases hi5 : i = 5
      · subst hi5
        simp only [↓reduceIte, Pi.single_eq_same, map_one, pderiv_pow, pderiv_X_self]
        ring
      · simp only [hi5, ↓reduceIte, Pi.single_eq_same, map_one, pderiv_X_self]
        ring
    · by_cases hi5 : i = 5
      · subst hi5
        have hk5 : k ≠ 5 := Ne.symm hik
        simp only [hk5, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hik), map_zero, pderiv_X_of_ne hk5]
        ring
      · by_cases hk5 : k = 5
        · subst hk5
          simp only [hi5, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hik), map_zero, pderiv_pow,
            pderiv_X_of_ne (Ne.symm hi5)]
          ring
        · simp only [hi5, hk5, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hik), map_zero,
            pderiv_X_of_ne (Ne.symm hik)]
          ring

theorem eval_squareLast (x : Fin 6 → ℂ) (p : HodgeComputer.Sextic.Poly) :
    eval x (squareLast p) = eval (fun i => if i = 5 then (x 5) ^ 2 else x i) p := by
  have h : (eval₂Hom (RingHom.id ℂ) x).comp squareLast =
      eval₂Hom (RingHom.id ℂ) (fun i => if i = 5 then (x 5) ^ 2 else x i) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; by_cases hi : i = 5 <;> simp [hi]
  exact congrArg (fun f : HodgeComputer.Sextic.Poly →+* ℂ => f p) h

theorem squareLast_injective : Function.Injective squareLast := by
  intro p q hpq
  apply MvPolynomial.funext
  intro x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x 5) (by decide : 0 < 2)
  let y : Fin 6 → ℂ := Function.update x 5 z
  have heval : (fun i => if i = 5 then (y 5) ^ 2 else y i) = x := by
    funext i
    by_cases hi : i = 5
    · subst i; simpa [y] using hz
    · simp [y, hi]
  have h := congrArg (eval y) hpq
  simpa only [eval_squareLast, heval] using h

theorem squareLast_hypersurface (k : ℂ) :
    squareLast (hypersurface k 3 1) = hypersurface k 6 2 := by
  simp only [hypersurface, map_add, map_mul, map_pow, map_ofNat, squareLast_C, squareLast_X,
    show (0 : Fin 6) ≠ 5 by decide, show (1 : Fin 6) ≠ 5 by decide,
    show (2 : Fin 6) ≠ 5 by decide, show (3 : Fin 6) ≠ 5 by decide,
    show (4 : Fin 6) ≠ 5 by decide, ↓reduceIte, pow_one, ← pow_mul]

theorem squareLast_residualSource :
    squareLast (residualSource (R := ℂ)) = residualSource (R := ℂ) := by
  simp [residualSource]

theorem squareLast_refl_invariant (p : HodgeComputer.Sextic.Poly) :
    signChange reflSign (squareLast p) = squareLast p := by
  have h : (signChange reflSign).comp squareLast = squareLast := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change signChange reflSign (squareLast (C c)) = squareLast (C c)
      rw [squareLast_C, signChange_C]
    · intro i
      change signChange reflSign (squareLast (X i)) = squareLast (X i)
      by_cases hi : i = 5
      · subst hi
        rw [squareLast_X]
        simp only [↓reduceIte, map_pow]
        rw [signChange_X]
        simp [reflSign]
      · have hsi : reflSign i = 1 := by
          fin_cases i
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact (hi rfl).elim
        rw [squareLast_X]
        simp only [hi, ↓reduceIte]
        rw [signChange_X, hsi, map_one, one_mul]
  exact congrArg (fun f : HodgeComputer.Sextic.Poly →+* HodgeComputer.Sextic.Poly => f p) h

/-- The companion Fano-quotient lift (`X5 * squareLast B`) is always `Y2`-odd and
therefore can never equal `HodgeSubmission.A = X0^3 * Y0^3`. -/
theorem fano_lift_cannot_hit_residual (B : HodgeComputer.Sextic.Poly) :
    X 5 * squareLast B ≠ HodgeSubmission.A := by
  intro h
  have hodd : signChange reflSign (X 5 * squareLast B) = -(X 5 * squareLast B) := by
    rw [map_mul, squareLast_refl_invariant, signChange_X]
    simp [reflSign]
  rw [h, signChange_refl_A] at hodd
  have hA0 : (2 : HodgeComputer.Sextic.Poly) * HodgeSubmission.A = 0 := by
    linear_combination hodd
  exact protected_A_ne_zero ((mul_eq_zero.mp hA0).resolve_left two_ne_zero)

theorem signChange_refl_monomial (m : Fin 6 →₀ ℕ) (a : ℂ) :
    signChange reflSign (monomial m a) = monomial m (a * (-1 : ℂ) ^ m 5) := by
  rw [monomial_eq, map_mul, signChange_C, Finsupp.prod, map_prod]
  have hprod : (∏ i ∈ m.support, signChange reflSign (X i ^ m i)) =
      C ((-1 : ℂ) ^ m 5) * ∏ i ∈ m.support, X i ^ m i := by
    have hterm : ∀ i ∈ m.support,
        signChange reflSign (X i ^ m i) =
          C ((reflSign i) ^ m i) * X i ^ m i := by
      intro i _
      rw [map_pow, signChange_X, mul_pow, ← map_pow]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod]
    congr 2
    by_cases h5 : (5 : Fin 6) ∈ m.support
    · rw [← Finset.mul_prod_erase _ _ h5]
      have hrest : (∏ i ∈ m.support.erase 5, reflSign i ^ m i) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have hne : i ≠ 5 := Finset.ne_of_mem_erase hi
        have h1 : reflSign i = 1 := by
          fin_cases i
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact (hne rfl).elim
        rw [h1, one_pow]
      rw [hrest, mul_one]
      rfl
    · have hm5 : m 5 = 0 := Finsupp.notMem_support_iff.mp h5
      rw [hm5, pow_zero]
      apply Finset.prod_eq_one
      intro i hi
      have hne : i ≠ 5 := by
        intro heq; subst heq; exact h5 hi
      have h1 : reflSign i = 1 := by
        fin_cases i
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact (hne rfl).elim
      rw [h1, one_pow]
  rw [hprod, monomial_eq, Finsupp.prod, map_mul]
  ring

theorem coeff_signChange_refl (p : HodgeComputer.Sextic.Poly) (m : Fin 6 →₀ ℕ) :
    (signChange reflSign p).coeff m = p.coeff m * (-1 : ℂ) ^ m 5 := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [coeff_sum]
  simp_rw [signChange_refl_monomial, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hm, zero_mul]

theorem squareLast_monomial (m : Fin 6 →₀ ℕ) (a : ℂ) :
    squareLast (monomial m a) = monomial (m + Finsupp.single 5 (m 5)) a := by
  let m' : Fin 6 →₀ ℕ := m + Finsupp.single 5 (m 5)
  rw [monomial_eq, map_mul, squareLast_C, Finsupp.prod, map_prod]
  have hprod : (∏ i ∈ m.support, squareLast (X i ^ m i)) =
      ∏ i ∈ m'.support, (X i : HodgeComputer.Sextic.Poly) ^ m' i := by
    have hsupp : m'.support = m.support := by
      ext i
      simp only [m', Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · simp
    rw [hsupp]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow, squareLast_X]
    simp only [m', Finsupp.add_apply, Finsupp.single_apply]
    by_cases h : i = 5
    · subst h
      simp only [↓reduceIte]
      rw [← pow_mul, two_mul]
    · simp only [h, Ne.symm h, ↓reduceIte, add_zero]
  rw [hprod]
  symm
  rw [monomial_eq, Finsupp.prod]

/-- Every `Y2`-even polynomial is in the image of `squareLast`. -/
theorem exists_squareLast_of_refl_even (p : HodgeComputer.Sextic.Poly)
    (hp : signChange reflSign p = p) :
    ∃ q : HodgeComputer.Sextic.Poly, p = squareLast q := by
  refine ⟨∑ m ∈ p.support, monomial (Finsupp.update m 5 (m 5 / 2)) (p.coeff m), ?_⟩
  rw [map_sum]
  conv_lhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [squareLast_monomial]
  refine congrArg (fun k => monomial k (p.coeff m)) ?_
  have hcoeff := congrArg (fun f : HodgeComputer.Sextic.Poly => f.coeff m) hp
  rw [coeff_signChange_refl] at hcoeff
  have hne : p.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
  have hpow : (-1 : ℂ) ^ m 5 = 1 := by
    apply mul_left_cancel₀ hne
    simpa only [mul_one] using hcoeff
  have heven : Even (m 5) := by
    rcases Nat.even_or_odd (m 5) with he | ho
    · exact he
    · rw [ho.neg_one_pow] at hpow
      norm_num at hpow
  ext i
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.update_apply]
  by_cases hi : i = 5
  · subst hi
    simp only [↓reduceIte]
    obtain ⟨k, hk⟩ := heven
    omega
  · simp [hi, Ne.symm hi]

/-- Every `Y2`-odd polynomial is `Y2` times an image of `squareLast`. -/
theorem exists_X5_mul_squareLast_of_refl_odd (p : HodgeComputer.Sextic.Poly)
    (hp : signChange reflSign p = -p) :
    ∃ q : HodgeComputer.Sextic.Poly, p = X 5 * squareLast q := by
  refine ⟨∑ m ∈ p.support, monomial (Finsupp.update m 5 (m 5 / 2)) (p.coeff m), ?_⟩
  rw [map_sum, Finset.mul_sum]
  conv_lhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [squareLast_monomial, X, monomial_mul_monomial, one_mul]
  refine congrArg (fun k => monomial k (p.coeff m)) ?_
  have hcoeff := congrArg (fun f : HodgeComputer.Sextic.Poly => f.coeff m) hp
  rw [coeff_signChange_refl, coeff_neg] at hcoeff
  have hne : p.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
  have hpow : (-1 : ℂ) ^ m 5 = -1 := by
    apply mul_left_cancel₀ hne
    simpa only [mul_neg, mul_one] using hcoeff
  have hodd : Odd (m 5) := by
    rcases Nat.even_or_odd (m 5) with he | ho
    · rw [he.neg_one_pow] at hpow
      norm_num at hpow
    · exact ho
  ext i
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.update_apply]
  by_cases hi : i = 5
  · subst hi
    simp only [↓reduceIte]
    obtain ⟨k, hk⟩ := hodd
    omega
  · simp [hi, Ne.symm hi]

private def squareLast5 : MvPolynomial (Fin 5) ℂ →+* MvPolynomial (Fin 5) ℂ :=
  eval₂Hom C (fun i => if i = 4 then X 4 ^ 2 else X i)

private theorem squareLast5_injective : Function.Injective squareLast5 := by
  intro p q hpq
  apply MvPolynomial.funext
  intro x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x 4) (by decide : 0 < 2)
  let y : Fin 5 → ℂ := Function.update x 4 z
  have heval : (fun i => if i = 4 then (y 4) ^ 2 else y i) = x := by
    funext i
    by_cases hi : i = 4
    · subst i; simpa [y] using hz
    · simp [y, hi]
  have hmap : ∀ r : MvPolynomial (Fin 5) ℂ,
      eval y (squareLast5 r) = eval (fun i => if i = 4 then (y 4) ^ 2 else y i) r := by
    intro r
    have heq : (eval₂Hom (RingHom.id ℂ) y).comp squareLast5 =
        eval₂Hom (RingHom.id ℂ) (fun i => if i = 4 then (y 4) ^ 2 else y i) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [squareLast5]
      · intro i; by_cases hi : i = 4 <;> simp [squareLast5, hi]
    exact congrArg (fun f : MvPolynomial (Fin 5) ℂ →+* ℂ => f r) heq
  have h := congrArg (eval y) hpq
  simpa only [hmap, heval] using h

private theorem squareLast_univariate (p : HodgeComputer.Sextic.Poly) :
    MvPolynomial.finSuccEquiv ℂ 5 (squareLast p) =
      (MvPolynomial.finSuccEquiv ℂ 5 p).map squareLast5 := by
  have he : (Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 5) ℂ))
      (fun j => Polynomial.C (MvPolynomial.X j))) =
      ![Polynomial.X, Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
        Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3),
        Polynomial.C (MvPolynomial.X 4)] := by
    funext i
    fin_cases i <;> rfl
  have hX (i : Fin 6) :
      MvPolynomial.finSuccEquiv ℂ 5 (squareLast (X i)) =
        (MvPolynomial.finSuccEquiv ℂ 5 (X i)).map squareLast5 := by
    fin_cases i <;>
      simp [squareLast_X, squareLast5, MvPolynomial.finSuccEquiv_apply, he]
  induction p using MvPolynomial.induction_on with
  | C c => simp [squareLast5, MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | mul_X p i hp => simp only [map_mul, hp, Polynomial.map_mul, hX]

theorem squareLast_legal (k : ℂ) (D : HodgeComputer.Sextic.Poly)
    (hD : IsRelPrime (hypersurface k 3 1) D) :
    IsRelPrime (hypersurface k 6 2) (squareLast D) := by
  apply (physical_irreducible k).isRelPrime_iff_not_dvd.mpr
  intro hd
  rw [← squareLast_hypersurface] at hd
  have hm := map_dvd (MvPolynomial.finSuccEquiv ℂ 5) hd
  rw [squareLast_univariate, squareLast_univariate, hypersurface_univariate] at hm
  have hd' := (Polynomial.map_dvd_map squareLast5 squareLast5_injective
    (univariatePoly_monic k 3 1)).mp hm
  have hnot := (weighted_quotient_irreducible k).isRelPrime_iff_not_dvd.mp hD
  apply hnot
  apply (map_dvd_iff (MvPolynomial.finSuccEquiv ℂ 5)).mp
  simpa only [hypersurface_univariate] using hd'

theorem squareLast_legal_of_physical (k : ℂ) (D : HodgeComputer.Sextic.Poly)
    (hD : ∀ {p : HodgeComputer.Sextic.Poly},
      p ∣ hypersurface k 6 2 → p ∣ squareLast D → IsUnit p) :
    IsRelPrime (hypersurface k 3 1) D := by
  apply (weighted_quotient_irreducible k).isRelPrime_iff_not_dvd.mpr
  intro hd
  have hd' : hypersurface k 6 2 ∣ squareLast D := by
    rw [← squareLast_hypersurface]
    exact map_dvd squareLast hd
  exact (physical_irreducible k).not_isUnit (hD (dvd_refl _) hd')

end SquareVariableQuotient

section TwistedQuotientEquivalence

/-- The `Y2`-even reflection lift of a quotient vector field `M`:
`N_i = M_i(x, Y2^2)` for `i < 5` and `N_5 = Y2 * M_5(x, Y2^2)`.
Contrast with the companion Fano lift, which multiplies `i < 5` by `Y2` instead. -/
def evenLift (M : Fin 6 → HodgeComputer.Sextic.Poly) :
    Fin 6 → HodgeComputer.Sextic.Poly :=
  fun i => if i = 5 then X 5 * squareLast (M 5) else squareLast (M i)

/-- The twisted directional derivative `∑_{i<5} M_i ∂_i p + 2 u M_5 ∂_u p` on the
weighted reflection quotient `H(x, u) = 0`. -/
def twistedDirectional (p : HodgeComputer.Sextic.Poly)
    (M : Fin 6 → HodgeComputer.Sextic.Poly) : HodgeComputer.Sextic.Poly :=
  ∑ i : Fin 6, M i * (if i = 5 then 2 * X 5 else 1) * pderiv i p

/-- The branch-ramified (`1/sqrt(u)`) twisted divergence
`∑_{i<5} ∂_i M_i + 2 u ∂_u M_5 + M_5 = 2 sqrt(u) ∂_u (sqrt(u) M_5) + ∑_{i<5} ∂_i M_i`. -/
def twistedDivergence (M : Fin 6 → HodgeComputer.Sextic.Poly) :
    HodgeComputer.Sextic.Poly :=
  ∑ i : Fin 6, ((if i = 5 then 2 * X 5 else 1) * pderiv i (M i) + (if i = 5 then M 5 else 0))

/-- Twisted divergence numerator `D * twistedDivergence M - twistedDirectional D M`. -/
def twistedDivNum (D : HodgeComputer.Sextic.Poly)
    (M : Fin 6 → HodgeComputer.Sextic.Poly) : HodgeComputer.Sextic.Poly :=
  D * twistedDivergence M - twistedDirectional D M

/-- Twisted cleared defect on the weighted reflection quotient `H(x, u) = 0`. -/
def twistedDefect (H A D : HodgeComputer.Sextic.Poly) (q : ℕ)
    (M : Fin 6 → HodgeComputer.Sextic.Poly) : HodgeComputer.Sextic.Poly :=
  A * D ^ 2 - (q : HodgeComputer.Sextic.Poly) * D * twistedDirectional H M +
    H * twistedDivNum D M

theorem evenLift_directional (p : HodgeComputer.Sextic.Poly)
    (M : Fin 6 → HodgeComputer.Sextic.Poly) :
    directional (squareLast p) (evenLift M) = squareLast (twistedDirectional p M) := by
  simp only [directional, twistedDirectional, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [squareLast_pderiv]
  by_cases hi : i = 5
  · subst hi
    simp only [evenLift, ↓reduceIte, map_mul, map_ofNat, squareLast_X]
    ring
  · simp only [evenLift, hi, ↓reduceIte, map_mul, one_mul, mul_one]
    ring

theorem evenLift_divergence (M : Fin 6 → HodgeComputer.Sextic.Poly) :
    divergence (evenLift M) = squareLast (twistedDivergence M) := by
  simp only [divergence, twistedDivergence, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 5
  · subst hi
    simp only [evenLift, ↓reduceIte, pderiv_mul, pderiv_X_self, squareLast_pderiv,
      map_add, map_mul, map_ofNat, squareLast_X]
    ring
  · simp only [evenLift, hi, ↓reduceIte, squareLast_pderiv, one_mul, add_zero]

theorem evenLift_divergenceNumerator (D : HodgeComputer.Sextic.Poly)
    (M : Fin 6 → HodgeComputer.Sextic.Poly) :
    divergenceNumerator (squareLast D) (evenLift M) = squareLast (twistedDivNum D M) := by
  simp only [divergenceNumerator, twistedDivNum, evenLift_divergence, evenLift_directional,
    map_sub, map_mul]

theorem evenLift_defect (H A D : HodgeComputer.Sextic.Poly) (q : ℕ)
    (M : Fin 6 → HodgeComputer.Sextic.Poly) :
    defect (squareLast H) (squareLast A) (squareLast D) q (evenLift M) =
      squareLast (twistedDefect H A D q M) := by
  unfold defect twistedDefect
  rw [evenLift_directional, evenLift_divergenceNumerator]
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast]

/-- Any legal normalized twisted-quotient solution on `H(x, u) = 0` lifts via
`evenLift` and homogenizes automatically via
`HoldoutConstruction.hasCertificate_of_normalized` to a full protected
certificate for `reflection-coupled-residual`. -/
theorem hasCertificate_of_twisted_normalized
    (D Q : HodgeComputer.Sextic.Poly) (M : Fin 6 → HodgeComputer.Sextic.Poly)
    (hlegal : IsRelPrime quotientH D)
    (hnormal : twistedDirectional quotientH M = residualSource * D)
    (hdiv : twistedDivNum D M = quotientH * Q) :
    HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  rw [protected_F, protected_q, protected_A]
  have hlegal' : IsRelPrime physicalF (squareLast D) :=
    squareLast_legal coupling D hlegal
  have hnormal' : directional physicalF (evenLift M) = residualSource * squareLast D := by
    calc
      directional physicalF (evenLift M)
          = directional (squareLast quotientH) (evenLift M) := by
            rw [squareLast_hypersurface coupling]
      _ = squareLast (twistedDirectional quotientH M) := evenLift_directional quotientH M
      _ = squareLast (residualSource * D) := by rw [hnormal]
      _ = residualSource * squareLast D := by rw [map_mul, squareLast_residualSource]
  have hdiv' : divergenceNumerator (squareLast D) (evenLift M) =
      physicalF * squareLast Q := by
    rw [evenLift_divergenceNumerator, hdiv, map_mul, squareLast_hypersurface coupling]
  exact HoldoutConstruction.hasCertificate_of_normalized physicalF residualSource
    (squareLast D) (evenLift M) (squareLast Q)
    (physical_isHomogeneous coupling) residualSource_isHomogeneous
    (physical_irreducible coupling).prime hlegal' hnormal' hdiv' 0
    (hypersurface_not_dvd_pderiv_zero coupling 6 2 (by decide))

/-- Conversely, every certificate for `reflection-coupled-residual` averages under
`Y2 ↦ -Y2` and descends to a legal twisted-quotient solution on `H(x, u) = 0`. -/
theorem exists_twisted_of_hasCertificate
    (h : HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A) :
    ∃ (D Q : HodgeComputer.Sextic.Poly) (M : Fin 6 → HodgeComputer.Sextic.Poly),
      D ≠ 0 ∧ IsRelPrime quotientH D ∧
      twistedDefect quotientH residualSource D 1 M = quotientH ^ 2 * Q := by
  obtain ⟨D, N, Q, hV, hDeven, hNeven, hNodd, hQeven⟩ :=
    exists_refl_equivariant_certificate h
  obtain ⟨Dq, hDq⟩ := exists_squareLast_of_refl_even D hDeven
  obtain ⟨Qq, hQq⟩ := exists_squareLast_of_refl_even Q hQeven
  have hMexists : ∀ i : Fin 6, ∃ m : HodgeComputer.Sextic.Poly,
      N i = if i = 5 then X 5 * squareLast m else squareLast m := by
    intro i
    by_cases hi : i = 5
    · subst hi
      obtain ⟨m, hm⟩ := exists_X5_mul_squareLast_of_refl_odd (N 5) hNodd
      exact ⟨m, by simp only [↓reduceIte]; exact hm⟩
    · obtain ⟨m, hm⟩ := exists_squareLast_of_refl_even (N i) (hNeven i hi)
      exact ⟨m, by simp only [hi, ↓reduceIte]; exact hm⟩
  obtain ⟨M, hM⟩ := Classical.axiomOfChoice hMexists
  have hNeq : N = evenLift M := by
    funext i
    have hiSpec := hM i
    by_cases hi : i = 5
    · subst hi
      simp only [evenLift, ↓reduceIte] at hiSpec ⊢
      exact hiSpec
    · simp only [evenLift, hi, ↓reduceIte] at hiSpec ⊢
      exact hiSpec
  have hDq0 : Dq ≠ 0 := by
    intro hz
    apply hV.denominator_ne_zero
    rw [hDq, hz, map_zero]
  have hlegal : IsRelPrime quotientH Dq := by
    apply squareLast_legal_of_physical coupling Dq
    intro p hp1 hp2
    have hleg := hV.denominator_legal
    rw [protected_F, hDq] at hleg
    exact hleg hp1 hp2
  have hid : twistedDefect quotientH residualSource Dq 1 M = quotientH ^ 2 * Qq := by
    apply squareLast_injective
    have hi := hV.identity
    rw [protected_F, protected_A, hDq, hQq, hNeq] at hi
    calc
      squareLast (twistedDefect quotientH residualSource Dq 1 M)
          = defect (squareLast quotientH) (squareLast residualSource) (squareLast Dq) 1
              (evenLift M) :=
        (evenLift_defect quotientH residualSource Dq 1 M).symm
      _ = defect physicalF residualSource (squareLast Dq) 1 (evenLift M) := by
        rw [squareLast_hypersurface coupling, squareLast_residualSource]
      _ = physicalF ^ (1 + 1) * squareLast Qq := hi
      _ = squareLast (quotientH ^ 2 * Qq) := by
        rw [map_mul, map_pow, squareLast_hypersurface coupling]
  exact ⟨Dq, Qq, M, hDq0, hlegal, hid⟩

end TwistedQuotientEquivalence

section JacobianObstruction

/-- Euler's homogeneous polynomial identity in `n + 1` variables: for a homogeneous
polynomial `p` of degree `d`, `∑ i, X i * ∂_i p = d * p`. -/
theorem euler_identity_homogeneous {n d : ℕ} (p : AmbientPoly n)
    (hp : p.IsHomogeneous d) :
    ∑ i : Fin (n + 1), X i * pderiv i p = (d : AmbientPoly n) * p := by
  conv_lhs => rw [p.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [p.as_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : ∑ i : Fin (n + 1), m i = d := by
    have h := hp (Finsupp.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  have hterm (i : Fin (n + 1)) :
      X i * pderiv i (monomial m (p.coeff m)) =
        (m i : AmbientPoly n) * monomial m (p.coeff m) := by
    rw [pderiv_monomial]
    by_cases hmi : m i = 0
    · simp [hmi]
    · have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
        ext j
        simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.tsub_apply]
        by_cases hij : i = j
        · subst hij; simp; omega
        · simp [hij]
      calc
        X i * monomial (m - Finsupp.single i 1) (p.coeff m * (m i : ℂ))
            = monomial (Finsupp.single i 1) (1 : ℂ) *
                monomial (m - Finsupp.single i 1) (p.coeff m * (m i : ℂ)) := rfl
        _ = monomial (Finsupp.single i 1 + (m - Finsupp.single i 1))
              (1 * (p.coeff m * (m i : ℂ))) := monomial_mul_monomial
        _ = monomial m ((m i : ℂ) * p.coeff m) := by rw [hadd, one_mul, mul_comm]
        _ = C (m i : ℂ) * monomial m (p.coeff m) := C_mul_monomial.symm
        _ = (m i : AmbientPoly n) * monomial m (p.coeff m) := by rw [map_natCast]
  simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum, hdeg]

/-- The `E_1` necessary condition (`kejace` C3): for every unrestricted
pole-order-one certificate `(D, N, Q)` on a prime degree-`d` (`d ≥ 1`) homogeneous
hypersurface `F`, `A * D` lies in the Jacobian ideal `J(F) = (∂_0 F, ..., ∂_n F)`. -/
theorem certificate_A_mul_D_mem_jacobian {n d : ℕ} (hd : d ≠ 0)
    {F A D Q : AmbientPoly n} {N : Fin (n + 1) → AmbientPoly n}
    (hprime : Prime F) (h : Verify F A d 1 D N Q) :
    A * D ∈ Ideal.span (Set.range fun i : Fin (n + 1) => pderiv i F) := by
  let J := Ideal.span (Set.range fun i : Fin (n + 1) => pderiv i F)
  have hF_mem : F ∈ J := by
    have heuler := euler_identity_homogeneous F h.hypersurface_homogeneous
    have hsum : (∑ i : Fin (n + 1), X i * pderiv i F) ∈ J :=
      Ideal.sum_mem J fun i _ => Ideal.mul_mem_left J (X i) (Ideal.subset_span ⟨i, rfl⟩)
    rw [heuler] at hsum
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hinv : (C ((d : ℂ)⁻¹) : AmbientPoly n) * (d : AmbientPoly n) = 1 := by
      have hc : (d : ℂ)⁻¹ * (d : ℂ) = 1 := inv_mul_cancel₀ hdC
      have hC := congrArg (C (σ := Fin (n + 1))) hc
      simpa only [map_mul, map_natCast, map_one] using hC
    have hmem := Ideal.mul_mem_left J (C ((d : ℂ)⁻¹)) hsum
    simpa only [← mul_assoc, hinv, one_mul] using hmem
  have hdir_mem : directional F N ∈ J := by
    unfold directional
    exact Ideal.sum_mem J fun i _ => Ideal.mul_mem_right (N i) J (Ideal.subset_span ⟨i, rfl⟩)
  have hdvd : F ∣ D * (A * D - directional F N) := by
    refine ⟨F * Q - divergenceNumerator D N, ?_⟩
    have hi := h.identity
    simp only [defect, Nat.cast_one, one_mul] at hi
    linear_combination hi
  have hnotD : ¬ F ∣ D := by
    intro hdvdD
    exact hprime.not_isUnit (h.denominator_legal (dvd_refl F) hdvdD)
  have hdvd' : F ∣ A * D - directional F N := (hprime.dvd_or_dvd hdvd).resolve_left hnotD
  obtain ⟨R, hR⟩ := hdvd'
  have hAD : A * D = directional F N + F * R := by linear_combination hR
  rw [hAD]
  exact J.add_mem hdir_mem (Ideal.mul_mem_right R J hF_mem)

/-- Specialization of `certificate_A_mul_D_mem_jacobian` to the protected
`reflection-coupled-residual` target. -/
theorem protected_A_mul_D_mem_jacobian
    {D Q : AmbientPoly 5} {N : Fin 6 → AmbientPoly 5}
    (h : Verify HodgeSubmission.F HodgeSubmission.A 6 1 D N Q) :
    HodgeSubmission.A * D ∈
      Ideal.span (Set.range fun i : Fin 6 => pderiv i HodgeSubmission.F) :=
  certificate_A_mul_D_mem_jacobian (by decide) protected_F_irreducible.prime h

end JacobianObstruction

end ReflectionCoupledResidual

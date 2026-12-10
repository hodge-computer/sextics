import Proposal.QcrGenericCartier

/-!
# Character-sector comparison for the Cartier matrix

The polynomial numerator sector has 37 orbit coordinates. The 33 cohomology
coordinates arise after removing the four Jacobian relations. This module proves
that the full character eigenspace equals the frame span and specializes that
comparison to the localized Frobenius family. Signed coordinate pullbacks commute
with the transported Cartier operators and preserve the full residue character.
This gives unconditional generic invertibility and invertibility after every
injective field specialization.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierMatrix

open MvPolynomial QcrMonomials QcrEtaleCharts QcrHodgeFrame QcrCartierLift
open QcrFermatCartier QcrGenericCartier
open scoped BigOperators

universe u
variable {R : Type u} [CommRing R]

private def fin6Cases {motive : Fin 6 → Sort*}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) (h4 : motive 4) (h5 : motive 5) : ∀ k : Fin 6, motive k :=
  Fin.cases h0 <| Fin.cases h1 <| Fin.cases h2 <| Fin.cases h3 <| Fin.cases h4 <|
    Fin.cases h5 (fun i ↦ Fin.elim0 i)

private theorem monomial_action_coeff
    (f : MvPolynomial (Fin 6) R →ₗ[R] MvPolynomial (Fin 6) R)
    (ρ : Tuple → Tuple) (hρ : Function.Injective ρ) (w : Tuple → R)
    (hf : ∀ e, f (monomial (toExp e) 1) = w e • monomial (toExp (ρ e)) 1)
    (P : MvPolynomial (Fin 6) R) (e : Tuple) :
    (f P).coeff (toExp (ρ e)) = w e * P.coeff (toExp e) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    let a : Tuple := fun k ↦ m k
    have hm : toExp a = m := by ext k; rfl
    rw [← hm, show monomial (toExp a) r = r • monomial (toExp a) (1 : R) by
      rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, hf]
    simp only [coeff_smul, coeff_monomial, toExp_injective.eq_iff, hρ.eq_iff,
      smul_eq_mul]
    by_cases h : a = e
    · subst e
      simp only [ite_true]
      rw [mul_one, mul_one, mul_comm]
    · simp only [h, ite_false, mul_zero]
  | add P Q hP hQ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP, hQ, mul_add]

private theorem polynomialAction_diag_monomial (g : H) (c : Fin 6 → R)
    (hc : ∀ k, coordinateImage R g k = C (c k) * X k) (e : Tuple) :
    polynomialAction R g (monomial (toExp e) 1) =
      (∏ k : Fin 6, c k ^ e k) • monomial (toExp e) 1 := by
  rw [monomial_toExp, map_prod]
  simp_rw [map_pow, polynomialAction_X, hc, mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod, smul_eq_C_mul]

private theorem polynomialAction_perm_monomial (g : H) (σ : Equiv.Perm (Fin 6))
    (hσ : Function.Involutive σ) (hc : ∀ k, coordinateImage R g k = X (σ k)) (e : Tuple) :
    polynomialAction R g (monomial (toExp e) 1) =
      monomial (toExp (fun k ↦ e (σ k))) 1 := by
  rw [monomial_toExp, monomial_toExp, map_prod]
  simp_rw [map_pow, polynomialAction_X, hc]
  rw [← Equiv.prod_comp σ (fun k : Fin 6 ↦ (X (σ k) : MvPolynomial (Fin 6) R) ^ e k)]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [hσ k]

private theorem C_one_mul_X (k : Fin 6) :
    (C (1 : R) : MvPolynomial (Fin 6) R) * X k = X k := by
  rw [map_one, one_mul]

private theorem C_neg_one_mul_X (k : Fin 6) :
    (C (-1 : R) : MvPolynomial (Fin 6) R) * X k = -X k := by
  rw [map_neg, map_one, neg_one_mul]

private theorem int_one_mul_X2 :
    ((1 : ℤ) : MvPolynomial (Fin 6) R) * X 2 = C (1 : R) * X 2 := by
  rw [Int.cast_one, map_one]

private theorem int_one_one_mul_X5 :
    ((1 : ℤ) : MvPolynomial (Fin 6) R) * ((1 : ℤ) : MvPolynomial (Fin 6) R) * X 5 =
      C (1 : R) * X 5 := by
  rw [Int.cast_one, one_mul, map_one]

theorem polynomialAction_s0_monomial (e : Tuple) :
    polynomialAction R s0 (monomial (toExp e) 1) =
      (-1 : R) ^ (e 0 + e 3) • monomial (toExp e) 1 := by
  have hc : ∀ k, coordinateImage R s0 k = C ((![-1, 1, 1, -1, 1, 1] : Fin 6 → R) k) * X k :=
    fin6Cases (C_neg_one_mul_X 0).symm (C_one_mul_X 1).symm int_one_mul_X2
      (C_neg_one_mul_X 3).symm (C_one_mul_X 4).symm int_one_one_mul_X5
  rw [polynomialAction_diag_monomial s0 _ hc e]
  congr 1
  rw [Fin.prod_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow,
    mul_one, pow_add]

theorem polynomialAction_s1_monomial (e : Tuple) :
    polynomialAction R s1 (monomial (toExp e) 1) =
      (-1 : R) ^ (e 1 + e 4) • monomial (toExp e) 1 := by
  have hc : ∀ k, coordinateImage R s1 k = C ((![1, -1, 1, 1, -1, 1] : Fin 6 → R) k) * X k :=
    fin6Cases (C_one_mul_X 0).symm (C_neg_one_mul_X 1).symm int_one_mul_X2
      (C_one_mul_X 3).symm (C_neg_one_mul_X 4).symm int_one_one_mul_X5
  rw [polynomialAction_diag_monomial s1 _ hc e]
  congr 1
  rw [Fin.prod_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow,
    mul_one, one_mul, pow_add]

theorem polynomialAction_s2_monomial (e : Tuple) :
    polynomialAction R s2 (monomial (toExp e) 1) =
      (-1 : R) ^ (e 2 + e 5) • monomial (toExp e) 1 := by
  have hc : ∀ k, coordinateImage R s2 k = C ((![1, 1, -1, 1, 1, -1] : Fin 6 → R) k) * X k :=
    fin6Cases (C_one_mul_X 0).symm (C_one_mul_X 1).symm
      (by change ((-1 : ℤ) : MvPolynomial (Fin 6) R) * X 2 = C (-1 : R) * X 2
          rw [Int.cast_neg, Int.cast_one, map_neg, map_one])
      (C_one_mul_X 3).symm (C_one_mul_X 4).symm
      (by change ((-1 : ℤ) : MvPolynomial (Fin 6) R) * ((1 : ℤ) : MvPolynomial (Fin 6) R) * X 5 =
            C (-1 : R) * X 5
          rw [Int.cast_neg, Int.cast_one, mul_one, map_neg, map_one])
  rw [polynomialAction_diag_monomial s2 _ hc e]
  congr 1
  rw [Fin.prod_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow,
    mul_one, one_mul, pow_add]

theorem polynomialAction_sigma0_monomial (e : Tuple) :
    polynomialAction R sigma0 (monomial (toExp e) 1) = monomial (toExp (sw0 e)) 1 := by
  have hc : ∀ k, coordinateImage R sigma0 k = X (Equiv.swap (0 : Fin 6) 3 k) :=
    fin6Cases rfl rfl (int_one_mul_X2.trans (C_one_mul_X 2)) rfl rfl
      (int_one_one_mul_X5.trans (C_one_mul_X 5))
  rw [polynomialAction_perm_monomial sigma0 (Equiv.swap 0 3) (Equiv.swap_apply_self 0 3) hc e]
  exact congrArg (fun a ↦ monomial (toExp a) 1)
    (funext (fin6Cases rfl rfl rfl rfl rfl rfl))

theorem polynomialAction_sigma1_monomial (e : Tuple) :
    polynomialAction R sigma1 (monomial (toExp e) 1) = monomial (toExp (sw1 e)) 1 := by
  have hc : ∀ k, coordinateImage R sigma1 k = X (Equiv.swap (1 : Fin 6) 4 k) :=
    fin6Cases rfl rfl (int_one_mul_X2.trans (C_one_mul_X 2)) rfl rfl
      (int_one_one_mul_X5.trans (C_one_mul_X 5))
  rw [polynomialAction_perm_monomial sigma1 (Equiv.swap 1 4) (Equiv.swap_apply_self 1 4) hc e]
  exact congrArg (fun a ↦ monomial (toExp a) 1)
    (funext (fin6Cases rfl rfl rfl rfl rfl rfl))

theorem polynomialAction_tau_coeff (P : MvPolynomial (Fin 6) R) (e : Tuple) :
    (polynomialAction R tau P).coeff (toExp e) =
      (-1 : R) ^ (e 3 + e 4 + e 5) * P.coeff (toExp e) := by
  apply monomial_action_coeff (polynomialAction R tau).toLinearMap id Function.injective_id
    (fun a ↦ (-1 : R) ^ (a 3 + a 4 + a 5))
  intro a
  change polynomialAction R tau (monomial (toExp a) 1) = _
  simpa only [polynomialAction_tau, id_eq, smul_eq_C_mul, map_pow, map_neg, map_one] using
    (tauPolynomial_monomial (R := R) a)

private theorem parity_zero_of_coeff (h2 : IsUnit (2 : R)) {c : R} (hc : c ≠ 0)
    {n : ℕ} (h : (-1 : R) ^ n * c = c) : n % 2 = 0 := by
  by_contra hn
  have hn1 : n % 2 = 1 := (Nat.mod_two_eq_zero_or_one n).resolve_left hn
  rw [neg_one_pow_eq_pow_mod_two, hn1, pow_one, neg_one_mul] at h
  apply hc
  apply h2.mul_left_cancel
  rw [mul_zero]
  exact (two_mul c).trans ((congrArg (· + c) h.symm).trans (neg_add_cancel c))

private theorem parity_one_of_coeff (h2 : IsUnit (2 : R)) {c : R} (hc : c ≠ 0)
    {n : ℕ} (h : (-1 : R) ^ n * c = -c) : n % 2 = 1 := by
  by_contra hn
  have hn0 : n % 2 = 0 := (Nat.mod_two_eq_zero_or_one n).resolve_right hn
  rw [neg_one_pow_eq_pow_mod_two, hn0, pow_zero, one_mul] at h
  apply hc
  apply h2.mul_left_cancel
  rw [mul_zero]
  exact (two_mul c).trans ((congrArg (c + ·) h).trans (add_neg_cancel c))

/-- The full numerator character is exactly the degree-six orbit sector. -/
theorem numeratorSector_of_character (h2 : IsUnit (2 : R))
    (P : MvPolynomial (Fin 6) R) (hP : P.IsHomogeneous 6)
    (hchar : ∀ g : H, polynomialAction R g P = ((numeratorCharacter g : ℤ) : R) • P) :
    NumeratorSector P := by
  have hsign (g : H) (n : Tuple → ℕ) (hg : numeratorCharacter g = 1)
      (hm : ∀ e, polynomialAction R g (monomial (toExp e) 1) =
        (-1 : R) ^ n e • monomial (toExp e) 1) (e : Tuple) :
      (-1 : R) ^ n e * P.coeff (toExp e) = P.coeff (toExp e) := by
    have h := monomial_action_coeff (polynomialAction R g).toLinearMap
      id Function.injective_id (fun a ↦ (-1 : R) ^ n a) hm P e
    change (polynomialAction R g P).coeff (toExp e) = _ at h
    rw [hchar, hg] at h
    simpa only [Units.val_one, Int.cast_one, one_smul] using h.symm
  have hswap (g : H) (ρ : Tuple → Tuple) (hρ : Function.Involutive ρ)
      (hg : numeratorCharacter g = 1)
      (hm : ∀ e, polynomialAction R g (monomial (toExp e) 1) =
        monomial (toExp (ρ e)) 1) (e : Tuple) :
      P.coeff (toExp (ρ e)) = P.coeff (toExp e) := by
    have h := monomial_action_coeff (polynomialAction R g).toLinearMap
      ρ hρ.injective (fun _ ↦ 1) (fun a ↦ by
        change polynomialAction R g (monomial (toExp a) 1) = 1 • _
        rw [one_smul]
        exact hm a) P e
    change (polynomialAction R g P).coeff (toExp (ρ e)) = _ at h
    rw [hchar, hg] at h
    simpa only [Units.val_one, Int.cast_one, one_smul, one_mul] using h
  have hs0 := hswap sigma0 sw0 sw0_sw0 rfl polynomialAction_sigma0_monomial
  have hs1 := hswap sigma1 sw1 sw1_sw1 rfl polynomialAction_sigma1_monomial
  refine ⟨?_, ?_⟩
  · intro e he
    have hd : (toExp e).degree = 6 := by
      by_contra hn
      exact he (hP.coeff_eq_zero hn)
    have hdeg : totalDeg e = 6 := by
      simpa [Finsupp.degree_eq_sum, totalDeg, Fin.sum_univ_succ, add_assoc] using hd
    refine ⟨hdeg, ?_, ?_⟩
    · exact ⟨parity_zero_of_coeff h2 he (hsign s0 (fun a ↦ a 0 + a 3) rfl
          polynomialAction_s0_monomial e),
        parity_zero_of_coeff h2 he (hsign s1 (fun a ↦ a 1 + a 4) rfl
          polynomialAction_s1_monomial e),
        parity_zero_of_coeff h2 he (hsign s2 (fun a ↦ a 2 + a 5) rfl
          polynomialAction_s2_monomial e)⟩
    · apply parity_one_of_coeff h2 he
      have h := polynomialAction_tau_coeff P e
      rw [hchar, numeratorCharacter_tau] at h
      simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_smul, coeff_neg] using h.symm
  · intro e
    have h := self_mem_canonical_orbit e
    simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact congrArg (fun a ↦ P.coeff (toExp a)) h
    · exact (congrArg (fun a ↦ P.coeff (toExp a)) h).trans (hs0 _)
    · exact (congrArg (fun a ↦ P.coeff (toExp a)) h).trans (hs1 _)
    · exact (congrArg (fun a ↦ P.coeff (toExp a)) h).trans ((hs0 _).trans (hs1 _))

/-- Character classes are spanned by the 33 Griffiths frame classes when the
four Jacobian relations eliminate the remaining numerator coordinates. -/
theorem gammaH1_surjective_chi (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (h64 : IsUnit (64 : R)) (hfix : ∀ g : H, polynomialAction R g F = F)
    (hsec : ∀ r : Fin 4, NumeratorSector (jacobianRelation F r))
    (hu : IsUnit (frameMinorDet F)) (z : H1Omega3 R F hF)
    (hz : IsChiEigen F hF hs h6 hfix z) :
    z ∈ Submodule.span R (Set.range (gammaFrameH1 F hF)) := by
  obtain ⟨P, hP, rfl, hc⟩ :=
    gammaH1_surjective_character_polynomial F hF hs h6 h64 hfix z hz
  have h2 : IsUnit (2 : R) := isUnit_of_mul_isUnit_left
    (show IsUnit ((2 : R) * 32) by convert h64 using 1; norm_num)
  have hsector := numeratorSector_of_character h2 P hP hc
  apply (Submodule.mem_span_range_iff_exists_fun R).mpr
  exact ⟨frameCoordinates F P, (gammaH1_eq_sum_gammaFrameH1 F hF hsec hu P hsector).symm⟩

/-- The averaged homogeneous numerator satisfies the support and exchange
conditions used by the frozen frame decomposition. -/
theorem chiNumeratorAverage_mem_sector (h64 : IsUnit (64 : R))
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous 6) :
    NumeratorSector (chiNumeratorAverage h64 P) := by
  have h2 : IsUnit (2 : R) := isUnit_of_mul_isUnit_left
    (show IsUnit ((2 : R) * 32) by convert h64 using 1; norm_num)
  exact numeratorSector_of_character h2 _ (chiNumeratorAverage_homogeneous h64 hP)
    (chiNumeratorAverage_eigen h64 P)

private def pairFlipBit (p : PairSym) : Bool :=
  match p with
  | .r i => i.val = 2
  | .sr i => i.val = 1

private def pairSwapBit (p : PairSym) : Bool :=
  match p with
  | .r _ => false
  | .sr _ => true

private def symmetryWord (b : Fin 6 → Bool) : H :=
  (if b 0 then s0 else 1) * (if b 1 then s1 else 1) * (if b 2 then s2 else 1) *
    (if b 3 then sigma0 else 1) * (if b 4 then sigma1 else 1) * (if b 5 then tau else 1)

private def symmetryBits (g : H) : Fin 6 → Bool :=
  let b5 : Bool := decide (pairParity g.1.1.1 = -1)
  let p0 : PairSym := if b5 then g.1.1.1 * .sr 0 else g.1.1.1
  let p1 : PairSym := if b5 then g.1.1.2 * .sr 0 else g.1.1.2
  ![pairFlipBit p0, pairFlipBit p1, decide (g.2.toAdd.val ≠ 0),
    pairSwapBit p0, pairSwapBit p1, b5]

private theorem symmetryWord_bits_eq :
    ∀ (a b : PairSym) (hab : pairParity a = pairParity b) (c : Multiplicative (ZMod 2)),
      symmetryWord (symmetryBits (⟨(a, b), hab⟩, c)) = (⟨(a, b), hab⟩, c) := by decide

private theorem symmetryWord_surjective : Function.Surjective symmetryWord :=
  fun ⟨⟨⟨a, b⟩, hab⟩, c⟩ ↦ ⟨symmetryBits (⟨(a, b), hab⟩, c), symmetryWord_bits_eq a b hab c⟩

private theorem eigen_of_generators {M : Type*} [AddCommMonoid M] [Module R M]
    (act : H → M → M) (χ : H →* ℤˣ) (z : M)
    (h_one : act 1 z = z)
    (h_mul : ∀ a b, act (a * b) z = act a (act b z))
    (h_smul : ∀ a (c : R) w, act a (c • w) = c • act a w)
    (h0 : act s0 z = ((χ s0 : ℤ) : R) • z)
    (h1 : act s1 z = ((χ s1 : ℤ) : R) • z)
    (h2 : act s2 z = ((χ s2 : ℤ) : R) • z)
    (h3 : act sigma0 z = ((χ sigma0 : ℤ) : R) • z)
    (h4 : act sigma1 z = ((χ sigma1 : ℤ) : R) • z)
    (h5 : act tau z = ((χ tau : ℤ) : R) • z) (g : H) :
    act g z = ((χ g : ℤ) : R) • z := by
  have hid : act 1 z = ((χ 1 : ℤ) : R) • z := by
    rw [h_one, map_one, Units.val_one, Int.cast_one, one_smul]
  have hmul (a b : H) (ha : act a z = ((χ a : ℤ) : R) • z)
      (hb : act b z = ((χ b : ℤ) : R) • z) :
      act (a * b) z = ((χ (a * b) : ℤ) : R) • z := by
    rw [h_mul, hb, h_smul, ha, smul_smul, map_mul, Units.val_mul, Int.cast_mul, mul_comm]
  have hif (b : Bool) (a : H) (ha : act a z = ((χ a : ℤ) : R) • z) :
      act (if b then a else 1) z = ((χ (if b then a else 1) : ℤ) : R) • z := by
    cases b
    · exact hid
    · exact ha
  obtain ⟨b, rfl⟩ := symmetryWord_surjective g
  exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _
    (hif (b 0) s0 h0) (hif (b 1) s1 h1)) (hif (b 2) s2 h2))
      (hif (b 3) sigma0 h3)) (hif (b 4) sigma1 h4)) (hif (b 5) tau h5)

/-- The six involutions, including tau, suffice to check a polynomial character. -/
theorem polynomialAction_eigen_of_generators (χ : H →* ℤˣ)
    (P : MvPolynomial (Fin 6) R)
    (h0 : polynomialAction R s0 P = ((χ s0 : ℤ) : R) • P)
    (h1 : polynomialAction R s1 P = ((χ s1 : ℤ) : R) • P)
    (h2 : polynomialAction R s2 P = ((χ s2 : ℤ) : R) • P)
    (h3 : polynomialAction R sigma0 P = ((χ sigma0 : ℤ) : R) • P)
    (h4 : polynomialAction R sigma1 P = ((χ sigma1 : ℤ) : R) • P)
    (h5 : polynomialAction R tau P = ((χ tau : ℤ) : R) • P) (g : H) :
    polynomialAction R g P = ((χ g : ℤ) : R) • P :=
  eigen_of_generators (fun a Q ↦ polynomialAction R a Q) χ P
    (by rw [polynomialAction_one, AlgHom.id_apply])
    (fun a b ↦ by rw [polynomialAction_mul, AlgHom.comp_apply])
    (fun a c Q ↦ map_smul (polynomialAction R a) c Q) h0 h1 h2 h3 h4 h5 g

private theorem polynomialAction_scalar_of_monomials (g : H)
    (P : MvPolynomial (Fin 6) R) (w : Tuple → R) (c : R)
    (hm : ∀ e, polynomialAction R g (monomial (toExp e) 1) =
      w e • monomial (toExp e) 1)
    (hw : ∀ e, P.coeff (toExp e) ≠ 0 → w e = c) :
    polynomialAction R g P = c • P := by
  classical
  ext m
  let e : Tuple := fun k ↦ m k
  have he : toExp e = m := by ext k; rfl
  rw [← he, coeff_smul, smul_eq_mul]
  have h := monomial_action_coeff (polynomialAction R g).toLinearMap
    id Function.injective_id w hm P e
  change (polynomialAction R g P).coeff (toExp e) = _ at h
  rw [h]
  by_cases hc : P.coeff (toExp e) = 0
  · rw [hc, mul_zero, mul_zero]
  · rw [hw e hc]

private theorem polynomialAction_exchange_of_coeff (g : H)
    (P : MvPolynomial (Fin 6) R) (ρ : Tuple → Tuple) (hρ : Function.Involutive ρ)
    (hm : ∀ e, polynomialAction R g (monomial (toExp e) 1) =
      monomial (toExp (ρ e)) 1)
    (hc : ∀ e, P.coeff (toExp (ρ e)) = P.coeff (toExp e)) :
    polynomialAction R g P = P := by
  classical
  ext m
  let e : Tuple := fun k ↦ m k
  have he : toExp e = m := by ext k; rfl
  rw [← he]
  have h := monomial_action_coeff (polynomialAction R g).toLinearMap
    ρ hρ.injective (fun _ ↦ 1) (fun a ↦ by
      change polynomialAction R g (monomial (toExp a) 1) = 1 • _
      rw [one_smul]
      exact hm a) P (ρ e)
  change (polynomialAction R g P).coeff (toExp (ρ (ρ e))) = _ at h
  simpa only [hρ e, one_mul, hc e] using h

/-- Paired sign parity and the two exchanges determine the full polynomial
character; tau contributes the parity of the three Y exponents. -/
theorem polynomialAction_of_parity (P : MvPolynomial (Fin 6) R) (d : ℕ)
    (hs : ∀ e, P.coeff (toExp e) ≠ 0 → pairedEven e ∧ yParity e = d % 2)
    (hc : ∀ e, P.coeff (toExp e) = P.coeff (toExp (canonical e))) (g : H) :
    polynomialAction R g P = (((numeratorCharacter g : ℤ) : R) ^ d) • P := by
  have hd (a : H) (n : Tuple → ℕ)
      (hm : ∀ e, polynomialAction R a (monomial (toExp e) 1) =
        (-1 : R) ^ n e • monomial (toExp e) 1)
      (hn : ∀ e, P.coeff (toExp e) ≠ 0 → n e % 2 = 0) :
      polynomialAction R a P = P := by
    have h := polynomialAction_scalar_of_monomials a P (fun e ↦ (-1 : R) ^ n e) 1 hm
      (fun e he ↦ by rw [neg_one_pow_eq_pow_mod_two, hn e he, pow_zero])
    simpa only [one_smul] using h
  have h0 := hd s0 (fun e ↦ e 0 + e 3) polynomialAction_s0_monomial
    (fun e he ↦ (hs e he).1.1)
  have h1 := hd s1 (fun e ↦ e 1 + e 4) polynomialAction_s1_monomial
    (fun e he ↦ (hs e he).1.2.1)
  have h2 := hd s2 (fun e ↦ e 2 + e 5) polynomialAction_s2_monomial
    (fun e he ↦ (hs e he).1.2.2)
  have h3 := polynomialAction_exchange_of_coeff sigma0 P sw0 sw0_sw0
    polynomialAction_sigma0_monomial (fun e ↦ by rw [hc (sw0 e), canonical_sw0, ← hc e])
  have h4 := polynomialAction_exchange_of_coeff sigma1 P sw1 sw1_sw1
    polynomialAction_sigma1_monomial (fun e ↦ by rw [hc (sw1 e), canonical_sw1, ← hc e])
  have h5 : polynomialAction R tau P = (-1 : R) ^ d • P := by
    apply polynomialAction_scalar_of_monomials tau P (fun e ↦ (-1 : R) ^ (e 3 + e 4 + e 5))
      ((-1 : R) ^ d)
    · intro e
      simpa only [polynomialAction_tau, smul_eq_C_mul, map_pow, map_neg, map_one] using
        (tauPolynomial_monomial (R := R) e)
    · intro e he
      have hy : (e 3 + e 4 + e 5) % 2 = d % 2 := (hs e he).2
      rw [neg_one_pow_eq_pow_mod_two (e 3 + e 4 + e 5), hy,
        ← neg_one_pow_eq_pow_mod_two d]
  have h := polynomialAction_eigen_of_generators (numeratorCharacter ^ d) P
    (by simpa [show numeratorCharacter s0 = 1 from rfl] using h0)
    (by simpa [show numeratorCharacter s1 = 1 from rfl] using h1)
    (by simpa [show numeratorCharacter s2 = 1 from rfl] using h2)
    (by simpa [show numeratorCharacter sigma0 = 1 from rfl] using h3)
    (by simpa [show numeratorCharacter sigma1 = 1 from rfl] using h4)
    (by simpa [numeratorCharacter_tau] using h5) g
  simpa only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, Int.cast_pow] using h

/-- Every numerator in the frozen orbit sector has the full group character. -/
theorem numeratorSector_character {P : MvPolynomial (Fin 6) R}
    (hP : NumeratorSector P) (g : H) :
    polynomialAction R g P = ((numeratorCharacter g : ℤ) : R) • P := by
  simpa only [pow_one] using polynomialAction_of_parity P 1
    (fun e he ↦ (hP.1 e he).2) hP.2 g

/-- The 33 Griffiths classes have the same full H character as the residue. -/
theorem gammaFrameH1_mem_chiSector (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hfix : ∀ g : H, polynomialAction R g F = F) (a : Fin 33) :
    IsChiEigen F hF hs h6 hfix (gammaFrameH1 F hF a) := by
  intro g
  rw [gammaFrameH1, HActionH1_gamma]
  have hp := numeratorSector_character (frameNumerator_sector (R := R) a) g
  have hhom : (((numeratorCharacter g : ℤ) : R) • orbitPoly R (B6 a)).IsHomogeneous 6 := by
    simpa only [smul_eq_C_mul] using
      (numeratorSector_homogeneous _ (frameNumerator_sector (R := R) a)).C_mul
        ((numeratorCharacter g : ℤ) : R)
  rw [gammaH1_congr F hF hp _ hhom, gammaH1_smul, smul_smul]
  have hsq : (ambientDet g : ℤ) * ambientDet g = 1 := by
    rcases Int.units_eq_one_or (ambientDet g) with h | h <;> simp [h]
  have hprod : ((ambientDet g : ℤ) : R) * ((numeratorCharacter g : ℤ) : R) =
      ((chi g : ℤ) : R) := by
    rw [numeratorCharacter_eq_ambientDet_mul_chi, Units.val_mul, Int.cast_mul,
      ← mul_assoc, ← Int.cast_mul, hsq, Int.cast_one, one_mul]
  rw [hprod]

/-- The canonical even orbit polynomials used in the family are H invariant. -/
theorem polynomialAction_even_orbit (e : Tuple) (he : canonical e = e)
    (hp : pairedEven e) (hy : yParity e = 0) (g : H) :
    polynomialAction R g (orbitPoly R e) = orbitPoly R e := by
  have hm (a : Tuple) : a ∈ orbitFinset e ↔ canonical a = e := by
    constructor
    · intro ha
      exact (canonical_of_mem ha).trans he
    · intro ha
      rw [← ha]
      exact self_mem_canonical_orbit a
  have hc (a : Tuple) : (orbitPoly R e).coeff (toExp a) =
      (orbitPoly R e).coeff (toExp (canonical a)) := by
    simp only [orbitPoly_coeff, hm, canonical_idempotent]
  have hs (a : Tuple) (ha : (orbitPoly R e).coeff (toExp a) ≠ 0) :
      pairedEven a ∧ yParity a = 0 % 2 := by
    have ham : a ∈ orbitFinset e := by
      by_contra hn
      exact ha (by simp only [orbitPoly_coeff, hn, ite_false])
    exact ⟨orbit_pairedEven e a hp ham, (orbit_yParity e a hp ham).trans hy⟩
  simpa only [pow_zero, one_smul] using polynomialAction_of_parity (orbitPoly R e) 0 hs hc g

/-- All 64 signed coordinate substitutions fix the localized sextic family. -/
theorem polynomialAction_localizedF (g : H) :
    polynomialAction (Rloc R) g (localizedF R) = localizedF R := by
  have hC (c : Rloc R) : polynomialAction (Rloc R) g (C c) = C c :=
    (polynomialAction (Rloc R) g).commutes c
  simp only [localizedF, universalF, map_sum, map_mul, map_C, orbitPoly_map, hC,
    polynomialAction_even_orbit _ (E40_canonical _) (E40_pairedEven _) (E40_even _)]

/-- Signed coordinate substitution commutes with every coefficient-ring map. -/
theorem polynomialAction_map {S : Type*} [CommRing S] (φ : R →+* S)
    (g : H) (P : MvPolynomial (Fin 6) R) :
    polynomialAction S g (MvPolynomial.map φ P) =
      MvPolynomial.map φ (polynomialAction R g P) := by
  have hx : ∀ k : Fin 6, MvPolynomial.map φ (coordinateImage R g k) = coordinateImage S g k :=
    fin6Cases
      (by change MvPolynomial.map φ (pairImage g.1.1.1 (X 0) (X 3) 0) = pairImage g.1.1.1 (X 0) (X 3) 0
          simpa only [map_X] using pairImage_map (MvPolynomial.map φ) g.1.1.1 (X 0) (X 3) 0)
      (by change MvPolynomial.map φ (pairImage g.1.1.2 (X 1) (X 4) 0) = pairImage g.1.1.2 (X 1) (X 4) 0
          simpa only [map_X] using pairImage_map (MvPolynomial.map φ) g.1.1.2 (X 1) (X 4) 0)
      (by change MvPolynomial.map φ (((thirdSign g.2 : ℤ) : MvPolynomial (Fin 6) R) * X 2) = _
          simp only [map_mul, map_intCast, map_X]; rfl)
      (by change MvPolynomial.map φ (pairImage g.1.1.1 (X 0) (X 3) 1) = pairImage g.1.1.1 (X 0) (X 3) 1
          simpa only [map_X] using pairImage_map (MvPolynomial.map φ) g.1.1.1 (X 0) (X 3) 1)
      (by change MvPolynomial.map φ (pairImage g.1.1.2 (X 1) (X 4) 1) = pairImage g.1.1.2 (X 1) (X 4) 1
          simpa only [map_X] using pairImage_map (MvPolynomial.map φ) g.1.1.2 (X 1) (X 4) 1)
      (by change MvPolynomial.map φ (((thirdSign g.2 : ℤ) : MvPolynomial (Fin 6) R) *
            ((pairParity g.1.1.1 : ℤ) : MvPolynomial (Fin 6) R) * X 5) = _
          simp only [map_mul, map_intCast, map_X]; rfl)
  induction P using MvPolynomial.induction_on with
  | C c => simp [polynomialAction]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, map_X, polynomialAction_X, hP, hx]

/-- The Frobenius-twisted localized sextic has the same full symmetry group. -/
theorem polynomialAction_frobPoly_localizedF (p : ℕ) [Fact p.Prime]
    [CharP (Rloc R) p] (g : H) :
    polynomialAction (Rloc R) g (frobPoly p (localizedF R)) =
      frobPoly p (localizedF R) := by
  rw [frobPoly, polynomialAction_map, polynomialAction_localizedF]

theorem six_isUnit_localizedF {p q : ℕ} (hq : p = 6 * q + 1) :
    IsUnit (6 : Rloc (ZMod p)) := by
  simpa only [map_ofNat] using
    (QcrFermatWilson.six_isUnit hq).map (algebraMap (ZMod p) (Rloc (ZMod p)))

theorem sixtyFour_isUnit_localizedF {p q : ℕ} (hq : p = 6 * q + 1) :
    IsUnit (64 : Rloc (ZMod p)) := by
  simpa only [map_ofNat] using
    (sixtyFour_isUnit hq).map (algebraMap (ZMod p) (Rloc (ZMod p)))

/-- On the Frobenius-twisted localized family, every full-character class is
in the frame span, with all smoothness and frame-minor hypotheses discharged. -/
theorem gammaH1_surjective_chi_frob_localizedF {p q : ℕ} [Fact p.Prime]
    [CharP (Rloc (ZMod p)) p] (hq : p = 6 * q + 1)
    (z : H1Omega3 (Rloc (ZMod p)) (frobPoly p (localizedF (ZMod p)))
      (frobPoly_homogeneous p localizedF_homogeneous))
    (hz : IsChiEigen (frobPoly p (localizedF (ZMod p)))
      (frobPoly_homogeneous p localizedF_homogeneous)
      (frobPoly_smoothWitness p localizedF_smooth) (six_isUnit_localizedF hq)
      (polynomialAction_frobPoly_localizedF p) z) :
    z ∈ Submodule.span (Rloc (ZMod p))
      (Set.range (gammaFrameH1 (frobPoly p (localizedF (ZMod p)))
        (frobPoly_homogeneous p localizedF_homogeneous))) :=
  gammaH1_surjective_chi _ _ _ _ (sixtyFour_isUnit_localizedF hq) _
    (frobPoly_jacobianRelation_sector p jacobianRelation_localized_sector)
    (frobPoly_frameMinorDet_isUnit p localizedF_frame) z hz

/-- The full character eigenspace contains the span of the Griffiths frame. -/
theorem isChiEigen_of_mem_frameSpan (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hfix : ∀ g : H, polynomialAction R g F = F) (z : H1Omega3 R F hF)
    (hz : z ∈ Submodule.span R (Set.range (gammaFrameH1 F hF))) :
    IsChiEigen F hF hs h6 hfix z := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hz
  intro g
  simp only [map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [gammaFrameH1_mem_chiSector F hF hs h6 hfix a g]
  exact smul_comm (c a) ((chi g : ℤ) : R) (gammaFrameH1 F hF a)

/-- The frame span is exactly the full character eigenspace. -/
theorem isChiEigen_iff_mem_frameSpan (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (h64 : IsUnit (64 : R)) (hfix : ∀ g : H, polynomialAction R g F = F)
    (hsec : ∀ r : Fin 4, NumeratorSector (jacobianRelation F r))
    (hu : IsUnit (frameMinorDet F)) (z : H1Omega3 R F hF) :
    IsChiEigen F hF hs h6 hfix z ↔
      z ∈ Submodule.span R (Set.range (gammaFrameH1 F hF)) :=
  ⟨gammaH1_surjective_chi F hF hs h6 h64 hfix hsec hu z,
    isChiEigen_of_mem_frameSpan F hF hs h6 hfix z⟩

/-- Precisely the remaining equivariance condition is needed for matrix
existence; invertibility then follows from the frozen Fermat specialization. -/
theorem exists_invertible_cartierMatrix_localizedF_iff_chi {p q : ℕ} [Fact p.Prime]
    [CharP (Rloc (ZMod p)) p] (hq : p = 6 * q + 1)
    (h2 : IsUnit (2 : Rloc (ZMod p))) :
    (∃ C : Matrix (Fin 33) (Fin 33) (Rloc (ZMod p)),
      HasCartierMatrix p (localizedF (ZMod p)) localizedF_homogeneous
        localizedF_smooth tauPolynomial_localizedF h2 C ∧ C.det ≠ 0) ↔
    ∀ a : Fin 33, IsChiEigen (frobPoly p (localizedF (ZMod p)))
      (frobPoly_homogeneous p localizedF_homogeneous)
      (frobPoly_smoothWitness p localizedF_smooth) (six_isUnit_localizedF hq)
      (polynomialAction_frobPoly_localizedF p)
      (cartierOnH1_frame p (localizedF (ZMod p)) localizedF_homogeneous
        localizedF_smooth tauPolynomial_localizedF h2 a) := by
  constructor
  · rintro ⟨C, hC, _⟩ a
    apply isChiEigen_of_mem_frameSpan
    exact (Submodule.mem_span_range_iff_exists_fun (Rloc (ZMod p))).mpr
      ⟨fun b ↦ C b a, (hC a).symm⟩
  · intro hχ
    obtain ⟨C, hC⟩ := exists_hasCartierMatrix_of_span p (localizedF (ZMod p))
      localizedF_homogeneous localizedF_smooth tauPolynomial_localizedF h2
      (fun a ↦ gammaH1_surjective_chi_frob_localizedF hq _ (hχ a))
    exact ⟨C, hC, localizedF_cartierMatrix_det_ne_zero hq C h2 hC⟩

/-- Once the Cartier images have the full character, the resulting matrix is
invertible over any field receiving an injective coefficient-ring map. -/
theorem exists_invertible_cartierMatrix_field_of_chi {p q : ℕ} [Fact p.Prime]
    [CharP (Rloc (ZMod p)) p] (hq : p = 6 * q + 1)
    (h2 : IsUnit (2 : Rloc (ZMod p)))
    (hχ : ∀ a : Fin 33, IsChiEigen (frobPoly p (localizedF (ZMod p)))
      (frobPoly_homogeneous p localizedF_homogeneous)
      (frobPoly_smoothWitness p localizedF_smooth) (six_isUnit_localizedF hq)
      (polynomialAction_frobPoly_localizedF p)
      (cartierOnH1_frame p (localizedF (ZMod p)) localizedF_homogeneous
        localizedF_smooth tauPolynomial_localizedF h2 a))
    {K : Type} [Field K] [CharP K p]
    (φ : Rloc (ZMod p) →+* K) (hφ : Function.Injective φ) :
    ∃ C : Matrix (Fin 33) (Fin 33) K,
      HasCartierMatrix p (MvPolynomial.map φ (localizedF (ZMod p)))
        (localizedF_homogeneous.map φ) (smoothWitness_map φ localizedF_smooth)
        (by rw [tauPolynomial_map, tauPolynomial_localizedF])
        (by simpa only [map_ofNat] using h2.map φ) C ∧ IsUnit C.det := by
  obtain ⟨C, hC, _⟩ := (exists_invertible_cartierMatrix_localizedF_iff_chi hq h2).mpr hχ
  exact ⟨C.map φ, localizedF_cartierMatrix_baseChange_isUnit_det hq φ hφ h2 hC⟩

/-- An integral signed coordinate involution. Its coefficient signs are fixed
by every coefficient-ring homomorphism, including Frobenius. -/
structure CoordinateInvolution where
  perm : Equiv.Perm (Fin 6)
  involutive : Function.Involutive perm
  sign : Fin 6 → ℤˣ
  sign_perm : ∀ k, sign (perm k) = sign k

namespace CoordinateInvolution

open HodgeComputer.CechDeRham

variable (s : CoordinateInvolution)

@[simp] theorem perm_perm (k : Fin 6) : s.perm (s.perm k) = k := s.involutive k

def unit (A : Type*) [CommRing A] (k : Fin 6) : Aˣ :=
  Units.map (Int.castRingHom A).toMonoidHom (s.sign k)

@[simp] theorem unit_val (A : Type*) [CommRing A] (k : Fin 6) :
    (s.unit A k : A) = ((s.sign k : ℤ) : A) := rfl

theorem sign_sq (A : Type*) [CommRing A] (k : Fin 6) :
    ((s.sign k : ℤ) : A) * ((s.sign k : ℤ) : A) = 1 := by
  rcases Int.units_eq_one_or (s.sign k) with h | h <;> simp [h]

def coords {A : Type*} [CommRing A] (z : Fin 6 → A) (k : Fin 6) : A :=
  ((s.sign k : ℤ) : A) * z (s.perm k)

def polynomial (R : Type*) [CommRing R] :
    MvPolynomial (Fin 6) R →ₐ[R] MvPolynomial (Fin 6) R :=
  aeval fun k ↦ C (((s.sign k : ℤ) : R)) * X (s.perm k)

@[simp] theorem polynomial_X (k : Fin 6) :
    s.polynomial R (X k) = C (((s.sign k : ℤ) : R)) * X (s.perm k) := by
  simp [polynomial]

@[simp] theorem polynomial_C (r : R) : s.polynomial R (C r) = C r :=
  (s.polynomial R).commutes r

theorem polynomial_involutive : Function.Involutive (s.polynomial R) := by
  have h : (s.polynomial R).comp (s.polynomial R) = AlgHom.id R _ := by
    ext k : 1
    simp only [AlgHom.comp_apply, polynomial_X, map_mul, polynomial_C,
      s.involutive k, s.sign_perm k, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, s.sign_sq, map_one, one_mul]
  exact fun P ↦ AlgHom.congr_fun h P

theorem eval_coords {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (P : MvPolynomial (Fin 6) R) :
    aeval (s.coords z) P = aeval z (s.polynomial R P) := by
  have h : aeval (s.coords z) = (aeval z).comp (s.polynomial R) := by
    ext k : 1
    simp [coords]
  exact AlgHom.congr_fun h P

theorem polynomial_pderiv (i : Fin 6) (P : MvPolynomial (Fin 6) R) :
    pderiv (s.perm i) (s.polynomial R P) =
      C (((s.sign i : ℤ) : R)) * s.polynomial R (pderiv i P) := by
  have hx (k : Fin 6) : pderiv (s.perm i) (s.polynomial R (X k)) =
      C (((s.sign i : ℤ) : R)) * s.polynomial R (pderiv i (X k)) := by
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk, s.perm.injective.ne hk]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add]
  | mul_X P k hP =>
    simp only [map_mul, map_add, pderiv_mul, hP, hx]
    rw [mul_add, mul_assoc, mul_left_comm (s.polynomial R P)]

theorem polynomial_partial (F : MvPolynomial (Fin 6) R)
    (hfix : s.polynomial R F = F) (i : Fin 6) :
    s.polynomial R (pderiv i F) =
      C (((s.sign i : ℤ) : R)) * pderiv (s.perm i) F := by
  have h := s.polynomial_pderiv i F
  rw [hfix] at h
  rw [h, ← mul_assoc, ← map_mul, s.sign_sq, map_one, one_mul]

def chartIdx (ia : ChartIdx) : ChartIdx :=
  ⟨(s.perm ia.1.1, s.perm ia.1.2), fun h ↦ ia.2 (s.perm.injective h)⟩

@[simp] theorem chartIdx_involutive (ia : ChartIdx) : s.chartIdx (s.chartIdx ia) = ia := by
  apply Subtype.ext
  exact Prod.ext (s.involutive ia.1.1) (s.involutive ia.1.2)

theorem chartPoint_equation (F : MvPolynomial (Fin 6) R)
    (hfix : s.polynomial R F = F) (ia : ChartIdx) :
    aeval (s.coords (etaleCoord F ia)) F = 0 := by
  rw [s.eval_coords, hfix, etaleCoord_eval, etaleChart_equation]

theorem chartPoint_normalized (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    s.coords (etaleCoord F ia) (s.chartIdx ia).1.2 =
      (s.unit (etaleChartRing F ia) ia.1.2 : etaleChartRing F ia) := by
  change ((s.sign (s.perm ia.1.2) : ℤ) : etaleChartRing F ia) *
    etaleCoord F ia (s.perm (s.perm ia.1.2)) = _
  rw [s.sign_perm, s.involutive, etaleCoord_normalized, mul_one, unit_val]

theorem chartPoint_partial (F : MvPolynomial (Fin 6) R)
    (hfix : s.polynomial R F = F) (ia : ChartIdx) :
    IsUnit (aeval (s.coords (etaleCoord F ia)) (pderiv (s.chartIdx ia).1.1 F)) := by
  rw [s.eval_coords, s.polynomial_partial F hfix, map_mul, aeval_C]
  change IsUnit (algebraMap R (etaleChartRing F ia) (((s.sign (s.perm ia.1.1) : ℤ) : R)) *
    aeval (etaleCoord F ia) (pderiv (s.perm (s.perm ia.1.1)) F))
  rw [s.sign_perm, s.involutive, map_intCast]
  exact (s.unit (etaleChartRing F ia) ia.1.1).isUnit.mul
    (by rw [etaleCoord_eval]; exact etaleChart_partial_isUnit F ia)

/-- Pullback from the reindexed Jacobian chart under the signed involution. -/
def chartHom (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia : ChartIdx) :
    etaleChartRing F (s.chartIdx ia) →ₐ[R] etaleChartRing F ia :=
  etalePointMap F hF (s.coords (etaleCoord F ia)) (s.chartPoint_equation F hfix ia)
    (s.chartIdx ia) (s.unit (etaleChartRing F ia) ia.1.2) (s.chartPoint_normalized F ia)
    (s.chartPoint_partial F hfix ia)

theorem chartHom_coord (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia : ChartIdx) (k : Fin 6) :
    s.chartHom F hF hfix ia (etaleCoord F (s.chartIdx ia) k) =
      (↑(s.unit (etaleChartRing F ia) ia.1.2)⁻¹ : etaleChartRing F ia) *
        s.coords (etaleCoord F ia) k :=
  etalePointMap_coord F hF _ _ _ _ _ _ k

@[simp] theorem unit_inv (A : Type*) [CommRing A] (k : Fin 6) :
    (s.unit A k)⁻¹ = s.unit A k := by
  rcases Int.units_eq_one_or (s.sign k) with h | h <;> simp [unit, h]

theorem chartHom_coord_sign (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia : ChartIdx) (k : Fin 6) :
    s.chartHom F hF hfix ia (etaleCoord F (s.chartIdx ia) k) =
      ((s.sign ia.1.2 : ℤ) : etaleChartRing F ia) * ((s.sign k : ℤ) : etaleChartRing F ia) *
        etaleCoord F ia (s.perm k) := by
  rw [s.chartHom_coord, s.unit_inv, unit_val, coords, mul_assoc]

private theorem overlap_normalized (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    overlapCoord F ia jb ia.1.2 = 1 := by
  rw [← resLeft_coord F ia jb, etaleCoord_normalized, map_one]

def overlapPoint (F : MvPolynomial (Fin 6) R)
    (hfix : s.polynomial R F = F) (ia jb : ChartIdx) :
    PairPoint F (s.chartIdx ia) (s.chartIdx jb) (overlapRing F ia jb) where
  coord := s.coords (overlapCoord F ia jb)
  equation := by
    rw [s.eval_coords, hfix, overlapCoord_eval, chart_equation, map_zero]
  leftUnit := s.unit (overlapRing F ia jb) ia.1.2
  rightUnit := s.unit (overlapRing F ia jb) jb.1.2 * overlapScale F ia jb
  left_spec := by
    change ((s.sign (s.perm ia.1.2) : ℤ) : overlapRing F ia jb) *
      overlapCoord F ia jb (s.perm (s.perm ia.1.2)) = _
    rw [s.sign_perm, s.involutive, overlap_normalized, mul_one, unit_val]
  right_spec := by
    change ((s.sign (s.perm jb.1.2) : ℤ) : overlapRing F ia jb) *
      overlapCoord F ia jb (s.perm (s.perm jb.1.2)) = _
    rw [s.sign_perm, s.involutive, Units.val_mul, unit_val]
    exact congrArg _ (overlap_units F ia jb).2.1.unit_spec.symm
  left_partial := by
    rw [s.eval_coords, s.polynomial_partial F hfix, map_mul, aeval_C]
    change IsUnit (algebraMap R (overlapRing F ia jb) (((s.sign (s.perm ia.1.1) : ℤ) : R)) *
      aeval (overlapCoord F ia jb) (pderiv (s.perm (s.perm ia.1.1)) F))
    rw [s.sign_perm, s.involutive, map_intCast, overlapCoord_eval]
    exact (s.unit (overlapRing F ia jb) ia.1.1).isUnit.mul (overlap_units F ia jb).1
  right_partial := by
    rw [s.eval_coords, s.polynomial_partial F hfix, map_mul, aeval_C]
    change IsUnit (algebraMap R (overlapRing F ia jb) (((s.sign (s.perm jb.1.1) : ℤ) : R)) *
      aeval (overlapCoord F ia jb) (pderiv (s.perm (s.perm jb.1.1)) F))
    rw [s.sign_perm, s.involutive, map_intCast, overlapCoord_eval]
    exact (s.unit (overlapRing F ia jb) jb.1.1).isUnit.mul (overlap_units F ia jb).2.2

def overlapHom (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia jb : ChartIdx) :
    overlapRing F (s.chartIdx ia) (s.chartIdx jb) →ₐ[R] overlapRing F ia jb :=
  (s.overlapPoint F hfix ia jb).overlapMap hF

theorem overlapHom_coord (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia jb : ChartIdx) (k : Fin 6) :
    s.overlapHom F hF hfix ia jb (overlapCoord F (s.chartIdx ia) (s.chartIdx jb) k) =
      ((s.sign ia.1.2 : ℤ) : overlapRing F ia jb) * ((s.sign k : ℤ) : overlapRing F ia jb) *
        overlapCoord F ia jb (s.perm k) := by
  rw [overlapHom, PairPoint.overlapMap_coord]
  change (↑(s.unit (overlapRing F ia jb) ia.1.2)⁻¹ : overlapRing F ia jb) *
    s.coords (overlapCoord F ia jb) k = _
  rw [s.unit_inv, unit_val, coords, mul_assoc]

theorem overlapHom_resLeft (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia jb : ChartIdx) :
    (s.overlapHom F hF hfix ia jb).comp (resLeft F (s.chartIdx ia) (s.chartIdx jb)) =
      (resLeft F ia jb).comp (s.chartHom F hF hfix ia) := by
  apply etaleCoord_hom_ext
  intro k
  simp only [AlgHom.comp_apply, resLeft_coord, s.overlapHom_coord, s.chartHom_coord_sign,
    map_mul, map_intCast]

theorem overlapHom_resRight (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia jb : ChartIdx) :
    (s.overlapHom F hF hfix ia jb).comp (resRight F hF (s.chartIdx ia) (s.chartIdx jb)) =
      (resRight F hF ia jb).comp (s.chartHom F hF hfix jb) := by
  rw [overlapHom, PairPoint.resRight_square]
  apply etaleCoord_hom_ext
  intro k
  rw [PairPoint.rightEtale, etalePointMap_coord]
  change (↑(s.unit (overlapRing F ia jb) jb.1.2 * overlapScale F ia jb)⁻¹ :
      overlapRing F ia jb) * s.coords (overlapCoord F ia jb) k =
    resRight F hF ia jb (s.chartHom F hF hfix jb (etaleCoord F (s.chartIdx jb) k))
  rw [s.chartHom_coord_sign, map_mul, map_mul, map_intCast, map_intCast,
    resRight_coord, mul_inv_rev, Units.val_mul, s.unit_inv, unit_val, coords,
    mul_assoc, mul_left_comm (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb),
    mul_left_comm (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb), mul_assoc]

def linear (A : Type*) [CommRing A] : AmbientCotangent A →ₗ[A] AmbientCotangent A where
  toFun := s.coords
  map_add' v w := by ext k; simp [coords, mul_add]
  map_smul' a v := by ext k; simp [coords, mul_left_comm]

theorem linear_basis (A : Type*) [CommRing A] (k : Fin 6) :
    s.linear A (Pi.basisFun A (Fin 6) k) =
      ((s.sign k : ℤ) : A) • Pi.basisFun A (Fin 6) (s.perm k) := by
  ext j
  have hkj : k = s.perm j ↔ s.perm k = j := by
    constructor
    · intro h
      rw [h, s.involutive]
    · intro h
      rw [← h, s.involutive]
  by_cases hj : j = s.perm k
  · subst j
    change ((s.sign (s.perm k) : ℤ) : A) * (Pi.basisFun A (Fin 6) k) (s.perm (s.perm k)) =
      ((s.sign k : ℤ) : A) * (Pi.basisFun A (Fin 6) (s.perm k)) (s.perm k)
    rw [s.sign_perm, s.involutive]
    simp
  · simp [linear, coords, Pi.basisFun_apply, hkj, Ne.symm hj]

def determinant : ℤˣ := (∏ k : Fin 6, s.sign k) * Equiv.Perm.sign s.perm

theorem determinant_cast (A : Type*) [CommRing A] :
    ((s.determinant : ℤ) : A) =
      (∏ k : Fin 6, ((s.sign k : ℤ) : A)) * ((Equiv.Perm.sign s.perm : ℤ) : A) := by
  simp only [determinant, Units.val_mul, Units.coe_prod, Int.cast_mul, Int.cast_prod]

def exterior (A : Type*) [CommRing A] :
    ExteriorAlgebra A (AmbientCotangent A) →ₐ[A] ExteriorAlgebra A (AmbientCotangent A) :=
  ExteriorAlgebra.map (s.linear A)

theorem exterior_volume (A : Type*) [CommRing A] :
    s.exterior A (freeCoordinateVolume A).1 =
      ((s.determinant : ℤ) : A) • (freeCoordinateVolume A).1 := by
  rw [freeCoordinateVolume_coe]
  change ExteriorAlgebra.map (s.linear A)
    (ExteriorAlgebra.ιMulti A 6 (Pi.basisFun A (Fin 6))) = _
  rw [ExteriorAlgebra.map_apply_ιMulti]
  simp only [Function.comp_def, s.linear_basis]
  rw [AlternatingMap.map_smul_univ]
  change _ • ExteriorAlgebra.ιMulti A 6 ((Pi.basisFun A (Fin 6)) ∘ s.perm) = _
  rw [AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul A,
    smul_smul, s.determinant_cast]

theorem exterior_contraction (A : Type*) [CommRing A] (i : Fin 6)
    (x : ExteriorAlgebra A (AmbientCotangent A)) :
    s.exterior A (CliffordAlgebra.contractLeft (coordinateCovector A i) x) =
      ((s.sign i : ℤ) : A) • CliffordAlgebra.contractLeft (coordinateCovector A (s.perm i))
        (s.exterior A x) := by
  have hp (v : AmbientCotangent A) :
      (((s.sign i : ℤ) : A) • coordinateCovector A (s.perm i)) (s.linear A v) =
        (RingHom.id A) (coordinateCovector A i v) := by
    change ((s.sign i : ℤ) : A) * (((s.sign (s.perm i) : ℤ) : A) *
      v (s.perm (s.perm i))) = v i
    rw [s.sign_perm, s.involutive, ← mul_assoc, s.sign_sq, one_mul]
  have h := exteriorMap_contraction (RingHom.id A) (s.linear A) (s.exterior A).toRingHom
    (fun a ↦ (s.exterior A).commutes a) (ExteriorAlgebra.map_apply_ι (s.linear A))
    (coordinateCovector A i) (((s.sign i : ℤ) : A) • coordinateCovector A (s.perm i)) hp x
  change CliffordAlgebra.contractLeft (((s.sign i : ℤ) : A) • coordinateCovector A (s.perm i))
    (s.exterior A x) = s.exterior A (CliffordAlgebra.contractLeft (coordinateCovector A i) x) at h
  rw [← h]
  exact congrArg (fun f : ExteriorAlgebra A (AmbientCotangent A) →ₗ[A]
    ExteriorAlgebra A (AmbientCotangent A) ↦ f (s.exterior A x))
      (map_smul (CliffordAlgebra.contractLeft
        (Q := (0 : QuadraticForm A (AmbientCotangent A)))) ((s.sign i : ℤ) : A) _)

theorem exterior_euler (A : Type*) [CommRing A] (z : Fin 6 → A) :
    s.exterior A (freeEulerForm (s.coords z)).1 =
      ((s.determinant : ℤ) : A) • (freeEulerForm z).1 := by
  let l := ∑ k, z k • coordinateCovector A k
  let l' := ∑ k, s.coords z k • coordinateCovector A k
  have hp (v : AmbientCotangent A) : l (s.linear A v) = (RingHom.id A) (l' v) := by
    simp only [l, l', LinearMap.sum_apply, LinearMap.smul_apply, coordinateCovector_apply,
      RingHom.id_apply, smul_eq_mul]
    change (∑ k, z k * (((s.sign k : ℤ) : A) * v (s.perm k))) =
      ∑ k, (((s.sign k : ℤ) : A) * z (s.perm k)) * v k
    rw [← Equiv.sum_comp s.perm (fun k ↦ z k * (((s.sign k : ℤ) : A) * v (s.perm k)))]
    simp only [s.perm_perm, s.sign_perm]
    exact Finset.sum_congr rfl (fun k _ ↦ by rw [mul_left_comm, mul_assoc])
  have hn := exteriorMap_contraction (RingHom.id A) (s.linear A) (s.exterior A).toRingHom
    (fun a ↦ (s.exterior A).commutes a) (ExteriorAlgebra.map_apply_ι (s.linear A))
    l' l hp (freeCoordinateVolume A).1
  change CliffordAlgebra.contractLeft l (s.exterior A (freeCoordinateVolume A).1) =
    s.exterior A (CliffordAlgebra.contractLeft l' (freeCoordinateVolume A).1) at hn
  rw [freeEulerForm_coe, hn.symm, s.exterior_volume, map_smul, freeEulerForm_coe]

theorem exterior_residueOne (A : Type*) [CommRing A] (z : Fin 6 → A) (i : Fin 6) :
    s.exterior A (freeResidueOne (s.coords z) i).1 =
      (((s.determinant : ℤ) : A) * ((s.sign i : ℤ) : A)) •
        (freeResidueOne z (s.perm i)).1 := by
  rw [freeResidueOne_coe, s.exterior_contraction, s.exterior_euler, map_smul,
    smul_smul, mul_comm, freeResidueOne_coe]

theorem exterior_residueTwo (A : Type*) [CommRing A] (z : Fin 6 → A) (i j : Fin 6) :
    s.exterior A (freeResidueTwo (s.coords z) i j).1 =
      (((s.determinant : ℤ) : A) * ((s.sign i : ℤ) : A) * ((s.sign j : ℤ) : A)) •
        (freeResidueTwo z (s.perm i) (s.perm j)).1 := by
  rw [freeResidueTwo_coe_one, s.exterior_contraction, s.exterior_residueOne, map_smul,
    smul_smul, mul_comm ((s.sign j : ℤ) : A), freeResidueTwo_coe_one]

theorem differentialMap {A : Type u} [CommRing A] [Algebra R A] (z : Fin 6 → A) :
    coordinateDifferentialMap R (s.coords z) =
      (coordinateDifferentialMap R z).comp (s.linear A) := by
  apply (Pi.basisFun A (Fin 6)).ext
  intro k
  rw [LinearMap.comp_apply, s.linear_basis, map_smul]
  simp only [coordinateDifferentialMap, Module.Basis.constr_basis]
  change KaehlerDifferential.D R A (((s.sign k : ℤ) : A) * z (s.perm k)) =
    ((s.sign k : ℤ) : A) • KaehlerDifferential.D R A (z (s.perm k))
  rcases Int.units_eq_one_or (s.sign k) with h | h <;> simp [h]

theorem evaluated_map {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (n : ℕ) (α α' : ⋀[A]^n (AmbientCotangent A)) (c : A)
    (h : s.exterior A α'.1 = c • α.1) :
    exteriorPower.map n (coordinateDifferentialMap R (s.coords z)) α' =
      c • exteriorPower.map n (coordinateDifferentialMap R z) α := by
  apply Subtype.ext
  simp only [exteriorPower.coe_map, Submodule.coe_smul]
  rw [s.differentialMap]
  change ExteriorAlgebra.map ((coordinateDifferentialMap R z).comp (s.linear A)) α'.1 = _
  rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  change ExteriorAlgebra.map (coordinateDifferentialMap R z) (s.exterior A α'.1) = _
  rw [h, map_smul]

theorem evaluatedEulerTwo_signed {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i j : Fin 6) :
    evaluatedEulerTwo R (s.coords z) i j =
      (((s.determinant : ℤ) : A) * ((s.sign i : ℤ) : A) * ((s.sign j : ℤ) : A)) •
        evaluatedEulerTwo R z (s.perm i) (s.perm j) :=
  s.evaluated_map z 3 _ _ _ (s.exterior_residueTwo A z i j)

theorem eulerResidueForm_signed {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (i : Fin 6) :
    eulerResidueForm R (s.coords z) i =
      (((s.determinant : ℤ) : A) * ((s.sign i : ℤ) : A)) •
        eulerResidueForm R z (s.perm i) :=
  s.evaluated_map z 4 _ _ _ (s.exterior_residueOne A z i)

theorem sign_pow_even (A : Type*) [CommRing A] (k : Fin 6) (n : ℕ) :
    ((s.sign k : ℤ) : A) ^ (2 * n) = 1 := by
  rw [pow_mul, pow_two, s.sign_sq, one_pow]

theorem sign_pow_odd (A : Type*) [CommRing A] (k : Fin 6) (n : ℕ) :
    ((s.sign k : ℤ) : A) ^ (2 * n + 1) = ((s.sign k : ℤ) : A) := by
  rw [pow_succ, s.sign_pow_even, one_mul]

theorem eval_normalized {A : Type u} [CommRing A] [Algebra R A]
    (z : Fin 6 → A) (a : Fin 6) (P : MvPolynomial (Fin 6) R)
    {d : ℕ} (hP : P.IsHomogeneous d) :
    aeval (((s.sign a : ℤ) : A) • s.coords z) P =
      ((s.sign a : ℤ) : A) ^ d * aeval z (s.polynomial R P) := by
  have h := (hP.map (algebraMap R A)).eval_smul ((s.sign a : ℤ) : A) (s.coords z)
  have h' : aeval (((s.sign a : ℤ) : A) • s.coords z) P =
      ((s.sign a : ℤ) : A) ^ d * aeval (s.coords z) P := by
    simpa only [aeval_def, eval_map] using h
  rw [h', s.eval_coords]

theorem chartHom_eval (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia : ChartIdx) (P : MvPolynomial (Fin 6) R)
    {d : ℕ} (hP : P.IsHomogeneous d) :
    s.chartHom F hF hfix ia (aeval (etaleCoord F (s.chartIdx ia)) P) =
      ((s.sign ia.1.2 : ℤ) : etaleChartRing F ia) ^ d *
        aeval (etaleCoord F ia) (s.polynomial R P) := by
  have h : (s.chartHom F hF hfix ia).comp (aeval (etaleCoord F (s.chartIdx ia))) =
      aeval (((s.sign ia.1.2 : ℤ) : etaleChartRing F ia) • s.coords (etaleCoord F ia)) := by
    ext k : 1
    simp only [AlgHom.comp_apply, aeval_X, s.chartHom_coord_sign, Pi.smul_apply,
      smul_eq_mul, coords, mul_assoc]
  exact (AlgHom.congr_fun h P).trans (s.eval_normalized _ _ P hP)

theorem overlapHom_eval (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia jb : ChartIdx) (P : MvPolynomial (Fin 6) R)
    {d : ℕ} (hP : P.IsHomogeneous d) :
    s.overlapHom F hF hfix ia jb (aeval (overlapCoord F (s.chartIdx ia) (s.chartIdx jb)) P) =
      ((s.sign ia.1.2 : ℤ) : overlapRing F ia jb) ^ d *
        aeval (overlapCoord F ia jb) (s.polynomial R P) := by
  have h : (s.overlapHom F hF hfix ia jb).comp
      (aeval (overlapCoord F (s.chartIdx ia) (s.chartIdx jb))) =
      aeval (((s.sign ia.1.2 : ℤ) : overlapRing F ia jb) • s.coords (overlapCoord F ia jb)) := by
    ext k : 1
    simp only [AlgHom.comp_apply, aeval_X, s.overlapHom_coord, Pi.smul_apply,
      smul_eq_mul, coords, mul_assoc]
  exact (AlgHom.congr_fun h P).trans (s.eval_normalized _ _ P hP)

theorem chartHom_partial (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia : ChartIdx) (k : Fin 6) :
    s.chartHom F hF hfix ia (aeval (etaleCoord F (s.chartIdx ia)) (pderiv k F)) =
      ((s.sign ia.1.2 : ℤ) : etaleChartRing F ia) * ((s.sign k : ℤ) : etaleChartRing F ia) *
        aeval (etaleCoord F ia) (pderiv (s.perm k) F) := by
  rw [s.chartHom_eval F hF hfix ia _ hF.pderiv, s.polynomial_partial F hfix,
    s.sign_pow_odd _ _ 2, map_mul, aeval_C, map_intCast, mul_assoc]

theorem overlapHom_partial (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia jb : ChartIdx) (k : Fin 6) :
    s.overlapHom F hF hfix ia jb
      (aeval (overlapCoord F (s.chartIdx ia) (s.chartIdx jb)) (pderiv k F)) =
      ((s.sign ia.1.2 : ℤ) : overlapRing F ia jb) * ((s.sign k : ℤ) : overlapRing F ia jb) *
        aeval (overlapCoord F ia jb) (pderiv (s.perm k) F) := by
  rw [s.overlapHom_eval F hF hfix ia jb _ hF.pderiv, s.polynomial_partial F hfix,
    s.sign_pow_odd _ _ 2, map_mul, aeval_C, map_intCast, mul_assoc]

private theorem eulerResidueForm_pullback_scaled {A : Type u} [CommRing A] [Algebra R A]
    (z z' : Fin 6 → A) (i a : Fin 6)
    (hz : z' = ((s.sign a : ℤ) : A) • s.coords z) :
    eulerResidueForm R z' (s.perm i) =
      (((s.determinant : ℤ) : A) * (((s.sign a : ℤ) : A) * ((s.sign i : ℤ) : A))) •
        eulerResidueForm R z i := by
  rw [hz, eulerResidueForm_rescale, s.eulerResidueForm_signed, s.sign_perm, s.perm_perm,
    s.sign_pow_odd A a 2, smul_smul, mul_left_comm]

private theorem evaluatedEulerTwo_pullback_scaled {A : Type u} [CommRing A] [Algebra R A]
    (z z' : Fin 6 → A) (i j a : Fin 6)
    (hz : z' = ((s.sign a : ℤ) : A) • s.coords z) :
    evaluatedEulerTwo R z' (s.perm i) (s.perm j) =
      (((s.determinant : ℤ) : A) * (((s.sign i : ℤ) : A) * ((s.sign j : ℤ) : A))) •
        evaluatedEulerTwo R z i j := by
  rw [hz, evaluatedEulerTwo_rescale, s.evaluatedEulerTwo_signed, s.sign_perm, s.sign_perm,
    s.perm_perm, s.perm_perm, s.sign_pow_even A a 2, one_smul, mul_assoc]

private theorem chart_partial_isUnit (F : MvPolynomial (Fin 6) R) (ia : ChartIdx) :
    IsUnit (aeval (etaleCoord F ia) (pderiv ia.1.1 F)) := by
  rw [etaleCoord_eval]
  exact etaleChart_partial_isUnit F ia

private theorem chartHom_partial_self (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia : ChartIdx) :
    s.chartHom F hF hfix ia
      (aeval (etaleCoord F (s.chartIdx ia)) (pderiv (s.chartIdx ia).1.1 F)) =
      ((s.sign ia.1.2 : ℤ) : etaleChartRing F ia) *
        ((s.sign ia.1.1 : ℤ) : etaleChartRing F ia) *
        aeval (etaleCoord F ia) (pderiv ia.1.1 F) := by
  simpa only [chartIdx, s.sign_perm, s.perm_perm] using
    s.chartHom_partial F hF hfix ia (s.chartIdx ia).1.1

private theorem cancel_signed_form {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (q b p d : A) (hq : IsUnit q) (hb : IsUnit b)
    (x y w : M) (hx : (q * b) • x = p • ((d * q) • w)) (hy : b • y = p • w) :
    x = d • y := by
  apply unit_smul_injective (hq.mul hb)
  dsimp only
  rw [hx, smul_smul, mul_comm p (d * q), ← smul_smul, ← hy, smul_smul,
    mul_assoc d q b, mul_comm d (q * b), ← smul_smul]

private theorem cancel_signed_form_one {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] {q b₁ b₂ d : A} (hq : IsUnit q) (hb : IsUnit b₂)
    {x y w₁ w₂ : M} (hden : b₁ = q * b₂) (hx : b₁ • x = w₁) (hr : w₁ = (d * q) • w₂)
    (hy : b₂ • y = w₂) :
    x = d • y := by
  subst hden hr
  exact cancel_signed_form q b₂ 1 d hq hb x y w₂ (by rwa [one_smul]) (by rwa [one_smul])

private theorem cancel_signed_form_int {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {q b₁ b₂ p₁ p₂ : A} {d : ℤ} (hq : IsUnit q) (hb : IsUnit b₂)
    {x y w₁ w₂ : M} (hden : b₁ = q * b₂) (hnum : p₁ = p₂)
    (hx : b₁ • x = p₁ • w₁) (hr : w₁ = ((d : A) * q) • w₂) (hy : b₂ • y = p₂ • w₂) :
    x = (d : R) • y := by
  subst hden hnum hr
  exact (cancel_signed_form q b₂ p₁ (d : A) hq hb x y w₂ hx hy).trans
    (by rw [← map_intCast (algebraMap R A), IsScalarTower.algebraMap_smul])

private theorem cancel_sq_form_int {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {b₁ b₂ p₁ p₂ : A} {d : ℤ} (hb : IsUnit b₂)
    {x y w₁ w₂ : M} (hden : b₁ = b₂) (hnum : p₁ = p₂)
    (hx : b₁ • x = p₁ • w₁) (hw : w₁ = (d : A) • w₂) (hy : b₂ • y = p₂ • w₂) :
    x = (d : R) • y := by
  subst hden hnum hw
  apply unit_smul_injective hb
  dsimp only
  rw [hx, ← map_intCast (algebraMap R A) d, IsScalarTower.algebraMap_smul,
    smul_comm p₁ (d : R) w₂, ← hy, smul_comm]

theorem chartHom_omegaCY (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia : ChartIdx) :
    deRhamMap (s.chartHom F hF hfix ia) 4 (omegaCYChart F (s.chartIdx ia)) =
      ((s.determinant : ℤ) : etaleChartRing F ia) • omegaCYChart F ia := by
  let A := etaleChartRing F ia
  have hc : (fun k ↦ s.chartHom F hF hfix ia (etaleCoord F (s.chartIdx ia) k)) =
      ((s.sign ia.1.2 : ℤ) : A) • s.coords (etaleCoord F ia) :=
    funext fun k ↦ (s.chartHom_coord_sign F hF hfix ia k).trans (mul_assoc _ _ _)
  exact cancel_signed_form_one (M := deRhamModule R A 4)
    ((s.unit A ia.1.2).isUnit.mul (s.unit A ia.1.1).isUnit) (chart_partial_isUnit F ia)
    (s.chartHom_partial_self F hF hfix ia)
    (omegaCYChart_pullback_clears F (s.chartIdx ia) (s.chartHom F hF hfix ia))
    (s.eulerResidueForm_pullback_scaled (R := R) (etaleCoord F ia) _ ia.1.1 ia.1.2 hc)
    (omegaCYChart_denominator_clears F ia)

theorem overlapHom_gamma (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (hP : P.IsHomogeneous 6) (ia jb : ChartIdx) :
    deRhamMap (s.overlapHom F hF hfix ia jb) 3
      (gamma F P (s.chartIdx ia) (s.chartIdx jb)) =
      ((s.determinant : ℤ) : R) • gamma F (s.polynomial R P) ia jb := by
  let A := overlapRing F ia jb
  let a : A := ((s.sign ia.1.2 : ℤ) : A)
  let i : A := ((s.sign ia.1.1 : ℤ) : A)
  let j : A := ((s.sign jb.1.1 : ℤ) : A)
  let fi := aeval (overlapCoord F ia jb) (pderiv ia.1.1 F)
  let fj := aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)
  have hfi : IsUnit fi := by
    dsimp [fi]; rw [overlapCoord_eval]; exact (overlap_units F ia jb).1
  have hfj : IsUnit fj := by
    dsimp [fj]; rw [overlapCoord_eval]; exact (overlap_units F ia jb).2.2
  have hc : (fun k ↦ s.overlapHom F hF hfix ia jb
      (overlapCoord F (s.chartIdx ia) (s.chartIdx jb) k)) =
      a • s.coords (overlapCoord F ia jb) :=
    funext fun k ↦ (s.overlapHom_coord F hF hfix ia jb k).trans (mul_assoc _ _ _)
  have hp (k : Fin 6) : s.overlapHom F hF hfix ia jb
      (aeval (overlapCoord F (s.chartIdx ia) (s.chartIdx jb)) (pderiv (s.perm k) F)) =
      a * ((s.sign k : ℤ) : A) * aeval (overlapCoord F ia jb) (pderiv k F) := by
    simpa only [s.sign_perm, s.perm_perm] using
      s.overlapHom_partial F hF hfix ia jb (s.perm k)
  have hn : s.overlapHom F hF hfix ia jb
      (aeval (overlapCoord F (s.chartIdx ia) (s.chartIdx jb)) P) =
      aeval (overlapCoord F ia jb) (s.polynomial R P) := by
    simpa only [s.sign_pow_even A ia.1.2 3, one_mul] using
      s.overlapHom_eval F hF hfix ia jb P hP
  have hden : s.overlapHom F hF hfix ia jb
      (aeval (overlapCoord F (s.chartIdx ia) (s.chartIdx jb))
        (pderiv (s.chartIdx ia).1.1 F)) *
    s.overlapHom F hF hfix ia jb
      (aeval (overlapCoord F (s.chartIdx ia) (s.chartIdx jb))
        (pderiv (s.chartIdx jb).1.1 F)) = (i * j) * (fi * fj) := by
    change s.overlapHom F hF hfix ia jb (aeval _ (pderiv (s.perm ia.1.1) F)) *
      s.overlapHom F hF hfix ia jb (aeval _ (pderiv (s.perm jb.1.1) F)) = _
    rw [hp, hp, mul_mul_mul_comm (a * i) fi (a * j) fj, mul_mul_mul_comm a i a j,
      show a * a = 1 from s.sign_sq A ia.1.2, one_mul]
  exact cancel_signed_form_int (R := R) (M := deRhamModule R A 3)
    ((s.unit A ia.1.1).isUnit.mul (s.unit A jb.1.1).isUnit) (hfi.mul hfj) hden hn
    (gamma_pullback_denominator_clears F P (s.chartIdx ia) (s.chartIdx jb)
      (s.overlapHom F hF hfix ia jb))
    (s.evaluatedEulerTwo_pullback_scaled (R := R) (overlapCoord F ia jb) _ ia.1.1 jb.1.1 ia.1.2 hc)
    (gamma_denominator_clears F (s.polynomial R P) ia jb)

theorem polynomial_phiNumerator (F P : MvPolynomial (Fin 6) R)
    (hfix : s.polynomial R F = F) (k : Fin 6) :
    s.polynomial R (phiNumeratorMap F k P) =
      phiNumeratorMap F (s.perm k) (s.polynomial R P) := by
  have hs : C (((s.sign k : ℤ) : R)) * C (((s.sign k : ℤ) : R)) = (1 : MvPolynomial (Fin 6) R) := by
    rw [← map_mul, s.sign_sq, map_one]
  have hp : s.polynomial R (pderiv k P) =
      C (((s.sign k : ℤ) : R)) * pderiv (s.perm k) (s.polynomial R P) := by
    have h := congrArg (C (((s.sign k : ℤ) : R)) * ·) (s.polynomial_pderiv (R := R) k P)
    simpa only [← mul_assoc, hs, one_mul] using h.symm
  have hf := s.polynomial_partial F hfix k
  have hff := s.polynomial_pderiv (R := R) k (pderiv k F)
  rw [hf] at hff
  simp only [pderiv_mul, pderiv_C, zero_mul, zero_add] at hff
  have hff' : s.polynomial R (pderiv k (pderiv k F)) =
      pderiv (s.perm k) (pderiv (s.perm k) F) := by
    have h := congrArg (C (((s.sign k : ℤ) : R)) * ·) hff
    simpa only [← mul_assoc, hs, one_mul] using h.symm
  rw [phiNumeratorMap_apply, map_sub, map_mul, map_mul,
    phiNumeratorMap_apply, hp, hf, hff']
  exact congrArg (· - _) (by rw [mul_mul_mul_comm, hs, one_mul])

theorem chartHom_phi (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (hP : P.IsHomogeneous 6) (ia : ChartIdx) :
    deRhamMap (s.chartHom F hF hfix ia) 4 (phi F (s.chartIdx ia) P) =
      ((s.determinant : ℤ) : R) • phi F ia (s.polynomial R P) := by
  let A := etaleChartRing F ia
  let a : A := ((s.sign ia.1.2 : ℤ) : A)
  let i : A := ((s.sign ia.1.1 : ℤ) : A)
  let fi := aeval (etaleCoord F ia) (pderiv ia.1.1 F)
  have hn : s.chartHom F hF hfix ia
      (aeval (etaleCoord F (s.chartIdx ia)) (phiNumeratorMap F (s.chartIdx ia).1.1 P)) =
      aeval (etaleCoord F ia) (phiNumeratorMap F ia.1.1 (s.polynomial R P)) := by
    have he := s.chartHom_eval F hF hfix ia _
      (phiNumerator_homogeneous F P hF hP (s.chartIdx ia).1.1)
    simpa only [s.polynomial_phiNumerator F P hfix, chartIdx, s.perm_perm,
      s.sign_pow_even A ia.1.2 5, one_mul] using he
  have hden : (a * i * fi) ^ 2 = fi ^ 2 := by
    rw [mul_pow, mul_pow, show a ^ 2 = 1 from s.sign_pow_even A ia.1.2 1,
      show i ^ 2 = 1 from s.sign_pow_even A ia.1.1 1, one_mul, one_mul]
  exact cancel_sq_form_int (R := R) (M := deRhamModule R A 4) ((chart_partial_isUnit F ia).pow 2)
    ((congrArg (fun b : A ↦ b ^ 2) (s.chartHom_partial_self F hF hfix ia)).trans hden) hn
    (phi_pullback_denominator_clears F P (s.chartIdx ia) (s.chartHom F hF hfix ia))
    (s.chartHom_omegaCY F hF hfix ia)
    (phi_denominator_clears F (s.polynomial R P) ia)

theorem polynomial_map {S : Type*} [CommRing S] (ψ : R →+* S)
    (P : MvPolynomial (Fin 6) R) :
    MvPolynomial.map ψ (s.polynomial R P) = s.polynomial S (MvPolynomial.map ψ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP => simp only [map_mul, s.polynomial_X, hP, map_X, map_intCast]

theorem polynomial_frob (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hfix : s.polynomial R F = F) :
    s.polynomial R (frobPoly p F) = frobPoly p F := by
  rw [frobPoly, ← s.polynomial_map, hfix]

private theorem overlap_ringHom_ext {B : Type u} [CommRing B]
    (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) (f g : overlapRing F ia jb →+* B)
    (hc : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hx : ∀ k, f (overlapCoord F ia jb k) = g (overlapCoord F ia jb k)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDenominator F ia jb))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · exact hc
  · intro k
    change f (overlapBase F ia jb (chartMap F ia.1.2 (X k))) =
      g (overlapBase F ia jb (chartMap F ia.1.2 (X k)))
    simpa only [overlapCoord, chartCoord, dehomog_X_ne] using hx k.1

def frobOverlapRingHom (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    overlapRing F ia jb →+* overlapRing (frobPoly p F) ia jb :=
  (frobTwistOverlapEquiv p F ia jb).toRingHom.comp (FrobTwist.includeLeft R p _)

@[simp] theorem frobOverlapRingHom_coord (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) (k : Fin 6) :
    frobOverlapRingHom p F ia jb (overlapCoord F ia jb k) =
      overlapCoord (frobPoly p F) ia jb k := frobTwistOverlapEquiv_coord p F ia jb k

@[simp] theorem frobOverlapRingHom_coeff (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) (r : R) :
    frobOverlapRingHom p F ia jb (algebraMap R _ r) = algebraMap R _ (r ^ p) := by
  change frobTwistOverlapEquiv p F ia jb (FrobTwist.tmul R p _ (algebraMap R _ r) 1) = _
  rw [frobTwist_tmul_algebraMap, AlgEquiv.commutes]

private theorem frob_commutes_coeff {A₁ A₂ B₁ B₂ : Type*}
    [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra R A₁] [Algebra R A₂] [Algebra R B₁] [Algebra R B₂]
    (f₁ : A₁ →ₐ[R] A₂) (f₂ : B₁ →ₐ[R] B₂) (φ₁ : A₁ →+* B₁) (φ₂ : A₂ →+* B₂)
    (p : ℕ) (h₁ : ∀ r : R, φ₁ (algebraMap R A₁ r) = algebraMap R B₁ (r ^ p))
    (h₂ : ∀ r : R, φ₂ (algebraMap R A₂ r) = algebraMap R B₂ (r ^ p)) (r : R) :
    (φ₂.comp f₁.toRingHom) (algebraMap R A₁ r) =
      (f₂.toRingHom.comp φ₁) (algebraMap R A₁ r) := by
  change φ₂ (f₁ (algebraMap R A₁ r)) = f₂ (φ₁ (algebraMap R A₁ r))
  rw [f₁.commutes, h₂, h₁, f₂.commutes]

private theorem frob_commutes_coord {A₁ A₂ B₁ B₂ : Type*} [CommRing A₁] [CommRing A₂]
    [CommRing B₁] [CommRing B₂] (f₁ : A₁ →+* A₂) (f₂ : B₁ →+* B₂)
    (φ₁ : A₁ →+* B₁) (φ₂ : A₂ →+* B₂) {x₁ : A₁} {y₁ : B₁} {x₂ : A₂} {y₂ : B₂}
    (a b : ℤ) (hx : φ₁ x₁ = y₁) (hy : φ₂ x₂ = y₂)
    (hf₁ : f₁ x₁ = (a : A₂) * (b : A₂) * x₂) (hf₂ : f₂ y₁ = (a : B₂) * (b : B₂) * y₂) :
    (φ₂.comp f₁) x₁ = (f₂.comp φ₁) x₁ := by
  change φ₂ (f₁ x₁) = f₂ (φ₁ x₁)
  rw [hf₁, map_mul, map_mul, map_intCast, map_intCast, hy, hx, hf₂]

theorem overlapHom_frob (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia jb : ChartIdx) :
    (frobTwistOverlapEquiv p F ia jb).toAlgHom.comp
        (FrobTwist.map (p := p) (s.overlapHom F hF hfix ia jb)) =
      (s.overlapHom (frobPoly p F) (frobPoly_homogeneous p hF)
        (s.polynomial_frob p F hfix) ia jb).comp
          (frobTwistOverlapEquiv p F (s.chartIdx ia) (s.chartIdx jb)).toAlgHom := by
  have hcomp : (frobOverlapRingHom p F ia jb).comp (s.overlapHom F hF hfix ia jb).toRingHom =
      (s.overlapHom (frobPoly p F) (frobPoly_homogeneous p hF)
        (s.polynomial_frob p F hfix) ia jb).toRingHom.comp
          (frobOverlapRingHom p F (s.chartIdx ia) (s.chartIdx jb)) := by
    apply overlap_ringHom_ext F (s.chartIdx ia) (s.chartIdx jb)
    · exact frob_commutes_coeff (s.overlapHom F hF hfix ia jb)
        (s.overlapHom (frobPoly p F) (frobPoly_homogeneous p hF)
          (s.polynomial_frob p F hfix) ia jb)
        (frobOverlapRingHom p F (s.chartIdx ia) (s.chartIdx jb))
        (frobOverlapRingHom p F ia jb) p
        (frobOverlapRingHom_coeff p F (s.chartIdx ia) (s.chartIdx jb))
        (frobOverlapRingHom_coeff p F ia jb)
    · intro k
      exact frob_commutes_coord (s.overlapHom F hF hfix ia jb).toRingHom
        (s.overlapHom (frobPoly p F) (frobPoly_homogeneous p hF)
          (s.polynomial_frob p F hfix) ia jb).toRingHom
        (frobOverlapRingHom p F (s.chartIdx ia) (s.chartIdx jb))
        (frobOverlapRingHom p F ia jb) (s.sign ia.1.2 : ℤ) (s.sign k : ℤ)
        (frobOverlapRingHom_coord p F (s.chartIdx ia) (s.chartIdx jb) k)
        (frobOverlapRingHom_coord p F ia jb (s.perm k))
        (s.overlapHom_coord F hF hfix ia jb k)
        (s.overlapHom_coord (frobPoly p F) (frobPoly_homogeneous p hF)
          (s.polynomial_frob p F hfix) ia jb k)
  apply frobTwist_algHom_ext p
  intro x
  exact RingHom.congr_fun hcomp x

theorem overlapCartier_natural (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (ia jb : ChartIdx) (r : ℕ)
    (ω : (deRhamFrobComplex R p (overlapRing F (s.chartIdx ia) (s.chartIdx jb))).cycles
      (Int.ofNat r)) :
    overlapCartier p F ia jb r (mapClosedForm p (s.overlapHom F hF hfix ia jb) r ω) =
      deRhamMap (s.overlapHom (frobPoly p F) (frobPoly_homogeneous p hF)
        (s.polynomial_frob p F hfix) ia jb) r
        (overlapCartier p F (s.chartIdx ia) (s.chartIdx jb) r ω) :=
  transportedCartier_natural p 4 4 (overlapCoordMap F (s.chartIdx ia) (s.chartIdx jb))
    (overlapCoordMap F ia jb) (frobTwistOverlapEquiv p F (s.chartIdx ia) (s.chartIdx jb))
    (frobTwistOverlapEquiv p F ia jb) (s.overlapHom F hF hfix ia jb)
    (s.overlapHom (frobPoly p F) (frobPoly_homogeneous p hF)
      (s.polynomial_frob p F hfix) ia jb) (s.overlapHom_frob p F hF hfix ia jb) r ω

def pullback0 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (r : ℕ) (v : Cech0 R F r) : Cech0 R F r :=
  fun ia ↦ deRhamMap (s.chartHom F hF hfix ia) r (v (s.chartIdx ia))

private def piLinearMap2 {ι : Type*} {M : ι → ι → Type*}
    [∀ i j, AddCommMonoid (M i j)] [∀ i j, Module R (M i j)]
    (σ : ι → ι) (f : ∀ i j, M (σ i) (σ j) →ₗ[R] M i j) :
    (∀ i j, M i j) →ₗ[R] (∀ i j, M i j) where
  toFun v i j := f i j (v (σ i) (σ j))
  map_add' _ _ := funext fun i ↦ funext fun j ↦ (f i j).map_add _ _
  map_smul' c _ := funext fun i ↦ funext fun j ↦ (f i j).map_smul c _

private theorem deRhamMap_comm {A B C D : Type u} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D]
    {f : A →ₐ[R] B} {g : B →ₐ[R] C} {h : A →ₐ[R] D} {k : D →ₐ[R] C}
    (heq : g.comp f = k.comp h) (r : ℕ) (x : deRhamModule R A r) :
    deRhamMap g r (deRhamMap f r x) = deRhamMap k r (deRhamMap h r x) := by
  have hc : (deRhamMap g r).comp (deRhamMap f r) = (deRhamMap k r).comp (deRhamMap h r) := by
    rw [← deRhamMap_comp, ← deRhamMap_comp, heq]
  exact LinearMap.congr_fun hc x

private theorem map_sub_eq {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) {x y : M} {x' y' : N}
    (hx : f x = x') (hy : f y = y') : f (x - y) = x' - y' := by
  rw [map_sub, hx, hy]

private theorem pullback_coboundary_eq {α M : Type*} [AddCommGroup M] [Module R M]
    (pb : M →ₗ[R] M) (γ : α → M) {u w c g d : M} {c₁ c₂ : R} {a₁ a₂ : α}
    (hδ : pb u = w) (hv : u = c - g) (hcd : pb c = d)
    (hγ : pb g = c₁ • γ a₁) (hc : c₁ = c₂) (ha : a₁ = a₂) :
    w = d - c₂ • γ a₂ := by
  subst hc ha hδ hv hcd
  rw [map_sub, hγ]

private theorem eq_of_transport {α β : Type*} (f : α → β) {a a' : α} {b b' c : β}
    (ha : a = a') (hf : f a' = b') (hb : b = b') (hc : b = c) : f a = c := by
  subst ha hb hc; exact hf

private theorem haction_mk_eq {α : Type*} (f : α → α) {x y z z' w : α}
    (h1 : x = y) (h2 : f y = z) (h3 : z = z') (h4 : w = z') : f x = w := by
  subst h1 h2 h3 h4; rfl

def pullback1 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (r : ℕ) : Cech1 R F r →ₗ[R] Cech1 R F r :=
  piLinearMap2 s.chartIdx (fun ia jb ↦ deRhamMap (s.overlapHom F hF hfix ia jb) r)

theorem pullback_delta0 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (r : ℕ) (v : Cech0 R F r) :
    s.pullback1 F hF hfix r (cechDelta0 R F hF r v) =
      cechDelta0 R F hF r (s.pullback0 F hF hfix r v) := by
  funext ia jb
  exact map_sub_eq (deRhamMap (s.overlapHom F hF hfix ia jb) r)
    (deRhamMap_comm (s.overlapHom_resRight F hF hfix ia jb) r (v (s.chartIdx jb)))
    (deRhamMap_comm (s.overlapHom_resLeft F hF hfix ia jb) r (v (s.chartIdx ia)))

theorem pullback_gamma (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (hP : P.IsHomogeneous 6) :
    s.pullback1 F hF hfix 3 (gamma F P) =
      ((s.determinant : ℤ) : R) • gamma F (s.polynomial R P) := by
  funext ia jb
  exact s.overlapHom_gamma F P hF hfix hP ia jb

theorem HActionH1_transport (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hfix : ∀ g : H, polynomialAction R g F = F) (g : H)
    (hpoly : s.polynomial R = polynomialAction R g) (hdet : s.determinant = ambientDet g)
    (c d : Cech1 R F 3) (hc : cechDelta1 R F hF 3 c = 0)
    (hd : cechDelta1 R F hF 3 d = 0)
    (hcd : s.pullback1 F hF (by rw [hpoly, hfix]) 3 c = d) :
    HActionH1 F hF hs h6 hfix g (mkH1Omega3 c hc) = mkH1Omega3 d hd := by
  have hfixs : s.polynomial R F = F := by rw [hpoly, hfix]
  obtain ⟨P, hP, hz⟩ := gammaH1_surjective F hF hs h6 (mkH1Omega3 c hc)
  obtain ⟨v, hv⟩ := (mkH1Omega3_eq_iff _ _ _ _).mp hz
  refine haction_mk_eq (HActionH1 F hF hs h6 hfix g) hz
    (HActionH1_gamma F hF hs h6 hfix g P hP) (mkH1Omega3_smul _ _ _) ?_
  exact (mkH1Omega3_eq_iff _ _ _ _).mpr ⟨s.pullback0 F hF hfixs 3 v,
    pullback_coboundary_eq (s.pullback1 F hF hfixs 3) (gamma F)
      (s.pullback_delta0 F hF hfixs 3 v) hv hcd (s.pullback_gamma F P hF hfixs hP)
      (congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) hdet) (AlgHom.congr_fun hpoly P)⟩

private theorem eigenLift_primitive_eq {A B B' C D : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup D] [Module R D]
    (d₁ : B → C) (d₂ : B' → D) (f₁ : B → B') (f₂ : C → D) (φ₂ : A →ₗ[R] D)
    {x : B} {y : C} {a₂ a₃ : A} {c : R}
    (hcomm : f₂ (d₁ x) = d₂ (f₁ x))
    (hprim : d₁ x = y)
    (hphi : f₂ y = c • φ₂ a₂)
    (heigen : c • a₂ = a₃) :
    d₂ (f₁ x) = φ₂ a₃ := by
  rw [← hcomm, hprim, hphi, ← φ₂.map_smul, heigen]

def eigenLift (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (hP : P.IsHomogeneous 6) (c : R)
    (heigen : ((s.determinant : ℤ) : R) • s.polynomial R P = c • P)
    (L : ClosedCartierLift F hF P) : ClosedCartierLift F hF (c • P) where
  primitive := s.pullback0 F hF hfix 3 L.primitive
  primitive_spec ia :=
    eigenLift_primitive_eq (deRhamDiff R (etaleChartRing F (s.chartIdx ia)) 3)
      (deRhamDiff R (etaleChartRing F ia) 3)
      (deRhamMap (s.chartHom F hF hfix ia) 3)
      (deRhamMap (s.chartHom F hF hfix ia) 4)
      (phi F ia)
      (deRhamMap_diff (s.chartHom F hF hfix ia) 3 (L.primitive (s.chartIdx ia)))
      (L.primitive_spec (s.chartIdx ia))
      (s.chartHom_phi F P hF hfix hP ia) heigen

theorem eigenLift_val (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (hP : P.IsHomogeneous 6) (c : R)
    (heigen : ((s.determinant : ℤ) : R) • s.polynomial R P = c • P)
    (L : ClosedCartierLift F hF P) :
    s.pullback1 F hF hfix 3 L.val = (s.eigenLift F P hF hfix hP c heigen L).val := by
  have hγ : s.pullback1 F hF hfix 3 (gamma F P) = gamma F (c • P) := by
    refine (s.pullback_gamma F P hF hfix hP).trans ?_
    funext ia jb
    exact (gamma_smul F (s.polynomial R P) _ ia jb).symm.trans
      (congrArg (fun Q ↦ gamma F Q ia jb) heigen)
  exact map_sub_eq (s.pullback1 F hF hfix 3) hγ (s.pullback_delta0 F hF hfix 3 L.primitive)

private theorem subtype_map_eq {α β : Type*} {p : α → Prop} (f : Subtype p → β)
    {x : β} {a b : Subtype p} (h1 : f a = x) (h2 : a.1 = b.1) : x = f b := by
  rw [← h1, Subtype.ext h2]

theorem eigenLift_cartierCochain (p : ℕ) [CharP R p] [Fact p.Prime]
    (F P : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hfix : s.polynomial R F = F) (hP : P.IsHomogeneous 6) (c : R)
    (heigen : ((s.determinant : ℤ) : R) • s.polynomial R P = c • P)
    (L : ClosedCartierLift F hF P) :
    s.pullback1 (frobPoly p F) (frobPoly_homogeneous p hF)
      (s.polynomial_frob p F hfix) 3 (L.cartierCochain p hP) =
      (s.eigenLift F P hF hfix hP c heigen L).cartierCochain p
        (by simpa only [smul_eq_C_mul] using hP.C_mul c) := by
  funext ia jb
  exact subtype_map_eq (overlapCartier p F ia jb 3)
    (s.overlapCartier_natural p F hF hfix ia jb 3
      ⟨L.val (s.chartIdx ia) (s.chartIdx jb), L.deRham_closed hP _ _⟩)
    (congrFun (congrFun (s.eigenLift_val F P hF hfix hP c heigen L) ia) jb)

theorem cartierOnH1_eigen (p : ℕ) [CharP R p] [Fact p.Prime]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hτ : tauPolynomial R F = F) (h2 : IsUnit (2 : R))
    (hfix : ∀ g : H, polynomialAction R g F = F)
    (hfix' : ∀ g : H, polynomialAction R g (frobPoly p F) = frobPoly p F)
    (g : H) (hpoly : s.polynomial R = polynomialAction R g)
    (hdet : s.determinant = ambientDet g)
    (P : MvPolynomial (Fin 6) R) (hP : NumeratorSector P) :
    HActionH1 (frobPoly p F) (frobPoly_homogeneous p hF)
      (frobPoly_smoothWitness p hs) h6 hfix' g
      (cartierOnH1 p F hF hs hτ h2 P hP) =
        ((chi g : ℤ) : R) • cartierOnH1 p F hF hs hτ h2 P hP := by
  have heigen : ((s.determinant : ℤ) : R) • s.polynomial R P =
      ((chi g : ℤ) : R) • P := by
    rw [hpoly, numeratorSector_character hP g, hdet,
      numeratorCharacter_eq_ambientDet_mul_chi, Units.val_mul, Int.cast_mul, smul_smul]
    have hsq : ((ambientDet g : ℤ) : R) * ((ambientDet g : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    rw [← mul_assoc, hsq, one_mul]
  obtain ⟨L⟩ := exists_closedCartierLift p F P hF hs hτ h2 hP
  have hfixs : s.polynomial R F = F := by rw [hpoly, hfix]
  have hP' : NumeratorSector (((chi g : ℤ) : R) • P) :=
    (numeratorSector (R := R)).smul_mem ((chi g : ℤ) : R) hP
  let L' := s.eigenLift F P hF hfixs (numeratorSector_homogeneous P hP)
    ((chi g : ℤ) : R) heigen L
  exact eq_of_transport
    (HActionH1 (frobPoly p F) (frobPoly_homogeneous p hF)
      (frobPoly_smoothWitness p hs) h6 hfix' g)
    (cartierOnH1_eq_of_lift p F hF hs hτ h2 P hP L)
    (s.HActionH1_transport (frobPoly p F) (frobPoly_homogeneous p hF)
      (frobPoly_smoothWitness p hs) h6 hfix' g hpoly hdet
      (L.cartierCochain p (numeratorSector_homogeneous P hP))
      (L'.cartierCochain p (numeratorSector_homogeneous _ hP'))
      (by funext ia jb kc; exact L.cartierCochain_cech_closed p _ ia jb kc)
      (by funext ia jb kc; exact L'.cartierCochain_cech_closed p _ ia jb kc)
      (s.eigenLift_cartierCochain p F P hF hfixs _ _ heigen L))
    (cartierOnH1_eq_of_lift p F hF hs hτ h2 _ hP' L')
    (cartierOnH1_smul p F hF hs hτ h2 ((chi g : ℤ) : R) P hP)

end CoordinateInvolution

private def symmetryGenerator : Fin 6 → H := ![s0, s1, s2, sigma0, sigma1, tau]

private def generatorPerm : Fin 6 → Equiv.Perm (Fin 6) :=
  ![Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.swap 0 3, Equiv.swap 1 4, Equiv.refl _]

private def generatorSigns : Fin 6 → Fin 6 → ℤˣ :=
  ![![-1, 1, 1, -1, 1, 1], ![1, -1, 1, 1, -1, 1], ![1, 1, -1, 1, 1, -1],
    fun _ ↦ 1, fun _ ↦ 1, ![1, 1, 1, -1, -1, -1]]

private def generatorInvolution (n : Fin 6) : CoordinateInvolution where
  perm := generatorPerm n
  involutive := fin6Cases (motive := fun n ↦ Function.Involutive (generatorPerm n))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (Equiv.swap_apply_self 0 3) (Equiv.swap_apply_self 1 4) (fun _ ↦ rfl) n
  sign := generatorSigns n
  sign_perm := fin6Cases (motive := fun n ↦ ∀ k, generatorSigns n (generatorPerm n k) =
      generatorSigns n k)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) n

private theorem generatorInvolution_det :
    ∀ n : Fin 6, (generatorInvolution n).determinant = ambientDet (symmetryGenerator n) :=
  fin6Cases
    (by change (∏ k, generatorSigns 0 k) * Equiv.Perm.sign (Equiv.refl (Fin 6)) = ambientDet s0
        rw [Equiv.Perm.sign_refl, mul_one]; decide)
    (by change (∏ k, generatorSigns 1 k) * Equiv.Perm.sign (Equiv.refl (Fin 6)) = ambientDet s1
        rw [Equiv.Perm.sign_refl, mul_one]; decide)
    (by change (∏ k, generatorSigns 2 k) * Equiv.Perm.sign (Equiv.refl (Fin 6)) = ambientDet s2
        rw [Equiv.Perm.sign_refl, mul_one]; decide)
    (by change (∏ _ : Fin 6, (1 : ℤˣ)) * Equiv.Perm.sign (Equiv.swap (0 : Fin 6) 3) = -1
        rw [Finset.prod_const_one, one_mul, Equiv.Perm.sign_swap (by decide)])
    (by change (∏ _ : Fin 6, (1 : ℤˣ)) * Equiv.Perm.sign (Equiv.swap (1 : Fin 6) 4) = -1
        rw [Finset.prod_const_one, one_mul, Equiv.Perm.sign_swap (by decide)])
    (by change (∏ k, generatorSigns 5 k) * Equiv.Perm.sign (Equiv.refl (Fin 6)) = ambientDet tau
        rw [Equiv.Perm.sign_refl, mul_one]; decide)

private theorem C_int_one_mul_X (k : Fin 6) :
    (C ((1 : ℤ) : R) : MvPolynomial (Fin 6) R) * X k = X k := by
  rw [Int.cast_one, map_one, one_mul]

private theorem C_int_neg_one_mul_X (k : Fin 6) :
    (C ((-1 : ℤ) : R) : MvPolynomial (Fin 6) R) * X k = -X k := by
  rw [Int.cast_neg, Int.cast_one, map_neg, map_one, neg_one_mul]

private theorem C_int_one_mul_X2 :
    (C ((1 : ℤ) : R) : MvPolynomial (Fin 6) R) * X 2 =
      ((1 : ℤ) : MvPolynomial (Fin 6) R) * X 2 := by
  rw [map_intCast]

private theorem C_int_neg_one_mul_X2 :
    (C ((-1 : ℤ) : R) : MvPolynomial (Fin 6) R) * X 2 =
      ((-1 : ℤ) : MvPolynomial (Fin 6) R) * X 2 := by
  rw [map_intCast]

private theorem C_int_one_mul_X5 :
    (C ((1 : ℤ) : R) : MvPolynomial (Fin 6) R) * X 5 =
      ((1 : ℤ) : MvPolynomial (Fin 6) R) * ((1 : ℤ) : MvPolynomial (Fin 6) R) * X 5 := by
  simp only [Int.cast_one, map_one, one_mul]

private theorem generatorInvolution_polynomial :
    ∀ n : Fin 6, (generatorInvolution n).polynomial R = polynomialAction R (symmetryGenerator n) :=
  fin6Cases
    (by ext k : 1; rw [CoordinateInvolution.polynomial_X, polynomialAction_X]; revert k
        exact fin6Cases (C_int_neg_one_mul_X 0) (C_int_one_mul_X 1) C_int_one_mul_X2
          (C_int_neg_one_mul_X 3) (C_int_one_mul_X 4) C_int_one_mul_X5)
    (by ext k : 1; rw [CoordinateInvolution.polynomial_X, polynomialAction_X]; revert k
        exact fin6Cases (C_int_one_mul_X 0) (C_int_neg_one_mul_X 1) C_int_one_mul_X2
          (C_int_one_mul_X 3) (C_int_neg_one_mul_X 4) C_int_one_mul_X5)
    (by ext k : 1; rw [CoordinateInvolution.polynomial_X, polynomialAction_X]; revert k
        exact fin6Cases (C_int_one_mul_X 0) (C_int_one_mul_X 1) C_int_neg_one_mul_X2
          (C_int_one_mul_X 3) (C_int_one_mul_X 4)
          (by change C ((-1 : ℤ) : R) * X 5 =
                ((-1 : ℤ) : MvPolynomial (Fin 6) R) * ((1 : ℤ) : MvPolynomial (Fin 6) R) * X 5
              rw [Int.cast_one, mul_one, map_intCast]))
    (by ext k : 1; rw [CoordinateInvolution.polynomial_X, polynomialAction_X]; revert k
        exact fin6Cases (C_int_one_mul_X 3) (C_int_one_mul_X 1) C_int_one_mul_X2
          (C_int_one_mul_X 0) (C_int_one_mul_X 4) C_int_one_mul_X5)
    (by ext k : 1; rw [CoordinateInvolution.polynomial_X, polynomialAction_X]; revert k
        exact fin6Cases (C_int_one_mul_X 0) (C_int_one_mul_X 4) C_int_one_mul_X2
          (C_int_one_mul_X 3) (C_int_one_mul_X 1) C_int_one_mul_X5)
    (by ext k : 1; rw [CoordinateInvolution.polynomial_X, polynomialAction_X]; revert k
        exact fin6Cases (C_int_one_mul_X 0) (C_int_one_mul_X 1) C_int_one_mul_X2
          (C_int_neg_one_mul_X 3) (C_int_neg_one_mul_X 4)
          (by change C ((-1 : ℤ) : R) * X 5 =
                ((1 : ℤ) : MvPolynomial (Fin 6) R) * ((-1 : ℤ) : MvPolynomial (Fin 6) R) * X 5
              rw [Int.cast_one, one_mul, map_intCast]))

private theorem HActionH1_eigen_of_generators (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hfix : ∀ g : H, polynomialAction R g F = F) (z : H1Omega3 R F hF)
    (hgen : ∀ n : Fin 6, HActionH1 F hF hs h6 hfix (symmetryGenerator n) z =
      ((chi (symmetryGenerator n) : ℤ) : R) • z) :
    IsChiEigen F hF hs h6 hfix z :=
  eigen_of_generators (fun a w ↦ HActionH1 F hF hs h6 hfix a w) chi z
    (HActionH1_one F hF hs h6 hfix z)
    (fun a b ↦ HActionH1_mul F hF hs h6 hfix a b z)
    (fun a c w ↦ (HActionH1 F hF hs h6 hfix a).map_smul c w)
    (hgen 0) (hgen 1) (hgen 2) (hgen 3) (hgen 4) (hgen 5)

/-- Cartier preserves the full residue character on the localized family. -/
theorem cartierOnH1_mem_chiSector {p q : ℕ} [Fact p.Prime]
    [CharP (Rloc (ZMod p)) p] (hq : p = 6 * q + 1)
    (h2 : IsUnit (2 : Rloc (ZMod p))) (a : Fin 33) :
    IsChiEigen (frobPoly p (localizedF (ZMod p)))
      (frobPoly_homogeneous p localizedF_homogeneous)
      (frobPoly_smoothWitness p localizedF_smooth) (six_isUnit_localizedF hq)
      (polynomialAction_frobPoly_localizedF p)
      (cartierOnH1_frame p (localizedF (ZMod p)) localizedF_homogeneous
        localizedF_smooth tauPolynomial_localizedF h2 a) := by
  apply HActionH1_eigen_of_generators
  intro n
  exact (generatorInvolution n).cartierOnH1_eigen p (localizedF (ZMod p))
    localizedF_homogeneous localizedF_smooth (six_isUnit_localizedF hq)
    tauPolynomial_localizedF h2 polynomialAction_localizedF
    (polynomialAction_frobPoly_localizedF p) (symmetryGenerator n)
    (generatorInvolution_polynomial n) (generatorInvolution_det n)
    (orbitPoly _ (B6 a)) (frameNumerator_sector a)

theorem two_isUnit_localizedF {p q : ℕ} (hq : p = 6 * q + 1) :
    IsUnit (2 : Rloc (ZMod p)) := by
  simpa only [map_ofNat] using
    (two_isUnit hq).map (algebraMap (ZMod p) (Rloc (ZMod p)))

/-- Existence and generic invertibility of the localized 33 by 33 Cartier matrix. -/
theorem exists_invertible_cartierMatrix_localizedF {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) :
    letI : CharP (Rloc (ZMod p)) p := charP_Rloc p (QcrFermatWilson.six_isUnit hq)
    ∃ C : Matrix (Fin 33) (Fin 33) (Rloc (ZMod p)),
      HasCartierMatrix p (localizedF (ZMod p)) localizedF_homogeneous
        localizedF_smooth tauPolynomial_localizedF (two_isUnit_localizedF hq) C ∧ C.det ≠ 0 := by
  let : CharP (Rloc (ZMod p)) p := charP_Rloc p (QcrFermatWilson.six_isUnit hq)
  exact (exists_invertible_cartierMatrix_localizedF_iff_chi hq (two_isUnit_localizedF hq)).mpr
    (cartierOnH1_mem_chiSector hq (two_isUnit_localizedF hq))

/-- Invertible Cartier matrices after every injective field specialization. -/
theorem exists_invertible_cartierMatrix_field {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) {K : Type} [Field K]
    (φ : Rloc (ZMod p) →+* K) (hφ : Function.Injective φ) :
    letI : CharP (Rloc (ZMod p)) p := charP_Rloc p (QcrFermatWilson.six_isUnit hq)
    letI : CharP K p := charP_of_injective_ringHom hφ p
    ∃ C : Matrix (Fin 33) (Fin 33) K,
      HasCartierMatrix p (MvPolynomial.map φ (localizedF (ZMod p)))
        (localizedF_homogeneous.map φ) (smoothWitness_map φ localizedF_smooth)
        (by rw [tauPolynomial_map, tauPolynomial_localizedF])
        (by simpa only [map_ofNat] using (two_isUnit_localizedF hq).map φ) C ∧ IsUnit C.det := by
  let : CharP (Rloc (ZMod p)) p := charP_Rloc p (QcrFermatWilson.six_isUnit hq)
  let : CharP K p := charP_of_injective_ringHom hφ p
  exact exists_invertible_cartierMatrix_field_of_chi hq (two_isUnit_localizedF hq)
    (cartierOnH1_mem_chiSector hq (two_isUnit_localizedF hq)) φ hφ

end QcrCartierMatrix

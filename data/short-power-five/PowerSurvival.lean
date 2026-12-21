import Proposal.PowerNormal

/-!
# An integral coordinate for the mod-seven specialization

Scale the derivative words by integer lifts of the inverse diagonal partials.
The resulting coefficient matrix specializes to the identity in every grade.
The Cramer coordinate at the reduced mark therefore survives without inverting
any coefficient at the specialization. The word argument follows the construction
for the three cubic decks and uses the normalized frame of this family.
-/

set_option autoImplicit false

namespace Power.Survival

open MvPolynomial Matrix Power.Normal Power.Grading Power.Labels Power.Family
  DoubleOctic.Projection DoubleOctic.Directions
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]
  {K L : Type*} [Field K] [Field L]

/-- The detected reduced monomial. -/
def mark : Exp := Finsupp.equivFunOnFinite.symm ![4, 1, 4, 1, 4, 4]

private def marked : Label (wt mark) := ⟨mark, rfl⟩

/-- The diagonal fibre over a characteristic-seven ring. -/
def diagonal (R : Type*) [CommRing R] : Poly R :=
  ∑ i : Fin 6, C (![2, 5, 2, 6, 5, 1] i) * X i ^ 6

private def multiplier : Fin 6 → ℕ := ![3, 4, 3, 1, 4, 6]

private def scale (R : Type*) [CommRing R] (a : Exp) : R :=
  ∏ i, (multiplier i : R) ^ (a i / cap i)

private def column (f : Poly R) (a : Exp) : Poly R :=
  ∏ i : Fin 6, X i ^ (a i % cap i) *
    (C (multiplier i : R) * pderiv i f) ^ (a i / cap i)

private def frame (f : Poly R) (g : Grade) : Matrix (Label g) (Label g) R :=
  Matrix.of fun i j => (column f j.val).coeff i.val

/-- The Cramer coordinate, defined over arbitrary commutative rings. -/
def row (f : Poly R) (p : Poly R) : R :=
  (frame f (wt mark)).cramer (fun i => p.coeff i.val) marked

private theorem column_map (T : R →+* S) (f : Poly R) (a : Exp) :
    MvPolynomial.map T (column f a) = column (MvPolynomial.map T f) a := by
  simp only [column, map_prod, map_mul, map_pow, map_X, map_natCast, pderiv_map]

private theorem frame_map (T : R →+* S) (f : Poly R) (g : Grade) :
    T.mapMatrix (frame f g) = frame (MvPolynomial.map T f) g := by
  ext i j
  simp [frame, ← column_map, coeff_map]

theorem row_map (T : R →+* S) (f p : Poly R) :
    T (row f p) = row (MvPolynomial.map T f) (MvPolynomial.map T p) := by
  rw [row, row, cramer_apply, cramer_apply, RingHom.map_det, RingHom.mapMatrix_apply,
    map_updateCol, ← RingHom.mapMatrix_apply, frame_map]
  simp [Function.comp_def, coeff_map]

theorem row_project [Algebra K L] (m : L →ₗ[K] K) (f : Poly K) (p : Poly L) :
    row f (project m p) = m (row (MvPolynomial.map (algebraMap K L) f) p) := by
  rw [row, row, cramer_eq_adjugate_mulVec, cramer_eq_adjugate_mulVec, ← frame_map,
    ← RingHom.map_adjugate]
  simp only [mulVec, dotProduct, project_coeff, RingHom.mapMatrix_apply, Matrix.map_apply,
    map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem unit [CharP S 7] (i : Fin 6) :
    (multiplier i : S) * (![2, 5, 2, 6, 5, 1] i : S) * 6 = 1 := by
  have hz : (7 : S) = 0 := by simpa using CharP.cast_eq_zero S 7
  fin_cases i <;> norm_num [multiplier]
  all_goals first | linear_combination 5 * hz | linear_combination 17 * hz

private theorem diagonal_partial [CharP S 7] (i : Fin 6) :
    C (multiplier i : S) * pderiv i (diagonal S) = X i ^ cap i := by
  rw [diagonal, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_natCast (C (σ := Fin 6) (R := S)), ← map_mul]
    norm_num only [Nat.cast_ofNat]
    rw [unit i, map_one, one_mul, cap]
  intro j _ h
  rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne h, mul_zero, mul_zero]

private theorem diagonal_column [CharP S 7] (a : Exp) :
    column (diagonal S) a = monomial a 1 := by
  simp only [column, diagonal_partial, ← pow_mul, ← pow_add, Nat.mod_add_div,
    monomial_eq, map_one, one_mul, Finsupp.prod_pow]

private theorem diagonal_frame [CharP S 7] (g : Grade) :
    frame (diagonal S) g = 1 := by
  ext i j
  simp [frame, diagonal_column, coeff_monomial, Matrix.one_apply, Subtype.val_inj, eq_comm]

theorem diagonal_row [CharP S 7] (p : Poly S) :
    row (diagonal S) p = p.coeff mark := by
  rw [row, diagonal_frame, cramer_one]
  rfl

private theorem column_eq (f : Poly K) (a : Exp) :
    column f a = scale K a • word f a := by
  rw [smul_eq_C_mul, scale, map_prod, word, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [factor, mul_pow, map_pow, mul_left_comm]
  rfl

private theorem scale_ne [CharZero K] (a : Exp) : scale K a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _
    (Nat.cast_ne_zero.mpr (show multiplier i ≠ 0 by fin_cases i <;> decide))

private theorem frame_ne {A : Subring L} [Nontrivial S] [CharP S 7] (T : A →+* S)
    {f₀ : Poly A} (hdiag : MvPolynomial.map T f₀ = diagonal S) (g : Grade) :
    (frame (MvPolynomial.map A.subtype f₀) g).det ≠ 0 := by
  rw [← frame_map, ← RingHom.map_det]
  apply (map_ne_zero_iff _ Subtype.val_injective).mpr
  intro hz
  have h := congrArg T hz
  rw [RingHom.map_det, frame_map, hdiag, diagonal_frame, det_one, map_zero] at h
  exact one_ne_zero h

private def coord (g : Grade) : Poly K →ₗ[K] (Label g → K) where
  toFun := coefficients g
  map_add' _ _ := rfl
  map_smul' c p := by
    ext a
    exact coeff_smul _ _ _

private def linear (f : Poly K) : Poly K →ₗ[K] K :=
  (LinearMap.proj marked).comp ((frame f (wt mark)).cramer.comp (coord _))

private theorem row_word [CharZero K] {f : Poly K} (hp : Pure degree f) {a : Exp}
    (ha : a ≠ mark) : linear f (word f a) = 0 := by
  by_cases h : wt a = wt mark
  · let j : Label (wt mark) := ⟨a, h⟩
    apply (mul_eq_zero.mp (show scale K a * linear f (word f a) = 0 from ?_)).resolve_left
      (scale_ne a)
    rw [← smul_eq_mul, ← map_smul, ← column_eq]
    let M := frame f (wt mark)
    change M.cramer (coefficients (wt mark) (column f a)) marked = 0
    rw [cramer_row_self M (coefficients _ (column f a)) j (fun _ => rfl), Pi.single_apply]
    exact ite_eq_right (show marked ≠ j from fun he => ha (congrArg Subtype.val he.symm))
  · have hz : coefficients (wt mark) (word f a) = 0 := by
      funext i
      exact word_pure hp a _ (fun e => h (e.symm.trans i.property))
    change (frame f (wt mark)).cramer (coefficients _ (word f a)) marked = 0
    rw [hz, map_zero]
    rfl

private theorem spans {f : Poly K} (hp : Pure degree f) {r : Grade}
    {p : Poly K} (h : Pure r p) :
    ∃ v : Label r → K, (∑ a : Label r, v a • column f a.val) = (frame f r).det • p := by
  let M := frame f r
  let b := coefficients r p
  let v := M.cramer b
  refine ⟨v, ?_⟩
  have hu : Pure r (∑ a : Label r, v a • column f a.val) := by
    apply pure_sum
    intro a _
    rw [column_eq]
    have hw := word_pure hp a.val
    rw [a.property] at hw
    exact (hw.smul _).smul _
  apply coefficients_injective hu (h.smul _)
  funext i
  have he := congrFun (mulVec_cramer M b) i
  change (∑ a : Label r, (column f a.val).coeff i.val * v a) = M.det * p.coeff i.val at he
  change (∑ a : Label r, v a • column f a.val).coeff i.val = (M.det • p).coeff i.val
  simp only [coeff_sum, coeff_smul, smul_eq_mul]
  simpa only [mul_comm] using he

private theorem shifted (a : Exp) (i : Fin 6) :
    a + Finsupp.single i (cap i) ≠ mark := by
  have hm : mark i < cap i := by fin_cases i <;> decide +kernel
  intro he
  have ht := DFunLike.congr_fun he i
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at ht
  omega

private theorem kill [CharZero K] {f : Poly K} (hp : Pure degree f)
    (hn : ∀ g, (frame f g).det ≠ 0) (p : Poly K) (i : Fin 6) :
    linear f (p * partialD K i f) = 0 := by
  have hw (a : Exp) : linear f (column f a * partialD K i f) = 0 := by
    rw [column_eq, smul_mul_assoc, map_smul, ← word_step, row_word hp (shifted a i), smul_zero]
  induction p using MvPolynomial.induction_on' with
  | add p q h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
  | monomial a k =>
    obtain ⟨v, hv⟩ := spans hp (pure_monomial a k)
    apply (mul_eq_zero.mp (show (frame f (wt a)).det *
      linear f (monomial a k * partialD K i f) = 0 from ?_)).resolve_left (hn _)
    rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc, ← hv, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_mul_assoc, map_smul, hw, smul_zero]

/-- A nonzero value of the marked coordinate excludes the whole gradient ideal. -/
theorem survives [CharZero K] [Algebra K L] {A : Subring L} [Nontrivial S] [CharP S 7]
    (T : A →+* S) {f p : Poly K} {f₀ : Poly A}
    (hf : MvPolynomial.map A.subtype f₀ = MvPolynomial.map (algebraMap K L) f)
    (hdiag : MvPolynomial.map T f₀ = diagonal S)
    (hp : Pure degree f) (hne : row f p ≠ 0) : p ∉ gradient f := by
  have hn (g : Grade) : (frame f g).det ≠ 0 := by
    have h := frame_ne T hdiag g
    rw [hf, ← frame_map, ← RingHom.map_det] at h
    exact fun he => h ((congrArg (algebraMap K L) he).trans (map_zero _))
  intro h
  obtain ⟨P, hP⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  apply hne
  change linear f p = 0
  rw [← hP, map_sum]
  exact Finset.sum_eq_zero fun i _ => kill hp hn (P i) i

end
end Power.Survival

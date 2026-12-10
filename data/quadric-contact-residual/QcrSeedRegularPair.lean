import Proposal.QcrSeedTrace
import Proposal.QcrSeedTraceST
import Proposal.QcrSeedTraceCert
import Mathlib.Algebra.Polynomial.Homogenize

set_option autoImplicit false

noncomputable section

/-!
# Frozen seed representation used by Track D

The matrix representation, packed arithmetic checks, and shifted quotient are
used by the trace certificates. The superseded abstract regular-pair model is
omitted. Whole-column packing hints are computed from the stored columns.
-/

namespace QcrSeedRegularPair

open MvPolynomial Matrix

open scoped BigOperators IsMulCommutative

abbrev k := QcrSeedTrace.k
abbrev P := QcrSeedTraceST.P

/-- Evaluation in a pairwise commuting family of polynomial matrices. -/
def commutingEvaluation {n : Type*} [Fintype n] [DecidableEq n]
    (T : Fin 6 → Matrix n n P) (h : ∀ i j, Commute (T i) (T j)) :
    P →ₐ[k] Matrix n n P := by
  let W := Algebra.adjoin P (Set.range T)
  have : IsMulCommutative W := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact h i j
  let vars : Fin 6 → W := fun i ↦ ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  exact (W.val.restrictScalars k).comp (MvPolynomial.aeval vars)

@[simp] theorem commutingEvaluation_X {n : Type*} [Fintype n] [DecidableEq n]
    (T : Fin 6 → Matrix n n P) (h : ∀ i j, Commute (T i) (T j)) (i : Fin 6) :
    commutingEvaluation T h (X i) = T i := by
  simp [commutingEvaluation]

/-- The frozen seed generators in the two hyperplane coordinates. -/
def shiftedGenerators (i : Fin 6) : P :=
  QcrSeedTraceCert.shiftAlg (QcrSeedTraceST.curveGenerators i)

private theorem unshift_shift (p : P) :
    QcrSeedTraceCert.unshiftAlg (QcrSeedTraceCert.shiftAlg p) = p := by
  have h : QcrSeedTraceCert.unshiftAlg.comp QcrSeedTraceCert.shiftAlg = AlgHom.id k P := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [QcrSeedTraceCert.unshiftAlg, QcrSeedTraceCert.shiftAlg] <;> ring
  exact AlgHom.congr_fun h p

private theorem shift_unshift (p : P) :
    QcrSeedTraceCert.shiftAlg (QcrSeedTraceCert.unshiftAlg p) = p := by
  have h : QcrSeedTraceCert.shiftAlg.comp QcrSeedTraceCert.unshiftAlg = AlgHom.id k P := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [QcrSeedTraceCert.unshiftAlg, QcrSeedTraceCert.shiftAlg] <;> ring
  exact AlgHom.congr_fun h p

private theorem shift_mem {p : P} (hp : p ∈ QcrSeedTraceST.curveIdeal) :
    QcrSeedTraceCert.shiftAlg p ∈ Ideal.span (Set.range shiftedGenerators) := by
  have hle : QcrSeedTraceST.curveIdeal ≤
      Ideal.comap QcrSeedTraceCert.shiftAlg.toRingHom (Ideal.span (Set.range shiftedGenerators)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i, rfl⟩
  exact hle hp

private theorem unshift_mem {p : P} (hp : p ∈ Ideal.span (Set.range shiftedGenerators)) :
    QcrSeedTraceCert.unshiftAlg p ∈ QcrSeedTraceST.curveIdeal := by
  have hle : Ideal.span (Set.range shiftedGenerators) ≤
      Ideal.comap QcrSeedTraceCert.unshiftAlg.toRingHom QcrSeedTraceST.curveIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change QcrSeedTraceCert.unshiftAlg
      (QcrSeedTraceCert.shiftAlg (QcrSeedTraceST.curveGenerators i)) ∈ QcrSeedTraceST.curveIdeal
    rw [unshift_shift]
    exact Ideal.subset_span ⟨i, rfl⟩
  exact hle hp

private def quotientShift : QcrSeedTraceST.SeedCurve →ₐ[k]
    (P ⧸ Ideal.span (Set.range shiftedGenerators)) :=
  Ideal.Quotient.liftₐ QcrSeedTraceST.curveIdeal
    ((Ideal.Quotient.mkₐ k _).comp QcrSeedTraceCert.shiftAlg)
    (fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (shift_mem hp))

private def quotientUnshift : (P ⧸ Ideal.span (Set.range shiftedGenerators)) →ₐ[k]
    QcrSeedTraceST.SeedCurve :=
  Ideal.Quotient.liftₐ _ (QcrSeedTraceST.curveMap.comp QcrSeedTraceCert.unshiftAlg)
    (fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (unshift_mem hp))

/-- Shifting the two hyperplanes preserves the actual seed quotient ring. -/
def shiftedQuotientEquiv : (P ⧸ Ideal.span (Set.range shiftedGenerators)) ≃ₐ[k]
    QcrSeedTraceST.SeedCurve :=
  AlgEquiv.ofAlgHom quotientUnshift quotientShift
    (by
      ext q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      change QcrSeedTraceST.curveMap
        (QcrSeedTraceCert.unshiftAlg (QcrSeedTraceCert.shiftAlg p)) =
          QcrSeedTraceST.curveMap p
      rw [unshift_shift])
    (by
      ext q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk _
        (QcrSeedTraceCert.shiftAlg (QcrSeedTraceCert.unshiftAlg p)) = Ideal.Quotient.mk _ p
      rw [shift_unshift])

namespace BinaryPacked

open QcrSeedTraceCert (limbMask)

private theorem limbMask_zero (W U : Nat) : limbMask W U 0 = 0 := by
  change (2 ^ W - 2 ^ U) * ((2 ^ (W * 0) - 1) / (2 ^ W - 1)) = 0
  simp

private theorem limbMask_succ (W U L : Nat) (hW : 1 ≤ W) :
    limbMask W U (L + 1) = limbMask W U L + (2 ^ W - 2 ^ U) * 2 ^ (W * L) := by
  unfold limbMask
  change (2 ^ W - 2 ^ U) * ((2 ^ (W * (L + 1)) - 1) / (2 ^ W - 1)) =
    (2 ^ W - 2 ^ U) * ((2 ^ (W * L) - 1) / (2 ^ W - 1)) + (2 ^ W - 2 ^ U) * 2 ^ (W * L)
  rw [← mul_add]
  congr 1
  have h1 : 1 ≤ 2 ^ (W * L) := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW
  have hpos : 0 < 2 ^ W - 1 := by omega
  have heq : 2 ^ (W * (L + 1)) - 1 = (2 ^ (W * L) - 1) + 2 ^ (W * L) * (2 ^ W - 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_sub, Nat.mul_one, Nat.add_comm,
      Nat.sub_add_sub_cancel (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos W)) h1]
  rw [heq, Nat.add_mul_div_right _ _ hpos]

private theorem limbMask_lt (W U L : Nat) (hW : 1 ≤ W) (hU : U ≤ W) :
    limbMask W U L < 2 ^ (W * L) := by
  induction L with
  | zero => simp [limbMask_zero]
  | succ L ih =>
    rw [limbMask_succ W U L hW]
    have hpow : 2 ^ (W * (L + 1)) = 2 ^ W * 2 ^ (W * L) := by
      rw [Nat.mul_add, mul_one, pow_add, mul_comm]
    have h1 : 1 ≤ 2 ^ U := Nat.one_le_pow _ _ (by decide)
    have hle : 2 ^ U ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hU
    have h2 : (2 ^ W - 2 ^ U) * 2 ^ (W * L) + 2 ^ (W * L) ≤ 2 ^ W * 2 ^ (W * L) := by
      have : (2 ^ W - 2 ^ U + 1) * 2 ^ (W * L) ≤ 2 ^ W * 2 ^ (W * L) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    omega

private theorem testBit_add_mul_pow2 {a b k n : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit n = if n < k then a.testBit n else b.testBit (n - k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hn : n < k
  · simp only [hn, ↓reduceIte]
    have hk : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv : (a + b * 2 ^ k) / 2 ^ n = a / 2 ^ n + b * 2 ^ (k - n) := by
      rw [hk, show b * (2 ^ n * 2 ^ (k - n)) = b * 2 ^ (k - n) * 2 ^ n by ring,
          Nat.add_mul_div_right _ _ (by positivity)]
    have h2 : 2 ∣ 2 ^ (k - n) := dvd_pow_self 2 (by omega)
    obtain ⟨m, hm⟩ := h2
    rw [hdiv, hm, show b * (2 * m) = b * m * 2 by ring, Nat.add_mul_mod_self_right]
  · simp only [hn, ↓reduceIte]
    have hn' : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hn', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt ha, zero_add]

private theorem testBit_pow_sub_pow {W U b : Nat} (hUb : U ≤ b) (hbW : b < W) :
    (2 ^ W - 2 ^ U).testBit b = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have h1 : 2 ^ W = 2 ^ b * 2 ^ (W - b) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hle : 2 ^ U ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ b := by positivity
  have hsub : 2 ^ W - 2 ^ U = (2 ^ b - 2 ^ U) + (2 ^ (W - b) - 1) * 2 ^ b := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.add_comm,
      Nat.sub_add_sub_cancel (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (W - b)))
        (Nat.pow_le_pow_right (by decide) hUb), h1, Nat.mul_comm (2 ^ b)]
  rw [hsub, Nat.add_mul_div_right _ _ hpos]
  have hlt : 2 ^ b - 2 ^ U < 2 ^ b := by
    have hUpos : 0 < 2 ^ U := by positivity
    omega
  rw [Nat.div_eq_of_lt hlt, zero_add]
  have h2dvd : 2 ∣ 2 ^ (W - b) := dvd_pow_self 2 (by omega)
  obtain ⟨m, hm⟩ := h2dvd
  have hmpos : 0 < m := by
    have hWpos : 0 < 2 ^ (W - b) := by positivity
    omega
  rw [hm]; omega

private theorem limbMask_testBit (W U L : Nat) (hW : 1 ≤ W) (hU : U ≤ W)
    {j b : Nat} (hj : j < L) (hUb : U ≤ b) (hbW : b < W) :
    (limbMask W U L).testBit (W * j + b) = true := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [limbMask_succ W U L hW, testBit_add_mul_pow2 (limbMask_lt W U L hW hU)]
    by_cases hjL : j < L
    · have hlt : W * j + b < W * L := by
        have : W * (j + 1) ≤ W * L := Nat.mul_le_mul_left W (by omega)
        linarith
      simp only [hlt, ↓reduceIte]
      exact ih hjL
    · have hjEq : j = L := by omega
      subst hjEq
      have hge : ¬ (W * j + b < W * j) := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
      exact testBit_pow_sub_pow hUb hbW

private theorem nat_eq_sum_limbs (W L q : Nat) (hq : q < 2 ^ (W * L)) :
    q = ∑ j ∈ Finset.range L, ((q / 2 ^ (W * j)) % 2 ^ W) * 2 ^ (W * j) := by
  induction L generalizing q with
  | zero => simp at hq; simp [hq]
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (W * (L + 1)) = 2 ^ (W * L) * 2 ^ W := by rw [Nat.mul_add, mul_one, pow_add]
    have hlo : q % 2 ^ (W * L) < 2 ^ (W * L) := Nat.mod_lt _ (by positivity)
    have hhi : q / 2 ^ (W * L) < 2 ^ W := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]; exact hq
    have hsum : ∑ j ∈ Finset.range L, ((q % 2 ^ (W * L) / 2 ^ (W * j)) % 2 ^ W) * 2 ^ (W * j) =
        ∑ j ∈ Finset.range L, ((q / 2 ^ (W * j)) % 2 ^ W) * 2 ^ (W * j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjL : j < L := Finset.mem_range.mp hj
      congr 1
      have hsplit : 2 ^ (W * L) = 2 ^ (W * j) * 2 ^ (W * (L - j)) := by
        rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
      have hdiv_mod : (q % 2 ^ (W * L)) / 2 ^ (W * j) = (q / 2 ^ (W * j)) % 2 ^ (W * (L - j)) := by
        rw [hsplit, mul_comm, Nat.mod_mul_left_div_self]
      rw [hdiv_mod, Nat.mod_mod_of_dvd]
      exact pow_dvd_pow 2 (Nat.le_mul_of_pos_right W (by omega))
    have hih := ih (q % 2 ^ (W * L)) hlo
    rw [hsum] at hih
    rw [← hih, Nat.mod_eq_of_lt hhi, mul_comm (q / 2 ^ (W * L))]
    exact (Nat.mod_add_div q (2 ^ (W * L))).symm

private theorem sum_range_limb_lt_gen (W N : Nat) (f : Nat → Nat) (hf : ∀ j < N, f j < 2 ^ W) :
    ∑ j ∈ Finset.range N, f j * 2 ^ (W * j) < 2 ^ (W * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun j hj => hf j (by omega))
    have h2 := hf N (by omega)
    have hpow : 2 ^ (W * (N + 1)) = 2 ^ W * 2 ^ (W * N) := by
      rw [Nat.mul_add, mul_one, pow_add, mul_comm]
    have hle : (f N + 1) * 2 ^ (W * N) ≤ 2 ^ W * 2 ^ (W * N) := Nat.mul_le_mul_right _ h2
    linarith

private theorem limb_extract_gen (W N : Nat) (f : Nat → Nat) (hf : ∀ j < N, f j < 2 ^ W)
    (j : Nat) (hj : j < N) :
    ((∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) / 2 ^ (W * j)) % 2 ^ W = f j := by
  have hsplit : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) =
      (∑ i ∈ Finset.range j, f i * 2 ^ (W * i)) +
      (f j + (∑ i ∈ Finset.range (N - (j + 1)), f (j + 1 + i) * 2 ^ (W * i)) * 2 ^ W) * 2 ^ (W * j) := by
    have h1 : N = j + (N - j) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add]
    have h2 : N - j = 1 + (N - (j + 1)) := by omega
    rw [h2, Finset.sum_range_add]
    simp only [Finset.sum_range_one, add_zero]
    have h3 : ∑ x ∈ Finset.range (N - (j + 1)), f (j + (1 + x)) * 2 ^ (W * (j + (1 + x))) =
        (∑ x ∈ Finset.range (N - (j + 1)), f (j + 1 + x) * 2 ^ (W * x)) * 2 ^ W * 2 ^ (W * j) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      have he1 : j + (1 + x) = j + 1 + x := by omega
      have he2 : W * (j + 1 + x) = W * x + W + W * j := by ring
      rw [he1, he2, pow_add, pow_add]; ring
    rw [h3]; ring
  have hlo : ∑ i ∈ Finset.range j, f i * 2 ^ (W * i) < 2 ^ (W * j) :=
    sum_range_limb_lt_gen W j f (fun i hi => hf i (by omega))
  rw [hsplit, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf j hj)]

private theorem limbsZeroLand_sound (W U L v : Nat) (hW : 1 ≤ W) (hU : U ≤ W)
    (h109 : 109 * 2 ^ U ≤ 2 ^ W) (hv : v < 2 ^ (W * L))
    (hmod : Nat.beq (Nat.mod v 109) 0 = true)
    (hland : Nat.beq (Nat.land (Nat.div v 109) (limbMask W U L)) 0 = true) :
    ∀ j < L, ((v / 2 ^ (W * j)) % 2 ^ W) % 109 = 0 := by
  have hm0 : v % 109 = 0 := Nat.eq_of_beq_eq_true hmod
  have hl0 : Nat.land (v / 109) (limbMask W U L) = 0 := Nat.eq_of_beq_eq_true hland
  set q := v / 109
  have hvq : v = 109 * q := by have := Nat.div_add_mod v 109; omega
  have hq_lt : q < 2 ^ (W * L) := lt_of_le_of_lt (Nat.div_le_self v 109) hv
  have hq_limb_lt : ∀ j < L, (q / 2 ^ (W * j)) % 2 ^ W < 2 ^ U := by
    intro j hj
    set c := (q / 2 ^ (W * j)) % 2 ^ W
    have hc_lt_W : c < 2 ^ W := Nat.mod_lt _ (by positivity)
    apply Nat.lt_pow_two_of_testBit
    intro b hbU
    by_cases hbW : b < W
    · have hbit_mask : (limbMask W U L).testBit (W * j + b) = true :=
        limbMask_testBit W U L hW hU hj hbU hbW
      have hbit_and : (q &&& limbMask W U L).testBit (W * j + b) = false := by
        change (Nat.land q (limbMask W U L)).testBit (W * j + b) = false
        rw [hl0]; simp
      rw [Nat.testBit_and, hbit_mask, Bool.and_true] at hbit_and
      have hc_bit : c.testBit b = q.testBit (W * j + b) := by
        simp only [c, Nat.testBit_mod_two_pow, hbW, decide_true, Bool.true_and,
          Nat.testBit_div_two_pow, add_comm]
      rw [hc_bit, hbit_and]
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hc_lt_W (Nat.pow_le_pow_right (by decide) (by omega)))
  have hq_sum := nat_eq_sum_limbs W L q hq_lt
  have hv_sum : v = ∑ j ∈ Finset.range L, (109 * ((q / 2 ^ (W * j)) % 2 ^ W)) * 2 ^ (W * j) := by
    conv_lhs => rw [hvq, hq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  have hterm_lt : ∀ j < L, 109 * ((q / 2 ^ (W * j)) % 2 ^ W) < 2 ^ W := by
    intro j hj
    have hlt := hq_limb_lt j hj
    have : 109 * ((q / 2 ^ (W * j)) % 2 ^ W) < 109 * 2 ^ U := Nat.mul_lt_mul_of_pos_left hlt (by decide)
    omega
  intro j hj
  rw [hv_sum, limb_extract_gen W L (fun i => 109 * ((q / 2 ^ (W * i)) % 2 ^ W)) hterm_lt j hj]
  omega

/-- Every coefficient is bounded by the sum of all coefficients. -/
private theorem coeff_le_mass (p : Polynomial Nat) (j : Nat) : p.coeff j ≤ p.eval 1 := by
  classical
  rw [Polynomial.eval_eq_sum]
  simp only [Polynomial.sum, one_pow, mul_one]
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (p.coeff i)) hj
  · simp [Polynomial.notMem_support_iff.mp hj]

/-- A carry-free evaluation and a limb-mask check certify a polynomial identity modulo 109. -/
theorem map_zero_of_check_coeff (W U L v : Nat) (p : Polynomial Nat)
    (hW : 1 ≤ W) (hU : U ≤ W) (h109 : 109 * 2 ^ U ≤ 2 ^ W)
    (hd : p.natDegree < L) (hcoeff : ∀ j < L, p.coeff j < 2 ^ W)
    (hv : v = p.eval (2 ^ W))
    (hc : QcrSeedTraceCert.allZeroLand1 (limbMask W U L) v = true) :
    p.map (Nat.castRingHom k) = 0 := by
  have heval : p.eval (2 ^ W) =
      ∑ j ∈ Finset.range L, p.coeff j * 2 ^ (W * j) := by
    rw [Polynomial.eval_eq_sum_range' hd]
    simp only [← pow_mul]
  have hbound : v < 2 ^ (W * L) := by
    rw [hv, heval]
    exact sum_range_limb_lt_gen W L (fun j ↦ p.coeff j) hcoeff
  simp only [QcrSeedTraceCert.allZeroLand1, Bool.and_eq_true] at hc
  have hz := limbsZeroLand_sound W U L v hW hU h109 hbound hc.1 hc.2
  ext j
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
  change (p.coeff j : k) = 0
  by_cases hj : j < L
  · have hmod := hz j hj
    rw [hv, heval, limb_extract_gen W L (fun i ↦ p.coeff i) hcoeff j hj] at hmod
    have hcast : ((p.coeff j % 109 : Nat) : k) = 0 := by rw [hmod]; rfl
    simpa using hcast
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

/-- A carry-free evaluation and a limb-mask check certify a polynomial identity modulo 109. -/
theorem map_zero_of_check (W U L v : Nat) (p : Polynomial Nat)
    (hW : 1 ≤ W) (hU : U ≤ W) (h109 : 109 * 2 ^ U ≤ 2 ^ W)
    (hd : p.natDegree < L) (hm : p.eval 1 < 2 ^ W)
    (hv : v = p.eval (2 ^ W))
    (hc : QcrSeedTraceCert.allZeroLand1 (limbMask W U L) v = true) :
    p.map (Nat.castRingHom k) = 0 := by
  have hcoeff : ∀ j < L, p.coeff j < 2 ^ W :=
    fun j _ ↦ lt_of_le_of_lt (coeff_le_mass p j) hm
  have heval : p.eval (2 ^ W) =
      ∑ j ∈ Finset.range L, p.coeff j * 2 ^ (W * j) := by
    rw [Polynomial.eval_eq_sum_range' hd]
    simp only [← pow_mul]
  have hbound : v < 2 ^ (W * L) := by
    rw [hv, heval]
    exact sum_range_limb_lt_gen W L (fun j ↦ p.coeff j) hcoeff
  simp only [QcrSeedTraceCert.allZeroLand1, Bool.and_eq_true] at hc
  have hz := limbsZeroLand_sound W U L v hW hU h109 hbound hc.1 hc.2
  ext j
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
  change (p.coeff j : k) = 0
  by_cases hj : j < L
  · have hmod := hz j hj
    rw [hv, heval, limb_extract_gen W L (fun i ↦ p.coeff i) hcoeff j hj] at hmod
    have hcast : ((p.coeff j % 109 : Nat) : k) = 0 := by rw [hmod]; rfl
    simpa using hcast
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

/-- A polynomial whose coefficients are fixed-width digits of a natural number. -/
def decode (W L v : Nat) : Polynomial Nat :=
  ∑ j ∈ Finset.range L, Polynomial.monomial j ((v / 2 ^ (W * j)) % 2 ^ W)

@[simp] theorem coeff_decode (W L v j : Nat) :
    (decode W L v).coeff j = if j < L then (v / 2 ^ (W * j)) % 2 ^ W else 0 := by
  classical
  simp [decode, Polynomial.coeff_monomial, Finsupp.single_apply, eq_comm]

/-- Recombining all digits returns their encoded natural number. -/
theorem eval_decode (W L v : Nat) (hv : v < 2 ^ (W * L)) :
    (decode W L v).eval (2 ^ W) = v := by
  simp only [decode, Polynomial.eval_finsetSum, Polynomial.eval_monomial, ← pow_mul]
  exact (nat_eq_sum_limbs W L v hv).symm

/-- The decoder has no coefficients beyond its allotted digit range. -/
theorem degree_decode (W L v : Nat) (hL : 0 < L) :
    (decode W L v).natDegree < L := by
  have h : (decode W L v).natDegree ≤ L - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [coeff_decode, show ¬ j < L by omega]
  omega

/-- A uniform digit bound controls the total coefficient mass. -/
theorem mass_decode (W L v M : Nat)
    (h : ∀ j < L, (v / 2 ^ (W * j)) % 2 ^ W ≤ M) :
    (decode W L v).eval 1 ≤ L * M := by
  simp only [decode, Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_pow, mul_one]
  calc
    (∑ j ∈ Finset.range L, (v / 2 ^ (W * j)) % 2 ^ W) ≤
        ∑ _j ∈ Finset.range L, M :=
      Finset.sum_le_sum (fun j hj ↦ h j (Finset.mem_range.mp hj))
    _ = L * M := by simp

def rowPack {R : Type*} [CommSemiring R] (v : Fin 80 → Polynomial R) : Polynomial R :=
  ∑ r, Polynomial.X ^ (11 * r.val) * v r

/-- Separated blocks allow a coefficient of any vector component to be recovered. -/
theorem rowPack_coeff {R : Type*} [CommSemiring R]
    (v : Fin 80 → Polynomial R) (hd : ∀ r, (v r).natDegree < 11)
    (a : Fin 80) (t : Nat) (ht : t < 11) :
    (rowPack v).coeff (11 * a.val + t) = (v a).coeff t := by
  classical
  rw [rowPack, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
  · rw [Polynomial.coeff_X_pow_mul']
    simp
  · intro r _ hra
    have hr : r.val ≠ a.val := fun h ↦ hra (Fin.ext h)
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hidx : 11 ≤ 11 * a.val + t - 11 * r.val := by omega
      exact lt_of_lt_of_le (hd r) hidx
    · rfl
  · simp

/-- A zero packed polynomial has zero vector components. -/
theorem rowPack_eq_zero {R : Type*} [CommSemiring R]
    (v : Fin 80 → Polynomial R) (hd : ∀ r, (v r).natDegree < 11)
    (h : rowPack v = 0) : ∀ r, v r = 0 := by
  intro r
  ext t
  by_cases ht : t < 11
  · have hc := congrArg (fun p : Polynomial R ↦ p.coeff (11 * r.val + t)) h
    simpa only [rowPack_coeff v hd r t ht, Polynomial.coeff_zero] using hc
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hd r; omega), Polynomial.coeff_zero]

/-- A shorter code bounds the degree even when more digit slots are decoded. -/
theorem degree_decode_of_lt (W L v d : Nat) (hv : v < 2 ^ (W * (d + 1))) :
    (decode W L v).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_decode]
  split_ifs
  · have hpow : 2 ^ (W * (d + 1)) ≤ 2 ^ (W * j) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W (by omega))
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hv hpow), Nat.zero_mod]
  · rfl

/-- A whole-vector packed check proves that every component vanishes modulo 109. -/
theorem rowPack_check (v : Fin 80 → Polynomial Nat)
    (hd : ∀ r, (v r).natDegree < 11)
    (hm : ∀ r, (v r).eval 1 < 2 ^ 32)
    (code : Nat) (heval : code = (rowPack v).eval (2 ^ 32))
    (hc : QcrSeedTraceCert.allZeroLand1 (limbMask 32 25 880) code = true) :
    ∀ r, (v r).map (Nat.castRingHom k) = 0 := by
  have hdegree : (rowPack v).natDegree < 880 := by
    have hle : (rowPack v).natDegree ≤ 879 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro r _
      have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X ^ (11 * r.val)) (q := v r)
      simp only [Polynomial.natDegree_X_pow] at hmul
      have hv := hd r
      have hr := r.isLt
      omega
    omega
  have hcoeff : ∀ j < 880, (rowPack v).coeff j < 2 ^ 32 := by
    intro j hj
    let r : Fin 80 := ⟨j / 11, by omega⟩
    have ht : j % 11 < 11 := Nat.mod_lt _ (by decide)
    have he : j = 11 * r.val + j % 11 := by dsimp [r]; omega
    rw [he, rowPack_coeff v hd r (j % 11) ht]
    exact lt_of_le_of_lt (coeff_le_mass (v r) (j % 11)) (hm r)
  have hz := map_zero_of_check_coeff 32 25 880 code (rowPack v)
    (by decide) (by decide) (by decide) hdegree hcoeff heval hc
  have hmap : (rowPack v).map (Nat.castRingHom k) =
      rowPack (fun r ↦ (v r).map (Nat.castRingHom k)) := by
    simp [rowPack, Polynomial.map_sum]
  rw [hmap] at hz
  apply rowPack_eq_zero _ _ hz
  intro r
  exact lt_of_le_of_lt (Polynomial.natDegree_map_le) (hd r)

/-- Coefficient reduction commutes with Kronecker substitution. -/
abbrev Column := List (Nat × Nat × Nat)

abbrev NatVector := Fin 80 → Polynomial Nat

def columnRow (t : Nat × Nat × Nat) : Fin 80 := Fin.ofNat 80 t.1

def columnScalar (t : Nat × Nat × Nat) (neg : Bool) : Polynomial Nat :=
  decode 32 10 (if neg then t.2.2 else t.2.1)

/-- Mathematical interpretation of a sparse column. -/
def columnVector (c : Column) (neg : Bool) : NatVector :=
  (c.map (fun t ↦ Pi.single (columnRow t) (columnScalar t neg))).sum

/-- Mathematical interpretation of one sparse matrix-vector multiplication. -/
def columnAction (cols : Fin 4 → Fin 80 → Column) (i : Fin 4)
    (v : Column) (neg : Bool) : NatVector :=
  (v.map (fun t ↦ columnScalar t neg • columnVector (cols i (columnRow t)) false)).sum

@[simp] theorem rowPack_add {R : Type*} [CommSemiring R]
    (v w : Fin 80 → Polynomial R) : rowPack (v + w) = rowPack v + rowPack w := by
  simp [rowPack, mul_add, Finset.sum_add_distrib]

@[simp] theorem rowPack_smul {R : Type*} [CommSemiring R]
    (p : Polynomial R) (v : Fin 80 → Polynomial R) : rowPack (p • v) = p * rowPack v := by
  simp [rowPack, Finset.mul_sum, mul_comm, mul_assoc]

@[simp] theorem rowPack_single {R : Type*} [CommSemiring R]
    (r : Fin 80) (p : Polynomial R) :
    rowPack (Pi.single r p) = Polynomial.X ^ (11 * r.val) * p := by
  classical
  simp [rowPack, Pi.single_apply, mul_ite]

/-- The total coefficient mass of a short code, computed without constructing a polynomial. -/
def codeMass (v : Nat) : Nat :=
  (List.ofFn (fun i : Fin 10 ↦ (v / 2 ^ (32 * i.val)) % 2 ^ 32)).sum

theorem codeMass_sound (v : Nat) : (decode 32 10 v).eval 1 = codeMass v := by
  simp only [decode, codeMass, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    one_pow, mul_one, List.sum_ofFn]
  exact (Fin.sum_univ_eq_sum_range (fun j ↦ (v / 2 ^ (32 * j)) % 2 ^ 32) 10).symm

/-- Componentwise coefficient reduction of polynomial vectors. -/
def reduceVector : NatVector →+ (Fin 80 → Polynomial k) where
  toFun v r := (v r).map (Nat.castRingHom k)
  map_zero' := by ext r; simp
  map_add' v w := by ext r; simp [Polynomial.map_add]

@[simp] theorem reduceVector_single (r : Fin 80) (p : Polynomial Nat) :
    reduceVector (Pi.single r p) = Pi.single r (p.map (Nat.castRingHom k)) := by
  classical
  ext i
  by_cases hi : i = r <;> simp [reduceVector, hi]

@[simp] theorem reduceVector_smul (p : Polynomial Nat) (v : NatVector) :
    reduceVector (p • v) = p.map (Nat.castRingHom k) • reduceVector v := by
  funext r
  change (p * v r).map (Nat.castRingHom k) =
    p.map (Nat.castRingHom k) * (v r).map (Nat.castRingHom k)
  exact Polynomial.map_mul _

@[simp] theorem columnVector_nil (neg : Bool) : columnVector [] neg = 0 := rfl

@[simp] theorem columnVector_cons (t : Nat × Nat × Nat) (c : Column) (neg : Bool) :
    columnVector (t :: c) neg =
      Pi.single (columnRow t) (columnScalar t neg) + columnVector c neg := rfl

@[simp] theorem columnAction_nil (cols : Fin 4 → Fin 80 → Column) (i : Fin 4) (neg : Bool) :
    columnAction cols i [] neg = 0 := rfl

@[simp] theorem columnAction_cons (cols : Fin 4 → Fin 80 → Column) (i : Fin 4)
    (t : Nat × Nat × Nat) (c : Column) (neg : Bool) :
    columnAction cols i (t :: c) neg =
      columnScalar t neg • columnVector (cols i (columnRow t)) false +
        columnAction cols i c neg := rfl

/-- The univariate matrices represented by the sparse signed columns. -/
def univariateMatrix (cols : Fin 4 → Fin 80 → Column) (i : Fin 4) :
    Matrix (Fin 80) (Fin 80) (Polynomial k) :=
  fun r c ↦ reduceVector (columnVector (cols i c) false) r

/-- Sparse polynomial action is actual matrix-vector multiplication after coefficient reduction. -/
theorem reduce_columnAction (cols : Fin 4 → Fin 80 → Column) (i : Fin 4)
    (v : Column) (neg : Bool) :
    reduceVector (columnAction cols i v neg) =
      univariateMatrix cols i *ᵥ reduceVector (columnVector v neg) := by
  induction v with
  | nil => simp
  | cons t v ih =>
    simp only [columnAction_cons, columnVector_cons, map_add, reduceVector_smul,
      reduceVector_single, Matrix.mulVec_add, ih]
    congr 1
    rw [Matrix.mulVec_single]
    funext r
    change (columnScalar t neg).map (Nat.castRingHom k) *
        reduceVector (columnVector (cols i (columnRow t)) false) r =
      reduceVector (columnVector (cols i (columnRow t)) false) r *
        (columnScalar t neg).map (Nat.castRingHom k)
    exact mul_comm _ _

/-- A short signed-code check proves that two decoded coefficient polynomials are negatives. -/
theorem scalar_neg_of_check (a b : Nat)
    (ha : a < 2 ^ (32 * 10)) (hb : b < 2 ^ (32 * 10))
    (hma : codeMass a ≤ 1270) (hmb : codeMass b ≤ 1270)
    (hc : QcrSeedTraceCert.allZeroLand1 (limbMask 32 25 10) (a + b) = true) :
    (decode 32 10 b).map (Nat.castRingHom k) =
      -(decode 32 10 a).map (Nat.castRingHom k) := by
  let p := decode 32 10 a + decode 32 10 b
  have hd : p.natDegree < 10 := by
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (degree_decode 32 10 a (by decide)) (degree_decode 32 10 b (by decide)))
  have hm : p.eval 1 < 2 ^ 32 := by
    change (decode 32 10 a + decode 32 10 b).eval 1 < 2 ^ 32
    rw [Polynomial.eval_add, codeMass_sound, codeMass_sound]
    omega
  have he : a + b = p.eval (2 ^ 32) := by
    simp only [p, Polynomial.eval_add, eval_decode 32 10 a ha, eval_decode 32 10 b hb]
  have hz := map_zero_of_check 32 25 10 (a + b) p
    (by decide) (by decide) (by decide) hd hm he hc
  change (decode 32 10 a + decode 32 10 b).map (Nat.castRingHom k) = 0 at hz
  rw [Polynomial.map_add] at hz
  exact eq_neg_of_add_eq_zero_right hz

/-- A small integer predicate validates the signs of every sparse-column coefficient. -/
def signedColumnCheck (c : Column) : Bool :=
  c.all (fun t ↦
    decide (t.2.1 < 2 ^ (32 * 10) ∧ t.2.2 < 2 ^ (32 * 10) ∧
      codeMass t.2.1 ≤ 1270 ∧ codeMass t.2.2 ≤ 1270) &&
      QcrSeedTraceCert.allZeroLand1 (limbMask 32 25 10) (t.2.1 + t.2.2))

theorem signedColumnCheck_sound (c : Column) (hc : signedColumnCheck c = true) :
    ∀ t ∈ c, (columnScalar t true).map (Nat.castRingHom k) =
      -(columnScalar t false).map (Nat.castRingHom k) := by
  simp only [signedColumnCheck, List.all_eq_true, Bool.and_eq_true] at hc
  intro t ht
  obtain ⟨hshape, hsign⟩ := hc t ht
  have hs := of_decide_eq_true hshape
  exact scalar_neg_of_check t.2.1 t.2.2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hsign

/-- The negative-code column reduces to the negative of the positive-code column. -/
theorem reduce_column_neg (c : Column) (hc : signedColumnCheck c = true) :
    reduceVector (columnVector c true) = -reduceVector (columnVector c false) := by
  have hsign := signedColumnCheck_sound c hc
  clear hc
  induction c with
  | nil => simp
  | cons t c ih =>
    have ht := hsign t (by simp)
    have htail := ih (fun u hu ↦ hsign u (by simp [hu]))
    simp only [columnVector_cons, map_add, reduceVector_single, ht, htail]
    funext r
    by_cases hr : r = columnRow t <;> simp [hr, add_comm]

/-- A row absent from a sparse column has zero polynomial coefficient. -/
theorem columnVector_zero (c : Column) (neg : Bool) (r : Fin 80)
    (hc : ∀ t ∈ c, columnRow t ≠ r) : columnVector c neg r = 0 := by
  induction c with
  | nil => rfl
  | cons t c ih =>
    have ht := hc t (by simp)
    have hh := ih (fun u hu ↦ hc u (by simp [hu]))
    simp only [columnVector_cons, Pi.add_apply, hh, add_zero]
    simp [ht.symm]

/-- Distinct rows keep the coefficient mass of a column bounded by one stored entry. -/
theorem columnVector_mass (c : Column) (neg : Bool) (M : Nat)
    (hnd : c.Pairwise (fun a b ↦ columnRow a ≠ columnRow b))
    (hm : ∀ t ∈ c, (columnScalar t neg).eval 1 ≤ M) (r : Fin 80) :
    (columnVector c neg r).eval 1 ≤ M := by
  induction c with
  | nil => simp
  | cons t c ih =>
    obtain ⟨hn, htail⟩ := List.pairwise_cons.mp hnd
    have hc := ih htail (fun u hu ↦ hm u (by simp [hu]))
    rw [columnVector_cons, Pi.add_apply, Polynomial.eval_add]
    by_cases hr : columnRow t = r
    · have hz : columnVector c neg r = 0 := columnVector_zero c neg r (by
        intro u hu h
        apply hn u hu
        exact hr.trans h.symm)
      rw [hz, Polynomial.eval_zero, add_zero]
      simpa only [hr, Pi.single_eq_same] using hm t (by simp)
    · have hz : (Pi.single (columnRow t) (columnScalar t neg) : NatVector) r = 0 := by
        simp [(Ne.symm hr)]
      rw [hz, Polynomial.eval_zero, zero_add]
      exact hc

/-- Bounds on the entries that occupy a row bound the degree of that row. -/
theorem columnVector_degree (c : Column) (neg : Bool) (r : Fin 80) (D : Nat)
    (hc : ∀ t ∈ c, columnRow t = r → (columnScalar t neg).natDegree ≤ D) :
    (columnVector c neg r).natDegree ≤ D := by
  induction c with
  | nil => simp
  | cons t c ih =>
    have hh := ih (fun u hu hr ↦ hc u (by simp [hu]) hr)
    have ht : ((Pi.single (columnRow t) (columnScalar t neg) : NatVector) r).natDegree ≤ D := by
      by_cases hr : columnRow t = r
      · simpa only [hr, Pi.single_eq_same] using hc t (by simp) hr
      · simp [(Ne.symm hr)]
    rw [columnVector_cons, Pi.add_apply]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ht hh)

/-- Finite data conditions controlling signs, carries, and the graded matrix support. -/
structure VectorBounds (degrees : Fin 80 → Nat) (D : Nat) (c : Column) : Prop where
  length_le : c.length ≤ 80
  rows_lt : ∀ t ∈ c, t.1 < 80
  distinct : c.Pairwise (fun a b ↦ columnRow a ≠ columnRow b)
  signed : signedColumnCheck c = true
  graded : ∀ t ∈ c,
    degrees (columnRow t) ≤ D ∧
      t.2.1 < 2 ^ (32 * (D + 1 - degrees (columnRow t))) ∧
      t.2.2 < 2 ^ (32 * (D + 1 - degrees (columnRow t)))

abbrev ColumnBounds (degrees : Fin 80 → Nat) (j : Fin 80) (c : Column) :=
  VectorBounds degrees (degrees j + 1) c

private theorem signedColumn_shape (c : Column) (hc : signedColumnCheck c = true)
    (t : Nat × Nat × Nat) (ht : t ∈ c) :
    t.2.1 < 2 ^ (32 * 10) ∧ t.2.2 < 2 ^ (32 * 10) ∧
      codeMass t.2.1 ≤ 1270 ∧ codeMass t.2.2 ≤ 1270 := by
  simp only [signedColumnCheck, List.all_eq_true, Bool.and_eq_true] at hc
  exact of_decide_eq_true (hc t ht).1

namespace VectorBounds

variable {degrees : Fin 80 → Nat} {D : Nat} {c : Column}
variable (b : VectorBounds degrees D c)

include b

theorem scalar_mass (t : Nat × Nat × Nat) (ht : t ∈ c) (neg : Bool) :
    (columnScalar t neg).eval 1 ≤ 1270 := by
  have hs := signedColumn_shape c b.signed t ht
  cases neg with
  | false =>
    change (decode 32 10 t.2.1).eval 1 ≤ 1270
    rw [codeMass_sound]
    exact hs.2.2.1
  | true =>
    change (decode 32 10 t.2.2).eval 1 ≤ 1270
    rw [codeMass_sound]
    exact hs.2.2.2

theorem scalar_degree (t : Nat × Nat × Nat) (ht : t ∈ c) (neg : Bool) :
    (columnScalar t neg).natDegree ≤ D - degrees (columnRow t) := by
  have hg := b.graded t ht
  have he : D + 1 - degrees (columnRow t) =
      (D - degrees (columnRow t)) + 1 := by omega
  cases neg with
  | false =>
    change (decode 32 10 t.2.1).natDegree ≤ D - degrees (columnRow t)
    apply degree_decode_of_lt
    simpa only [he] using hg.2.1
  | true =>
    change (decode 32 10 t.2.2).natDegree ≤ D - degrees (columnRow t)
    apply degree_decode_of_lt
    simpa only [he] using hg.2.2

theorem row_mass (neg : Bool) (r : Fin 80) : (columnVector c neg r).eval 1 ≤ 1270 :=
  columnVector_mass c neg 1270 b.distinct (fun t ht ↦ b.scalar_mass t ht neg) r

theorem row_degree (neg : Bool) (r : Fin 80) :
    (columnVector c neg r).natDegree ≤ D - degrees r := by
  apply columnVector_degree
  intro t ht hr
  simpa only [hr] using b.scalar_degree t ht neg

theorem row_zero (neg : Bool) (r : Fin 80) (hr : D < degrees r) :
    columnVector c neg r = 0 := by
  apply columnVector_zero
  intro t ht h
  have hg := (b.graded t ht).1
  rw [h] at hg
  omega

end VectorBounds

/-- Sparse matrix-vector multiplication has a carry bound depending only on input length. -/
theorem columnAction_mass (cols : Fin 4 → Fin 80 → Column) (i : Fin 4)
    (v : Column) (neg : Bool)
    (hm : ∀ j r, (columnVector (cols i j) false r).eval 1 ≤ 1270)
    (hv : ∀ t ∈ v, (columnScalar t neg).eval 1 ≤ 1270) (r : Fin 80) :
    (columnAction cols i v neg r).eval 1 ≤ v.length * 1612900 := by
  induction v with
  | nil => simp
  | cons t v ih =>
    have hh := ih (fun u hu ↦ hv u (by simp [hu]))
    have hs := hv t (by simp)
    have hc := hm (columnRow t) r
    have hp : (columnScalar t neg).eval 1 *
        (columnVector (cols i (columnRow t)) false r).eval 1 ≤ 1612900 :=
      Nat.mul_le_mul hs hc
    rw [columnAction_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Polynomial.eval_add, Polynomial.eval_mul]
    simp only [List.length_cons]
    omega

/-- Entrywise degree bounds pass through sparse summation. -/
theorem columnAction_degree_of_terms (cols : Fin 4 → Fin 80 → Column) (i : Fin 4)
    (v : Column) (neg : Bool) (r : Fin 80) (D : Nat)
    (hv : ∀ t ∈ v,
      (columnScalar t neg * columnVector (cols i (columnRow t)) false r).natDegree ≤ D) :
    (columnAction cols i v neg r).natDegree ≤ D := by
  induction v with
  | nil => simp
  | cons t v ih =>
    have hh := ih (fun u hu ↦ hv u (by simp [hu]))
    rw [columnAction_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (hv t (by simp)) hh)

/-- Graded support restricts every component of a matrix product to eleven binary limbs. -/
theorem columnAction_degree (cols : Fin 4 → Fin 80 → Column) (degrees : Fin 80 → Nat)
    (hd : ∀ r, degrees r ≤ 8) (hb : ∀ i j, ColumnBounds degrees j (cols i j))
    (i j : Fin 4) (c r : Fin 80) (neg : Bool) :
    (columnAction cols i (cols j c) neg r).natDegree ≤ 10 := by
  apply columnAction_degree_of_terms
  intro t ht
  by_cases hr : degrees r ≤ degrees (columnRow t) + 1
  · have hleft := VectorBounds.scalar_degree (hb j c) t ht neg
    have hright := VectorBounds.row_degree (hb i (columnRow t)) false r
    have hs := (hb j c).graded t ht
    have hmul := Polynomial.natDegree_mul_le
      (p := columnScalar t neg) (q := columnVector (cols i (columnRow t)) false r)
    have hc := hd c
    omega
  · have hz := VectorBounds.row_zero (hb i (columnRow t)) false r (by omega)
    rw [hz, mul_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _

/-- Whole-column encoding used by the numerical matrix-vector checks. -/
def packColumn (c : Column) : Nat :=
  (c.map (fun t ↦ Nat.shiftLeft t.2.1 (32 * 11 * t.1))).sum

@[simp] theorem packColumn_nil : packColumn [] = 0 := rfl

@[simp] theorem packColumn_cons (t : Nat × Nat × Nat) (c : Column) :
    packColumn (t :: c) = Nat.shiftLeft t.2.1 (32 * 11 * t.1) + packColumn c := rfl

/-- Natural-number vector hints are evaluations of the actual packed polynomial vector. -/
theorem packColumn_sound (c : Column)
    (hr : ∀ t ∈ c, t.1 < 80)
    (hb : ∀ t ∈ c, t.2.1 < 2 ^ (32 * 10)) :
    (rowPack (columnVector c false)).eval (2 ^ 32) = packColumn c := by
  induction c with
  | nil => simp [rowPack]
  | cons t c ih =>
    have hh := ih (fun u hu ↦ hr u (by simp [hu])) (fun u hu ↦ hb u (by simp [hu]))
    have ht := hb t (by simp)
    have hrow : (columnRow t).val = t.1 := by
      change t.1 % 80 = t.1
      exact Nat.mod_eq_of_lt (hr t (by simp))
    rw [columnVector_cons, rowPack_add, rowPack_single, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hh, packColumn_cons]
    change (2 ^ 32) ^ (11 * (columnRow t).val) *
      (decode 32 10 t.2.1).eval (2 ^ 32) + packColumn c = _
    rw [eval_decode 32 10 t.2.1 ht, hrow, ← pow_mul, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    simp only [Nat.mul_assoc]
    rw [mul_comm (2 ^ (32 * (11 * t.1))) t.2.1]

/-- Sparse numerical action on whole-vector hints. -/
def packedAction (hints : Fin 4 → Fin 80 → Nat) (i : Fin 4)
    (v : Column) (neg : Bool) : Nat :=
  (v.map (fun t ↦ hints i (columnRow t) * (if neg then t.2.2 else t.2.1))).sum

@[simp] theorem packedAction_nil (hints : Fin 4 → Fin 80 → Nat) (i : Fin 4) (neg : Bool) :
    packedAction hints i [] neg = 0 := rfl

@[simp] theorem packedAction_cons (hints : Fin 4 → Fin 80 → Nat) (i : Fin 4)
    (t : Nat × Nat × Nat) (v : Column) (neg : Bool) :
    packedAction hints i (t :: v) neg =
      hints i (columnRow t) * (if neg then t.2.2 else t.2.1) +
        packedAction hints i v neg := rfl

/-- The short numerical dot product is the evaluation of the full polynomial action. -/
theorem packedAction_sound (cols : Fin 4 → Fin 80 → Column)
    (degrees : Fin 80 → Nat) (hb : ∀ i j, ColumnBounds degrees j (cols i j))
    (hints : Fin 4 → Fin 80 → Nat) (hh : ∀ i j, hints i j = packColumn (cols i j))
    (i : Fin 4) (v : Column) (neg : Bool)
    (hv : ∀ t ∈ v, (if neg then t.2.2 else t.2.1) < 2 ^ (32 * 10)) :
    (rowPack (columnAction cols i v neg)).eval (2 ^ 32) = packedAction hints i v neg := by
  induction v with
  | nil => simp [rowPack]
  | cons t v ih =>
    have ht := hv t (by simp)
    have htail := ih (fun u hu ↦ hv u (by simp [hu]))
    have hscalar : (columnScalar t neg).eval (2 ^ 32) =
        (if neg then t.2.2 else t.2.1) :=
      eval_decode 32 10 _ ht
    have hcol := packColumn_sound (cols i (columnRow t))
      (hb i (columnRow t)).rows_lt
      (fun u hu ↦ (signedColumn_shape _ (hb i (columnRow t)).signed u hu).1)
    rw [columnAction_cons, rowPack_add, rowPack_smul, Polynomial.eval_add,
      Polynomial.eval_mul, hscalar, hcol, htail, packedAction_cons, hh]
    rw [mul_comm (if neg then t.2.2 else t.2.1) (packColumn (cols i (columnRow t)))]

/-- Packed column checks establish commutativity in the actual univariate polynomial matrices. -/
theorem commutation_of_checks (cols : Fin 4 → Fin 80 → Column) (degrees : Fin 80 → Nat)
    (hd : ∀ r, degrees r ≤ 8) (hb : ∀ i j, ColumnBounds degrees j (cols i j))
    (hints : Fin 4 → Fin 80 → Nat) (hh : ∀ i j, hints i j = packColumn (cols i j))
    (i j : Fin 4)
    (hc : ∀ c, QcrSeedTraceCert.allZeroLand1 (limbMask 32 25 880)
      (packedAction hints i (cols j c) false + packedAction hints j (cols i c) true) = true) :
    Commute (univariateMatrix cols i) (univariateMatrix cols j) := by
  change univariateMatrix cols i * univariateMatrix cols j =
    univariateMatrix cols j * univariateMatrix cols i
  apply Matrix.ext
  intro r c
  let vp := columnAction cols i (cols j c) false
  let vn := columnAction cols j (cols i c) true
  let v : NatVector := vp + vn
  let code := packedAction hints i (cols j c) false + packedAction hints j (cols i c) true
  have hdegree : ∀ a, (v a).natDegree < 11 := by
    intro a
    have hp := columnAction_degree cols degrees hd hb i j c a false
    have hn := columnAction_degree cols degrees hd hb j i c a true
    change (vp a + vn a).natDegree < 11
    exact Nat.lt_succ_of_le
      (le_trans (Polynomial.natDegree_add_le _ _) (max_le hp hn))
  have hmass : ∀ a, (v a).eval 1 < 2 ^ 32 := by
    intro a
    have hp := columnAction_mass cols i (cols j c) false
      (fun q a ↦ VectorBounds.row_mass (hb i q) false a)
      (fun t ht ↦ VectorBounds.scalar_mass (hb j c) t ht false) a
    have hn := columnAction_mass cols j (cols i c) true
      (fun q a ↦ VectorBounds.row_mass (hb j q) false a)
      (fun t ht ↦ VectorBounds.scalar_mass (hb i c) t ht true) a
    have hlp := (hb j c).length_le
    have hln := (hb i c).length_le
    change (vp a + vn a).eval 1 < 2 ^ 32
    rw [Polynomial.eval_add]
    dsimp only [vp, vn]
    omega
  have heval : code = (rowPack v).eval (2 ^ 32) := by
    change code = (rowPack (vp + vn)).eval (2 ^ 32)
    rw [rowPack_add, Polynomial.eval_add]
    rw [packedAction_sound cols degrees hb hints hh i (cols j c) false (by
      intro t ht
      exact (signedColumn_shape _ (hb j c).signed t ht).1)]
    rw [packedAction_sound cols degrees hb hints hh j (cols i c) true (by
      intro t ht
      exact (signedColumn_shape _ (hb i c).signed t ht).2.1)]
  have hz := rowPack_check v hdegree hmass code heval (hc c)
  have hzero : reduceVector v = 0 := funext hz
  change reduceVector (vp + vn) = 0 at hzero
  rw [map_add, reduce_columnAction, reduce_columnAction,
    reduce_column_neg (cols i c) (hb i c).signed] at hzero
  change univariateMatrix cols i *ᵥ (univariateMatrix cols j).col c +
    univariateMatrix cols j *ᵥ (-(univariateMatrix cols i).col c) = 0 at hzero
  rw [Matrix.mulVec_neg, ← sub_eq_add_neg, sub_eq_zero] at hzero
  exact congrFun hzero r

abbrev PolyVector := Fin 80 → Polynomial k
abbrev PolyMatrix := Matrix (Fin 80) (Fin 80) (Polynomial k)

/-- Restore the two homogeneous parameter coordinates. -/
def binaryLift (D : Nat) (p : Polynomial k) : P :=
  MvPolynomial.aeval ![X 0, X 1] (p.homogenize D)

@[simp] theorem binaryLift_zero (D : Nat) : binaryLift D 0 = 0 := by simp [binaryLift]

@[simp] theorem binaryLift_add (D : Nat) (p q : Polynomial k) :
    binaryLift D (p + q) = binaryLift D p + binaryLift D q := by simp [binaryLift]

theorem binaryLift_sum (D : Nat) (p : Fin 80 → Polynomial k) :
    binaryLift D (∑ i, p i) = ∑ i, binaryLift D (p i) := by
  simp only [binaryLift, Polynomial.homogenize_finsetSum, map_sum]

theorem binaryLift_mul (D E : Nat) (p q : Polynomial k)
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    binaryLift (D + E) (p * q) = binaryLift D p * binaryLift E q := by
  simp only [binaryLift, Polynomial.homogenize_mul p q hp hq, map_mul]

/-- The degree condition for an endomorphism between shifted polynomial summands. -/
def GradedMatrix (degrees : Fin 80 → Nat) (D : Nat) (M : PolyMatrix) : Prop :=
  ∀ r c, (degrees c + D < degrees r → M r c = 0) ∧
    (M r c).natDegree ≤ degrees c + D - degrees r

/-- Homogenization of a graded matrix. -/
def liftMatrix (degrees : Fin 80 → Nat) (D : Nat) (M : PolyMatrix) :
    Matrix (Fin 80) (Fin 80) P :=
  fun r c ↦ binaryLift (degrees c + D - degrees r) (M r c)

private theorem sub_split {u v w x : Nat} (h1 : w ≤ u + x) (h2 : u ≤ v) :
    v + x - w = (u + x - w) + (v - u) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_sub_cancel_left, Nat.add_right_comm u t x, Nat.sub_add_comm h1]

/-- Homogenization preserves multiplication when the degree shifts agree. -/
theorem liftMatrix_mul (degrees : Fin 80 → Nat) (D E : Nat) (M N : PolyMatrix)
    (hM : GradedMatrix degrees D M) (hN : GradedMatrix degrees E N) :
    liftMatrix degrees (D + E) (M * N) =
      liftMatrix degrees D M * liftMatrix degrees E N := by
  apply Matrix.ext
  intro r c
  simp only [liftMatrix, Matrix.mul_apply, binaryLift_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hma : degrees a + D < degrees r
  · simp only [(hM r a).1 hma, zero_mul, binaryLift_zero]
  by_cases hnc : degrees c + E < degrees a
  · simp only [(hN a c).1 hnc, mul_zero, binaryLift_zero]
  have hdeg : degrees c + (D + E) - degrees r =
      (degrees a + D - degrees r) + (degrees c + E - degrees a) := by
    rw [Nat.add_comm D E, ← Nat.add_assoc]
    exact sub_split (Nat.le_of_not_lt hma) (Nat.le_of_not_lt hnc)
  rw [hdeg]
  exact binaryLift_mul _ _ _ _ (hM r a).2 (hN a c).2

/-- The sparse column bounds supply the grading required for homogenization. -/
theorem univariateMatrix_graded (cols : Fin 4 → Fin 80 → Column)
    (degrees : Fin 80 → Nat) (hb : ∀ i j, ColumnBounds degrees j (cols i j)) (i : Fin 4) :
    GradedMatrix degrees 1 (univariateMatrix cols i) := by
  intro r c
  constructor
  · intro hr
    change (columnVector (cols i c) false r).map (Nat.castRingHom k) = 0
    rw [VectorBounds.row_zero (hb i c) false r hr, Polynomial.map_zero]
  · change ((columnVector (cols i c) false r).map (Nat.castRingHom k)).natDegree ≤ _
    exact le_trans Polynomial.natDegree_map_le (VectorBounds.row_degree (hb i c) false r)

/-- Univariate commutativity gives commutativity in the original polynomial coefficient ring. -/
theorem liftMatrix_commute (degrees : Fin 80 → Nat) (M N : PolyMatrix)
    (hM : GradedMatrix degrees 1 M) (hN : GradedMatrix degrees 1 N) (h : Commute M N) :
    Commute (liftMatrix degrees 1 M) (liftMatrix degrees 1 N) := by
  have hh := congrArg (liftMatrix degrees 2) h.eq
  rw [liftMatrix_mul degrees 1 1 M N hM hN,
    liftMatrix_mul degrees 1 1 N M hN hM] at hh
  exact hh

/-- Degree bounds for a vector in the shifted free module. -/
def GradedVector (degrees : Fin 80 → Nat) (D : Nat) (v : PolyVector) : Prop :=
  ∀ r, (D < degrees r → v r = 0) ∧ (v r).natDegree ≤ D - degrees r

/-- Restore the homogeneous degree of each vector component. -/
def liftVector (degrees : Fin 80 → Nat) (D : Nat) (v : PolyVector) : Fin 80 → P :=
  fun r ↦ binaryLift (D - degrees r) (v r)

@[simp] theorem liftVector_zero (degrees : Fin 80 → Nat) (D : Nat) :
    liftVector degrees D 0 = 0 := by funext r; simp [liftVector]

@[simp] theorem liftVector_add (degrees : Fin 80 → Nat) (D : Nat) (v w : PolyVector) :
    liftVector degrees D (v + w) = liftVector degrees D v + liftVector degrees D w := by
  funext r
  exact binaryLift_add _ _ _

/-- Graded column bounds also apply to all normalized generator vectors. -/
theorem VectorBounds.gradedVector {degrees : Fin 80 → Nat} {D : Nat} {c : Column}
    (b : VectorBounds degrees D c) (neg : Bool) :
    GradedVector degrees D (reduceVector (columnVector c neg)) := by
  intro r
  constructor
  · intro hr
    change (columnVector c neg r).map (Nat.castRingHom k) = 0
    rw [b.row_zero neg r hr, Polynomial.map_zero]
  · change ((columnVector c neg r).map (Nat.castRingHom k)).natDegree ≤ _
    exact le_trans Polynomial.natDegree_map_le (b.row_degree neg r)

/-- Homogenization preserves the action on any vector of the specified degree. -/
theorem liftVector_mulVec (degrees : Fin 80 → Nat) (D : Nat) (M : PolyMatrix)
    (v : PolyVector) (hM : GradedMatrix degrees 1 M) (hv : GradedVector degrees D v) :
    liftVector degrees (D + 1) (M *ᵥ v) =
      liftMatrix degrees 1 M *ᵥ liftVector degrees D v := by
  funext r
  simp only [liftVector, Matrix.mulVec_apply_eq_sum, binaryLift_sum, liftMatrix]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hma : degrees a + 1 < degrees r
  · simp only [(hM r a).1 hma, zero_mul, binaryLift_zero]
  by_cases hva : D < degrees a
  · simp only [(hv a).1 hva, mul_zero, binaryLift_zero]
  have he : D + 1 - degrees r = (degrees a + 1 - degrees r) + (D - degrees a) :=
    sub_split (Nat.le_of_not_lt hma) (Nat.le_of_not_lt hva)
  rw [he]
  exact binaryLift_mul _ _ _ _ (hM r a).2 (hv a).2

/-- The binary monomial associated with the two parameter coordinates. -/
theorem binaryLift_X_pow (a b : Nat) :
    binaryLift (a + b) (Polynomial.X ^ a) = (X 0 : P) ^ a * X 1 ^ b := by
  simp [binaryLift, Polynomial.homogenize_X_pow (show a ≤ a + b by omega)]

/-- Multiplication by the two parameter coordinates respects homogeneous vector lifting. -/
theorem liftVector_binary_smul (degrees : Fin 80 → Nat) (D : Nat) (v : PolyVector)
    (hv : GradedVector degrees D v) (a b : Nat) :
    liftVector degrees (D + a + b) ((Polynomial.X : Polynomial k) ^ a • v) =
      ((X 0 : P) ^ a * X 1 ^ b) • liftVector degrees D v := by
  funext r
  dsimp only [liftVector, Pi.smul_apply, smul_eq_mul]
  by_cases hr : D < degrees r
  · simp only [(hv r).1 hr, mul_zero, binaryLift_zero]
  have he : D + a + b - degrees r = (a + b) + (D - degrees r) := by
    rw [Nat.add_assoc, Nat.sub_add_comm (Nat.le_of_not_lt hr), Nat.add_comm]
  rw [he]
  have hd : (Polynomial.X ^ a : Polynomial k).natDegree ≤ a + b := by
    rw [Polynomial.natDegree_X_pow]
    omega
  exact (binaryLift_mul (a + b) (D - degrees r) (Polynomial.X ^ a) (v r)
    hd (hv r).2).trans (congrArg (fun p ↦ p * binaryLift (D - degrees r) (v r))
      (binaryLift_X_pow a b))

@[simp] theorem decode_zero (W L : Nat) : decode W L 0 = 0 := by
  ext j
  simp only [coeff_decode, Nat.zero_div, Nat.zero_mod, ite_self, Polynomial.coeff_zero]

@[simp] theorem decode_one : decode 32 10 1 = 1 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_decode, Polynomial.coeff_one]
  by_cases hj : j = 0
  · subst j
    norm_num
  · have he : 1 ≤ 32 * j := by omega
    have hpow : 1 < 2 ^ (32 * j) :=
      lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) he)
    simp [hj, Nat.div_eq_of_lt hpow]

@[simp] theorem binaryLift_one (D : Nat) : binaryLift D 1 = (X 1 : P) ^ D := by
  simp [binaryLift]

@[simp] theorem binaryLift_smul (D : Nat) (a : k) (p : Polynomial k) :
    binaryLift D (a • p) = a • binaryLift D p := by
  simp only [binaryLift, Polynomial.homogenize_smul, map_smul]

@[simp] theorem liftVector_smul (degrees : Fin 80 → Nat) (D : Nat)
    (a : k) (v : PolyVector) :
    liftVector degrees D (a • v) = a • liftVector degrees D v := by
  funext r
  exact binaryLift_smul _ _ _

@[simp] theorem liftVector_single (degrees : Fin 80 → Nat) (D : Nat)
    (r : Fin 80) (p : Polynomial k) :
    liftVector degrees D (Pi.single r p) =
      Pi.single r (binaryLift (D - degrees r) p) := by
  funext a
  by_cases ha : a = r <;> simp [liftVector, ha]

def packSigned (c : Column) (neg : Bool) : Nat :=
  (c.map (fun t ↦ Nat.shiftLeft (if neg then t.2.2 else t.2.1) (32 * 11 * t.1))).sum

theorem packSigned_sound (c : Column) (neg : Bool)
    (hr : ∀ t ∈ c, t.1 < 80)
    (hb : ∀ t ∈ c, (if neg then t.2.2 else t.2.1) < 2 ^ (32 * 10)) :
    (rowPack (columnVector c neg)).eval (2 ^ 32) = packSigned c neg := by
  induction c with
  | nil => simp [rowPack, packSigned]
  | cons t c ih =>
    have hh := ih (fun u hu ↦ hr u (by simp [hu])) (fun u hu ↦ hb u (by simp [hu]))
    have ht := hb t (by simp)
    have hrow : (columnRow t).val = t.1 := by
      change t.1 % 80 = t.1
      exact Nat.mod_eq_of_lt (hr t (by simp))
    rw [columnVector_cons, rowPack_add, rowPack_single, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hh]
    change (2 ^ 32) ^ (11 * (columnRow t).val) *
      (decode 32 10 (if neg then t.2.2 else t.2.1)).eval (2 ^ 32) + packSigned c neg = _
    rw [eval_decode 32 10 _ ht, hrow]
    simp only [packSigned, List.map_cons, List.sum_cons, Nat.shiftLeft_eq',
      Nat.shiftLeft_eq, ← pow_mul, Nat.mul_assoc]
    rw [mul_comm (2 ^ (32 * (11 * t.1)))]

/-- A packed action identity is an equality of the actual polynomial vectors. -/
theorem action_of_check (cols : Fin 4 → Fin 80 → Column) (degrees : Fin 80 → Nat)
    (hb : ∀ i j, ColumnBounds degrees j (cols i j))
    (hints : Fin 4 → Fin 80 → Nat) (hh : ∀ i j, hints i j = packColumn (cols i j))
    (i : Fin 4) (D : Nat) (v w : Column) (hD : D ≤ 8)
    (hv : VectorBounds degrees D v) (hw : VectorBounds degrees (D + 1) w)
    (hc : QcrSeedTraceCert.allZeroLand1 (limbMask 32 25 880)
      (packedAction hints i v false + packSigned w true) = true) :
    univariateMatrix cols i *ᵥ reduceVector (columnVector v false) =
      reduceVector (columnVector w false) := by
  let vp := columnAction cols i v false
  let vn := columnVector w true
  let u : NatVector := vp + vn
  have hd : ∀ r, (u r).natDegree < 11 := by
    intro r
    have hp : (vp r).natDegree ≤ 10 := by
      apply columnAction_degree_of_terms
      intro t ht
      by_cases hr : degrees r ≤ degrees (columnRow t) + 1
      · have hs := hv.graded t ht
        have hl := hv.scalar_degree t ht false
        have hh := VectorBounds.row_degree (hb i (columnRow t)) false r
        have hm := Polynomial.natDegree_mul_le
          (p := columnScalar t false) (q := columnVector (cols i (columnRow t)) false r)
        omega
      · rw [VectorBounds.row_zero (hb i (columnRow t)) false r (by omega),
          mul_zero, Polynomial.natDegree_zero]
        exact Nat.zero_le _
    have hn := hw.row_degree true r
    change (vp r + vn r).natDegree < 11
    have := Polynomial.natDegree_add_le (vp r) (vn r)
    dsimp only [vn] at this ⊢
    omega
  have hm : ∀ r, (u r).eval 1 < 2 ^ 32 := by
    intro r
    have hp := columnAction_mass cols i v false
      (fun c a ↦ VectorBounds.row_mass (hb i c) false a)
      (fun t ht ↦ hv.scalar_mass t ht false) r
    have hn := hw.row_mass true r
    have hl := hv.length_le
    change (vp r + vn r).eval 1 < 2 ^ 32
    rw [Polynomial.eval_add]
    dsimp only [vp, vn]
    omega
  have he : packedAction hints i v false + packSigned w true =
      (rowPack u).eval (2 ^ 32) := by
    rw [show u = vp + vn from rfl, rowPack_add, Polynomial.eval_add]
    rw [packedAction_sound cols degrees hb hints hh i v false (by
      intro t ht
      exact (signedColumn_shape v hv.signed t ht).1)]
    rw [packSigned_sound w true hw.rows_lt (by
      intro t ht
      exact (signedColumn_shape w hw.signed t ht).2.1)]
  have hz : reduceVector u = 0 := funext (rowPack_check u hd hm _ he hc)
  change reduceVector (vp + vn) = 0 at hz
  rw [map_add, reduce_columnAction, reduce_column_neg w hw.signed] at hz
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hz)
/-- A linear scan verifies strictly increasing row indices. -/
def sortedRows : Nat → Column → Bool
  | _, [] => true
  | prev, t :: c => Nat.ble prev t.1 && sortedRows (t.1 + 1) c

theorem sortedRows_sound (prev : Nat) (c : Column) (h : sortedRows prev c = true) :
    (∀ t ∈ c, prev ≤ t.1) ∧ c.Pairwise (fun a b ↦ a.1 < b.1) := by
  induction c generalizing prev with
  | nil => simp
  | cons t c ih =>
    change (Nat.ble prev t.1 && sortedRows (t.1 + 1) c) = true at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨hprev, htail⟩ := h
    obtain ⟨hl, hp⟩ := ih _ htail
    constructor
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hprev
      · exact le_trans hprev (by have := hl u hu; omega)
    · exact List.pairwise_cons.mpr ⟨fun u hu ↦ by have := hl u hu; omega, hp⟩

/-- One limb-mask operation bounds all ten decoded coefficient digits. -/
theorem codeMass_of_mask (v : Nat)
    (h : Nat.beq (Nat.land v (limbMask 32 7 10)) 0 = true) : codeMass v ≤ 1270 := by
  have hl : Nat.land v (limbMask 32 7 10) = 0 := Nat.eq_of_beq_eq_true h
  have hd : ∀ j < 10, (v / 2 ^ (32 * j)) % 2 ^ 32 ≤ 127 := by
    intro j hj
    set c := (v / 2 ^ (32 * j)) % 2 ^ 32
    have hc : c < 2 ^ 32 := Nat.mod_lt _ (by positivity)
    have hu : c < 2 ^ 7 := by
      apply Nat.lt_pow_two_of_testBit
      intro b hb
      by_cases hbw : b < 32
      · have hm := limbMask_testBit 32 7 10 (by decide) (by decide) hj hb hbw
        have hz : (v &&& limbMask 32 7 10).testBit (32 * j + b) = false := by
          change (Nat.land v (limbMask 32 7 10)).testBit (32 * j + b) = false
          rw [hl]
          simp
        rw [Nat.testBit_and, hm, Bool.and_true] at hz
        have he : c.testBit b = v.testBit (32 * j + b) := by
          simp only [c, Nat.testBit_mod_two_pow, hbw, decide_true, Bool.true_and,
            Nat.testBit_div_two_pow, add_comm]
        rw [he, hz]
      · exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
    omega
  rw [← codeMass_sound]
  exact mass_decode 32 10 v 127 hd

/-- Primitive Boolean bounds avoid constructing large decidability proof trees. -/
def fastBoundsCheck (degrees : Fin 80 → Nat) (D : Nat) (c : Column) : Bool :=
  Nat.ble c.length 80 && sortedRows 0 c && c.all (fun t ↦
    Nat.blt t.1 80 && Nat.ble (degrees (columnRow t)) D &&
    Nat.blt t.2.1 (2 ^ (32 * (D + 1 - degrees (columnRow t)))) &&
    Nat.blt t.2.2 (2 ^ (32 * (D + 1 - degrees (columnRow t)))) &&
    Nat.blt t.2.1 (2 ^ (32 * 10)) && Nat.blt t.2.2 (2 ^ (32 * 10)) &&
    Nat.beq (Nat.land t.2.1 (limbMask 32 7 10)) 0 &&
    Nat.beq (Nat.land t.2.2 (limbMask 32 7 10)) 0 &&
    QcrSeedTraceCert.allZeroLand1 (limbMask 32 25 10) (t.2.1 + t.2.2))

theorem fastBoundsCheck_sound (degrees : Fin 80 → Nat) (D : Nat) (c : Column)
    (h : fastBoundsCheck degrees D c = true) : VectorBounds degrees D c := by
  simp only [fastBoundsCheck, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    List.all_eq_true] at h
  obtain ⟨⟨hlen, hsorted⟩, hall⟩ := h
  have hs := (sortedRows_sound 0 c hsorted).2
  refine ⟨hlen, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (hall t ht).1.1.1.1.1.1.1.1
  · apply hs.imp_of_mem
    intro t u ht hu htu heq
    have he := congrArg Fin.val heq
    change t.1 % 80 = u.1 % 80 at he
    have htr := (hall t ht).1.1.1.1.1.1.1.1
    have hur := (hall u hu).1.1.1.1.1.1.1.1
    rw [Nat.mod_eq_of_lt htr, Nat.mod_eq_of_lt hur] at he
    omega
  · simp only [signedColumnCheck, List.all_eq_true, Bool.and_eq_true]
    intro t ht
    have hh := hall t ht
    constructor
    · apply decide_eq_true
      exact ⟨hh.1.1.1.1.2, hh.1.1.1.2, codeMass_of_mask t.2.1 hh.1.1.2, codeMass_of_mask t.2.2 hh.1.2⟩
    · exact hh.2
  · intro t ht
    have hh := hall t ht
    exact ⟨hh.1.1.1.1.1.1.1.2, hh.1.1.1.1.1.1.2, hh.1.1.1.1.1.2⟩

end BinaryPacked
/-- Add the two scalar parameter matrices to four commuting multiplication matrices. -/
def sixMatrices (T : Fin 4 → Matrix (Fin 80) (Fin 80) P) :
    Fin 6 → Matrix (Fin 80) (Fin 80) P :=
  ![(X 0 : P) • 1, (X 1 : P) • 1, T 0, T 1, T 2, T 3]

theorem scalarMatrix_commute (a : P) (M : Matrix (Fin 80) (Fin 80) P) :
    Commute (a • 1) M := by
  change (a • 1) * M = M * (a • 1)
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem sixMatrices_commute (T : Fin 4 → Matrix (Fin 80) (Fin 80) P)
    (hT : ∀ i j, Commute (T i) (T j)) (i j : Fin 6) :
    Commute (sixMatrices T i) (sixMatrices T j) := by
  have hs : ∀ a : Fin 4, sixMatrices T a.succ.succ = T a :=
    fun a ↦ congrFun (FinVec.etaExpand_eq T) a
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · exact scalarMatrix_commute (X 0) _
  · exact scalarMatrix_commute (X 1) _
  · refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j
    · exact (scalarMatrix_commute (X 0) _).symm
    · exact (scalarMatrix_commute (X 1) _).symm
    · rw [hs i, hs j]
      exact hT i j

/-- Evaluation in the six certified coordinate matrices. -/
def sixEvaluation (T : Fin 4 → Matrix (Fin 80) (Fin 80) P)
    (hT : ∀ i j, Commute (T i) (T j)) : P →ₐ[k] Matrix (Fin 80) (Fin 80) P :=
  commutingEvaluation (sixMatrices T) (sixMatrices_commute T hT)

@[simp] theorem sixEvaluation_X (T : Fin 4 → Matrix (Fin 80) (Fin 80) P)
    (hT : ∀ i j, Commute (T i) (T j)) (i : Fin 6) :
    sixEvaluation T hT (X i) = sixMatrices T i :=
  commutingEvaluation_X (sixMatrices T) (sixMatrices_commute T hT) i

/-- A monomial in the four retained coordinates. -/
def retainedMonomial (e : Fin 4 → Nat) : P :=
  ∏ i : Fin 4, (X (Fin.ofNat 6 (i.val + 2)) : P) ^ e i

/-- Increasing one exponent multiplies the retained monomial by that coordinate. -/
theorem retainedMonomial_step (e e' : Fin 4 → Nat) (v : Fin 4)
    (he : ∀ i, e' i = e i + if i = v then 1 else 0) :
    retainedMonomial e' = X (Fin.ofNat 6 (v.val + 2)) * retainedMonomial e := by
  simp only [retainedMonomial, he, pow_add, Finset.prod_mul_distrib]
  have hh : (∏ i : Fin 4, (X (Fin.ofNat 6 (i.val + 2)) : P) ^
      (if i = v then 1 else 0)) = X (Fin.ofNat 6 (v.val + 2)) := by
    rw [Finset.prod_eq_single v]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [hh, mul_comm]

namespace SeedData
open BinaryPacked
/-- Expand seven-bit coefficients into the thirty-two-bit arithmetic limbs. -/
private def expandCoefficients : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => v % 128 + 2 ^ 32 * expandCoefficients n (v / 128)

/-- Each stored term has an eleven-bit header followed by seven-bit coefficients. -/
def unpackColumn : Nat → Nat → Column
  | 0, _ => []
  | n + 1, v =>
    let row := v % 128
    let d := (v / 128) % 16
    let code := expandCoefficients (d + 1) (v / 2048)
    let neg := 109 * ((2 ^ (32 * (d + 1)) - 1) / 4294967295) - code
    (row, code, neg) :: unpackColumn n (v / 2 ^ (11 + 7 * (d + 1)))

inductive Table where
  | leaf : Column → Nat → Table
  | node : Nat → Table → Table → Table → Table → Table

def lookup : Table → Nat → Column × Nat
  | .leaf c n, _ => (c, n)
  | .node span a b c d, k =>
    match k / span with
    | 0 => lookup a (k % span)
    | 1 => lookup b (k % span)
    | 2 => lookup c (k % span)
    | _ => lookup d (k % span)

def data : Table := (.node 256 (.node 64 (.node 16 (.node 4 (.node 1
    (.leaf (unpackColumn 80 0x8b9f242200341a776e67a84b469d902f70b689d3ec61559ee148f9e26b8c48eea69a02fbcc3efb45105322807976f5d6083d2d26946e712a18d7156925ad699b8b14925ae242e6ba8858d33293c7625243518eed1e78c581e359283b468af955796c23bc688c050fd01a82c18f0f38b0708ccf6cd0a61244902ba38d07311635e20a580560dea694b8267f54d3cd528e2be649f02186c55ea89e3293790af06c5a1208ba7b4d5c3b0914cbed0aa038774506be64424e62cee475d4e284b788ce0b10281ec530ecde93cb73f20f56d5920542057ab5702c4dcbb848e17687415e84a9343666d80eac9a891466493650cb1022b1470ea3657395855cb3b5b5150d97e8b3309680aab992f574229155b78d6aca0a3aac153c614926969f756305aba26afcb655ac6d18b927116522e89f98e0d2a890556bd4d4153d07f2674a44c5192c22bd12a34cf6acf0ef5922899909d336a8c92e256f3eb545001dbc26d10ca8e9028f44199401d6532a9f6f099415c879a13ac7d221d041e5d16c8715aa5ac5009d4c6ded87f1f0985341d6dac70e229929b1d97888617c49c69d2174d410da35994b68599c09942b9a067476d0a5fbee50484276d89b3ae5a292d37d997cc8443c6a41d8a104791ce531eae39e3a6387e4d6e16a0d04791bb319a716a0a62cf0e7ef8c52030b2f874128401c546211d744e0c3ead6fcc9862c5a08930baf55620970c45207b122020445ac92030f6080) 0)
    (.leaf (unpackColumn 80 0xc9423dc63223448313db222eb29b040c9e7047edcfd7c174fbcd93b1e0e147a2b4c5f329090560434bc4874d67d41651dcce1189b8b24c452a4069315a9e4166cf750c3b61a3eb306dc808da5a33e9d68cc67eb14dacacd0bea589004cbd8b58c2687b173da3260ac27f1ec9fab6560babcfd3c94815509a7e6cbabf62f6f023a8f8dd8ab44123d553c3463c8f34b3a6e9016c851ddde539a9dcd8f19d243d1efa95e199c9a17895176eae094b038dd5a56f1c74938b51b55687e46846a2423e29566a9668f27c982824ab396ef59bd051595728c7199462127940f4d183c0d91a1628abe2932288422eab645a7068b59506b2cc22cbbb24a34ec8132b6194ee0665155525a132a36eaa5f331f2a9a2845532d66089f3ca0ae8d309a12b29a5d69e883803152228074ebb447886cd3ae111191438a1a1b1694123402b438c70d0fb65c51c99e8cb2c1c33a09d25d467043831b2a245378a8611b350d37b8f04824326f39800661b4e1f74cbc0a0e09e542d2066ab4654d1d9af8ca69072e619379a459f6e84a1e1b7a8c88ecd79099023a5210f7160b90e2aa1b8331a84cdf2191a643217662a0214d2e468a627655984225689041e7509c4192195c417124109148883ce184155862058000) 0)
    (.leaf (unpackColumn 80 0xce573352b0a554b713e7bd279f1915b45e7225e49098a04e33cdad26a3d5995034c323212fb4210b4b1d4a9589e3d65230d76de05ab266cba16428a5095e4537711199a355a3a5c62adb1cf69a32b3160ce692b15263ab6a44b5883ec3f5a145636865528810bd52c2124ddd73db160d13546530481ae14a30bedabfc0d0a814c8f82df0a70ca3dc194fc57a8f011d73497299491dddc84cad20565d9d3d3239d9fa6119cd83cfcd398aae1e2184b536156f11c5036051b3c16f44a346b45d92640a7bd66810eae7a220ab37422fe21e09591f61b13af46324496d01d183dae5550fb8abdb865781922e6ca1eb69c8b76112b749a2c047591c2b6ca32b9a9289d8191553c24b63aa40aa6a2b0b31ea2862e56ad6a89e8b03c88d366606869a55034dbc2081526a10486e444632ae044551141943f51a1141f208340c4727ac110f860a65b19e673b39f33b5dab74c6734b12b2c1075363c6ab830d0d5874e6da5432417553666052e0804cb94637024c42d5c0bdd265438a5a44ca1577509993121c5147884b4150238c8a24a8b219072fd910fbf1d510e200c05831b6b2d021858c66216907ce214085003c62596870421f43ce41ef4f0c4188088a414c881094238832010410b4e205f000) 0)
    (.leaf (unpackColumn 80 0xab244c14b7ca80c113c04ebf104dda709e72c78fb21855195bcd30fdbb979892b4ca6cf00a52481b4b5b4126cccbd6565674c54cb0b268d73e46294512de4652e1e4313cb5a394910b217c149a3019370b100eb17227806f19a5880a53a8495cbd6865ce8bd429aac2ac32922b8e160ec5cc58d9481773e110151abf051ee2e5c8f919bc879b23d890e44f328f08e6baf43415441dd9d988ec69500d9d455101b54d11d9cc0d8e8e8f00ae10cd04d4b1d56e255d571611b1bbd381e846b1763a3d0ddb46691449aa4984ab34166f282b9d590b146ef3646339c9ad2b5184d301e16546abdbcc15399a2e923d74e4c8b5cd0d754322cd5a6b2c6cd0b32ba01488f0271554e04463e478aa73132b4e8a28be8dd296689ecebb7acd3486b52b9a5a308711862d523738a62bf44757082204111166ad879a116ae9dd341952ba536d0faf237d419e74e74ea33a65859a26734306b4410d5362528bce010d5ba5588b143342c0bc466313fce58cbe548a899242c1d54cc8656209bcb4ca4aa7a141934d7ccc57e84a6e11e80c8d0833351905d87010f791c310e44a443b31a955b12198e181216731572158e264ae625ac972422a46b041e5140a4196940c415e07108b0c0834b1c411f142068000) 0)) (.node 1
    (.leaf (unpackColumn 80 0x3c8953a74e70e5d313d7b12c0d2433331e710c186d5dab967bcd31af4a3ad0d734c9505fc13baccb4b0ef07666b25653bb6211e0b0b247bc7a355aba165e4101ab9a5a1275a39f92bd6c0d291a353943da95beb174da18ab0095889d9a4333e73e68738d908102a2c218da10464cd60d03c5a909480f902c6929a2bfbb1e481428fa2ca7e49b23d2110f83188f2c59cc25f812509ddb87c2286329259d2e687356c86199ccf45392c69aae06aa972b5b656ee5f6aae0d1b41002f00946a81bb6b868c42669a251c1d7562b3a060fc71841594f9a8cab54621d7023b791853636638d7eabcb8ec61c822e896c9968a8b5b0e0420022c2d61c519133232bd73d882d6e1553c0094c1c66aa54de3c395a284f904378689de469a64d3010c9999a51e4a6249071526493834d94475605dbf79115e5d61c9a1b2e930d3412e3b500990f9f7d8cf19e1ce258533a20b35d0670e5bd055422537264ebb39d0d27bb19d31432a1c69c6663182aad0cbba59a5d6a42c3aec3ce65435c6338ca49bb8e1193017e02e58849b1a1f0cc8ad588939907415b10fa551c90e06b485131a6685c219aa0212167e83b21448a21486247e038422d814641c88032419c3e6e41449e10986108346d84118802045800) 0)
    (.leaf (unpackColumn 1 0x804) 0)
    (.leaf (unpackColumn 79 0x11f3296a8a6a40cf3e9a23b7059dc0d3b199c80b484c8d3741dbe38fd75986d6390a02e2cbaef0e5fb49285413f1d02490c1aedf1586534886c18374071639cb482a0c92b191eb40a3424558c4c0a1a9131950a7d4df586a6cbe94c92169cf2d365483840df7c702252872efa3fcaca4cf37ced7bc626f553a2c4cde32c4864b985219db1b88a35eceae83e8d75a3675732919198011c0a471e30c46f38a6a966da49a7584daec8af1239b8ad0813d32e2233906841bce8ca812ce84d898a51af9b067631c5328bca9e8160d75890ed49ad76f6116358343251455caab62cdf8f028ab050b0ce22294f3e3273513159d1269d1b742499218b8495d05d90502247ea1a9c34670c32b668a9a2384864027048091a6154cf9a75488f5b232c8eac14dc8e6a6b852af4361f3940e66983b952cccc15eb88c17398c8b84635b299693ae991521557114a9311113ccb71da32519e02223909b52217d108f39ac471bcb248689ca230662116c1788a8da0c109145444625621cd6810db18885b6011e8036a009d801) 0)
    (.leaf (unpackColumn 79 0x9a46631864559af3dde11b571053ad3aca30cdf49508d36ee3bed51335995f5b72ccc22cbd48f15a9692a0ae82e4ea4924e99b9af928b487825209085963d9723966834b1a496d72d22450970e5ea091179320018b15872721974ad21316280e0b4838eb8a5c70306cd728223f2cc708237cdf3d9206f69df4b3cde174af9c4f6d919de7d05dc8070aeb01b021a9875728edc818491c24a89e4d346f5544aa26da0cf951cda961719d4ed2ad2c429d1c92330acd99d968c838d161cd88b3c3639b0cc10963768be76aac48d71d9b0939ad486c66a3581ab0b51a40aab10d289d8c8a889140b9b229b20cc2f3502e337a669e8c4d249b6427e494e61ccda62249e0273d3463429fac68a10f82486db5c44806327b08cfd2ad0c8f5972648e86c6b88e519291239437554bc5e669c2d4660cccc19648c4a51488bebc7060996b370d115af664914282d591382f18203243ebde222cef0e2201db08f3570475ec92086845c23076111600a88a6e66c909493044177c21f52b10c8418850601068036a0095001) 0)) (.node 1
    (.leaf (unpackColumn 79 0xb87a39ba0de95cf3d8211564e1c0ad39ce1b42cb67bed363e5530ab0e5997533db3150acb3b622d27e9296ab560ec249cedc250245a53480ed35060f3563c1a9b002372b18b63258d7a455675931209104e0459832d58641f9da5a521448b536584822448f10700cc599a5123f2ec015937d274db586f4e91a230de23a212fc182e19dcd2d5dbcf1aae9855d38f1a9572cb590991d1c40d0c201846ed5dce0e6d88529d00dac5a74a441bead10bd1e6512331b15f169c8c84a70138d8d440d4f9b0bd3d63abe8bdc49d568d702238da9ad74b13083598e9c04839b2ab2a09697088a87d9269d922990a541d351642015069d93d4449b26054496ecfc0a0e224b8155bc34604f2736688c3d16485a2f184807d2985ccfcc40308f335cc08ebcc00c8e5948875c9437927c8ac669523831cccb65d748c0900c88baa7e694196b789a115ad12e9148ba409137c872573241f56522375c2d22017308f9ce84731330086b362230db61162cc08a42c85909c248444fbc21c6c910d476085b0012e8037c0095801) 0)
    (.leaf (unpackColumn 1 0x808) 0)
    (.leaf (unpackColumn 79 0x19aa0dbaf054f46f3cc4008fb03612d3b5012ab9282b8d35918cb32590598c713cd226d2cbca862ba26928b0f555ca249b2d22e65cc1ab48af5728bd91963cd74c6319c6b18a6b5918d24548ed36c8a9122573c71f92587181310749216c26d1aae482b6c9a4a700fb07969223f08fa9de37c963dd686f46e86b90de5eaa6d463a8b19d980b0ccda9cae9d90484b12957254a410e251c3dcc5e76446e206c13c6dae0b1240dab4133c6e5bead3011b6021233928cb85068ca42888f0d8ea292ee1b0c8ee7cb368bd1b10510d737bb96a9ad0c5632c358840d3c662d2ab6cb2e9e8a8aa0059189a229194aa3f3506300f5c69c654ba498f410e49569c693612245b574d934760cb87868871b9e485601844810e750b4cfa529708f1b1d988ebd09648e6728f8e13436872233266a3ad3814ccacc0548c2cc7888be07ab5219672ed7915012e011432075913481cc6832539991222c23c022022f88f1178475d1d888693d023135f11624188a2ecd9109297c44075221e94d10c48e8855e010900386009d801) 0)
    (.leaf (unpackColumn 79 0x161b3317734c010f3edcca940a329ad3af0e0cf07a86ed370d6d379145599324870e84f2cb60336679692886a71b13249c399beb587683485356025c26d63b69254286ceb191033eed8245d9619d76091309187aac82587b0e16ce85214712a56814833e13a4c7003db7e8e323f4fa67ba37cda5a40c6f40e80f18de66beb28e222a19d9010f851668aea4187031682573ad71b15911c2400c694746e20322d86da2163140daad2e3c4d8c4ad0e3f7a3cd2330799acbb48cb2a8c8e8d88db8e2f9b056148b8268bd608c8bcd7175f2591ad3489aa63599b4b75d673aab650ce1e588a85b0a765ca2901b0c3735048dc44469d69b1c49a0be664944c0d6ef3a2486bb59e346117255e689999be484ccd04480f678640cfd442188f2ba8888e96219c8e43787a5ad4375581f36669142d8b8ccbf03008c1f61588b93a190999674fae91548590114559e81131ec041e324a9fa822228a2022033108f6f8c4724363886b52c230b22116a6108a22e0c109199c4465b221eb8b10d5df0854001010033a00a4001) 0)) (.node 1
    (.leaf (unpackColumn 79 0x15dd8e4c4cb68aaf3d0919c083c6ccd3a83cb4b4e2b24d36021d098062598545b35635bacb554adc220929036754e0249ca7618f9751e3488a40895af2963be8b6c45aa8b1915f4e7d4245ae99d1936911d81bc0acb658614f2f8ef5211414e62434833a9100a701d563c9c1a3f7756a5b37d7e3d1166f43c11e18de553a22cbb39259dd3cc5119c88aeaddeae621d057270bc802a11c4740ed3bb46f683a5d26dacb9a358dad243607081cad27dd2ab71233116403c5e8ca43b0018d8cb100879b0ad55132268bf10ea61cd75d9e5031add8ae75c3591a75f1c6d02ab3abd44f248aa046b2335a29335b59f3517a0d88e69c69a844990096249513a98b33a2449771c93474929c3e689f14be48422326481f2c5ee0cfc5758c8f3e271c8ed104888e396972540436fc3cfa866849c7c88ccc896288c1c7a5c8bb50c7741963b70c115d0ee4914134d491338b502d325474972230a2a922073508f9b184748050486db5c232da211643088a37b3390978204430a421db2e10d3498856c012900350008d801) 0)
    (.leaf (unpackColumn 1 0x80c) 0)
    (.leaf (unpackColumn 79 0x11f48c9e7303c50f3f50a72cf5e786d39c21d74e5008ed369508ef6847598274830c1032cbc25e88b0692a8ab9ee44a49019470f4a654b482e31dd1448d63aa4b244b5c2b1a7e6d2613245c12678d78911c955ce52425868e48520d5211a5c1690c48254b40d2700599ad31323f21294b037c08fcf386f53ec2228de24d905f3738619dcd0268f0c8cae81311e39dd15730eb4540911c4445aec6146f3dd2e2e6d870428a8dadb5aa9b8782ad1a93494f4a3352ba6201c8cae6950f4d8b40505a9b07c4441e048bc5530280d76c378359ad94461153583e9689f647aab84245b3908a92aacedd4a2998ceb0b3514423c5a69f06bc04987d8c649691a8f02aa24beeee99346850614e68a2cba24865e8024803b1d340cfd08b448f572e388e8b1c9c8e3c4171e2a436329c70e6685057a9ccce13aa48c3676588bb76f96f1965aac3915671979147f3c01136706fb2325352b52224c7cf22152e08fb688475d7e9086d0d623164c11728308a345c2109a41044671821f56810ca2b0853a0127003900089801) 0)
    (.leaf (unpackColumn 79 0xa9b06510e09b70f3d8cf85aa0cc2ed3813ea2524d69ed363040172d26598b6206ce32d2cb59a3064c292b19896c4fa49068e230527c6b487c226512a0d63d2b7acc17c4b182631ca12a45851c2903e9125a5540f36058741d9c2445215464f6e1e482a2741727007469b9c4a3fcb8f38f37d582d0126f45a83ee8de073271fbd2d199d9d26e90db76ae8b5c54f8c465738ea288eed1c1e9489d1e46f2d30c786d8b1ca834da804451ea352ad07c34adf423348293b0688c9335aa88d8ac2efac1b0be7905e828bd98c9d38d745a11401ad0a8f458358734c61e1d12ab2edaf41d08a950779074229aa083633509555f5869e4080c49b246624974e2a6701a2474ea21b346f43e4686891a024487407904824934838cfbf6f608f06d47c8ea158f88e41cf6168b43651ed426668b441740ccc116f48c2e4d9c8be3d72c11960ad591157894d1141cae8113680ca363248ea32222ba25922100a88f412447348a6086c9742315461164aa88aba658109aee444555621d8af10c0830857001130035e0088001) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 1 0x80f) 0)
    (.leaf (unpackColumn 10 0x3600d6448100122002090d803810011bac0601014002089d201f5805) 0)
    (.leaf (unpackColumn 1 0x811) 0)
    (.leaf (unpackColumn 75 0xb0c762b2e428b4fac7cf06d25d673bd535b1baeb3729842e9724cb4d59e16a92e5d92360e502944f29c94b918542c9d643a673e04648e2985d3955233f167879c5a908888388a35b4a78921aace6a61c297109683837f6692815e2658e6ff236044f82476c4f4632524f2a280551dcb57759862251d1d2b0912b9a4733ac686a6e2aaa0c28dbb733ac9b0a8f3c9ab56ad9f3546900f0ecc6cce30401cd94520d498b98468986492a069af76c5412e30d5492d04f6c12ccc721d10e8aedb68510d502051ae1a917807928033c1927bb1853386c2961b704a8d20c572491981060915c6c284aa91408e5e623e09889ed9004ebf00272051af54cdc1aeb48d3fbeec8cae8226324912e40aa822c9418952b6c4a559624c436b444911b12318b8906003cc80ec86c46bf018a405a10153738892c022580726018f805) 0)) (.node 1
    (.leaf (unpackColumn 75 0xc61621e3e005b4f3d61bbac89967422c454b27ab362a69158ca4c48d74695492d3debd34e5248ca041c90f3d7308119642a9b1eeda48f7d7db08e9230964c131c5954f425388f16d63c55218f8d2009c2aba72dd382a053628185e3d326ff3afbe4fa94a264f590f744f2a0b8559458576198b6b9691d4f4666f45472d23d0a26e092d6094db89217c9b608a349a937e70fc846884ca0246ce62c86e8d9215fa098ba0454985d1106f9afbb63612e7056e92d0e88292c94ee696a88ac0a07efcd53546bae1a970dc0928668509275534532d9e296ebb4860d224a65c91e4b924912cba28709714045c5623f89a89e11a04eb26c27333faf30cd8e9cd48d37961c8c9a542631af12edd35822c69a09538884a4d0824dc2898449a5f1236280907c03d800ea24c46df018ec059d0150d9089c20221007ba01af805) 0)
    (.leaf (unpackColumn 75 0x1ebd619bc9b4b4f373db385b4567126ed2ea3b4b368356e492a4c7743226a092cea3255ce550878509c9a071b9874716424c4251b048e80f9e8555234852d221c55e769423881f0b448d1218ac91c89c26c66553382cc71e2815f0c0486ff1473a4fad69344f4ea6044f0343915d90a5769548924c91d378ae5b14472f09cf1e6e24221c3cdbd205b09b0a113c9aa35e557264689d1a3366ce3a252f8d942cf0098df18f89869a2d1e9af3a96312eb522112dbb7e712ca60348f808ae9920160d5534d6559a96179c928147c692740f4534d80294d9e259cd2118ea491887d20915738286f0a1406675723eda289e8c704eae02272a84be88cd8a18688d1e7f8c8ccc8026329a12ef285022d4cb095a7704a667424c00c72449ae21225e88904e03c200ebd5046e5018cc05a00157330890e0236007cc0183805) 0)
    (.leaf (unpackColumn 1 0x815) 0)
    (.leaf (unpackColumn 75 0x3165729c2ed6b4f1d55a4bbcc9673a9906aaf3eb340377b88524cd8e53990292c6392e90e559d2fc49c98a3001aad7d64437b09c1c48f6d3c8a00523652a4b51c5500a01a388d4629586d218f116ee1c2b1a8e0d3831ec1d28162d8fa46ff3d1624f9300124f5808284f2e918b1cd0b5762416155411d699b214d6472b2358cc6e03263598db849ecc9b111d289a824c67094468997d2c86cc242042cd908476498a0cf5498329538c1af1d8f112ec442812dae5c692c74d250ad68af4cb9b10d53d8f8719a9d3999128befd8927390853414829520bbc58d20e0e0491a4aa0091262c284731140defcf23edc809e1e184e9e38271eb07464cddebb748d42a6948cd0c226243912ebe88e22d08b095c2f84a316224db6b40449c631231f0890ce03c180e853446bc0191c05ad0144b48896c0216007b00181005) 0)) (.node 1
    (.leaf (unpackColumn 75 0x4e2a35686587b4fd2971833f956765727338544b348e823402a4c305abcea492d1356ea8e55abc2101c95986028a719643284f890548ef82a81831235dca0811c5cc0e311389587b58119218d015e21c2c0dec273833c0dc2800c206426fcb01004f9c9b844f6146064f006468a0ad35777858b47a91d52378865d4734d860a46e0511c504dbaf32fc9b39ba389aa8534f65846919734346cf0080da0d966469498e3d728981c3004f9af151f612e692d912d088ef92c369b455128ada5c4814d5544d4219a9ad88a1280f2a09274a00530ca6296998d534d234450891d7b2409131562865e6141aabb823f94809e91504ee9ba2713a17124cdaa4e388d0528f88ca68a260f5a12f9234022c5348952db04a113c24c9843444af4b1228478906003ea80e44dc46e50189005a2014bd2089ac022a0079a01a9005) 0)
    (.leaf (unpackColumn 1 0x818) 0)
    (.leaf (unpackColumn 10 0x3600d646c100134002099d805c10012dac0a81026002092d20435809) 0)
    (.leaf (unpackColumn 1 0x81a) 0)) (.node 1
    (.leaf (unpackColumn 75 0xa535835d99bb4f0716444852167685f88e57c4b369062a363a4c6906f080a92dee34708e565779ac1c99d69b11b44964225f1d91448f6cfb8884523023e8f61c54900d8b3899d4108459218f018069c282608ca382cb002280d1386026febdb784f9a3a9e4f4861764f271bb68b4085762c6de72391d63482219f4733349fb26e15670cccdbe565789b0950589a9570be84b468634abb46cc03a0d28d921926898997e609811b89e79afb6d3092e7522892db0ec712c69448cc568adf859490d536b28249a9b6f8412886cf01279e94535f72297582c970d22a32489188bc8c9117ca28454c140fee2a23f30d09e4d604ea7b827036a4464cda971548d5406ac8c9d8226168212e36bc822c91d09598884a37a824c5bcb6449939122f510909603d800e2fb046a20184c05b80158db88976020e0072c01a6005) 0)
    (.leaf (unpackColumn 75 0x6b62a5f609c334f225aa90120567303d4f3b74ab370e9c0f9424c0ce8822aa92cdb0125ce50a0a6111c9682ca279c4d644b187841d48f855253c512330643a59c514e1805389695b3d49521e4d05139c27d62ead383730c92817712a826fcf52644f9e42924f44adb84f31a1997d6505763e11e74c51d63b19365d472f809d586e1836be64dbe88cd09b1bc5889ad724d35e4468ea44c0c6cc3c328a4d9682d4c98b62a1c985ab091e9af6bb2912e0ca5592d8a9ac92c2c81305968af430325cd5283d0249a97f8e99289e28192712185336ca29573d2a4cd23fc9589198a0e891085a28411c1405e9ab23e8a289e2f4c4ea848273446acb4cda563548d0a4aa08ca4d826110a12e34fe222c94b095b2104a04c224e5aec44481d412300b8906e03c280ebd24469201888058a015aed889920207807b001ad805) 0)
    (.leaf (unpackColumn 75 0x8ce40dfbd6dfb4f7a6f5c4866d67170c6c08668b371d33d04224c7302fde7692ef37be9ce5306ad1f9c932675551839646c5cb40ad48e5979f3815235cd44ee9c54d3e7a13891aa23517d21bed40af9c2d0ad395383473d028008cd3106fe1b2b04f9fdfca4f5595204f040c6d80a3f5763a9337e1d1d30b22c0c44726eb2e1c6e29883560db83081c9b0f0ce09abba38d5174681d9497e6cdcdfc6c4d94d60909883aa68985eb6da69afcd00692e7633592d6922f92ccaa55928a8acc099f4cd512354931a9b6bed928a01af12764fc532a082964da897cd21a073091b38704912774285862140b4e5323eba109e27744ed1262700bb5adccd8854008d08197c8ca8ce26035c12e0b02122cde089530084a41a624f0325a449f9f1223c6890d003cd80e713846930199c05ab01418188966022d8077401ad805) 0)
    (.leaf (unpackColumn 1 0x81e) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 75 0x1c0801c7a351b4fc218d280235673f3f5303b7ab36d25d8e07a4cb99afd20892f6543d24e51bd26441c9a6826e863216431cb8839448f0b01584f92306bb0031c566e4817388804bf70f9219616b6e9c2bc09d8f382bf4b2281b138a546fe5c1be4fb0374a4f6531424f0b2c61829b857654197d50d1d08492c0b647246c2e946e014ab504dbe643909b482ea09aad812e21846940be55a6ccca6a094d92b373898a40634985aba2191af7ab3392ecb32a12dcd8ec12c76e94687e8ac6a22128d536243841a90c7e29286e6b612784f0532f6229560a4750d21e0f80918b335491609c2854a81400365123eb7289e99a04e90842716bd8808cdc290ec8d3b7e148cc7ae2619e712f7c2c922d88e89540244a0bd424d043aa4495b912250b090d003e880ed56446dc0191005df014575889c002110077e018c005) 0)
    (.leaf (unpackColumn 75 0x23a5b69acfb0b4fa8589ce6b8d6741589ae386eb3458995300a4ca2f8bd93e92f0a4bcbce557886029c90ce709fa2716468cd918d848f5f0497cad230acb21c1c59149086389ab3506cd5219bd409d1c25531c9a38320d00281675a16a6fc90d544f9863064f5d82864f03337db068957631d019ce11d0dd8193c54728e203646e0564561cdb9046f49b4a04e09a95a18111c46978194d26ccf056cd0d9080570988978009853bb3141af06ecf12e32f0892d249c812c38e159a408ad6be9f80d56a6d35f1a9441289283ec16127878853522429649ac57cd2452af891d4206c912814284c581417ca6c23f76a89ec9204e94d027201e9b08cd9a4ce48d4d35888cb3c426045f12e6adc722ce9b095d8b84a556024d205be44a394122df18909203d780ec29446a10183405df014221089d802008078601a4805) 0)
    (.leaf (unpackColumn 1 0x821) 0)
    (.leaf (unpackColumn 10 0x3600d64901001460020a2d808010013fac0f01038002096d2053580d) 0)) (.node 1
    (.leaf (unpackColumn 1 0x823) 0)
    (.leaf (unpackColumn 75 0xd0ef3c85378cb4fa0397a54a71673b2b7ad8e1eb36b1a7c8ed24c33951205c92d500cb40e54754c139c9602035d7631644ec61c88048ec110a8d2d233b4b3101c559b21e1388c1bbdc90d2190643299c26f125be3839b342280b0866446fcd3b044fad954c4f4789524f26c55391354576a320abd491d457fa19264738a9460e6e1b07a4c4dbc687289b33d6d89ab53b0591446935b043e6cce915564d920cfb098c250249832509321af5ea5092e4612512d5090912c5090207a08af380c0a4d569d03609a9d494a928b56ef9276728534d402950158e7cd258293891e91280913aa22842551417c0e423e3c189e03044e8bd6272f9fcf18cdadbe788d1918b88ca4482621c812f1ef1e22ced0095c1144a544024f522c0448a071232aa8902a03ea80eb39046e20199c05840140a58893e02310075c019f805) 0)
    (.leaf (unpackColumn 75 0xa123dd94461b4f959cdd13c71670c269666380b362bd375aba4c90df1d4a492cbe61230e56ca03e79c95faec5082b964666411ab848f91dc0cab12366ae55f9c5b6b4d993883cac35909219534fc99c25a052ba383359e0280bb22a0c6fd7b23a4fa7d50c4f6f29664f36635d3e7215779ca6228dd1d13aa4273f4721e58cac6e342d3b78db8a04e09b1c25709a91be676174687f4616c6ce405b374d9562c28989630b89869886a01af6a4e312e4c24e12d1391112c7c86394d48ac2e1ba44d536c644b1a944de09287ced7927aea8536cd02966cace70d23a725091b4ba64912532285b4c140b6d6523f21909e3f404e8b942706e5c80ccde409508d530ec88cb53e261eb612f2a6c322d58d89564784a60a824d72c68448ce1122c450902403eb00e158c46c3018b405be01542f8896c021d0074201b4805) 0)
    (.leaf (unpackColumn 1 0x826) 0)) (.node 1
    (.leaf (unpackColumn 10 0x3600d64a41001500020a7d8094100145ac108103a002099d205f5810) 0)
    (.leaf (unpackColumn 1 0x828) 0)
    (.leaf (unpackColumn 10 0x3600d64ac1001540020a9d809c100149ac118103e00209bd20675812) 0)
    (.leaf (unpackColumn 1 0x82a) 0)) (.node 1
    (.leaf (unpackColumn 66 0xad5a438351967b18699c6a49c729940c3126ae300d79ccd870b3f396d50a329471ae329376adad135240f659de1c74001cea38c4ebea28b9cc05288f008d3470ec3a2850a0e3ca505ebc180f4d9627ed140be77885e80382f280ed19caa3b4e39a0c37512c553c6e5dd1664e2bbd064de96316d5e80b59b050b1368725cb2666cec3264c508b13c04586604d097932a2b9b4415a4668acd49d604356030d425452d202527408a8be5853d404c7412e3b0fc9214c628e9dd144fc10b204055189f2a078401d8c07242c7e46c36a1341218994e0605017d2904b3602a580a010270e1892c20460010220367809) 0)
    (.leaf (unpackColumn 66 0x1f2eec0822967971255b0d49d09b010af126cf5a1b11cca538089396e9f992953575b292b423a4f79244b9484e1c7a39e82838d9d39128a7d71e28880d4ab670e0540250892fd4504a181811c28227e78b0be5a045e8a0c2f12873a47023b72ca43d374c80d5846e7638a84e09d2ba4df2b816d18e8b589616d9368989c62668de1426418f0b15a8058300aa497946e2b958615ba4d0ac2a2183435635936254855df2523b20a8aa7853ab04d94129abda892126628e1c01441410c104068c89f5807a081d0807341d3046da451351dd0991c063601784884b0202b6c0a1902680b892ca0444010560368009) 0)
    (.leaf (unpackColumn 66 0x5e8c74c3db167e934fe3c949cea71d755126bcbee5f9cc311f1ac396472a029595da22937550597ad24338930a9c70af615438c489e628bae6e428924daf1c70cfa44050aadc24506ca8181443ec27e2ae8be08f85ee1902f253eb6f0b23b970adea3744d518b66e4fc2604e0ad4284df63b16c8580b5bc61fb33693d1ab266234e42645180b1baf05805544c97ad002b80d515a31b8ac66d218f3570b145254df30c2537580a81a30538804cf012cfaa7c922f2828c3841444010e404170589f96079281d600725023646c2e01348e2899aa06048177e784b1302a280a4b026617892300466810540341809) 0)
    (.leaf (unpackColumn 1 0x82e) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 66 0x42c0eab96d67c3751f2a049d3288c2a9526e4cd1909cc8a98b3e397941812943812929359c829b4924280085c1c7cb0c9c938c04a1c28b5535b289183ca3e70f3867250b166565041ba1811ee3427f7a50becab05e944c2f17931c05a23b6f8ec3a374551af426e75e34a4e3119be4dc76a16c7ef8b584650cb368dc6b52664253d264b988b13c8c5822209097b0ba2ba58815aa5d0ac382100e357a064b2553ecd4252fd00a8ca6853a204d5412990efc9268c828cc88144f010df04109389f32079e81d640700818846c2011349e90992406238177a484b1502adc0a1f0275b58921a0470810bc0352009) 0)
    (.leaf (unpackColumn 66 0x8db03eb28967de4b25bd849d826b402fd26c52b5d41cc6132b993963eece294bd6c12936c43162212415b18f11c746271ad38ca516928b91a53288b53599870e3c6be50a1cf62506e501811623a27f4600beab805ee47e2f0dcac90e8a3b2e0084f374368094c6e4310d24e118b4e4ddc5416d5200b5b654963368632122675d1672640a60b14ac4584bd61097cc242bb06015b7030ac977e4e5356d14682559eae425308c8a8b7a853c704cac12cb3e349250c228d36b1440c10b304066489f58078d81d6807303c4246de3c13469a8997c060a81788f04b0602b440a16026785092d4047281080036b809) 0)
    (.leaf (unpackColumn 1 0x831) 0)
    (.leaf (unpackColumn 10 0x3600d64d01001660020b2d80c010015fac17010580020a4d208b5816) 0)) (.node 1
    (.leaf (unpackColumn 1 0x833) 0)
    (.leaf (unpackColumn 66 0x54e797b0f567ec8f3353049c47330b03126b8306689cc1ad4dab3976b29c294c5fcf29365d833271245ace1451c758f211c38d9cfc128ba738d28876db62670c44d6a50988f82505891181001c427f1740be9e945ec0842f2002a935723ba8b1334374a805a0c6e74a3c64e28d0c44dca1816d7d20b51b36191369362cd266c63602658a80b1b3985858201497a1742b821015a5900ac39ab35b356c8534254305882535b00a87b1c53bb04d1812da80e892098828da621452c10a30414f409f96079801d54071fd54646c8021345928995206348176f144b3b02b6c0a1102621809266044b010360363009) 0)
    (.leaf (unpackColumn 66 0xd809464334967aa8c060c449cae0d2915526c88e8cd9cc3f02fb4397b093c295513a02933edead9312418c15851c79b1c6cc38c0891f28a7760f2899509e9670c1859650b49198506807180ba59427f7e48beb37c5ed82e2f2d9dac26723b29ace8e3742aa57966e49618c4e05cc904dea1316d45d8b5429c2b8369663c9267392cb26468c8b1bb005815b94c97b64a2b851d15aad00ac0a159da357972bb2542113c25325e8a870f0538604c9412d6b248922d3e28c5b01442010da0417dc89fd8079701d020702e22046c7a6134bed899b2062d01779b04b1902a8c0a59026611092a2045d01018034a809) 0)
    (.leaf (unpackColumn 1 0x836) 0)) (.node 1
    (.leaf (unpackColumn 10 0x3600d64e41001700020b7d80d4100165ac188105a0020a9d209f5819) 0)
    (.leaf (unpackColumn 1 0x838) 0)
    (.leaf (unpackColumn 10 0x3600d64ec1001740020b9d80dc100169ac198105e0020abd20a7581b) 0)
    (.leaf (unpackColumn 1 0x83a) 0)) (.node 1
    (.leaf (unpackColumn 66 0x3a8b0133589678fc9735ea49d48fa3995926b33a0e31cc630225e3971926c29506ca0292c016c96bd242e3e4431c7231171b38c3a92d28b62f592891c7176070d19a70508d000650683618085f8a27e8810be1d4c5ee9422f108dbd620a3b8fb1137374df5a03a6e5384264e04d9384dd85016ce260b545a68ca36969a302671eedb26512e8b16b0c58593f2897c8462b8e3115ade88acab6356c356211a825566f662522c58a8425853de04cc4129d1700922f6228cc171452c109204154a89fa607ae01dc2070ccac446e4e81340d009980062e81746684b2c02b1c0a390279d2892ae045f010180375009) 0)
    (.leaf (unpackColumn 66 0xaa843533d0d679d820455949c776500e692689c0c351cc35aa288396aa06529428b53292fdfd1447524451ca6a9c75291e6838d0872528b451a328936fc07c70c4b646509c07ba5041dd1808109c27e8438bec6f85e934a2f1c0f2aac2a3b14309a8374d5e35706e4b1b984e20c6924df4c816c3ae0b53d5134c3683954a266516bf264a148b18b5c5838105c97b3a22b9c3215b7a68ac84af0b735618dcc255195b125318f8a86ab453d504d34129064f492556e28c1d41456410e50409d209f28079f81da20722e68c46f255134998899040603817c8184b2f02a200a5402642f0927a0458010d80349009) 0)
    (.leaf (unpackColumn 66 0x5ebd09cae8967cf149c68349db1c1327a5269f244c01ccc0cc34c397050c2294921c629371a65695d240b050eb9c7865da2238c2222b28ae8d37288ccb4e8270c9436a508ce26c506c09180d31de27fa310be24b45e9e062f0e972ec2da3b0af590237438ab47e6e44b8d64e0c13b24df4c316cf5c8b5548b1943682879e267a2e312647280b178bc581c234497b0a22ba36815ad9d0ac96f074935628d2725521f9f2528130a8792c539b04c8012a13c7c92669228d4321440410af04155189f28079501d1e0726192046c4941341cf099520616817c76c4b3102a940a3e026f820921404478107e0367009) 0)
    (.leaf (unpackColumn 1 0x83e) 0)))) (.node 16 (.node 4 (.node 1
    (.leaf (unpackColumn 65 0x3520d8a639359fa4f3b217d27201faa1bc49bb2bb6a87324abd46ce5e52914a517432ca4dd419cc5c49056ee28e71dcd96f88e31472b0a2ad2238a221ab22c9c3bb3f21421eac194163046009a7109fa98e2f8e9517ad428bc8005129b88ee72f1c78dd27101281b963a811385c9d3937c4f05b17ba2d57c7d114da21680099d008f0990eb22c551c160a231725f21a0ae2f1c56d2442b1aebaa40d5ecb66895062ae09490462a08a114f44130c04a834862480160a3a98451530428c100dd827da01e84076a81ca134911b79784d30a2265e0180ce84b2402ac80a6b026875092d20465810380352009) 0)
    (.leaf (unpackColumn 49 0x6203600c893e8001200e74904d921cd496ca14c8006f94b4f14652582324b63055ce4572990a3894630a311b031599b1890ca4628686c8c2929c608b080a218bf240faf83d360f29026e90dddfb6d49d07004c9c89902e28e516e901b3506b6f48b26820c8b371585917062fa70afa20b9e82d1e0b126cb04ad6031540830a98c0a140274a50523a04760112403ede789b4c0698019c805aa812) 0)
    (.leaf (unpackColumn 10 0x3600d650c1001840020c1d810010017fac1f010780020afd20b7581f) 0)
    (.leaf (unpackColumn 1 0x842) 0)) (.node 1
    (.leaf (unpackColumn 50 0x35800001da4f4e01f0039c58061b6736bdec8531f986c52c712194b128c9106804339195caf28e4469d28d8010c59f08622c7394a1b46830a0831827820054a2fcd03ece0f5703cc202adb3764af15274024362723ea8b892045b8b06d201a8a00a49a10b42cf0031648018b7060a080af1e0bb502d780b01b0b44adc43154e130a9340a2b827cf80525704648116503f56509b3e06918191c05b4012) 0)
    (.leaf (unpackColumn 49 0xd802a80d093e5009e00e701615ca1cdd8f0d14c34b3094b24e46502ba3242276120e4693e78a3c23e58a3523e3153e51888cfe62860270c2d7a460cb0807f28bf4e0fae83d640f2bb08250dda179289d262e0c9cc8242e158716f981b6606a6c6ae2683340b31f58591e060e070af060b8d82dbe0b06d8284ac2c615471a0a9480a1c827a730523104660110a03f04e89b1c06910193005a1012) 0)
    (.leaf (unpackColumn 1 0x845) 0)
    (.leaf (unpackColumn 10 0x3600d652010018e0020c6d8110100187ac210107e0020b4d20cb5824) 0)) (.node 1
    (.leaf (unpackColumn 1 0x847) 0)
    (.leaf (unpackColumn 50 0x2b809c01224fcc02d0039c05f1394737626bc5307c7c652ee9e1940ed0c9b015f653905719328f9670528c32b8c5be4c621fc7a4a1bd1430b598182482059d42fd103e220f4e83cccfafca377053412742319b2720448b83f0c5b9306d641a90bc989a62862cc0471658018e10600c40afbe0b8782dd20b1b1c344aced81552740a9420a1b0270254525404780116903f7c909b240686819740589812) 0)
    (.leaf (unpackColumn 50 0x12803e03624fc00318039d4d7a208734d14a05316293052d7ba194e5a8c98db178a3909c10a28f3df2d28cdd50c5a67c62320470a1a3d6309a06182e42057be2fd803e220f4203c44be204376e8a682758873c272d620b8cc685be006d701a881e2c9a64422cea2e164c818ac06081a8af180ba182d600b34521c4adf0a1545d70a9d80a2582714dc5267046e8114c03f12489b0606b601942058a812) 0)
    (.leaf (unpackColumn 1 0x84a) 0)) (.node 1
    (.leaf (unpackColumn 10 0x3600d65341001980020cbd812410018dac22810820020b9d20df5829) 0)
    (.leaf (unpackColumn 1 0x84c) 0)
    (.leaf (unpackColumn 10 0x3600d653c10019c0020cdd812c100191ac23810860020bbd20e7582b) 0)
    (.leaf (unpackColumn 1 0x84e) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 80 0xaef6634972df9b1d4a67b8034eaa8874db2689ca2dd2858d838596e2689744b54a5b8323cccd2551c261a00f797819b236695346947a5ac7555c48693198995cc5ca8556e246a371315a739cfbc7a0e6eaf4d3288e78d84fce14a176b68b30aac4499a8b688fa9b1d364925d0f0eadf7881eb8aed0a4301a655cd4ad05632058228958048a3f968286267efd941ceea2abebba56d5071d5edb9b7d34906af136c6cba320c74efc3b10a608c0847355774d88da37721de0cee6185c90706882ce2c07172649f38cdde8ece4616a56d2ce61702a62b50b3aa4e60965907687533e4cfd23266749aae347b42c66540926a402e2b11775785bc555860a815f10279597c42e01fc848ab87a9848464055b047e42216aaacba6e0245962bb27560a23b556efc0654550d392b571b6531e13012731aa80050d1f9d2953bf85a21cc44ce9625126d12ca3b6c5aa8235923b8e0143fd0a8d0210f38ebf544d27936171108aaf486e54416e3c24c0a229fa0ede27548793257b1aba1d5495b6346873586ac26d8a86c6c33c570325d535a495d1c71f2990210cbd2c8602aa49a7221706296990c894b034196fbb42a4159017090a4e96dcf8542751e04c5588a92916d6544e84450549311210046e25631eea0ca8e6397cbd8d7320dc5754653182f0077c62ea632144c54bd38a7e4412b4db36062061bae3cc39549353986d64111830b5d7d8208b11572060df2920564d08202d8e880) 0)
    (.leaf (unpackColumn 80 0x84719901a69eec7513cc2dba10eba682de75d57167ad405adbcd69136691a6e6b4cd22e84850683b4b42231cb51a5651e6d4a1d182b262ba0ba538e5715e44cd236f6b34b1a3a9d452e43d615a352890140b46b15c87c09b138588488aab61eaea68600c39af4f52c2b9a174ea43160be0f880354814a34000fe8abf2acb446008f90984a25c23da8164c58e8f0fd36d6d3a17579ddd54b262cc71b19d52a58af6762759cd729249ca66ae159112aaa9156f09129b2091b2d1d74b8e46b661dfc2c020a669a21be0f29f2b3796d9a65b615940ce09d07462024353d8d1837907923ea6abcfbfb4fd722e435c720568b4f8e73917a2c47502e14a60eb2b73927b3d91d553c7c816ea30aa5056966caa28a3a5d078689ef5fc84cd308d48001a5687eee3660d5214575168b44690a48252511196890c1a1279403d3407672e509d0fca5000499ecca334733ac03632e670c0e8cc5d9553663021cd1d0d118da580d432e5d2a20660a9a3038cbe2b06a9cc42ce2c101a65401e60e4ca66b23ca19324dd3996884a1b82d28c8989c13019065b0490fc620210e6e8c5c131aac348218248392179721921490a83c6624c4b80422c242641ca602041ae2192414a101084e7083a6744144062049000) 0)
    (.leaf (unpackColumn 80 0x52b690b18b04324713d988676524092f1e71a56ae362a98a7bcd02bd5658512d34c18a453c26f2eb4b4084f3b36e1654dcebc1a836b24a624e0274ad65de402c43549d322da3bc4d7b59c5215a33cac9323034b15b65951285f588ba0119eb6dd16860ce89511102c2ad923a2a69d60de072b0204815550a552cdabf2d8db96c48fa08f1082523d045732fc48f251922228bb8eb5dddba19d28c95099d6b1abce0881819cca5e68c5126ae30a474a541656e2520f0b551b20ae5c5e446a157cd556608266920585a710e2b3cf754bd66d559056672b0e4622aed49b15185758d2cda30abd0e5d20e3a2ea2f45037e8b509ea4c87a2c204476460245b2ba1993bbd509555d366096576aa5e0a7d5e0a281b4a93e8489f15cb43cd30b44b909a5ba8545a68a152451d99c164467ee257b651119875329a11c420883413abc64f010fb1282a199e175013433b8b3c42867121f5e79f92536269dc04e90d26b4d9acd4336a6d3886631e56b2ccbb6a35225e42c9db4db26551b91f64ca37300479932e9d0dc3484b663c29cc8de797ca190d8a8a10f6628c90e5c9863231b713852183291a21705f092142ed159a624b0a7c42061c9a41dd8a7641a7aa404150cc108b48083c7ac4166be205f800) 0)
    (.leaf (unpackColumn 80 0x642862502d8d21b113e608626572b344de73e6c22d117dae13cd20ff42a3944b34c0185b10c5861b4b0ab9ec760cd65541ebf2b038b26433336249cb329e420c00e405538da38214f533c821da31b42850ccceb1453a8409bd2588bd7276a0cb5d6877a821434042c2515704990bd60a0035131f480bcf97329e1abfcc4a233948f9d841564623d4abc03b828f0c49569420020a5dda071114a861299d37236a0ad54299cd58109bcf34ae364948bd0b956f66309a19d1b5f387a84846b1e26cb878bbc66980315d9ae9ab3a46d8984ee5590468c1b094623e94d5629183a14ae8b500abdc542853022eb7232412a8b65e6d25f422c3239bc1c629ab2b98a70b4134d5509724aac65aaa52a53d5d4a280ed49591289dcbf0ef0d369d274b1a522cf05c4af95241838681a446c4a13a199116b472019a149a9aa33401679fd0710fbd3345f19e061525233b9c76788670d09988edd1537170193d310d296590eaa4333db63466634325e8ccbeca981cd442cce3c526656346acf8ca1a7a59f1936472e548a84826c7550c8e6566749904edf010fac56310e864ed5a31ada465218c5f152167184a2145aa574a6254cc844201056441df1b744183243841506a1080528831640411f122069000) 0)) (.node 1
    (.leaf (unpackColumn 80 0xab244c14b7ca80c113c04ebf104dda709e72c78fb21855195bcd30fdbb979892b4ca6cf00a52481b4b5b4126cccbd6565674c54cb0b268d73e46294512de4652e1e4313cb5a394910b217c149a3019370b100eb17227806f19a5880a53a8495cbd6865ce8bd429aac2ac32922b8e160ec5cc58d9481773e110151abf051ee2e5c8f919bc879b23d890e44f328f08e6baf43415441dd9d988ec69500d9d455101b54d11d9cc0d8e8e8f00ae10cd04d4b1d56e255d571611b1bbd381e846b1763a3d0ddb46691449aa4984ab34166f282b9d590b146ef3646339c9ad2b5184d301e16546abdbcc15399a2e923d74e4c8b5cd0d754322cd5a6b2c6cd0b32ba01488f0271554e04463e478aa73132b4e8a28be8dd296689ecebb7acd3486b52b9a5a308711862d523738a62bf44757082204111166ad879a116ae9dd341952ba536d0faf237d419e74e74ea33a65859a26734306b4410d5362528bce010d5ba5588b143342c0bc466313fce58cbe548a899242c1d54cc8656209bcb4ca4aa7a141934d7ccc57e84a6e11e80c8d0833351905d87010f791c310e44a443b31a955b12198e181216731572158e264ae625ac972422a46b041e5140a4196940c415e07108b0c0834b1c411f142068000) 0)
    (.leaf (unpackColumn 1 0x803) 0)
    (.leaf (unpackColumn 79 0x9c1c0444f1216ef3e909c8643e078d3a23e9a2a64a1ed366354545a5f5988c8cd9f9d4acb0215c35b492970916981a49acd66c0d53cb348b31d85aa69d63dbcacd3af56b1b3a0d2c53a45b1117e140910bbf9946967586d64d3554921193f4a285482787987a701eb22ab0b23f6d4e5dc37c559db5a6f53e48a38de4dbd391afd9419dc996bf31cbaae995d8a261e55739da648c351c5d5aca82e46eda1a5126daf92280cdac79f265518ead3660268f0a33843d4ecc28c91bc5350d8b90ae281b025b1a95008be60a3250d73928e0c1adc4f6e45358a82e2539142ab18441aa488a9dbc6c5a3a29ce2ca28351898aeb469db8e26499ac850494c4852d30224bf3e0203461873d52689bd1464855a5544814006fa0cfdf8cf48f5a54208ecda4708e27595e740437490ba22668f398f20cce393508c074ed88beac09ea1963add81151061d1142b31e1138a5a9b63252a04122344c5922185b08fb53c47311f5486b6d4232b83116fcf08a5d7df909730044117021e74710c90888562012a00326008f801) 0)
    (.leaf (unpackColumn 79 0x170586a29159b38f3df6845728d65cd3a30385a11554ed373b9c40dfcc598b95d14e023acbd9807a78e928b9e6b5622496c0b5e0cf495b482e1c54d91a563d476d2612c6b18438a30dca45149c286ba910d5f5f0af4a5876e345817d210b1e05b4148261bb3127024801d79fa3f6d22a2c37d4f2db006f63c335a0de1e78a6dad234d9db5ae15841acae9ae92ed74c25732362c42491c4d528920346e29d4f126da0bf26d8dae20d0eeb7aaad1a832aea2233d8d67af428caebad624d899be96b9b0265e42d2a8bd0405094d733cfa511ad9f05dce3582228a3152daab7e40b013e8a9369c8a45a2982d1aa435146dbc8069e5ce1849abdea44958af8d353224a03879434710f9b2a688dc49c4873b916482c0f6af0cfe747688f10c8988ebd5ce48e5186e0e294368d7d81e66a6130704cc897f188c3fd0708b8aa4a1919631af391546d49114d89351138b5d2c8324ec4b9222f629c220b1d88f50ac47307d5086c59e23220e1162c408ad91f090998d844052621f31e10d04e0856601018037a00a1801) 0)) (.node 1
    (.leaf (unpackColumn 79 0x9a46631864559af3dde11b571053ad3aca30cdf49508d36ee3bed51335995f5b72ccc22cbd48f15a9692a0ae82e4ea4924e99b9af928b487825209085963d9723966834b1a496d72d22450970e5ea091179320018b15872721974ad21316280e0b4838eb8a5c70306cd728223f2cc708237cdf3d9206f69df4b3cde174af9c4f6d919de7d05dc8070aeb01b021a9875728edc818491c24a89e4d346f5544aa26da0cf951cda961719d4ed2ad2c429d1c92330acd99d968c838d161cd88b3c3639b0cc10963768be76aac48d71d9b0939ad486c66a3581ab0b51a40aab10d289d8c8a889140b9b229b20cc2f3502e337a669e8c4d249b6427e494e61ccda62249e0273d3463429fac68a10f82486db5c44806327b08cfd2ad0c8f5972648e86c6b88e519291239437554bc5e669c2d4660cccc19648c4a51488bebc7060996b370d115af664914282d591382f18203243ebde222cef0e2201db08f3570475ec92086845c23076111600a88a6e66c909493044177c21f52b10c8418850601068036a0095001) 0)
    (.leaf (unpackColumn 1 0x807) 0)
    (.leaf (unpackColumn 79 0xacf11043c8a8c2f3efbcacb6ba5b2d3a94e726eba70ad35d1f62d8ae9598d28d0018162cb449852d909297d62d0ea249971908fd0560b481f3565e602563c609a6951b8b19eb26a191a457e76e1e2c91244ad4a006158600860359d2127af1830848322bd664702e94ac82523f5052a2437c4cd19486f45291650de553b52fd0861d9dad2d628b93aae831c3a96deb5726cfd089951c378b5e8a946f2c92a806da7526548dab319861c740ad1da216754233597a033048c96537b0cd8e3408f11b08c7c92d588bed13be44d712d85f09ad08f9d87359852575d1542abb27efa0748aa198b7174a299b94450351219224669dc8f9449ad9eb6496a92219482241b76f9a34682835aa6898a982485dcb9a48056bcad0cfc935088f62a4a48ee404a08e01c8d629043678b513a66ac33a354ccbe45208c283d048be34945b996a435e915b47f091498d5211330a7251325881cc2233cfd5220d1288f69804766a4dc86cad2231a44116c8e08a856a4909174444572e21df9810c50508560011f803280088001) 0)
    (.leaf (unpackColumn 79 0x8eb1f50f415d68f3d927cfa963534d38848c839b189ed3645fa92b655598dc8a8d6f0dacb4051eb5469288463609da4981520928c1f63487d425b719a16380d76804d88b1b10339597a451a5a914ac9125bfa79e8385865dd32800d2147076f2de48305142a6702f0502d0423f434d5ab37c865673c6f7364a6b4de1c6274119c1ad9d836d698c0caaeaa49a7641e1572e1722a2391c0aaa704cc46e89b8a546d9416aec8dabf988889312ad2b55d67c5a335f622adb68c92437728d88b9bacb1b00811d178c8bc74d82d8d711156991ad35636123584cf25179c22aba99873e668a81899561d229d898ecd35152d19c269d28f1a4989d1d64963500c85d224c94120b347395076268abab104847967248336cbcb0cfc85fa48f5f23988ea5cc588e15c261a684361dbdc8a6688a16928ccc289748c598e508bd630d4b196710f59150a7961142e6551139c3cd953244561822268ac82215d708f137447176c6c8681c2231f3611702508a9e7a7109bef044155021d64810d84f085580117803ca0097001) 0)) (.node 1
    (.leaf (unpackColumn 79 0x161b3317734c010f3edcca940a329ad3af0e0cf07a86ed370d6d379145599324870e84f2cb60336679692886a71b13249c399beb587683485356025c26d63b69254286ceb191033eed8245d9619d76091309187aac82587b0e16ce85214712a56814833e13a4c7003db7e8e323f4fa67ba37cda5a40c6f40e80f18de66beb28e222a19d9010f851668aea4187031682573ad71b15911c2400c694746e20322d86da2163140daad2e3c4d8c4ad0e3f7a3cd2330799acbb48cb2a8c8e8d88db8e2f9b056148b8268bd608c8bcd7175f2591ad3489aa63599b4b75d673aab650ce1e588a85b0a765ca2901b0c3735048dc44469d69b1c49a0be664944c0d6ef3a2486bb59e346117255e689999be484ccd04480f678640cfd442188f2ba8888e96219c8e43787a5ad4375581f36669142d8b8ccbf03008c1f61588b93a190999674fae91548590114559e81131ec041e324a9fa822228a2022033108f6f8c4724363886b52c230b22116a6108a22e0c109199c4465b221eb8b10d5df0854001010033a00a4001) 0)
    (.leaf (unpackColumn 1 0x80b) 0)
    (.leaf (unpackColumn 79 0x956768e03682cf3da435706f3e6ed39855364214ec0d3523fcb657bd599acb3f6c4972cb0f1e513ac929539761d0249c4a6897d8a17b48d564943b53563d9992e3d35cb1a130b2400a4588fa52288910d3b8bab59c5879dccbb7312160888162b483a6e9cc670325f5a70023fa33503837c986361e6f5446a0f0de5114599cf69199de397a1b6286aea00d030b3605734269c7f851c51629554b46ed5fd29e6db0557850da8523a9a4c00ad33afbe9d82330da13e5948cab2d058cd8a6c6a089b03e2325f968bd4beba60d71a86aa79ad86698cc358cf1d57b76d2ab53aa58c8a8aa2ae1589ea29760a2b635008d6cce69cfcdca499d0560496ea8bb4eda245da684d3464a5e292688b0eb448530d844823285d74cfd4b8a88f337c208eea8b648e175a22cce4366c2130a668ae67964ccb5c09c8c0732148b9fbf490996a6fa191549056114b780d113cc78c863251aa2d2237e9a422020a08f9b7447044d9c86b71c230bdc1163f508a69a4c9094098446b7221eb3510c52f885660103803d6008c001) 0)
    (.leaf (unpackColumn 79 0x11f48c9e7303c50f3f50a72cf5e786d39c21d74e5008ed369508ef6847598274830c1032cbc25e88b0692a8ab9ee44a49019470f4a654b482e31dd1448d63aa4b244b5c2b1a7e6d2613245c12678d78911c955ce52425868e48520d5211a5c1690c48254b40d2700599ad31323f21294b037c08fcf386f53ec2228de24d905f3738619dcd0268f0c8cae81311e39dd15730eb4540911c4445aec6146f3dd2e2e6d870428a8dadb5aa9b8782ad1a93494f4a3352ba6201c8cae6950f4d8b40505a9b07c4441e048bc5530280d76c378359ad94461153583e9689f647aab84245b3908a92aacedd4a2998ceb0b3514423c5a69f06bc04987d8c649691a8f02aa24beeee99346850614e68a2cba24865e8024803b1d340cfd08b448f572e388e8b1c9c8e3c4171e2a436329c70e6685057a9ccce13aa48c3676588bb76f96f1965aac3915671979147f3c01136706fb2325352b52224c7cf22152e08fb688475d7e9086d0d623164c11728308a345c2109a41044671821f56810ca2b0853a0127003900089801) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 1 0x80e) 0)
    (.leaf (unpackColumn 1 0x80f) 0)
    (.leaf (unpackColumn 1 0x810) 0)
    (.leaf (unpackColumn 75 0x654905e18c4534f76d212b2071672fab8875314b3740b7331024c62218a7d092c14958b8e54217b329c940042998b5d642964e0f6848f2af246639231d1e2e29c524ced0938861c04991521e7b0e2a9c296f99ae383a6834280f24ca686fc9ac464fa541404f6c31624f29c942b5be357704729ba951d14b47115b4738a8c93c6e188d6c44db922afc9b426adc9ae256500b5468444d7ae6cd5cecc8cd903d90c98bf46c4985a76aca1af2280f12ea66b112d301de92c302f414568acecfb330d513cb0141a94d8041284180b9274e8453090c294942a348d217093891db34a89157b02867b71406f28423e19c09e211c4ee87427064d5d9ccdb7524c8d562e7c8caa62262a1612f3629722d87289554c84a328a24e1d5c04496d012226d0907203ca80e0ae046890185c05c60142968890a022f8073a0188805) 0)) (.node 1
    (.leaf (unpackColumn 75 0x5770c36d988634f92bc227361167553400bceceb3506a09564a4ccd340e82292ed2a3610e517b6bd39c926a683d398164326e7469848f5665726fd2368d146b9c5bb72b3f388faa15836121c1959139c25b3cd4f3827684128022531c46fe068824f8527724f44e0b84f0eba3b6225c577784dcc4f51d5d9980c8047255c45a06e27b89f20dbc459889b4c57749ae1d04c2df469087b61e6cdcd7d1a0d93ec9b098d24e8498148b06d1af1a29192e4536d92d3accd12c8845994c68ae1474c00d564138759a95ef1f12852db4927150853296229750f9c9cd26185649188b60c916b7628538f1404114f23f0cf09e21784ea0c82720d82178cde949248d038e8c8c8eae262ddd12ee9dbb22d8580957a944a29a824f15b1644b0051226c5090be03f100e5c644695018b005de01424d889ae0210007720193005) 0)
    (.leaf (unpackColumn 75 0xc61621e3e005b4f3d61bbac89967422c454b27ab362a69158ca4c48d74695492d3debd34e5248ca041c90f3d7308119642a9b1eeda48f7d7db08e9230964c131c5954f425388f16d63c55218f8d2009c2aba72dd382a053628185e3d326ff3afbe4fa94a264f590f744f2a0b8559458576198b6b9691d4f4666f45472d23d0a26e092d6094db89217c9b608a349a937e70fc846884ca0246ce62c86e8d9215fa098ba0454985d1106f9afbb63612e7056e92d0e88292c94ee696a88ac0a07efcd53546bae1a970dc0928668509275534532d9e296ebb4860d224a65c91e4b924912cba28709714045c5623f89a89e11a04eb26c27333faf30cd8e9cd48d37961c8c9a542631af12edd35822c69a09538884a4d0824dc2898449a5f1236280907c03d800ea24c46df018ec059d0150d9089c20221007ba01af805) 0)
    (.leaf (unpackColumn 1 0x814) 0)
    (.leaf (unpackColumn 75 0x3ef9639ca6e934f06e65a107156720ba917d790b35d310aaab24c7d8a8ce5e92f6322710e50dd051a9c9a7261eb997d6410611961c48ea34203fa1231b405b21c5bf90f1b38891e6a7b0921bc72ac79c2363ec27382dddc628145d379c6fc4ba7e4fa3ec4a4f4fba4e4f0c3c86cdfba5771071fb9391d6bcd89a4e47250023086e018f9d80dbbe92709b23503c9a94bd8d8a74698cb50326cc6db8e84d935b0a098c242a8985e265489af4e0d092e384a812d0c36092c8726000a88aea2048d8d52fcc0439a975aaf9284104092737845310b82966211908d2082d2c9196a188913b9a284e10141a45e723e91589e4ba84e889627301b4580cdde80208d4f8ef88cbf0a26253c12f5500122c64089597704a613e24d6813644a0a112248e090ce03db00e372046ad0195c05d7014bc908968022f807ba01a4005) 0)) (.node 1
    (.leaf (unpackColumn 75 0x3165729c2ed6b4f1d55a4bbcc9673a9906aaf3eb340377b88524cd8e53990292c6392e90e559d2fc49c98a3001aad7d64437b09c1c48f6d3c8a00523652a4b51c5500a01a388d4629586d218f116ee1c2b1a8e0d3831ec1d28162d8fa46ff3d1624f9300124f5808284f2e918b1cd0b5762416155411d699b214d6472b2358cc6e03263598db849ecc9b111d289a824c67094468997d2c86cc242042cd908476498a0cf5498329538c1af1d8f112ec442812dae5c692c74d250ad68af4cb9b10d53d8f8719a9d3999128befd8927390853414829520bbc58d20e0e0491a4aa0091262c284731140defcf23edc809e1e184e9e38271eb07464cddebb748d42a6948cd0c226243912ebe88e22d08b095c2f84a316224db6b40449c631231f0890ce03c180e853446bc0191c05ad0144b48896c0216007b00181005) 0)
    (.leaf (unpackColumn 1 0x817) 0)
    (.leaf (unpackColumn 1 0x818) 0)
    (.leaf (unpackColumn 1 0x819) 0)) (.node 1
    (.leaf (unpackColumn 75 0x6cc22394f0a2b4f43a19b671016721c0d6f104ab35212b962ca4cacf01622c92e53b2b20e527913cf9c92c0f639b8cd6416aadcd9148e42d32795d231748bd01c56b3c1cf389694214f7d21dea971c9c2ca887ba3827ae90280bcb03606ff3d8984faca9444f6ed9564f085a04a59325776d8dd64891d5008d7009473a4dba446e0ee7c324dbb811809b0130d49acb2da272646886b98466cc9560b70d94b3a709888550c9847c0cb19afc996092ebf57092d62fca12c30864a5d48ad9c0ca6cd518231a51a931668928b70051271c2c533734295626537cd21eba1c91d9ba409169342869c5141a106123e00609e9f604ee04027194b007ccda3ab988d3d7b348c8542262f5812e01f0b22c43389513544a0d6a24e5b17e44b1b7122bb60903003f280e112c46df019a805e401582088942021d0072a0183805) 0)
    (.leaf (unpackColumn 75 0xbc396ad7a545b4fb91901b166167631f7174c04b3521870dde24c0e7ce23b892df3e613ce52a2ee2f1c9062eaecb30d641a5850f4a48f84e91437d2366a10461c528c59da38894a2e04ad21aa632199c264e2d5a3837436a280ca84fc06fed845a4f9880164f438f7e4f35b6b875e6a5771addb9c911d43c6a4a354726e75d1e6e2045d8c8db9c58289b3550c89ae07e79501468932e2286cd997ae5cd91f73a898d4a6449842017639af7117392e5885392d8ed6592cd13640e8e8ad6158424d508b0a409a9104861288c71012739b05348a02951e81f18d25e8b44918fbc5491476828459d140ae2b723eece89e265c4ee3362715610ec4cda5b8908d4f7c648cd39a262a3e12eb728022d9d989520c84a132224d28a5844985612242b8903803db00e7d4446d90198405c4014dd588924021c0078001ad005) 0)
    (.leaf (unpackColumn 75 0x6b62a5f609c334f225aa90120567303d4f3b74ab370e9c0f9424c0ce8822aa92cdb0125ce50a0a6111c9682ca279c4d644b187841d48f855253c512330643a59c514e1805389695b3d49521e4d05139c27d62ead383730c92817712a826fcf52644f9e42924f44adb84f31a1997d6505763e11e74c51d63b19365d472f809d586e1836be64dbe88cd09b1bc5889ad724d35e4468ea44c0c6cc3c328a4d9682d4c98b62a1c985ab091e9af6bb2912e0ca5592d8a9ac92c2c81305968af430325cd5283d0249a97f8e99289e28192712185336ca29573d2a4cd23fc9589198a0e891085a28411c1405e9ab23e8a289e2f4c4ea848273446acb4cda563548d0a4aa08ca4d826110a12e34fe222c94b095b2104a04c224e5aec44481d412300b8906e03c280ebd24469201888058a015aed889920207807b001ad805) 0)
    (.leaf (unpackColumn 1 0x81d) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 75 0xacd66db9f3cab4f7712006bee1674dd50cfd352b34f1d39755a4c2a29a46a092f6562720e53a8494a1c96d5eb9f8c95640485a89e648ec5564a13d232e92ecb9c532fa59d38995ede74d121ab275ae1c2a42f43e3837b12e2810e691246ff028024fb1daba4f6cb19c4f0bc4d8b423a576014e413211d2a8c2225147341e30186e15ebbadcdbe9bb509b05b54c9aa546b8e54469a3148986ce4a3515cd92f279498ec04789837c13869af6011d12e3f1e112dd11d892c0efe69e928ae7ba4d9cd55caa5ae1a9074cb12883aea927d724531c5c2940303260d265591c91a1c534913b222844571402129723e1f489eb24c4ed602271fe21cb0cdbc2e4c8d3d09588cac32262d2512eac03522ca4f89531a44a532824d5186e44a5411234900900c03ec00ea82846b30190405ad014e12089aa0204007be0192005) 0)
    (.leaf (unpackColumn 75 0x1c0801c7a351b4fc218d280235673f3f5303b7ab36d25d8e07a4cb99afd20892f6543d24e51bd26441c9a6826e863216431cb8839448f0b01584f92306bb0031c566e4817388804bf70f9219616b6e9c2bc09d8f382bf4b2281b138a546fe5c1be4fb0374a4f6531424f0b2c61829b857654197d50d1d08492c0b647246c2e946e014ab504dbe643909b482ea09aad812e21846940be55a6ccca6a094d92b373898a40634985aba2191af7ab3392ecb32a12dcd8ec12c76e94687e8ac6a22128d536243841a90c7e29286e6b612784f0532f6229560a4750d21e0f80918b335491609c2854a81400365123eb7289e99a04e90842716bd8808cdc290ec8d3b7e148cc7ae2619e712f7c2c922d88e89540244a0bd424d043aa4495b912250b090d003e880ed56446dc0191005df014575889c002110077e018c005) 0)
    (.leaf (unpackColumn 1 0x820) 0)
    (.leaf (unpackColumn 1 0x821) 0)) (.node 1
    (.leaf (unpackColumn 1 0x822) 0)
    (.leaf (unpackColumn 74 0x175521a0358b6d3cf36b2f661559ccf5c634e24acdc850590469318228a51024b5a70655394ba8140a7241dd16b9d2a591652550b5123a020041b848d8832ea47172a3b450e220894d3194870324a087092642700e09d6d08a009d43ca9bf9870513e4e6c093d9b40413c9afc4e300e15dd912a4bd0474a279c76191c8f5b0ee1b86a88be036e085ce26d1112426a484844d951a67a26339b3be3b1b33654e0eb262d4f68260ef54c726bda3b2c4b8992884b5a1e524b2e48ca11822b08dc7c03557ad65586a5c96a64a305db449cf6714c61d8a5058062e348d49852471e1d8244ab60a1b86c500e5c888fd0522787ca13a62109cc9763de3374c794235ae8ac2332230987a084bdfd0048b308e255346128e9089394b94912091848c93c241600f30039dbd11b780604016340548c4226f8079c01aa805) 0)
    (.leaf (unpackColumn 75 0xd0ef3c85378cb4fa0397a54a71673b2b7ad8e1eb36b1a7c8ed24c33951205c92d500cb40e54754c139c9602035d7631644ec61c88048ec110a8d2d233b4b3101c559b21e1388c1bbdc90d2190643299c26f125be3839b342280b0866446fcd3b044fad954c4f4789524f26c55391354576a320abd491d457fa19264738a9460e6e1b07a4c4dbc687289b33d6d89ab53b0591446935b043e6cce915564d920cfb098c250249832509321af5ea5092e4612512d5090912c5090207a08af380c0a4d569d03609a9d494a928b56ef9276728534d402950158e7cd258293891e91280913aa22842551417c0e423e3c189e03044e8bd6272f9fcf18cdadbe788d1918b88ca4482621c812f1ef1e22ced0095c1144a544024f522c0448a071232aa8902a03ea80eb39046e20199c05840140a58893e02310075c019f805) 0)
    (.leaf (unpackColumn 1 0x825) 0)) (.node 1
    (.leaf (unpackColumn 1 0x826) 0)
    (.leaf (unpackColumn 1 0x827) 0)
    (.leaf (unpackColumn 1 0x828) 0)
    (.leaf (unpackColumn 1 0x829) 0)) (.node 1
    (.leaf (unpackColumn 66 0x7411cc93ca567e63f51cb549c314e8ce912698084661cc3811aa13974ea9a29412809293782677069243dae60e9c72c0686538d7843f28a49609289102273070ca681a509e964450674c18061d0827e6cb8be4af45ec1022f324a4698923bc17ed1e3743c385a66e431d944e0b15d64de8e816c6f60b5a8802a53695141c26736225264d988b12e90580f40b097b10a2bb58915b1688ac7cb4f1e3572e3e12547a16a252cac0a8d88453ba04d5c12ce696092186a28d0451459c109604084c89f5c078881d8e072621c646efbe134dda09968060e017a6244b3502a900a1b0277ec092c20445810800364009) 0)
    (.leaf (unpackColumn 66 0x136e5cb9a6167d3304a8b649d51f14501d26e69e2611cc352ce1f39652c3829512e372925c05c242d2456ace259c79cfe16338d0b2bf28b165c32890231e2470c0a59e50a15cc45072071816889c27ef010be471c5e9b442f333f1a27523b666930f3741a18b206e59a4c64e02ac104de28f16cd0f8b534d2ade36849e342670254a2658ee0b1072c58504c2c97943c2b923915b1e78ac8f39a2a35634250255a10232524a10a8a6c4538304c9c129e083892150428f65114428109304099c89fbe079981da007266a6c46ee5e134bcf8990206178177f704b3c02aa80a550262280922e0441010340349009) 0)
    (.leaf (unpackColumn 66 0x1f2eec0822967971255b0d49d09b010af126cf5a1b11cca538089396e9f992953575b292b423a4f79244b9484e1c7a39e82838d9d39128a7d71e28880d4ab670e0540250892fd4504a181811c28227e78b0be5a045e8a0c2f12873a47023b72ca43d374c80d5846e7638a84e09d2ba4df2b816d18e8b589616d9368989c62668de1426418f0b15a8058300aa497946e2b958615ba4d0ac2a2183435635936254855df2523b20a8aa7853ab04d94129abda892126628e1c01441410c104068c89f5807a081d0807341d3046da451351dd0991c063601784884b0202b6c0a1902680b892ca0444010560368009) 0)
    (.leaf (unpackColumn 1 0x82d) 0)))) (.node 16 (.node 4 (.node 1
    (.leaf (unpackColumn 66 0x304b3653b8167c7ab381b049c0a532b91d268f046dd1cc458e4e3396f6a0729455a592925b0af4cc1246c8b36e9c756113d538d042a128b284d428910b94ba70d3d43250a1c3c8505bb91807ecb727fa0c0bea1205eb6462f365fbeba423b89a13af3742d12c2c6e410a264e1d40c84dd49116c56f8b596d4357369745d826670b81264a8b0b10a90583e310c97aabe2b920a15b78b8ac6cae7ab357a94672553c2222530688a88354538a04cf012bc674492119028e7381456810b704104589f2e07a701d160731982446d452135a728998e0604817cb8c4b2b02b880a400260500920e04418102e0355809) 0)
    (.leaf (unpackColumn 66 0x42c0eab96d67c3751f2a049d3288c2a9526e4cd1909cc8a98b3e397941812943812929359c829b4924280085c1c7cb0c9c938c04a1c28b5535b289183ca3e70f3867250b166565041ba1811ee3427f7a50becab05e944c2f17931c05a23b6f8ec3a374551af426e75e34a4e3119be4dc76a16c7ef8b584650cb368dc6b52664253d264b988b13c8c5822209097b0ba2ba58815aa5d0ac382100e357a064b2553ecd4252fd00a8ca6853a204d5412990efc9268c828cc88144f010df04109389f32079e81d640700818846c2011349e90992406238177a484b1502adc0a1f0275b58921a0470810bc0352009) 0)
    (.leaf (unpackColumn 1 0x830) 0)
    (.leaf (unpackColumn 1 0x831) 0)) (.node 1
    (.leaf (unpackColumn 1 0x832) 0)
    (.leaf (unpackColumn 66 0xd0d0daad5d6790717501f49dada97470926b02cd291cc96b35c939696067295058b22938c6dba789245bc635f1c723307df38cf95d528b60058288a4bc6c670c514d850ae595a5047661802ea8d27fa360be8fa85e88582f0d6911ad0a3b3cc19e7374fcb30ba6e52c4804e079b8e4de20216c4820b59f2076a3689645b266ff5df2656a70b18cc858642f2897d8322baf0c15add40ac14e57213567f0d9254bd3192529590a856c853a604cb812831560925fc428d7911459010c204074f89f5c07b281db00722861646e2b61347f3899bc060f817c6e44b6602a180a2b026799092320466810580351009) 0)
    (.leaf (unpackColumn 66 0x54e797b0f567ec8f3353049c47330b03126b8306689cc1ad4dab3976b29c294c5fcf29365d833271245ace1451c758f211c38d9cfc128ba738d28876db62670c44d6a50988f82505891181001c427f1740be9e945ec0842f2002a935723ba8b1334374a805a0c6e74a3c64e28d0c44dca1816d7d20b51b36191369362cd266c63602658a80b1b3985858201497a1742b821015a5900ac39ab35b356c8534254305882535b00a87b1c53bb04d1812da80e892098828da621452c10a30414f409f96079801d54071fd54646c8021345928995206348176f144b3b02b6c0a1102621809266044b010360363009) 0)
    (.leaf (unpackColumn 1 0x835) 0)) (.node 1
    (.leaf (unpackColumn 1 0x836) 0)
    (.leaf (unpackColumn 1 0x837) 0)
    (.leaf (unpackColumn 1 0x838) 0)
    (.leaf (unpackColumn 1 0x839) 0)) (.node 1
    (.leaf (unpackColumn 66 0xd8fd53e849967ec323739449d8f024988926d118fe91cc90d4c6b396269932940d63329270c401775242ec94329c77eb505038cb918c28a77532288599b21270f2968a508e6740506ed6180295c127e4a60be8a745ed0ba2f1f4ca6e2a23b66f758e374246e11c6e64b6064e23a37a4dc11916c7c88b52f92ba5369a6a61267562e32653500b1c878586a7b1897e6482b948715b62f8ac425d694356591e02546a225252e8f8a8589453b804d0c12a5724892509228e5441449c10a8041b2309fa607ab81d58072e17a446dcd813492f09942062a017b0284b0902a940a0f026ee0092ac0460810cc0367009) 0)
    (.leaf (unpackColumn 66 0x978c1114f6167d1ac09d5a49c0c9cba25d2689a56141cc9d70042396b76082948940e292ea94956e1240726a211c7c940abe38d5e05128a6f196289b16a71e70f096065088b6c6504aaf1805472c27f3c88be1c205ee90a2f09d092311a3b1161ed73744ca19566e539a7c4e254b564dc13616d9528b58477211369343bd2675e0be2645da0b1c114583a30c097bbb02ba8d615a5a60ac14a969035603105254a8fad2536cc0a880dc538304c6c12d1be5c92366228dcb41455c10910401d989f8807b081d0c07202d5246db61134d9c0991e062181730e84b3002a440a3f0271ac892840445810200367009) 0)
    (.leaf (unpackColumn 66 0xaa843533d0d679d820455949c776500e692689c0c351cc35aa288396aa06529428b53292fdfd1447524451ca6a9c75291e6838d0872528b451a328936fc07c70c4b646509c07ba5041dd1808109c27e8438bec6f85e934a2f1c0f2aac2a3b14309a8374d5e35706e4b1b984e20c6924df4c816c3ae0b53d5134c3683954a266516bf264a148b18b5c5838105c97b3a22b9c3215b7a68ac84af0b735618dcc255195b125318f8a86ab453d504d34129064f492556e28c1d41456410e50409d209f28079f81da20722e68c46f255134998899040603817c8184b2f02a200a5402642f0927a0458010d80349009) 0)
    (.leaf (unpackColumn 1 0x83d) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 66 0xbf310d652c1678e58fec1d49c8efbcd4dd26a6503941cc86c55d3397b10372953243429399be6891d2453661821c7314a9a938cd168728af2710288d85107c70d361d850898a3e506841180d1eba27e0978be62405e88a22f268e41a5fa3b4d46d833751f44a866e625d1e4e27e0c04ddd1716c4118b55992eb6369b132226772de026455a8b1c5885801650097ad4a2b8a6315b76c0ac4179e0135624f5425456d9f25318c0a88ebc539c04c6812af5660925fcc28c86c1441410b604136989f5e07a181d6e073537c846e4b71356b309980061e01740384b2402b540a41026953892640456810720369809) 0)
    (.leaf (unpackColumn 1 0x840) 0)
    (.leaf (unpackColumn 49 0x6203600c893e8001200e74904d921cd496ca14c8006f94b4f14652582324b63055ce4572990a3894630a311b031599b1890ca4628686c8c2929c608b080a218bf240faf83d360f29026e90dddfb6d49d07004c9c89902e28e516e901b3506b6f48b26820c8b371585917062fa70afa20b9e82d1e0b126cb04ad6031540830a98c0a140274a50523a04760112403ede789b4c0698019c805aa812) 0)
    (.leaf (unpackColumn 1 0x841) 0)) (.node 1
    (.leaf (unpackColumn 50 0x6003400ba4fba0060039d1dc97227353555653203f5052c6971948740c97b69cd1390c136128e6043d28da058c59b0c62314d54a1ab8e30a62318230206bb82fd103e5a0f4283c98e5591377a2aa6274e6b442724dc0b81a245bac06c281a89d0a49a51802cedc9164fc18cb0609980af6a0ba282dba0b0c172c4ac8211553568a9540a288277b98523504640111b03eacf89b2606ac019ce05ad812) 0)
    (.leaf (unpackColumn 50 0x35800001da4f4e01f0039c58061b6736bdec8531f986c52c712194b128c9106804339195caf28e4469d28d8010c59f08622c7394a1b46830a0831827820054a2fcd03ece0f5703cc202adb3764af15274024362723ea8b892045b8b06d201a8a00a49a10b42cf0031648018b7060a080af1e0bb502d780b01b0b44adc43154e130a9340a2b827cf80525704648116503f56509b3e06918191c05b4012) 0)
    (.leaf (unpackColumn 1 0x844) 0)
    (.leaf (unpackColumn 1 0x845) 0)) (.node 1
    (.leaf (unpackColumn 1 0x846) 0)
    (.leaf (unpackColumn 50 0x26009c032a4f580340039d6df634073490a5e531794a852d20f19526f8c92ee9f4a3915b30528fa4a8628d41f8c5b0dc6250cd84a1cf0e30926118398200c622fc483ed00f4683cc6faca03763c5482742de322726ac8b89f545be406d5c1ad1bc409a560a2cd9b9165a018c0061a8c0af860b9802d640b3628304ad64a1554f00a9740a26027054052320463c113103f67509b5806940196005b1012) 0)
    (.leaf (unpackColumn 50 0x2b809c01224fcc02d0039c05f1394737626bc5307c7c652ee9e1940ed0c9b015f653905719328f9670528c32b8c5be4c621fc7a4a1bd1430b598182482059d42fd103e220f4e83cccfafca377053412742319b2720448b83f0c5b9306d641a90bc989a62862cc0471658018e10600c40afbe0b8782dd20b1b1c344aced81552740a9420a1b0270254525404780116903f7c909b240686819740589812) 0)
    (.leaf (unpackColumn 1 0x849) 0)) (.node 1
    (.leaf (unpackColumn 1 0x84a) 0)
    (.leaf (unpackColumn 1 0x84b) 0)
    (.leaf (unpackColumn 1 0x84c) 0)
    (.leaf (unpackColumn 1 0x84d) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 80 0x84c058f0ac08ae8ef66796544f4a62f840b789c841e5735d7be121e269252cdd648b1533cc14153236d8449f797a112b4d306186950d1498b0ab2f692d2062d51ed22b78a244a382186a7f99a3c789154557b6cf1378c1f392521284c68b4c41920fcb4c689aeb925c5f20e44f0f5b23ccd643aed0b2dd741a21e36d05fc227aae4f5805d50ebf3174967ef41142605dabe30c65eb57495ebe5179fdf74af0b2b8cdd54d57099c3b16f2e9436a081c774658c02e402bc96ee6bc683356dc02ce01549c38e3bb6cde75c38809b056d85821c8898ab58d572920a58ead76826ba028ae83d667120bd746eada6656b0bdd6a8dab1047eddc56e1580e0a5152dbb1d97c4c82b1aa70abb2ead2fd46955a5755d801a52acd49adc7943620b7575514452492ca6558e4021112ea5653614292418f2a84524ecc947953d49ad00da44c240a33b4d1294cef60985ee5920a4a74c86bea8cf6bc2e6ce15459f030a48110de76a306a44125ed36ca0d29f92fd0672a879381443ea21dccdb42b44872cd9d636f9ad8c6e7cb90e6c2c53511e3ca066ba99382520bd68601cd15a05a17115275b3ce54b2c977855742a3e9bf8c610a5a4f004e64269a03492fc5292bc51cec2e84732cd8f46a1004a340231f390d6b863a13a18d2520d6968add318e0568a662df5b6ee0c5432e8909f4139a34fb0621d8f4140c38100a9818688c32e630b2d7e42098cb16206d24a6204c5fdc2030c0080) 0)
    (.leaf (unpackColumn 80 0x9a59a03bc41e471513cd236f98a1c1469e725bce7486891813cd1ea5b277ce00b4cc0499496a54234b726715896fd654542c5be662b2561dcba63150b99e450154a3316c89a3b2940675aced5a3479875dec86b16d99b69aa465888d6203411c0468695ed62a2cb2c25a9e9dc9e0160cdd2be2a34804ea15459032bfbe1ee67ca8fb4673062b23d5491d1ac88f1ecbd46d61345a9dd82483e451855d9d631946c0ea7559ca8013568f94ae00c536b6b1456eb6b907c5d1b1c48db3d746ad723601a5b1a66902ec638d18ab30c77133b4715954945f3b646216adc8a91185b62fc9318eabdf21c1434a2e2b58407968b6ca03b0f322c0a2e84bd1b11b2b7ac6faa07315515814702872aa6f43170eba289212ee98e89e0d94a78d345714881a5c016b594b95525c7478ade446447d6a99d114d6042f9a17d22ec434166fe042750fbe3d76699e433e52233a4ede72267041eb4102ae536514b318d10d4794850d14326da55ce6626b81a48cba7999df0342cbc020686548155ae0ca6c1aa4c99300165d0c484b1953b4cc8d9490ef990343df10fb122410ec634dde31ab5bdd218bade2217486b52157204b746271825a4205050a41c7537841b44a40415f67108a0d0831f24415ebc2056800) 0)
    (.leaf (unpackColumn 80 0xb64d2f58527d07d13d9205a822b12d4de752b36888bd81f43cdbaad74a4858234cd830c1b3faa6b4b7f52d68b87565060e614863cb268b960b6026bd35e452cc4cc9cc499a3b5678ec365265a358c8b271260b16c2faec509d5893c72ac02cc0e687a5dcb3265bac204c0e12948d60d60419915481a93a3205e82bf4709b07948f9a251b686a3d4829d285e8f0b074e770eaae29ddc38e8104767419d0617985d2467d9ca2284410e12ae2b1f7ad05ae56e05a83401d1b18d58e26246b324a124881c66693e7be6d322ab3a5a13075799594ab965d4b462ef5889339182fab31a9144abefa3288e2a2e90ba7e9b68b50e165201a2ca4f06ad4496db2b28be7e22d3955661cdf43d4caa5790568a42284084aac1c89c0c0d82cd30fac7719a5cc05ae324e55215d852020447503afc3791168021d49a106964da34131b1300310fc94e30919eb6ca3ea33aa5c881a6710a4852d668536c911706d10d6acec8cec432d35ea44662c9e2490cbb542d49e542c6e96872656d54b52cca04a658e1933e782b40a84b1496c9cc8dd4a8a5190a926210fc8f4490ed1954be31ba19e021844a322178c6be2153f197ba62511a34420c425041ca1864418d9c9e415e6b1081c4083a3544116642064800) 0)
    (.leaf (unpackColumn 80 0x52b690b18b04324713d988676524092f1e71a56ae362a98a7bcd02bd5658512d34c18a453c26f2eb4b4084f3b36e1654dcebc1a836b24a624e0274ad65de402c43549d322da3bc4d7b59c5215a33cac9323034b15b65951285f588ba0119eb6dd16860ce89511102c2ad923a2a69d60de072b0204815550a552cdabf2d8db96c48fa08f1082523d045732fc48f251922228bb8eb5dddba19d28c95099d6b1abce0881819cca5e68c5126ae30a474a541656e2520f0b551b20ae5c5e446a157cd556608266920585a710e2b3cf754bd66d559056672b0e4622aed49b15185758d2cda30abd0e5d20e3a2ea2f45037e8b509ea4c87a2c204476460245b2ba1993bbd509555d366096576aa5e0a7d5e0a281b4a93e8489f15cb43cd30b44b909a5ba8545a68a152451d99c164467ee257b651119875329a11c420883413abc64f010fb1282a199e175013433b8b3c42867121f5e79f92536269dc04e90d26b4d9acd4336a6d3886631e56b2ccbb6a35225e42c9db4db26551b91f64ca37300479932e9d0dc3484b663c29cc8de797ca190d8a8a10f6628c90e5c9863231b713852183291a21705f092142ed159a624b0a7c42061c9a41dd8a7641a7aa404150cc108b48083c7ac4166be205f800) 0)) (.node 1
    (.leaf (unpackColumn 80 0xce573352b0a554b713e7bd279f1915b45e7225e49098a04e33cdad26a3d5995034c323212fb4210b4b1d4a9589e3d65230d76de05ab266cba16428a5095e4537711199a355a3a5c62adb1cf69a32b3160ce692b15263ab6a44b5883ec3f5a145636865528810bd52c2124ddd73db160d13546530481ae14a30bedabfc0d0a814c8f82df0a70ca3dc194fc57a8f011d73497299491dddc84cad20565d9d3d3239d9fa6119cd83cfcd398aae1e2184b536156f11c5036051b3c16f44a346b45d92640a7bd66810eae7a220ab37422fe21e09591f61b13af46324496d01d183dae5550fb8abdb865781922e6ca1eb69c8b76112b749a2c047591c2b6ca32b9a9289d8191553c24b63aa40aa6a2b0b31ea2862e56ad6a89e8b03c88d366606869a55034dbc2081526a10486e444632ae044551141943f51a1141f208340c4727ac110f860a65b19e673b39f33b5dab74c6734b12b2c1075363c6ab830d0d5874e6da5432417553666052e0804cb94637024c42d5c0bdd265438a5a44ca1577509993121c5147884b4150238c8a24a8b219072fd910fbf1d510e200c05831b6b2d021858c66216907ce214085003c62596870421f43ce41ef4f0c4188088a414c881094238832010410b4e205f000) 0)
    (.leaf (unpackColumn 1 0x802) 0)
    (.leaf (unpackColumn 79 0xf860e5d8c35facf3dd60cc98b3f32d3b5a93a298570ed35beb058732e59951e263b1632cbbb58fddc092ac5e6230124979167a741417b486ebb3d4445163e0d218d4da8b1b22a6c72f24540e73cb3491078fb6324db58742e84994921479044a1c482261264070080f0c5a2a3f7a0874937ce2954426f65db54b4de381408286d3059d8a96ccc85aeae83471fa88df572d21de57651c34d418b3346e0582a726d84d8d178dab812cc9904aad04e6383ca2335f0580ec68c9618beb0d8b09232d1b0d4f3017728bcad87154d70b5da1e1ad4a3459535861ba7a07d4aab922ea364a8a8d9b9b26c229d4847a2351a240a1a69eb1f06499494b449541b6e74aa24a18db9b346400391868b658484868ec34480f280e8ccf8d94c08f1f8e488ee46af48e37c907263436a02db0c66b4bfd710ccd4bc948c0966e88bbc32525196577339155926f114252e1113119440c325848b52226db4622054588f8384472a8f30869d0623052e11624888a80098909a414443eac21dc5d10c8c6085ce0102003160086001) 0)
    (.leaf (unpackColumn 79 0x9c1c0444f1216ef3e909c8643e078d3a23e9a2a64a1ed366354545a5f5988c8cd9f9d4acb0215c35b492970916981a49acd66c0d53cb348b31d85aa69d63dbcacd3af56b1b3a0d2c53a45b1117e140910bbf9946967586d64d3554921193f4a285482787987a701eb22ab0b23f6d4e5dc37c559db5a6f53e48a38de4dbd391afd9419dc996bf31cbaae995d8a261e55739da648c351c5d5aca82e46eda1a5126daf92280cdac79f265518ead3660268f0a33843d4ecc28c91bc5350d8b90ae281b025b1a95008be60a3250d73928e0c1adc4f6e45358a82e2539142ab18441aa488a9dbc6c5a3a29ce2ca28351898aeb469db8e26499ac850494c4852d30224bf3e0203461873d52689bd1464855a5544814006fa0cfdf8cf48f5a54208ecda4708e27595e740437490ba22668f398f20cce393508c074ed88beac09ea1963add81151061d1142b31e1138a5a9b63252a04122344c5922185b08fb53c47311f5486b6d4232b83116fcf08a5d7df909730044117021e74710c90888562012a00326008f801) 0)) (.node 1
    (.leaf (unpackColumn 79 0x11f3296a8a6a40cf3e9a23b7059dc0d3b199c80b484c8d3741dbe38fd75986d6390a02e2cbaef0e5fb49285413f1d02490c1aedf1586534886c18374071639cb482a0c92b191eb40a3424558c4c0a1a9131950a7d4df586a6cbe94c92169cf2d365483840df7c702252872efa3fcaca4cf37ced7bc626f553a2c4cde32c4864b985219db1b88a35eceae83e8d75a3675732919198011c0a471e30c46f38a6a966da49a7584daec8af1239b8ad0813d32e2233906841bce8ca812ce84d898a51af9b067631c5328bca9e8160d75890ed49ad76f6116358343251455caab62cdf8f028ab050b0ce22294f3e3273513159d1269d1b742499218b8495d05d90502247ea1a9c34670c32b668a9a2384864027048091a6154cf9a75488f5b232c8eac14dc8e6a6b852af4361f3940e66983b952cccc15eb88c17398c8b84635b299693ae991521557114a9311113ccb71da32519e02223909b52217d108f39ac471bcb248689ca230662116c1788a8da0c109145444625621cd6810db18885b6011e8036a009d801) 0)
    (.leaf (unpackColumn 1 0x806) 0)
    (.leaf (unpackColumn 79 0xbb58092e8033c8f3cb825815ac676d391b7d148c281cd3743db4acf32599825532d0f1acb7d3e70b1a929d51d152124943990b90f0d1b480e15916cc9963a354beb4eacb193843c466a45b03a6e8689111b6d2c670d586d5cdbb62d2150848c33748268d8c9e700b3c222df23fc53d82437d11bd0d66f648a5964de409f32ea28cad9de33da753956ae9c9aa5331095739b1db623d1c1e821ac5346e74eeb326d93c0611cdae10e6cd087aad0d3377aea2333b65e82c08ca08a4190d8da48bf49b04778d59448bd90b44ecd70c399341adcd69426359a4aa478858aab675d12a308ab402aee442293015cc3351275809669e62f1c49b4c80649642e2e0cba247a15c3f346866404a68a30594485ee262481f9f0af4cfb2c55c8f1a1d488e83084c8e044cadd1a436721a56a66a334253ccccda4b48c0f644c8be5c8071196c2f6d11540214914735f291324d41b63241638e223300b42214c688f3434472a475486911823104411656788a132f0909c138442aca21ce8710c6e10857a01208033400b0801) 0)
    (.leaf (unpackColumn 79 0xacf11043c8a8c2f3efbcacb6ba5b2d3a94e726eba70ad35d1f62d8ae9598d28d0018162cb449852d909297d62d0ea249971908fd0560b481f3565e602563c609a6951b8b19eb26a191a457e76e1e2c91244ad4a006158600860359d2127af1830848322bd664702e94ac82523f5052a2437c4cd19486f45291650de553b52fd0861d9dad2d628b93aae831c3a96deb5726cfd089951c378b5e8a946f2c92a806da7526548dab319861c740ad1da216754233597a033048c96537b0cd8e3408f11b08c7c92d588bed13be44d712d85f09ad08f9d87359852575d1542abb27efa0748aa198b7174a299b94450351219224669dc8f9449ad9eb6496a92219482241b76f9a34682835aa6898a982485dcb9a48056bcad0cfc935088f62a4a48ee404a08e01c8d629043678b513a66ac33a354ccbe45208c283d048be34945b996a435e915b47f091498d5211330a7251325881cc2233cfd5220d1288f69804766a4dc86cad2231a44116c8e08a856a4909174444572e21df9810c50508560011f803280088001) 0)) (.node 1
    (.leaf (unpackColumn 79 0x19aa0dbaf054f46f3cc4008fb03612d3b5012ab9282b8d35918cb32590598c713cd226d2cbca862ba26928b0f555ca249b2d22e65cc1ab48af5728bd91963cd74c6319c6b18a6b5918d24548ed36c8a9122573c71f92587181310749216c26d1aae482b6c9a4a700fb07969223f08fa9de37c963dd686f46e86b90de5eaa6d463a8b19d980b0ccda9cae9d90484b12957254a410e251c3dcc5e76446e206c13c6dae0b1240dab4133c6e5bead3011b6021233928cb85068ca42888f0d8ea292ee1b0c8ee7cb368bd1b10510d737bb96a9ad0c5632c358840d3c662d2ab6cb2e9e8a8aa0059189a229194aa3f3506300f5c69c654ba498f410e49569c693612245b574d934760cb87868871b9e485601844810e750b4cfa529708f1b1d988ebd09648e6728f8e13436872233266a3ad3814ccacc0548c2cc7888be07ab5219672ed7915012e011432075913481cc6832539991222c23c022022f88f1178475d1d888693d023135f11624188a2ecd9109297c44075221e94d10c48e8855e010900386009d801) 0)
    (.leaf (unpackColumn 1 0x80a) 0)
    (.leaf (unpackColumn 79 0x8eb1f50f415d68f3d927cfa963534d38848c839b189ed3645fa92b655598dc8a8d6f0dacb4051eb5469288463609da4981520928c1f63487d425b719a16380d76804d88b1b10339597a451a5a914ac9125bfa79e8385865dd32800d2147076f2de48305142a6702f0502d0423f434d5ab37c865673c6f7364a6b4de1c6274119c1ad9d836d698c0caaeaa49a7641e1572e1722a2391c0aaa704cc46e89b8a546d9416aec8dabf988889312ad2b55d67c5a335f622adb68c92437728d88b9bacb1b00811d178c8bc74d82d8d711156991ad35636123584cf25179c22aba99873e668a81899561d229d898ecd35152d19c269d28f1a4989d1d64963500c85d224c94120b347395076268abab104847967248336cbcb0cfc85fa48f5f23988ea5cc588e15c261a684361dbdc8a6688a16928ccc289748c598e508bd630d4b196710f59150a7961142e6551139c3cd953244561822268ac82215d708f137447176c6c8681c2231f3611702508a9e7a7109bef044155021d64810d84f085580117803ca0097001) 0)
    (.leaf (unpackColumn 79 0x161b3317734c010f3edcca940a329ad3af0e0cf07a86ed370d6d379145599324870e84f2cb60336679692886a71b13249c399beb587683485356025c26d63b69254286ceb191033eed8245d9619d76091309187aac82587b0e16ce85214712a56814833e13a4c7003db7e8e323f4fa67ba37cda5a40c6f40e80f18de66beb28e222a19d9010f851668aea4187031682573ad71b15911c2400c694746e20322d86da2163140daad2e3c4d8c4ad0e3f7a3cd2330799acbb48cb2a8c8e8d88db8e2f9b056148b8268bd608c8bcd7175f2591ad3489aa63599b4b75d673aab650ce1e588a85b0a765ca2901b0c3735048dc44469d69b1c49a0be664944c0d6ef3a2486bb59e346117255e689999be484ccd04480f678640cfd442188f2ba8888e96219c8e43787a5ad4375581f36669142d8b8ccbf03008c1f61588b93a190999674fae91548590114559e81131ec041e324a9fa822228a2022033108f6f8c4724363886b52c230b22116a6108a22e0c109199c4465b221eb8b10d5df0854001010033a00a4001) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 1 0x80b) 0)
    (.leaf (unpackColumn 1 0x80c) 0)
    (.leaf (unpackColumn 1 0x80d) 0)
    (.leaf (unpackColumn 75 0x204e1383cedeb4f6d3c4eb80596703978433a50b370622006ea4c1cb6f09bc92d9a59ec4e56bb125c1c980cc6a32b75645d4b5e1e748e72f5541912354755261c5b48eea4388a2244622521b26a1719c23e58dab382d2e57280cece1746fd1c1c44fb644a44f5f10864f2f60d240922577552cf568d1d10591d1c84724d09db86e33c1d3acdbaac1749b6aa80c9a944e9e1154683c088386ce5ecc91cd93022f098c99498986b9d6221af6692612e7e94a92d22c9f12c3926458888ac2587a18d54e67b039a9104d41286a64792714c4530c062958aec820d21d0ae891c078389133ac28616b1400962b23e42c09ea8804edfca271e248740cd9b09408d32d4888cc97e2620af12eaa40322c8a60959b644a5d9424c2e63c44b63012344e0901803d580e1ac8469e0192005d30149440893a0224007b401b5805) 0)) (.node 1
    (.leaf (unpackColumn 75 0x654905e18c4534f76d212b2071672fab8875314b3740b7331024c62218a7d092c14958b8e54217b329c940042998b5d642964e0f6848f2af246639231d1e2e29c524ced0938861c04991521e7b0e2a9c296f99ae383a6834280f24ca686fc9ac464fa541404f6c31624f29c942b5be357704729ba951d14b47115b4738a8c93c6e188d6c44db922afc9b426adc9ae256500b5468444d7ae6cd5cecc8cd903d90c98bf46c4985a76aca1af2280f12ea66b112d301de92c302f414568acecfb330d513cb0141a94d8041284180b9274e8453090c294942a348d217093891db34a89157b02867b71406f28423e19c09e211c4ee87427064d5d9ccdb7524c8d562e7c8caa62262a1612f3629722d87289554c84a328a24e1d5c04496d012226d0907203ca80e0ae046890185c05c60142968890a022f8073a0188805) 0)
    (.leaf (unpackColumn 75 0xb0c762b2e428b4fac7cf06d25d673bd535b1baeb3729842e9724cb4d59e16a92e5d92360e502944f29c94b918542c9d643a673e04648e2985d3955233f167879c5a908888388a35b4a78921aace6a61c297109683837f6692815e2658e6ff236044f82476c4f4632524f2a280551dcb57759862251d1d2b0912b9a4733ac686a6e2aaa0c28dbb733ac9b0a8f3c9ab56ad9f3546900f0ecc6cce30401cd94520d498b98468986492a069af76c5412e30d5492d04f6c12ccc721d10e8aedb68510d502051ae1a917807928033c1927bb1853386c2961b704a8d20c572491981060915c6c284aa91408e5e623e09889ed9004ebf00272051af54cdc1aeb48d3fbeec8cae8226324912e40aa822c9418952b6c4a559624c436b444911b12318b8906003cc80ec86c46bf018a405a10153738892c022580726018f805) 0)
    (.leaf (unpackColumn 1 0x813) 0)
    (.leaf (unpackColumn 75 0x5770c36d988634f92bc227361167553400bceceb3506a09564a4ccd340e82292ed2a3610e517b6bd39c926a683d398164326e7469848f5665726fd2368d146b9c5bb72b3f388faa15836121c1959139c25b3cd4f3827684128022531c46fe068824f8527724f44e0b84f0eba3b6225c577784dcc4f51d5d9980c8047255c45a06e27b89f20dbc459889b4c57749ae1d04c2df469087b61e6cdcd7d1a0d93ec9b098d24e8498148b06d1af1a29192e4536d92d3accd12c8845994c68ae1474c00d564138759a95ef1f12852db4927150853296229750f9c9cd26185649188b60c916b7628538f1404114f23f0cf09e21784ea0c82720d82178cde949248d038e8c8c8eae262ddd12ee9dbb22d8580957a944a29a824f15b1644b0051226c5090be03f100e5c644695018b005de01424d889ae0210007720193005) 0)) (.node 1
    (.leaf (unpackColumn 75 0xc61621e3e005b4f3d61bbac89967422c454b27ab362a69158ca4c48d74695492d3debd34e5248ca041c90f3d7308119642a9b1eeda48f7d7db08e9230964c131c5954f425388f16d63c55218f8d2009c2aba72dd382a053628185e3d326ff3afbe4fa94a264f590f744f2a0b8559458576198b6b9691d4f4666f45472d23d0a26e092d6094db89217c9b608a349a937e70fc846884ca0246ce62c86e8d9215fa098ba0454985d1106f9afbb63612e7056e92d0e88292c94ee696a88ac0a07efcd53546bae1a970dc0928668509275534532d9e296ebb4860d224a65c91e4b924912cba28709714045c5623f89a89e11a04eb26c27333faf30cd8e9cd48d37961c8c9a542631af12edd35822c69a09538884a4d0824dc2898449a5f1236280907c03d800ea24c46df018ec059d0150d9089c20221007ba01af805) 0)
    (.leaf (unpackColumn 1 0x814) 0)
    (.leaf (unpackColumn 1 0x815) 0)
    (.leaf (unpackColumn 1 0x816) 0)) (.node 1
    (.leaf (unpackColumn 75 0x5e0ded69b30334f881c14c7165675226d592b90b35eb63a383a4c4a9e3d34092e23e7dace50b296a99c9bc0b2801875642773a109e48ed275695452360b565a1c5ba636483894a894545921818eda61c24f11407382a2647281153a2c06fe8d5844fa6238e4f75e3844f1d5530ba4245769d2baa4051d42971e482472d5639006e32084768dbd71c549b1716ac9aaccb54f3b468ca33c846cdf017a84d94d3a6898bed71498099719d9afa29b392e0d2d712d88d4312c9da8a2e8e8aee1dd080d565541c91a9d4715128ab52992782c8530d0829619a7c5cd24e3b14918a23a891441428623f141a4f9623ef5609e8a6c4e9234273396ac54cd94a7008d367e0c8c968c26281c12edb33322d26d89543984a43d024f0540244a00612342e0909403d580e96d846e70180c05c5015444889c402130078001a5005) 0)
    (.leaf (unpackColumn 75 0x6cc22394f0a2b4f43a19b671016721c0d6f104ab35212b962ca4cacf01622c92e53b2b20e527913cf9c92c0f639b8cd6416aadcd9148e42d32795d231748bd01c56b3c1cf389694214f7d21dea971c9c2ca887ba3827ae90280bcb03606ff3d8984faca9444f6ed9564f085a04a59325776d8dd64891d5008d7009473a4dba446e0ee7c324dbb811809b0130d49acb2da272646886b98466cc9560b70d94b3a709888550c9847c0cb19afc996092ebf57092d62fca12c30864a5d48ad9c0ca6cd518231a51a931668928b70051271c2c533734295626537cd21eba1c91d9ba409169342869c5141a106123e00609e9f604ee04027194b007ccda3ab988d3d7b348c8542262f5812e01f0b22c43389513544a0d6a24e5b17e44b1b7122bb60903003f280e112c46df019a805e401582088942021d0072a0183805) 0)
    (.leaf (unpackColumn 75 0xa535835d99bb4f0716444852167685f88e57c4b369062a363a4c6906f080a92dee34708e565779ac1c99d69b11b44964225f1d91448f6cfb8884523023e8f61c54900d8b3899d4108459218f018069c282608ca382cb002280d1386026febdb784f9a3a9e4f4861764f271bb68b4085762c6de72391d63482219f4733349fb26e15670cccdbe565789b0950589a9570be84b468634abb46cc03a0d28d921926898997e609811b89e79afb6d3092e7522892db0ec712c69448cc568adf859490d536b28249a9b6f8412886cf01279e94535f72297582c970d22a32489188bc8c9117ca28454c140fee2a23f30d09e4d604ea7b827036a4464cda971548d5406ac8c9d8226168212e36bc822c91d09598884a37a824c5bcb6449939122f510909603d800e2fb046a20184c05b80158db88976020e0072c01a6005) 0)
    (.leaf (unpackColumn 1 0x81c) 0)))) (.node 16 (.node 4 (.node 1
    (.leaf (unpackColumn 75 0xbc396ad7a545b4fb91901b166167631f7174c04b3521870dde24c0e7ce23b892df3e613ce52a2ee2f1c9062eaecb30d641a5850f4a48f84e91437d2366a10461c528c59da38894a2e04ad21aa632199c264e2d5a3837436a280ca84fc06fed845a4f9880164f438f7e4f35b6b875e6a5771addb9c911d43c6a4a354726e75d1e6e2045d8c8db9c58289b3550c89ae07e79501468932e2286cd997ae5cd91f73a898d4a6449842017639af7117392e5885392d8ed6592cd13640e8e8ad6158424d508b0a409a9104861288c71012739b05348a02951e81f18d25e8b44918fbc5491476828459d140ae2b723eece89e265c4ee3362715610ec4cda5b8908d4f7c648cd39a262a3e12eb728022d9d989520c84a132224d28a5844985612242b8903803db00e7d4446d90198405c4014dd588924021c0078001ad005) 0)
    (.leaf (unpackColumn 75 0x6b62a5f609c334f225aa90120567303d4f3b74ab370e9c0f9424c0ce8822aa92cdb0125ce50a0a6111c9682ca279c4d644b187841d48f855253c512330643a59c514e1805389695b3d49521e4d05139c27d62ead383730c92817712a826fcf52644f9e42924f44adb84f31a1997d6505763e11e74c51d63b19365d472f809d586e1836be64dbe88cd09b1bc5889ad724d35e4468ea44c0c6cc3c328a4d9682d4c98b62a1c985ab091e9af6bb2912e0ca5592d8a9ac92c2c81305968af430325cd5283d0249a97f8e99289e28192712185336ca29573d2a4cd23fc9589198a0e891085a28411c1405e9ab23e8a289e2f4c4ea848273446acb4cda563548d0a4aa08ca4d826110a12e34fe222c94b095b2104a04c224e5aec44481d412300b8906e03c280ebd24469201888058a015aed889920207807b001ad805) 0)
    (.leaf (unpackColumn 1 0x81d) 0)
    (.leaf (unpackColumn 1 0x81e) 0)) (.node 1
    (.leaf (unpackColumn 1 0x81f) 0)
    (.leaf (unpackColumn 75 0xacd66db9f3cab4f7712006bee1674dd50cfd352b34f1d39755a4c2a29a46a092f6562720e53a8494a1c96d5eb9f8c95640485a89e648ec5564a13d232e92ecb9c532fa59d38995ede74d121ab275ae1c2a42f43e3837b12e2810e691246ff028024fb1daba4f6cb19c4f0bc4d8b423a576014e413211d2a8c2225147341e30186e15ebbadcdbe9bb509b05b54c9aa546b8e54469a3148986ce4a3515cd92f279498ec04789837c13869af6011d12e3f1e112dd11d892c0efe69e928ae7ba4d9cd55caa5ae1a9074cb12883aea927d724531c5c2940303260d265591c91a1c534913b222844571402129723e1f489eb24c4ed602271fe21cb0cdbc2e4c8d3d09588cac32262d2512eac03522ca4f89531a44a532824d5186e44a5411234900900c03ec00ea82846b30190405ad014e12089aa0204007be0192005) 0)
    (.leaf (unpackColumn 75 0x1c0801c7a351b4fc218d280235673f3f5303b7ab36d25d8e07a4cb99afd20892f6543d24e51bd26441c9a6826e863216431cb8839448f0b01584f92306bb0031c566e4817388804bf70f9219616b6e9c2bc09d8f382bf4b2281b138a546fe5c1be4fb0374a4f6531424f0b2c61829b857654197d50d1d08492c0b647246c2e946e014ab504dbe643909b482ea09aad812e21846940be55a6ccca6a094d92b373898a40634985aba2191af7ab3392ecb32a12dcd8ec12c76e94687e8ac6a22128d536243841a90c7e29286e6b612784f0532f6229560a4750d21e0f80918b335491609c2854a81400365123eb7289e99a04e90842716bd8808cdc290ec8d3b7e148cc7ae2619e712f7c2c922d88e89540244a0bd424d043aa4495b912250b090d003e880ed56446dc0191005df014575889c002110077e018c005) 0)
    (.leaf (unpackColumn 1 0x820) 0)) (.node 1
    (.leaf (unpackColumn 1 0x821) 0)
    (.leaf (unpackColumn 1 0x822) 0)
    (.leaf (unpackColumn 1 0x823) 0)
    (.leaf (unpackColumn 1 0x824) 0)) (.node 1
    (.leaf (unpackColumn 66 0x15407ad64d967c496c170c49d66c59021926a4092029cc6175f5c396892b12941d3c5293533bba6d9243a482f59c74c3ce4438c3663228adedc42889f1e7a870f1d054509fb7c8506eba1812e74727f0610be60085e8f6a2f04acbce5ea3bbe2c7a4374d21e0746e6dae3e4e2da0444dc73616ca4a8b57187499368b0d9b266449da265b308b15e705848a86c97e5902b923815a1a30ac0f8f1413573e7632556b002252f038a889a453c604cc012d95ef8926c0428dfb5144ac1081040fcc89fce07b601d64072657c446c04b1356880996e062601713544b4e02b800a37026e558922e0471010cc0363009) 0)
    (.leaf (unpackColumn 66 0x7411cc93ca567e63f51cb549c314e8ce912698084661cc3811aa13974ea9a29412809293782677069243dae60e9c72c0686538d7843f28a49609289102273070ca681a509e964450674c18061d0827e6cb8be4af45ec1022f324a4698923bc17ed1e3743c385a66e431d944e0b15d64de8e816c6f60b5a8802a53695141c26736225264d988b12e90580f40b097b10a2bb58915b1688ac7cb4f1e3572e3e12547a16a252cac0a8d88453ba04d5c12ce696092186a28d0451459c109604084c89f5c078881d8e072621c646efbe134dda09968060e017a6244b3502a900a1b0277ec092c20445810800364009) 0)
    (.leaf (unpackColumn 66 0xad5a438351967b18699c6a49c729940c3126ae300d79ccd870b3f396d50a329471ae329376adad135240f659de1c74001cea38c4ebea28b9cc05288f008d3470ec3a2850a0e3ca505ebc180f4d9627ed140be77885e80382f280ed19caa3b4e39a0c37512c553c6e5dd1664e2bbd064de96316d5e80b59b050b1368725cb2666cec3264c508b13c04586604d097932a2b9b4415a4668acd49d604356030d425452d202527408a8be5853d404c7412e3b0fc9214c628e9dd144fc10b204055189f2a078401d8c07242c7e46c36a1341218994e0605017d2904b3602a580a010270e1892c20460010220367809) 0)
    (.leaf (unpackColumn 1 0x82c) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 66 0x136e5cb9a6167d3304a8b649d51f14501d26e69e2611cc352ce1f39652c3829512e372925c05c242d2456ace259c79cfe16338d0b2bf28b165c32890231e2470c0a59e50a15cc45072071816889c27ef010be471c5e9b442f333f1a27523b666930f3741a18b206e59a4c64e02ac104de28f16cd0f8b534d2ade36849e342670254a2658ee0b1072c58504c2c97943c2b923915b1e78ac8f39a2a35634250255a10232524a10a8a6c4538304c9c129e083892150428f65114428109304099c89fbe079981da007266a6c46ee5e134bcf8990206178177f704b3c02aa80a550262280922e0441010340349009) 0)
    (.leaf (unpackColumn 66 0x1f2eec0822967971255b0d49d09b010af126cf5a1b11cca538089396e9f992953575b292b423a4f79244b9484e1c7a39e82838d9d39128a7d71e28880d4ab670e0540250892fd4504a181811c28227e78b0be5a045e8a0c2f12873a47023b72ca43d374c80d5846e7638a84e09d2ba4df2b816d18e8b589616d9368989c62668de1426418f0b15a8058300aa497946e2b958615ba4d0ac2a2183435635936254855df2523b20a8aa7853ab04d94129abda892126628e1c01441410c104068c89f5807a081d0807341d3046da451351dd0991c063601784884b0202b6c0a1902680b892ca0444010560368009) 0)
    (.leaf (unpackColumn 1 0x82d) 0)
    (.leaf (unpackColumn 1 0x82e) 0)) (.node 1
    (.leaf (unpackColumn 1 0x82f) 0)
    (.leaf (unpackColumn 66 0x304b3653b8167c7ab381b049c0a532b91d268f046dd1cc458e4e3396f6a0729455a592925b0af4cc1246c8b36e9c756113d538d042a128b284d428910b94ba70d3d43250a1c3c8505bb91807ecb727fa0c0bea1205eb6462f365fbeba423b89a13af3742d12c2c6e410a264e1d40c84dd49116c56f8b596d4357369745d826670b81264a8b0b10a90583e310c97aabe2b920a15b78b8ac6cae7ab357a94672553c2222530688a88354538a04cf012bc674492119028e7381456810b704104589f2e07a701d160731982446d452135a728998e0604817cb8c4b2b02b880a400260500920e04418102e0355809) 0)
    (.leaf (unpackColumn 66 0x42c0eab96d67c3751f2a049d3288c2a9526e4cd1909cc8a98b3e397941812943812929359c829b4924280085c1c7cb0c9c938c04a1c28b5535b289183ca3e70f3867250b166565041ba1811ee3427f7a50becab05e944c2f17931c05a23b6f8ec3a374551af426e75e34a4e3119be4dc76a16c7ef8b584650cb368dc6b52664253d264b988b13c8c5822209097b0ba2ba58815aa5d0ac382100e357a064b2553ecd4252fd00a8ca6853a204d5412990efc9268c828cc88144f010df04109389f32079e81d640700818846c2011349e90992406238177a484b1502adc0a1f0275b58921a0470810bc0352009) 0)
    (.leaf (unpackColumn 1 0x830) 0)) (.node 1
    (.leaf (unpackColumn 1 0x831) 0)
    (.leaf (unpackColumn 1 0x832) 0)
    (.leaf (unpackColumn 1 0x833) 0)
    (.leaf (unpackColumn 1 0x834) 0)) (.node 1
    (.leaf (unpackColumn 66 0xaa309b0a0b967b5ba426d149da69a314212694832181cc7314d9a39694443295ade4b293356a74239241bd04df9c78e6588938cfc09e28a19ac9288701656c70d78c045085969a505220180491d327e7b30bec65c5eba9c2f2762c2f40a3bcf6f3e53757a0b4786e54e1864e2f9d8e4dedab16cdcc0b59929b06368ea251267823052653270b1370c586a1a44978b522bad6a15a6a38ac865a062357b154c255540b22524800a89b60538e04d1412b039889213d228dbe1145a410cf0410c509f0407a001d82071d17d046d61c13514f899820629817b24c4b4602a340a14027029892ba046a810400341009) 0)
    (.leaf (unpackColumn 66 0xd8fd53e849967ec323739449d8f024988926d118fe91cc90d4c6b396269932940d63329270c401775242ec94329c77eb505038cb918c28a77532288599b21270f2968a508e6740506ed6180295c127e4a60be8a745ed0ba2f1f4ca6e2a23b66f758e374246e11c6e64b6064e23a37a4dc11916c7c88b52f92ba5369a6a61267562e32653500b1c878586a7b1897e6482b948715b62f8ac425d694356591e02546a225252e8f8a8589453b804d0c12a5724892509228e5441449c10a8041b2309fa607ab81d58072e17a446dcd813492f09942062a017b0284b0902a940a0f026ee0092ac0460810cc0367009) 0)
    (.leaf (unpackColumn 66 0x3a8b0133589678fc9735ea49d48fa3995926b33a0e31cc630225e3971926c29506ca0292c016c96bd242e3e4431c7231171b38c3a92d28b62f592891c7176070d19a70508d000650683618085f8a27e8810be1d4c5ee9422f108dbd620a3b8fb1137374df5a03a6e5384264e04d9384dd85016ce260b545a68ca36969a302671eedb26512e8b16b0c58593f2897c8462b8e3115ade88acab6356c356211a825566f662522c58a8425853de04cc4129d1700922f6228cc171452c109204154a89fa607ae01dc2070ccac446e4e81340d009980062e81746684b2c02b1c0a390279d2892ae045f010180375009) 0)
    (.leaf (unpackColumn 1 0x83c) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 66 0x978c1114f6167d1ac09d5a49c0c9cba25d2689a56141cc9d70042396b76082948940e292ea94956e1240726a211c7c940abe38d5e05128a6f196289b16a71e70f096065088b6c6504aaf1805472c27f3c88be1c205ee90a2f09d092311a3b1161ed73744ca19566e539a7c4e254b564dc13616d9528b58477211369343bd2675e0be2645da0b1c114583a30c097bbb02ba8d615a5a60ac14a969035603105254a8fad2536cc0a880dc538304c6c12d1be5c92366228dcb41455c10910401d989f8807b081d0c07202d5246db61134d9c0991e062181730e84b3002a440a3f0271ac892840445810200367009) 0)
    (.leaf (unpackColumn 1 0x83d) 0)
    (.leaf (unpackColumn 1 0x83e) 0)
    (.leaf (unpackColumn 1 0x83f) 0)) (.node 1
    (.leaf (unpackColumn 1 0x840) 0)
    (.leaf (unpackColumn 49 0x6203600c893e8001200e74904d921cd496ca14c8006f94b4f14652582324b63055ce4572990a3894630a311b031599b1890ca4628686c8c2929c608b080a218bf240faf83d360f29026e90dddfb6d49d07004c9c89902e28e516e901b3506b6f48b26820c8b371585917062fa70afa20b9e82d1e0b126cb04ad6031540830a98c0a140274a50523a04760112403ede789b4c0698019c805aa812) 0)
    (.leaf (unpackColumn 1 0x841) 0)
    (.leaf (unpackColumn 1 0x842) 0)) (.node 1
    (.leaf (unpackColumn 1 0x843) 0)
    (.leaf (unpackColumn 50 0x6003400ba4fba0060039d1dc97227353555653203f5052c6971948740c97b69cd1390c136128e6043d28da058c59b0c62314d54a1ab8e30a62318230206bb82fd103e5a0f4283c98e5591377a2aa6274e6b442724dc0b81a245bac06c281a89d0a49a51802cedc9164fc18cb0609980af6a0ba282dba0b0c172c4ac8211553568a9540a288277b98523504640111b03eacf89b2606ac019ce05ad812) 0)
    (.leaf (unpackColumn 50 0x35800001da4f4e01f0039c58061b6736bdec8531f986c52c712194b128c9106804339195caf28e4469d28d8010c59f08622c7394a1b46830a0831827820054a2fcd03ece0f5703cc202adb3764af15274024362723ea8b892045b8b06d201a8a00a49a10b42cf0031648018b7060a080af1e0bb502d780b01b0b44adc43154e130a9340a2b827cf80525704648116503f56509b3e06918191c05b4012) 0)
    (.leaf (unpackColumn 1 0x844) 0)) (.node 1
    (.leaf (unpackColumn 1 0x845) 0)
    (.leaf (unpackColumn 1 0x846) 0)
    (.leaf (unpackColumn 1 0x847) 0)
    (.leaf (unpackColumn 1 0x848) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 80 0x558c3d7c8c56b110e267a33804bd32312a5089c7885c9c59cac6c9226e720c029d6d5cc3cc54375e8b0153e6797468072731418694522429f449136932e9268a085621efa2410419c5ca6f41f3c79738c581b7405e78ce9664766e28568afada31a71206688cada14b34b5b3af0debbc255d8882d0b3c60800d9a22d04c69247abdd5807063c20ead0a67f6aa0837216abe6d2a99c7b715ec6940a8a560af3616b5273d59847443b29128190795f16774da7c00c2caa104ee61866425e0aa0ce19dcac80b951acdd3584344b9556c331390b8d72b55838f3384c20b9768ea655665f665667051ec52412ac665364938d98cab132c831528b95853c8e182e433d9785870dca3c2ab85686d0261655a4846b340deaac24b68e4914d662756dc6a999a92396546972c4ecf3e8652d6c483efb0aa878c0929423953a4693695c44d38a27463d12a50d5b027b9a9925e479e73ab6a8c0e0b23c782545b0d82a70d1085783e2be440aded57c0c129f124682ad487a2d967a5ca1d6c801cb8e872acea8281968ec6e62e0e1030b534f94cc250b0a99d76ee430c862d8a14ed7a178478bb282314b385f0726242b06540bd510a224e547244266ab21415c0292d74e494c6845bb14645d210ae7b56231e587ce3063a90dc524120d40d5d52318e63026662ca5c9d48c53a0289405413248124e621735121cc3c7a0dd818627408a330a2c728208a483d207ac531205524cc202134880) 0)
    (.leaf (unpackColumn 1 0x800) 0)
    (.leaf (unpackColumn 80 0x9a59a03bc41e471513cd236f98a1c1469e725bce7486891813cd1ea5b277ce00b4cc0499496a54234b726715896fd654542c5be662b2561dcba63150b99e450154a3316c89a3b2940675aced5a3479875dec86b16d99b69aa465888d6203411c0468695ed62a2cb2c25a9e9dc9e0160cdd2be2a34804ea15459032bfbe1ee67ca8fb4673062b23d5491d1ac88f1ecbd46d61345a9dd82483e451855d9d631946c0ea7559ca8013568f94ae00c536b6b1456eb6b907c5d1b1c48db3d746ad723601a5b1a66902ec638d18ab30c77133b4715954945f3b646216adc8a91185b62fc9318eabdf21c1434a2e2b58407968b6ca03b0f322c0a2e84bd1b11b2b7ac6faa07315515814702872aa6f43170eba289212ee98e89e0d94a78d345714881a5c016b594b95525c7478ade446447d6a99d114d6042f9a17d22ec434166fe042750fbe3d76699e433e52233a4ede72267041eb4102ae536514b318d10d4794850d14326da55ce6626b81a48cba7999df0342cbc020686548155ae0ca6c1aa4c99300165d0c484b1953b4cc8d9490ef990343df10fb122410ec634dde31ab5bdd218bade2217486b52157204b746271825a4205050a41c7537841b44a40415f67108a0d0831f24415ebc2056800) 0)
    (.leaf (unpackColumn 80 0x84719901a69eec7513cc2dba10eba682de75d57167ad405adbcd69136691a6e6b4cd22e84850683b4b42231cb51a5651e6d4a1d182b262ba0ba538e5715e44cd236f6b34b1a3a9d452e43d615a352890140b46b15c87c09b138588488aab61eaea68600c39af4f52c2b9a174ea43160be0f880354814a34000fe8abf2acb446008f90984a25c23da8164c58e8f0fd36d6d3a17579ddd54b262cc71b19d52a58af6762759cd729249ca66ae159112aaa9156f09129b2091b2d1d74b8e46b661dfc2c020a669a21be0f29f2b3796d9a65b615940ce09d07462024353d8d1837907923ea6abcfbfb4fd722e435c720568b4f8e73917a2c47502e14a60eb2b73927b3d91d553c7c816ea30aa5056966caa28a3a5d078689ef5fc84cd308d48001a5687eee3660d5214575168b44690a48252511196890c1a1279403d3407672e509d0fca5000499ecca334733ac03632e670c0e8cc5d9553663021cd1d0d118da580d432e5d2a20660a9a3038cbe2b06a9cc42ce2c101a65401e60e4ca66b23ca19324dd3996884a1b82d28c8989c13019065b0490fc620210e6e8c5c131aac348218248392179721921490a83c6624c4b80422c242641ca602041ae2192414a101084e7083a6744144062049000) 0)) (.node 1
    (.leaf (unpackColumn 80 0xc9423dc63223448313db222eb29b040c9e7047edcfd7c174fbcd93b1e0e147a2b4c5f329090560434bc4874d67d41651dcce1189b8b24c452a4069315a9e4166cf750c3b61a3eb306dc808da5a33e9d68cc67eb14dacacd0bea589004cbd8b58c2687b173da3260ac27f1ec9fab6560babcfd3c94815509a7e6cbabf62f6f023a8f8dd8ab44123d553c3463c8f34b3a6e9016c851ddde539a9dcd8f19d243d1efa95e199c9a17895176eae094b038dd5a56f1c74938b51b55687e46846a2423e29566a9668f27c982824ab396ef59bd051595728c7199462127940f4d183c0d91a1628abe2932288422eab645a7068b59506b2cc22cbbb24a34ec8132b6194ee0665155525a132a36eaa5f331f2a9a2845532d66089f3ca0ae8d309a12b29a5d69e883803152228074ebb447886cd3ae111191438a1a1b1694123402b438c70d0fb65c51c99e8cb2c1c33a09d25d467043831b2a245378a8611b350d37b8f04824326f39800661b4e1f74cbc0a0e09e542d2066ab4654d1d9af8ca69072e619379a459f6e84a1e1b7a8c88ecd79099023a5210f7160b90e2aa1b8331a84cdf2191a643217662a0214d2e468a627655984225689041e7509c4192195c417124109148883ce184155862058000) 0)
    (.leaf (unpackColumn 1 0x801) 0)
    (.leaf (unpackColumn 1 0x802) 0)
    (.leaf (unpackColumn 1 0x803) 0)) (.node 1
    (.leaf (unpackColumn 1 0x804) 0)
    (.leaf (unpackColumn 1 0x805) 0)
    (.leaf (unpackColumn 79 0xf860e5d8c35facf3dd60cc98b3f32d3b5a93a298570ed35beb058732e59951e263b1632cbbb58fddc092ac5e6230124979167a741417b486ebb3d4445163e0d218d4da8b1b22a6c72f24540e73cb3491078fb6324db58742e84994921479044a1c482261264070080f0c5a2a3f7a0874937ce2954426f65db54b4de381408286d3059d8a96ccc85aeae83471fa88df572d21de57651c34d418b3346e0582a726d84d8d178dab812cc9904aad04e6383ca2335f0580ec68c9618beb0d8b09232d1b0d4f3017728bcad87154d70b5da1e1ad4a3459535861ba7a07d4aab922ea364a8a8d9b9b26c229d4847a2351a240a1a69eb1f06499494b449541b6e74aa24a18db9b346400391868b658484868ec34480f280e8ccf8d94c08f1f8e488ee46af48e37c907263436a02db0c66b4bfd710ccd4bc948c0966e88bbc32525196577339155926f114252e1113119440c325848b52226db4622054588f8384472a8f30869d0623052e11624888a80098909a414443eac21dc5d10c8c6085ce0102003160086001) 0)
    (.leaf (unpackColumn 79 0x9c1c0444f1216ef3e909c8643e078d3a23e9a2a64a1ed366354545a5f5988c8cd9f9d4acb0215c35b492970916981a49acd66c0d53cb348b31d85aa69d63dbcacd3af56b1b3a0d2c53a45b1117e140910bbf9946967586d64d3554921193f4a285482787987a701eb22ab0b23f6d4e5dc37c559db5a6f53e48a38de4dbd391afd9419dc996bf31cbaae995d8a261e55739da648c351c5d5aca82e46eda1a5126daf92280cdac79f265518ead3660268f0a33843d4ecc28c91bc5350d8b90ae281b025b1a95008be60a3250d73928e0c1adc4f6e45358a82e2539142ab18441aa488a9dbc6c5a3a29ce2ca28351898aeb469db8e26499ac850494c4852d30224bf3e0203461873d52689bd1464855a5544814006fa0cfdf8cf48f5a54208ecda4708e27595e740437490ba22668f398f20cce393508c074ed88beac09ea1963add81151061d1142b31e1138a5a9b63252a04122344c5922185b08fb53c47311f5486b6d4232b83116fcf08a5d7df909730044117021e74710c90888562012a00326008f801) 0)) (.node 1
    (.leaf (unpackColumn 79 0x11f3296a8a6a40cf3e9a23b7059dc0d3b199c80b484c8d3741dbe38fd75986d6390a02e2cbaef0e5fb49285413f1d02490c1aedf1586534886c18374071639cb482a0c92b191eb40a3424558c4c0a1a9131950a7d4df586a6cbe94c92169cf2d365483840df7c702252872efa3fcaca4cf37ced7bc626f553a2c4cde32c4864b985219db1b88a35eceae83e8d75a3675732919198011c0a471e30c46f38a6a966da49a7584daec8af1239b8ad0813d32e2233906841bce8ca812ce84d898a51af9b067631c5328bca9e8160d75890ed49ad76f6116358343251455caab62cdf8f028ab050b0ce22294f3e3273513159d1269d1b742499218b8495d05d90502247ea1a9c34670c32b668a9a2384864027048091a6154cf9a75488f5b232c8eac14dc8e6a6b852af4361f3940e66983b952cccc15eb88c17398c8b84635b299693ae991521557114a9311113ccb71da32519e02223909b52217d108f39ac471bcb248689ca230662116c1788a8da0c109145444625621cd6810db18885b6011e8036a009d801) 0)
    (.leaf (unpackColumn 1 0x806) 0)
    (.leaf (unpackColumn 79 0x170586a29159b38f3df6845728d65cd3a30385a11554ed373b9c40dfcc598b95d14e023acbd9807a78e928b9e6b5622496c0b5e0cf495b482e1c54d91a563d476d2612c6b18438a30dca45149c286ba910d5f5f0af4a5876e345817d210b1e05b4148261bb3127024801d79fa3f6d22a2c37d4f2db006f63c335a0de1e78a6dad234d9db5ae15841acae9ae92ed74c25732362c42491c4d528920346e29d4f126da0bf26d8dae20d0eeb7aaad1a832aea2233d8d67af428caebad624d899be96b9b0265e42d2a8bd0405094d733cfa511ad9f05dce3582228a3152daab7e40b013e8a9369c8a45a2982d1aa435146dbc8069e5ce1849abdea44958af8d353224a03879434710f9b2a688dc49c4873b916482c0f6af0cfe747688f10c8988ebd5ce48e5186e0e294368d7d81e66a6130704cc897f188c3fd0708b8aa4a1919631af391546d49114d89351138b5d2c8324ec4b9222f629c220b1d88f50ac47307d5086c59e23220e1162c408ad91f090998d844052621f31e10d04e0856601018037a00a1801) 0)
    (.leaf (unpackColumn 79 0x9a46631864559af3dde11b571053ad3aca30cdf49508d36ee3bed51335995f5b72ccc22cbd48f15a9692a0ae82e4ea4924e99b9af928b487825209085963d9723966834b1a496d72d22450970e5ea091179320018b15872721974ad21316280e0b4838eb8a5c70306cd728223f2cc708237cdf3d9206f69df4b3cde174af9c4f6d919de7d05dc8070aeb01b021a9875728edc818491c24a89e4d346f5544aa26da0cf951cda961719d4ed2ad2c429d1c92330acd99d968c838d161cd88b3c3639b0cc10963768be76aac48d71d9b0939ad486c66a3581ab0b51a40aab10d289d8c8a889140b9b229b20cc2f3502e337a669e8c4d249b6427e494e61ccda62249e0273d3463429fac68a10f82486db5c44806327b08cfd2ad0c8f5972648e86c6b88e519291239437554bc5e669c2d4660cccc19648c4a51488bebc7060996b370d115af664914282d591382f18203243ebde222cef0e2201db08f3570475ec92086845c23076111600a88a6e66c909493044177c21f52b10c8418850601068036a0095001) 0))))) (.node 64 (.node 16 (.node 4 (.node 1
    (.leaf (unpackColumn 1 0x807) 0)
    (.leaf (unpackColumn 1 0x808) 0)
    (.leaf (unpackColumn 1 0x809) 0)
    (.leaf (unpackColumn 1 0x80a) 0)) (.node 1
    (.leaf (unpackColumn 1 0x80b) 0)
    (.leaf (unpackColumn 1 0x80c) 0)
    (.leaf (unpackColumn 1 0x80d) 0)
    (.leaf (unpackColumn 1 0x80e) 0)) (.node 1
    (.leaf (unpackColumn 1 0x80f) 0)
    (.leaf (unpackColumn 1 0x810) 0)
    (.leaf (unpackColumn 1 0x811) 0)
    (.leaf (unpackColumn 1 0x812) 0)) (.node 1
    (.leaf (unpackColumn 75 0x204e1383cedeb4f6d3c4eb80596703978433a50b370622006ea4c1cb6f09bc92d9a59ec4e56bb125c1c980cc6a32b75645d4b5e1e748e72f5541912354755261c5b48eea4388a2244622521b26a1719c23e58dab382d2e57280cece1746fd1c1c44fb644a44f5f10864f2f60d240922577552cf568d1d10591d1c84724d09db86e33c1d3acdbaac1749b6aa80c9a944e9e1154683c088386ce5ecc91cd93022f098c99498986b9d6221af6692612e7e94a92d22c9f12c3926458888ac2587a18d54e67b039a9104d41286a64792714c4530c062958aec820d21d0ae891c078389133ac28616b1400962b23e42c09ea8804edfca271e248740cd9b09408d32d4888cc97e2620af12eaa40322c8a60959b644a5d9424c2e63c44b63012344e0901803d580e1ac8469e0192005d30149440893a0224007b401b5805) 0)
    (.leaf (unpackColumn 75 0x654905e18c4534f76d212b2071672fab8875314b3740b7331024c62218a7d092c14958b8e54217b329c940042998b5d642964e0f6848f2af246639231d1e2e29c524ced0938861c04991521e7b0e2a9c296f99ae383a6834280f24ca686fc9ac464fa541404f6c31624f29c942b5be357704729ba951d14b47115b4738a8c93c6e188d6c44db922afc9b426adc9ae256500b5468444d7ae6cd5cecc8cd903d90c98bf46c4985a76aca1af2280f12ea66b112d301de92c302f414568acecfb330d513cb0141a94d8041284180b9274e8453090c294942a348d217093891db34a89157b02867b71406f28423e19c09e211c4ee87427064d5d9ccdb7524c8d562e7c8caa62262a1612f3629722d87289554c84a328a24e1d5c04496d012226d0907203ca80e0ae046890185c05c60142968890a022f8073a0188805) 0)
    (.leaf (unpackColumn 75 0xb0c762b2e428b4fac7cf06d25d673bd535b1baeb3729842e9724cb4d59e16a92e5d92360e502944f29c94b918542c9d643a673e04648e2985d3955233f167879c5a908888388a35b4a78921aace6a61c297109683837f6692815e2658e6ff236044f82476c4f4632524f2a280551dcb57759862251d1d2b0912b9a4733ac686a6e2aaa0c28dbb733ac9b0a8f3c9ab56ad9f3546900f0ecc6cce30401cd94520d498b98468986492a069af76c5412e30d5492d04f6c12ccc721d10e8aedb68510d502051ae1a917807928033c1927bb1853386c2961b704a8d20c572491981060915c6c284aa91408e5e623e09889ed9004ebf00272051af54cdc1aeb48d3fbeec8cae8226324912e40aa822c9418952b6c4a559624c436b444911b12318b8906003cc80ec86c46bf018a405a10153738892c022580726018f805) 0)
    (.leaf (unpackColumn 1 0x813) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 75 0x5770c36d988634f92bc227361167553400bceceb3506a09564a4ccd340e82292ed2a3610e517b6bd39c926a683d398164326e7469848f5665726fd2368d146b9c5bb72b3f388faa15836121c1959139c25b3cd4f3827684128022531c46fe068824f8527724f44e0b84f0eba3b6225c577784dcc4f51d5d9980c8047255c45a06e27b89f20dbc459889b4c57749ae1d04c2df469087b61e6cdcd7d1a0d93ec9b098d24e8498148b06d1af1a29192e4536d92d3accd12c8845994c68ae1474c00d564138759a95ef1f12852db4927150853296229750f9c9cd26185649188b60c916b7628538f1404114f23f0cf09e21784ea0c82720d82178cde949248d038e8c8c8eae262ddd12ee9dbb22d8580957a944a29a824f15b1644b0051226c5090be03f100e5c644695018b005de01424d889ae0210007720193005) 0)
    (.leaf (unpackColumn 75 0xc61621e3e005b4f3d61bbac89967422c454b27ab362a69158ca4c48d74695492d3debd34e5248ca041c90f3d7308119642a9b1eeda48f7d7db08e9230964c131c5954f425388f16d63c55218f8d2009c2aba72dd382a053628185e3d326ff3afbe4fa94a264f590f744f2a0b8559458576198b6b9691d4f4666f45472d23d0a26e092d6094db89217c9b608a349a937e70fc846884ca0246ce62c86e8d9215fa098ba0454985d1106f9afbb63612e7056e92d0e88292c94ee696a88ac0a07efcd53546bae1a970dc0928668509275534532d9e296ebb4860d224a65c91e4b924912cba28709714045c5623f89a89e11a04eb26c27333faf30cd8e9cd48d37961c8c9a542631af12edd35822c69a09538884a4d0824dc2898449a5f1236280907c03d800ea24c46df018ec059d0150d9089c20221007ba01af805) 0)
    (.leaf (unpackColumn 1 0x814) 0)
    (.leaf (unpackColumn 1 0x815) 0)) (.node 1
    (.leaf (unpackColumn 1 0x816) 0)
    (.leaf (unpackColumn 75 0x3ef9639ca6e934f06e65a107156720ba917d790b35d310aaab24c7d8a8ce5e92f6322710e50dd051a9c9a7261eb997d6410611961c48ea34203fa1231b405b21c5bf90f1b38891e6a7b0921bc72ac79c2363ec27382dddc628145d379c6fc4ba7e4fa3ec4a4f4fba4e4f0c3c86cdfba5771071fb9391d6bcd89a4e47250023086e018f9d80dbbe92709b23503c9a94bd8d8a74698cb50326cc6db8e84d935b0a098c242a8985e265489af4e0d092e384a812d0c36092c8726000a88aea2048d8d52fcc0439a975aaf9284104092737845310b82966211908d2082d2c9196a188913b9a284e10141a45e723e91589e4ba84e889627301b4580cdde80208d4f8ef88cbf0a26253c12f5500122c64089597704a613e24d6813644a0a112248e090ce03db00e372046ad0195c05d7014bc908968022f807ba01a4005) 0)
    (.leaf (unpackColumn 75 0x3165729c2ed6b4f1d55a4bbcc9673a9906aaf3eb340377b88524cd8e53990292c6392e90e559d2fc49c98a3001aad7d64437b09c1c48f6d3c8a00523652a4b51c5500a01a388d4629586d218f116ee1c2b1a8e0d3831ec1d28162d8fa46ff3d1624f9300124f5808284f2e918b1cd0b5762416155411d699b214d6472b2358cc6e03263598db849ecc9b111d289a824c67094468997d2c86cc242042cd908476498a0cf5498329538c1af1d8f112ec442812dae5c692c74d250ad68af4cb9b10d53d8f8719a9d3999128befd8927390853414829520bbc58d20e0e0491a4aa0091262c284731140defcf23edc809e1e184e9e38271eb07464cddebb748d42a6948cd0c226243912ebe88e22d08b095c2f84a316224db6b40449c631231f0890ce03c180e853446bc0191c05ad0144b48896c0216007b00181005) 0)
    (.leaf (unpackColumn 1 0x817) 0)) (.node 1
    (.leaf (unpackColumn 1 0x818) 0)
    (.leaf (unpackColumn 1 0x819) 0)
    (.leaf (unpackColumn 1 0x81a) 0)
    (.leaf (unpackColumn 1 0x81b) 0)) (.node 1
    (.leaf (unpackColumn 1 0x81c) 0)
    (.leaf (unpackColumn 1 0x81d) 0)
    (.leaf (unpackColumn 1 0x81e) 0)
    (.leaf (unpackColumn 1 0x81f) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 1 0x820) 0)
    (.leaf (unpackColumn 1 0x821) 0)
    (.leaf (unpackColumn 1 0x822) 0)
    (.leaf (unpackColumn 1 0x823) 0)) (.node 1
    (.leaf (unpackColumn 1 0x824) 0)
    (.leaf (unpackColumn 1 0x825) 0)
    (.leaf (unpackColumn 1 0x826) 0)
    (.leaf (unpackColumn 1 0x827) 0)) (.node 1
    (.leaf (unpackColumn 1 0x828) 0)
    (.leaf (unpackColumn 1 0x829) 0)
    (.leaf (unpackColumn 1 0x82a) 0)
    (.leaf (unpackColumn 1 0x82b) 0)) (.node 1
    (.leaf (unpackColumn 66 0x15407ad64d967c496c170c49d66c59021926a4092029cc6175f5c396892b12941d3c5293533bba6d9243a482f59c74c3ce4438c3663228adedc42889f1e7a870f1d054509fb7c8506eba1812e74727f0610be60085e8f6a2f04acbce5ea3bbe2c7a4374d21e0746e6dae3e4e2da0444dc73616ca4a8b57187499368b0d9b266449da265b308b15e705848a86c97e5902b923815a1a30ac0f8f1413573e7632556b002252f038a889a453c604cc012d95ef8926c0428dfb5144ac1081040fcc89fce07b601d64072657c446c04b1356880996e062601713544b4e02b800a37026e558922e0471010cc0363009) 0)
    (.leaf (unpackColumn 66 0x7411cc93ca567e63f51cb549c314e8ce912698084661cc3811aa13974ea9a29412809293782677069243dae60e9c72c0686538d7843f28a49609289102273070ca681a509e964450674c18061d0827e6cb8be4af45ec1022f324a4698923bc17ed1e3743c385a66e431d944e0b15d64de8e816c6f60b5a8802a53695141c26736225264d988b12e90580f40b097b10a2bb58915b1688ac7cb4f1e3572e3e12547a16a252cac0a8d88453ba04d5c12ce696092186a28d0451459c109604084c89f5c078881d8e072621c646efbe134dda09968060e017a6244b3502a900a1b0277ec092c20445810800364009) 0)
    (.leaf (unpackColumn 66 0xad5a438351967b18699c6a49c729940c3126ae300d79ccd870b3f396d50a329471ae329376adad135240f659de1c74001cea38c4ebea28b9cc05288f008d3470ec3a2850a0e3ca505ebc180f4d9627ed140be77885e80382f280ed19caa3b4e39a0c37512c553c6e5dd1664e2bbd064de96316d5e80b59b050b1368725cb2666cec3264c508b13c04586604d097932a2b9b4415a4668acd49d604356030d425452d202527408a8be5853d404c7412e3b0fc9214c628e9dd144fc10b204055189f2a078401d8c07242c7e46c36a1341218994e0605017d2904b3602a580a010270e1892c20460010220367809) 0)
    (.leaf (unpackColumn 1 0x82c) 0))) (.node 4 (.node 1
    (.leaf (unpackColumn 66 0x136e5cb9a6167d3304a8b649d51f14501d26e69e2611cc352ce1f39652c3829512e372925c05c242d2456ace259c79cfe16338d0b2bf28b165c32890231e2470c0a59e50a15cc45072071816889c27ef010be471c5e9b442f333f1a27523b666930f3741a18b206e59a4c64e02ac104de28f16cd0f8b534d2ade36849e342670254a2658ee0b1072c58504c2c97943c2b923915b1e78ac8f39a2a35634250255a10232524a10a8a6c4538304c9c129e083892150428f65114428109304099c89fbe079981da007266a6c46ee5e134bcf8990206178177f704b3c02aa80a550262280922e0441010340349009) 0)
    (.leaf (unpackColumn 1 0x82d) 0)
    (.leaf (unpackColumn 1 0x82e) 0)
    (.leaf (unpackColumn 1 0x82f) 0)) (.node 1
    (.leaf (unpackColumn 1 0x830) 0)
    (.leaf (unpackColumn 1 0x831) 0)
    (.leaf (unpackColumn 1 0x832) 0)
    (.leaf (unpackColumn 1 0x833) 0)) (.node 1
    (.leaf (unpackColumn 1 0x834) 0)
    (.leaf (unpackColumn 1 0x835) 0)
    (.leaf (unpackColumn 1 0x836) 0)
    (.leaf (unpackColumn 1 0x837) 0)) (.node 1
    (.leaf (unpackColumn 1 0x838) 0)
    (.leaf (unpackColumn 1 0x839) 0)
    (.leaf (unpackColumn 1 0x83a) 0)
    (.leaf (unpackColumn 1 0x83b) 0))))
    (.leaf [] 0)
    (.leaf [] 0)
    (.leaf [] 0))
    (.leaf [] 0)
    (.leaf [] 0))

def degrees (r : Fin 80) : Nat := Nat.shiftRight 0x1122331223323343444122334423344344423344553445545553445545554556656665666677778 (4 * r.val) % 16

def cols (i : Fin 4) (j : Fin 80) : Column := (lookup data (i.val * 80 + j.val)).1

def hints (i : Fin 4) (j : Fin 80) : Nat := packColumn (cols i j)

def validityCheck : Bool :=
  (List.finRange 80).all (fun r ↦ Nat.ble (degrees r) 8) &&
  (List.finRange 4).all (fun i ↦ (List.finRange 80).all (fun j ↦
    fastBoundsCheck degrees (degrees j + 1) (cols i j)))

/-! ### Fast kernel evaluation of the finite checks

The Boolean certificates below are evaluated by the kernel. Each recursor step of a kernel
reduction is far more expensive than a primitive `Nat` operation, so the checks are routed
through recursor-level evaluators (`unpackF`, `packF`, `walk`) that are proved equal to the
specification-level definitions; one evaluation then certifies both column validity and all
six commutation checks. -/

private def expandF (n v : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih v => Nat.add (Nat.mod v 128) (Nat.mul 4294967296 (ih (Nat.div v 128)))) n v

private theorem expandF_eq (n v : Nat) : expandCoefficients n v = expandF n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    change v % 128 + 2 ^ 32 * expandCoefficients n (v / 128) =
      v % 128 + 4294967296 * expandF n (v / 128)
    rw [ih]
    rfl

private def unpackF (n v : Nat) : Column :=
  Nat.rec (motive := fun _ => Nat → Column) (fun _ => [])
    (fun _ ih v =>
      (Nat.mod v 128, expandF (Nat.succ (Nat.mod (Nat.div v 128) 16)) (Nat.div v 2048),
        Nat.sub (Nat.mul 109 (Nat.div (Nat.sub (Nat.pow 2
          (Nat.mul 32 (Nat.succ (Nat.mod (Nat.div v 128) 16)))) 1) 4294967295))
          (expandF (Nat.succ (Nat.mod (Nat.div v 128) 16)) (Nat.div v 2048))) ::
        ih (Nat.div v (Nat.pow 2 (Nat.add 11 (Nat.mul 7 (Nat.succ (Nat.mod (Nat.div v 128) 16))))))) n v

private theorem unpackF_eq : unpackColumn = unpackF := by
  funext n v
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    change (v % 128, expandCoefficients ((v / 128) % 16 + 1) (v / 2048),
        109 * ((2 ^ (32 * ((v / 128) % 16 + 1)) - 1) / 4294967295) -
          expandCoefficients ((v / 128) % 16 + 1) (v / 2048)) ::
        unpackColumn n (v / 2 ^ (11 + 7 * ((v / 128) % 16 + 1))) = _
    rw [ih, expandF_eq]
    rfl

private def packF (c : Column) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun t _ ih => Nat.add (Nat.shiftLeft t.2.1 (Nat.mul 352 t.1)) ih) c

private theorem packF_eq (c : Column) : packF c = packColumn c := by
  induction c with
  | nil => rfl
  | cons t c ih =>
    change Nat.shiftLeft t.2.1 (352 * t.1) + packF c =
      Nat.shiftLeft t.2.1 (32 * 11 * t.1) + packColumn c
    rw [ih]

private def hintsFrom (H : Nat → Nat) (r n : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih r => H r :: ih (Nat.succ r)) n r

private def walk (hs : List Nat) (r : Nat) (v : Column) (neg : Bool) : Nat :=
  List.rec (motive := fun _ => Nat → Column → Nat) (fun _ _ => 0)
    (fun h _ ih r v =>
      List.rec (motive := fun _ => Nat) 0
        (fun t v' _ => Bool.rec (ih (Nat.succ r) v)
          (Nat.add (Nat.mul h (Bool.rec t.2.1 t.2.2 neg)) (ih (Nat.succ r) v'))
          (Nat.beq t.1 r)) v) hs r v

private theorem walk_eq (H H' : Nat → Nat) (neg : Bool) (n : Nat) : ∀ (r : Nat) (v : Column),
    (∀ m, r ≤ m → m < r + n → H' m = H m) → sortedRows r v = true →
    (∀ t ∈ v, t.1 < r + n) →
    walk (hintsFrom H' r n) r v neg =
      (v.map (fun t ↦ H t.1 * (if neg then t.2.2 else t.2.1))).sum := by
  induction n with
  | zero =>
    intro r v _ hs hb
    cases v with
    | nil => rfl
    | cons t v =>
      change (Nat.ble r t.1 && sortedRows (t.1 + 1) v) = true at hs
      simp only [Bool.and_eq_true, Nat.ble_eq] at hs
      have h2 := hb t List.mem_cons_self
      omega
  | succ n ih =>
    intro r v hH hs hb
    cases v with
    | nil => rfl
    | cons t v =>
      change (Nat.ble r t.1 && sortedRows (t.1 + 1) v) = true at hs
      simp only [Bool.and_eq_true, Nat.ble_eq] at hs
      change Bool.rec (motive := fun _ ↦ Nat) (walk (hintsFrom H' (r + 1) n) (r + 1) (t :: v) neg)
          (H' r * (Bool.rec (motive := fun _ ↦ Nat) t.2.1 t.2.2 neg) +
            walk (hintsFrom H' (r + 1) n) (r + 1) v neg)
          (Nat.beq t.1 r) = _
      by_cases htr : t.1 = r
      · have hb1 : Nat.beq t.1 r = true := by rw [htr]; exact Nat.beq_refl r
        rw [hb1]
        change H' r * (Bool.rec (motive := fun _ ↦ Nat) t.2.1 t.2.2 neg) +
          walk (hintsFrom H' (r + 1) n) (r + 1) v neg = _
        rw [ih (r + 1) v (fun m h1 h2 ↦ hH m (by omega) (by omega)) (htr ▸ hs.2)
          (fun u hu ↦ by have := hb u (List.mem_cons_of_mem _ hu); omega),
          hH r (le_refl r) (by omega), List.map_cons, List.sum_cons, htr]
        cases neg <;> rfl
      · have hb0 : Nat.beq t.1 r = false := by
          rw [← Bool.not_eq_true]; exact fun h ↦ htr (Nat.eq_of_beq_eq_true h)
        rw [hb0]
        exact ih (r + 1) (t :: v) (fun m h1 h2 ↦ hH m (by omega) (by omega))
          (by
            change (Nat.ble (r + 1) t.1 && sortedRows (t.1 + 1) v) = true
            simp only [Bool.and_eq_true, Nat.ble_eq]
            exact ⟨by omega, hs.2⟩)
          (fun u hu ↦ by have := hb u hu; omega)

private def colN (D : Table) (k : Nat) : Column := (lookup D k).1

private def hintList (D : Table) (i : Fin 4) : List Nat :=
  hintsFrom (fun m ↦ packF (colN D (Nat.add (Nat.mul i.val 80) m))) 0 80

private def pairW (D : Table) (i j : Fin 4) : Bool :=
  (List.finRange 80).all (fun c ↦
    QcrSeedTraceCert.allZeroLand1 (QcrSeedTraceCert.limbMask 32 25 880)
      (Nat.add (walk (hintList D i) 0 (colN D (j.val * 80 + c.val)) false)
        (walk (hintList D j) 0 (colN D (i.val * 80 + c.val)) true)))

private def validF (D : Table) : Bool :=
  (List.finRange 80).all (fun r ↦ Nat.ble (degrees r) 8) &&
  (List.finRange 4).all (fun i ↦ (List.finRange 80).all (fun j ↦
    fastBoundsCheck degrees (degrees j + 1) (colN D (i.val * 80 + j.val))))

private def coreCheck (D : Table) : Bool :=
  validF D && (pairW D 0 1 && pairW D 0 2 && pairW D 0 3 &&
    pairW D 1 2 && pairW D 1 3 && pairW D 2 3)

private theorem core_ok : coreCheck data = true := by
  unfold data
  rw [unpackF_eq]
  decide +kernel

theorem validity_ok : validityCheck = true :=
  (Bool.and_eq_true _ _ ▸ core_ok).1

theorem degrees_le (r : Fin 80) : degrees r ≤ 8 := by
  have hh := validity_ok
  simp only [validityCheck, Bool.and_eq_true] at hh
  have h := hh.1
  exact Nat.ble_eq.mp (List.all_eq_true.mp h r (List.mem_finRange r))

theorem column_valid (i : Fin 4) (j : Fin 80) :
    fastBoundsCheck degrees (degrees j + 1) (cols i j) = true ∧ hints i j = packColumn (cols i j) := by
  have hh := validity_ok
  simp only [validityCheck, Bool.and_eq_true] at hh
  have h := hh.2
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  exact ⟨hj, rfl⟩

theorem bounds (i : Fin 4) (j : Fin 80) : ColumnBounds degrees j (cols i j) :=
  fastBoundsCheck_sound degrees (degrees j + 1) (cols i j) (column_valid i j).1

theorem hints_eq (i : Fin 4) (j : Fin 80) : hints i j = packColumn (cols i j) :=
  rfl

def pairCheck (i j : Fin 4) : Bool :=
  (List.finRange 80).all (fun c ↦
    QcrSeedTraceCert.allZeroLand1 (QcrSeedTraceCert.limbMask 32 25 880)
      (packedAction hints i (cols j c) false + packedAction hints j (cols i c) true))

def allChecks : Bool :=
  pairCheck 0 1 && pairCheck 0 2 && pairCheck 0 3 &&
    pairCheck 1 2 && pairCheck 1 3 && pairCheck 2 3

private theorem packedAction_walk (i : Fin 4) (v : Column) (neg : Bool)
    (hs : sortedRows 0 v = true) (hb : ∀ t ∈ v, t.1 < 80) :
    packedAction hints i v neg = walk (hintList data i) 0 v neg := by
  refine (walk_eq (fun m ↦ hints i (Fin.ofNat 80 m)) _ neg 80 0 v ?_ hs
    (fun t ht ↦ by have := hb t ht; omega)).symm
  intro m _ hm
  change packF (colN data (i.val * 80 + m)) = packColumn (colN data (i.val * 80 + m % 80))
  rw [Nat.mod_eq_of_lt (by omega), packF_eq]

private theorem column_sorted (i : Fin 4) (j : Fin 80) :
    sortedRows 0 (cols i j) = true ∧ ∀ t ∈ cols i j, t.1 < 80 := by
  have h := (column_valid i j).1
  simp only [fastBoundsCheck, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true] at h
  exact ⟨h.1.2, fun t ht ↦ (h.2 t ht).1.1.1.1.1.1.1.1⟩

private theorem pairW_sound (i j : Fin 4) (h : pairW data i j = true) : pairCheck i j = true := by
  refine List.all_eq_true.mpr fun c hc ↦ ?_
  have hj := column_sorted j c
  have hi := column_sorted i c
  rw [packedAction_walk i (cols j c) false hj.1 hj.2,
    packedAction_walk j (cols i c) true hi.1 hi.2]
  exact List.all_eq_true.mp h c hc

theorem allChecks_ok : allChecks = true := by
  have h := (Bool.and_eq_true _ _ ▸ core_ok).2
  simp only [Bool.and_eq_true] at h
  simp only [allChecks, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨pairW_sound 0 1 h.1.1.1.1.1, pairW_sound 0 2 h.1.1.1.1.2⟩,
    pairW_sound 0 3 h.1.1.1.2⟩, pairW_sound 1 2 h.1.1.2⟩, pairW_sound 1 3 h.1.2⟩,
    pairW_sound 2 3 h.2⟩

abbrev U (i : Fin 4) : PolyMatrix := univariateMatrix cols i

theorem pair_commute (i j : Fin 4) (h : pairCheck i j = true) : Commute (U i) (U j) :=
  commutation_of_checks cols degrees degrees_le bounds hints hints_eq i j
    (fun c ↦ List.all_eq_true.mp h c (List.mem_finRange c))

theorem matrices_commute (i j : Fin 4) : Commute (U i) (U j) := by
  have h := allChecks_ok
  simp only [allChecks, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩ := h
  have c01 := pair_commute 0 1 h01
  have c02 := pair_commute 0 2 h02
  have c03 := pair_commute 0 3 h03
  have c12 := pair_commute 1 2 h12
  have c13 := pair_commute 1 3 h13
  have c23 := pair_commute 2 3 h23
  have four : ∀ {p : Fin 4 → Prop}, p 0 → p 1 → p 2 → p 3 → ∀ a, p a :=
    fun h0 h1 h2 h3 ↦ Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (fun a ↦ a.elim0))))
  exact four (p := fun i ↦ ∀ j, Commute (U i) (U j))
    (four (Commute.refl _) c01 c02 c03)
    (four c01.symm (Commute.refl _) c12 c13)
    (four c02.symm c12.symm (Commute.refl _) c23)
    (four c03.symm c13.symm c23.symm (Commute.refl _)) i j

abbrev T (i : Fin 4) : Matrix (Fin 80) (Fin 80) P := liftMatrix degrees 1 (U i)

theorem lifted_commute (i j : Fin 4) : Commute (T i) (T j) :=
  liftMatrix_commute degrees (U i) (U j) (univariateMatrix_graded cols degrees bounds i)
    (univariateMatrix_graded cols degrees bounds j) (matrices_commute i j)

end SeedData

namespace SeedVectors
open BinaryPacked SeedData
noncomputable def data : SeedData.Table := (.node 64 (.node 16 (.node 4 (.node 1
    (.leaf [(79, 0x1, 0x6c)] 0)
    (.leaf [(59, 0x1, 0x6c)] 33560577)
    (.leaf [(72, 0x1, 0x6c)] 2101249)
    (.leaf [(77, 0x1, 0x6c)] 133121)) (.node 1
    (.leaf [(78, 0x1, 0x6c)] 8193)
    (.leaf [(43, 0x1, 0x6c)] 67115026)
    (.leaf [(52, 0x1, 0x6c)] 35655698)
    (.leaf [(67, 0x1, 0x6c)] 4198434)) (.node 1
    (.leaf [(57, 0x1, 0x6c)] 33687570)
    (.leaf [(70, 0x1, 0x6c)] 2230306)
    (.leaf [(75, 0x1, 0x6c)] 264242)
    (.leaf [(58, 0x1, 0x6c)] 33562642)) (.node 1
    (.leaf [(71, 0x1, 0x6c)] 2105378)
    (.leaf [(76, 0x1, 0x6c)] 139314)
    (.leaf [(43, 0x6b, 0x2), (57, 0x69, 0x4), (59, 0x4, 0x69), (67, 0x1, 0x6c), (71, 0x6b, 0x2), (72, 0x200000000, 0x6b00000000), (75, 0x6c, 0x1), (77, 0x4, 0x69), (78, 0x200000000, 0x6b00000000), (79, 0x6c000000000000006b, 0x10000000000000002)] 16450)
    (.leaf [(27, 0x1, 0x6c)] 100669523))) (.node 4 (.node 1
    (.leaf [(36, 0x1, 0x6c)] 69210195)
    (.leaf [(47, 0x1, 0x6c)] 37752931)
    (.leaf [(63, 0x1, 0x6c)] 6295667)
    (.leaf [(41, 0x1, 0x6c)] 67242067)) (.node 1
    (.leaf [(50, 0x1, 0x6c)] 35784803)
    (.leaf [(65, 0x1, 0x6c)] 4327539)
    (.leaf [(55, 0x1, 0x6c)] 33818755)
    (.leaf [(68, 0x1, 0x6c)] 2361491)) (.node 1
    (.leaf [(73, 0x1, 0x6c)] 395427)
    (.leaf [(42, 0x1, 0x6c)] 67117139)
    (.leaf [(51, 0x1, 0x6c)] 35659875)
    (.leaf [(66, 0x1, 0x6c)] 4202611)) (.node 1
    (.leaf [(56, 0x1, 0x6c)] 33693827)
    (.leaf [(69, 0x1, 0x6c)] 2236563)
    (.leaf [(74, 0x1, 0x6c)] 270499)
    (.leaf [(27, 0x6b, 0x2), (41, 0x69, 0x4), (43, 0x4, 0x69), (47, 0x1, 0x6c), (51, 0x6b, 0x2), (52, 0x200000000, 0x6b00000000), (55, 0x6c, 0x1), (57, 0x4, 0x69), (58, 0x200000000, 0x6b00000000), (59, 0x6c000000000000006b, 0x10000000000000002)] 33570995))) (.node 4 (.node 1
    (.leaf [(36, 0x6b, 0x2), (50, 0x69, 0x4), (52, 0x4, 0x69), (63, 0x1, 0x6c), (66, 0x6b, 0x2), (67, 0x200000000, 0x6b00000000), (68, 0x6c, 0x1), (70, 0x4, 0x69), (71, 0x200000000, 0x6b00000000), (72, 0x6c000000000000006b, 0x10000000000000002)] 2113731)
    (.leaf [(41, 0x6b, 0x2), (55, 0x69, 0x4), (57, 0x4, 0x69), (65, 0x1, 0x6c), (69, 0x6b, 0x2), (70, 0x200000000, 0x6b00000000), (73, 0x6c, 0x1), (75, 0x4, 0x69), (76, 0x200000000, 0x6b00000000), (77, 0x6c000000000000006b, 0x10000000000000002)] 147667)
    (.leaf [(36, 0x4, 0x69), (42, 0x6b, 0x2), (43, 0x6900000000, 0x400000000), (50, 0x8, 0x65), (52, 0x65, 0x8), (56, 0x69, 0x4), (57, 0x6500000000, 0x800000000), (58, 0x4, 0x69), (59, 0x800000000, 0x6500000000), (63, 0x6b, 0x2), (66, 0x5, 0x68), (67, 0x6b00000000, 0x200000000), (68, 0x2, 0x6b), (70, 0x65, 0x8), (71, 0x6700000000, 0x600000000), (72, 0x60000000000000004, 0x670000000000000069), (74, 0x6c, 0x1), (75, 0x6b00000000, 0x200000000), (76, 0x4, 0x69), (77, 0x800000000, 0x6500000000), (78, 0x3000000000000006b, 0x6a0000000000000002), (79, 0x6b000000000000006900000000, 0x2000000000000000400000000)] 24803)
    (.leaf [(18, 0x1, 0x6c)] 134224116)) (.node 1
    (.leaf [(22, 0x1, 0x6c)] 102764788)
    (.leaf [(31, 0x1, 0x6c)] 71307524)
    (.leaf [(44, 0x1, 0x6c)] 39850260)
    (.leaf [(60, 0x1, 0x6c)] 8392996)) (.node 1
    (.leaf [(25, 0x1, 0x6c)] 100796660)
    (.leaf [(34, 0x1, 0x6c)] 69339396)
    (.leaf [(45, 0x1, 0x6c)] 37882132)
    (.leaf [(61, 0x1, 0x6c)] 6424868)) (.node 1
    (.leaf [(39, 0x1, 0x6c)] 67373364)
    (.leaf [(48, 0x1, 0x6c)] 35916100)
    (.leaf [(64, 0x1, 0x6c)] 4458836)
    (.leaf [(53, 0x1, 0x6c)] 33950052))) (.node 4 (.node 1
    (.leaf [(18, 0x5b, 0x12), (22, 0x67, 0x6), (25, 0x58, 0x15), (26, 0x13, 0x5a), (27, 0x2b0000001f, 0x420000004e), (31, 0x1b, 0x52), (34, 0x10, 0x5d), (35, 0x35, 0x38), (36, 0x3d00000066, 0x3000000007), (39, 0x51, 0x1c), (40, 0x2a, 0x43), (41, 0x4d0000002d, 0x2000000040), (42, 0x1000000021, 0x5d0000004c), (43, 0x180000001700000016, 0x550000005600000057), (44, 0x5d, 0x10), (45, 0x45, 0x28), (46, 0x35, 0x38), (47, 0x2600000030, 0x470000003d), (48, 0x4b, 0x22), (49, 0x3f, 0x2e), (50, 0x5b00000049, 0x1200000024), (51, 0x5100000040, 0x1c0000002d), (52, 0x90000006800000029, 0x640000000500000044), (53, 0xa, 0x63), (54, 0x2c, 0x41), (55, 0xd00000009, 0x6000000064), (56, 0x1300000038, 0x5a00000035), (57, 0x390000005600000044, 0x340000001700000029), (58, 0x680000005500000026, 0x50000001800000047), (59, 0x4c000000390000002b00000011, 0x2100000034000000420000005c), (60, 0x5, 0x68), (61, 0x2d, 0x40), (62, 0x22, 0x4b), (63, 0x6b0000005c, 0x200000011), (64, 0xc, 0x61), (65, 0x4c00000023, 0x210000004a), (66, 0x2b00000047, 0x4200000026), (67, 0x310000002600000055, 0x3c0000004700000018), (68, 0x4d00000043, 0x200000002a), (69, 0x680000000b, 0x500000062), (70, 0x18000000080000003d, 0x550000006500000030), (71, 0x300000002600000061, 0x3d000000470000000c), (72, 0x3d0000005a0000003900000051, 0x3000000013000000340000001c), (73, 0x2100000068, 0x4c00000005), (74, 0xd00000017, 0x6000000056), (75, 0x400000003f00000028, 0x2d0000002e00000045), (76, 0x26000000550000002b, 0x470000001800000042), (77, 0x47000000390000001700000011, 0x2600000034000000560000005c), (78, 0x5d000000000000000c00000000, 0x10000000000000006100000000), (79, 0xc000000000000001a0000000000000017, 0x6100000000000000530000000000000056)] 2492788)
    (.leaf [(18, 0x62, 0xb), (22, 0x30, 0x3d), (25, 0x28, 0x45), (26, 0x2c, 0x41), (27, 0x590000006a, 0x1400000003), (31, 0x31, 0x3c), (34, 0xf, 0x5e), (35, 0x32, 0x3b), (36, 0x200000050, 0x6b0000001d), (39, 0x4c, 0x21), (40, 0x3a, 0x33), (41, 0x5300000060, 0x1a0000000d), (42, 0x2c0000004a, 0x4100000023), (43, 0x6c0000002800000018, 0x10000004500000055), (44, 0x32, 0x3b), (45, 0x30, 0x3d), (46, 0x43, 0x2a), (47, 0x6a00000018, 0x300000055), (48, 0x40, 0x2d), (49, 0x68, 0x5), (50, 0x3300000039, 0x3a00000034), (51, 0x5600000005, 0x1700000068), (52, 0x510000005e00000010, 0x1c0000000f0000005d), (53, 0x57, 0x16), (54, 0x64, 0x9), (55, 0x4f00000055, 0x1e00000018), (56, 0x1a00000059, 0x5300000014), (57, 0xb0000003c00000032, 0x62000000310000003b), (58, 0xf0000000a00000048, 0x5e0000006300000025), (59, 0x630000003e0000005900000020, 0xa0000002f000000140000004d), (60, 0xd, 0x60), (61, 0x68, 0x5), (62, 0x9, 0x64), (63, 0xc00000031, 0x610000003c), (64, 0x66, 0x7), (65, 0x2400000061, 0x490000000c), (66, 0x4f00000007, 0x1e00000066), (67, 0x500000006600000061, 0x1d000000070000000c), (68, 0x5800000037, 0x1500000036), (69, 0x500000003f, 0x1d0000002e), (70, 0x690000001500000006, 0x40000005800000067), (71, 0x560000006600000005, 0x170000000700000068), (72, 0x170000003a0000003e0000004a, 0x56000000330000002f00000023), (73, 0x490000005f, 0x240000000e), (74, 0x240000000f, 0x490000005e), (75, 0x2f0000001400000054, 0x3e0000005900000019), (76, 0x120000000a0000002f, 0x5b000000630000003e), (77, 0x5b0000003e0000006300000020, 0x120000002f0000000a0000004d), (78, 0x2c000000000000006800000000, 0x41000000000000000500000000), (79, 0x4c000000000000004e0000000000000065, 0x21000000000000001f0000000000000008)] 526724)
    (.leaf [(26, 0x1, 0x6c)] 100671732)
    (.leaf [(35, 0x1, 0x6c)] 69214468)) (.node 1
    (.leaf [(46, 0x1, 0x6c)] 37757204)
    (.leaf [(62, 0x1, 0x6c)] 6299940)
    (.leaf [(40, 0x1, 0x6c)] 67248436)
    (.leaf [(49, 0x1, 0x6c)] 35791172)) (.node 1
    (.leaf [(18, 0x55, 0x18), (22, 0x64, 0x9), (25, 0x30, 0x3d), (26, 0x26, 0x47), (27, 0x370000004f, 0x360000001e), (31, 0x24, 0x49), (34, 0x58, 0x15), (35, 0x3a, 0x33), (36, 0x2500000014, 0x4800000059), (39, 0x28, 0x45), (40, 0x46, 0x27), (41, 0x200000006, 0x6b00000067), (42, 0x2c00000003, 0x410000006a), (43, 0x240000006c00000058, 0x490000000100000015), (44, 0xf, 0x5e), (45, 0x3d, 0x30), (46, 0x51, 0x1c), (47, 0x3e0000004e, 0x2f0000001f), (49, 0x17, 0x56), (50, 0x3800000056, 0x3500000017), (51, 0x800000019, 0x6500000054), (52, 0x5b000000690000000b, 0x120000000400000062), (53, 0x35, 0x38), (54, 0x24, 0x49), (55, 0x5100000065, 0x1c00000008), (56, 0x900000048, 0x6400000025), (57, 0x70000000000000013, 0x66000000000000005a), (58, 0x5f0000005b00000035, 0xe0000001200000038), (59, 0x52000000020000003700000024, 0x1b0000006b0000003600000049), (60, 0x1b, 0x52), (61, 0x5f, 0xe), (62, 0x12, 0x5b), (63, 0x2800000043, 0x450000002a), (64, 0xb, 0x62), (65, 0x4900000027, 0x2400000046), (66, 0x2100000059, 0x4c00000014), (67, 0x430000001400000046, 0x2a0000005900000027), (68, 0x330000001b, 0x3a00000052), (69, 0x1100000058, 0x5c00000015), (70, 0x9000000230000000c, 0x640000004a00000061), (71, 0x570000001400000064, 0x160000005900000009), (72, 0x16000000630000000200000057, 0x570000000a0000006b00000016), (73, 0x2500000041, 0x480000002c), (74, 0x2700000045, 0x4600000028), (75, 0x40000000010000005f, 0x2d0000006c0000000e), (76, 0x240000005b00000014, 0x490000001200000059), (77, 0x49000000020000003600000024, 0x240000006b0000003700000049), (78, 0x50000000000000000900000000, 0x1d000000000000006400000000), (79, 0x31000000000000006c0000000000000064, 0x3c00000000000000010000000000000009)] 4333908)
    (.leaf [(54, 0x1, 0x6c)] 33825124)
    (.leaf [(18, 0x68, 0x5), (22, 0xe, 0x5f), (25, 0x23, 0x4a), (26, 0x1f, 0x4e), (27, 0x550000004a, 0x1800000023), (31, 0x65, 0x8), (34, 0x12, 0x5b), (35, 0x57, 0x16), (36, 0x6700000060, 0x60000000d), (39, 0x57, 0x16), (40, 0x1a, 0x53), (41, 0x3800000026, 0x3500000047), (42, 0x3800000043, 0x350000002a), (43, 0x3000000300000005a, 0x6a0000003d00000013), (44, 0x3c, 0x31), (45, 0x6a, 0x3), (46, 0xf, 0x5e), (47, 0x2800000010, 0x450000005d), (48, 0x37, 0x36), (49, 0x20, 0x4d), (50, 0x6000000003, 0xd0000006a), (51, 0x100000005a, 0x5d00000013), (52, 0xa0000000000000029, 0x630000000000000044), (53, 0x48, 0x25), (54, 0xb, 0x62), (55, 0x4900000001, 0x240000006c), (56, 0xf00000055, 0x5e00000018), (57, 0x4800000036, 0x2500000037), (58, 0x120000005e00000015, 0x5b0000000f00000058), (59, 0x6100000000000000550000005b, 0xc000000000000001800000012), (60, 0x2e, 0x3f), (61, 0x67, 0x6), (62, 0x1a, 0x53), (63, 0x500000025, 0x6800000048), (64, 0x1e, 0x4f), (65, 0x4100000003, 0x2c0000006a), (66, 0x3400000034, 0x3900000039), (67, 0x2c0000003900000065, 0x410000003400000008), (68, 0x4f00000042, 0x1e0000002b), (69, 0x6000000002, 0xd0000006b), (70, 0x110000000d0000001d, 0x5c0000006000000050), (71, 0x65000000390000002f, 0x8000000340000003e), (72, 0x80000001a0000000000000043, 0x6500000053000000000000002a), (73, 0x2c00000025, 0x4100000048), (74, 0xe00000012, 0x5f0000005b), (75, 0x3f0000001800000036, 0x2e0000005500000037), (76, 0x570000005e00000064, 0x160000000f00000009), (77, 0x1600000000000000610000005b, 0x57000000000000000c00000012), (78, 0x27000000000000003e00000000, 0x46000000000000002f00000000), (79, 0x6b0000000000000000000000000000003b, 0x200000000000000000000000000000032)] 2367860)
    (.leaf [(18, 0x13, 0x5a), (22, 0x3a, 0x33), (25, 0xd, 0x60), (26, 0x12, 0x5b), (27, 0x5f00000012, 0xe0000005b), (31, 0x69, 0x4), (34, 0x60, 0xd), (35, 0x54, 0x19), (36, 0x100000015, 0x6c00000058), (39, 0x36, 0x37), (40, 0x21, 0x4c), (41, 0x4900000068, 0x2400000005), (42, 0x1d00000058, 0x5000000015), (43, 0x360000001c0000001a, 0x370000005100000053), (44, 0x69, 0x4), (45, 0xf, 0x5e), (46, 0x5f, 0xe), (47, 0x300000008, 0x6a00000065), (48, 0x61, 0xc), (49, 0x60, 0xd), (50, 0x47, 0x26), (51, 0x6200000043, 0xb0000002a), (52, 0x100000005e00000026, 0x5d0000000f00000047), (53, 0x59, 0x14), (54, 0x13, 0x5a), (55, 0x1f00000043, 0x4e0000002a), (56, 0x100000009, 0x6c00000064), (57, 0x8000000630000001b, 0x650000000a00000052), (58, 0x410000002600000041, 0x2c000000470000002c), (59, 0x660000003e0000005f0000004a, 0x70000002f0000000e00000023), (60, 0x1d, 0x50), (61, 0x11, 0x5c), (62, 0x22, 0x4b), (63, 0x590000006a, 0x1400000003), (64, 0x12, 0x5b), (65, 0x6b00000018, 0x200000055), (66, 0x3d0000000a, 0x3000000063), (67, 0x1f0000006300000069, 0x4e0000000a00000004), (68, 0x5f00000013, 0xe0000005a), (69, 0xc00000057, 0x6100000016), (70, 0x650000004e00000005, 0x80000001f00000068), (71, 0x150000006300000013, 0x580000000a0000005a), (72, 0x58000000050000003e00000065, 0x15000000680000002f00000008), (73, 0x30000005a, 0x6a00000013), (74, 0x5d0000001e, 0x100000004f), (75, 0xf0000004700000063, 0x5e000000260000000a), (76, 0x6c000000260000005e, 0x1000000470000000f), (77, 0x10000003e000000130000004a, 0x6c0000002f0000005a00000023), (78, 0x66000000000000005a00000000, 0x7000000000000001300000000), (79, 0x57000000000000004e0000000000000024, 0x16000000000000001f0000000000000049)] 401796)) (.node 1
    (.leaf [(18, 0x6b, 0x2), (25, 0x69, 0x4), (27, 0x4, 0x69), (31, 0x1, 0x6c), (35, 0x6b, 0x2), (36, 0x200000000, 0x6b00000000), (39, 0x6c, 0x1), (41, 0x4, 0x69), (42, 0x200000000, 0x6b00000000), (43, 0x6c000000000000006b, 0x10000000000000002)] 67125652)
    (.leaf [(22, 0x6b, 0x2), (34, 0x69, 0x4), (36, 0x4, 0x69), (44, 0x1, 0x6c), (46, 0x6b, 0x2), (47, 0x200000000, 0x6b00000000), (48, 0x6c, 0x1), (50, 0x4, 0x69), (51, 0x200000000, 0x6b00000000), (52, 0x6c000000000000006b, 0x10000000000000002)] 35668388)
    (.leaf [(31, 0x6b, 0x2), (45, 0x69, 0x4), (47, 0x4, 0x69), (60, 0x1, 0x6c), (62, 0x6b, 0x2), (63, 0x200000000, 0x6b00000000), (64, 0x6c, 0x1), (65, 0x4, 0x69), (66, 0x200000000, 0x6b00000000), (67, 0x6c000000000000006b, 0x10000000000000002)] 4211124)
    (.leaf [(25, 0x6b, 0x2), (39, 0x69, 0x4), (41, 0x4, 0x69), (45, 0x1, 0x6c), (49, 0x6b, 0x2), (50, 0x200000000, 0x6b00000000), (53, 0x6c, 0x1), (55, 0x4, 0x69), (56, 0x200000000, 0x6b00000000), (57, 0x6c000000000000006b, 0x10000000000000002)] 33702340)))) (.node 16 (.node 4 (.node 1
    (.leaf [(18, 0x42, 0x2b), (22, 0x18, 0x55), (25, 0x22, 0x4b), (26, 0xe, 0x5f), (27, 0x410000001d, 0x2c00000050), (31, 0xa, 0x63), (34, 0x18, 0x55), (35, 0x31, 0x3c), (36, 0x530000004c, 0x1a00000021), (39, 0x39, 0x34), (40, 0x24, 0x49), (41, 0x1c00000034, 0x5100000039), (42, 0x500000046, 0x6800000027), (43, 0xd0000005800000014, 0x600000001500000059), (44, 0x5f, 0xe), (45, 0x1b, 0x52), (46, 0x3, 0x6a), (47, 0x380000000e, 0x350000005f), (48, 0x1e, 0x4f), (50, 0xf00000056, 0x5e00000017), (51, 0xc00000068, 0x6100000005), (52, 0x1b0000000d0000002e, 0x52000000600000003f), (53, 0x66, 0x7), (54, 0x66, 0x7), (55, 0x2b00000007, 0x4200000066), (56, 0x4800000012, 0x250000005b), (57, 0x260000001700000003, 0x47000000560000006a), (58, 0x210000003c0000004a, 0x4c0000003100000023), (59, 0x57000000300000004100000014, 0x160000003d0000002c00000059), (60, 0x32, 0x3b), (61, 0x5d, 0x10), (62, 0x27, 0x46), (63, 0x1f00000065, 0x4e00000008), (64, 0x4b, 0x22), (65, 0x6b00000069, 0x200000004), (66, 0x4e, 0x1f), (67, 0x230000001f00000066, 0x4a0000004e00000007), (68, 0x2700000065, 0x4600000008), (69, 0x520000001f, 0x1b0000004e), (70, 0x420000001f00000016, 0x2b0000004e00000057), (71, 0x690000001f0000001e, 0x40000004e0000004f), (72, 0x4000000270000003000000048, 0x69000000460000003d00000025), (73, 0x20000005d, 0x6b00000010), (74, 0x1200000039, 0x5b00000034), (75, 0x1a0000002c00000061, 0x53000000410000000c), (76, 0x6c0000003c0000001a, 0x10000003100000053), (77, 0x1000000300000005700000014, 0x6c0000003d0000001600000059), (78, 0x4a000000000000004f00000000, 0x23000000000000001e00000000), (79, 0x6c00000000000000550000000000000068, 0x100000000000000180000000000000005)] 2245076)
    (.leaf [(18, 0x15, 0x58), (22, 0x21, 0x4c), (25, 0x6c, 0x1), (26, 0x3, 0x6a), (27, 0x4400000049, 0x2900000024), (31, 0x4c, 0x21), (34, 0x3a, 0x33), (35, 0x67, 0x6), (36, 0xa00000037, 0x6300000036), (39, 0x4b, 0x22), (40, 0x6c, 0x1), (41, 0x170000002e, 0x560000003f), (42, 0x3e0000000a, 0x2f00000063), (43, 0x68000000520000000e, 0x50000001b0000005f), (44, 0x30, 0x3d), (45, 0x43, 0x2a), (46, 0xc, 0x61), (47, 0x2000000035, 0x4d00000038), (48, 0x2c, 0x41), (49, 0x32, 0x3b), (50, 0x540000002e, 0x190000003f), (51, 0x6400000021, 0x90000004c), (52, 0x80000000f0000000b, 0x650000005e00000062), (53, 0x5c, 0x11), (54, 0x60, 0xd), (55, 0x660000001a, 0x700000053), (56, 0x3500000044, 0x3800000029), (57, 0x620000000e0000003c, 0xb0000005f00000031), (58, 0x3a0000001400000068, 0x330000005900000005), (59, 0x220000002f0000004400000004, 0x4b0000003e0000002900000069), (60, 0x4, 0x69), (61, 0x11, 0x5c), (62, 0x30, 0x3d), (63, 0x570000005f, 0x160000000e), (64, 0x39, 0x34), (65, 0x3400000006, 0x3900000067), (66, 0x230000006b, 0x4a00000002), (67, 0x32000000020000001c, 0x3b0000006b00000051), (68, 0x530000001f, 0x1a0000004e), (69, 0x370000002a, 0x3600000043), (70, 0x4f0000003e0000002d, 0x1e0000002f00000040), (71, 0x27000000020000000a, 0x460000006b00000063), (72, 0x460000006c0000002f0000000a, 0x27000000010000003e00000063), (73, 0x3900000035, 0x3400000038), (74, 0x2f0000003a, 0x3e00000033), (75, 0x2c0000002900000018, 0x410000004400000055), (76, 0x1a0000001400000050, 0x53000000590000001d), (77, 0x530000002f0000002200000004, 0x1a0000003e0000004b00000069), (78, 0x60000000000000006300000000, 0xd000000000000000a00000000), (79, 0x25000000000000001f000000000000006c, 0x48000000000000004e0000000000000001)] 279012)
    (.leaf [(22, 0x4, 0x69), (26, 0x6b, 0x2), (27, 0x6900000000, 0x400000000), (34, 0x8, 0x65), (36, 0x65, 0x8), (40, 0x69, 0x4), (41, 0x6500000000, 0x800000000), (42, 0x4, 0x69), (43, 0x800000000, 0x6500000000), (44, 0x6b, 0x2), (46, 0x5, 0x68), (47, 0x6b00000000, 0x200000000), (48, 0x2, 0x6b), (50, 0x65, 0x8), (51, 0x6700000000, 0x600000000), (52, 0x60000000000000004, 0x670000000000000069), (54, 0x6c, 0x1), (55, 0x6b00000000, 0x200000000), (56, 0x4, 0x69), (57, 0x800000000, 0x6500000000), (58, 0x3000000000000006b, 0x6a0000000000000002), (59, 0x6b000000000000006900000000, 0x2000000000000000400000000)] 33579508)
    (.leaf [(18, 0x5, 0x68), (22, 0x5f, 0xe), (25, 0x4a, 0x23), (26, 0x4e, 0x1f), (27, 0x1800000023, 0x550000004a), (31, 0xc, 0x61), (34, 0x5b, 0x12), (35, 0x14, 0x59), (36, 0x20000000d, 0x6b00000060), (39, 0x16, 0x57), (40, 0x53, 0x1a), (41, 0x3500000047, 0x3800000026), (42, 0x350000002a, 0x3800000043), (43, 0x6a0000003d00000013, 0x3000000300000005a), (44, 0x31, 0x3c), (45, 0xb, 0x62), (46, 0x5e, 0xf), (47, 0x4500000055, 0x2800000018), (48, 0x36, 0x37), (49, 0x49, 0x24), (50, 0x50000006a, 0x6800000003), (51, 0x5d00000017, 0x1000000056), (52, 0x630000000800000044, 0xa0000006500000029), (53, 0x25, 0x48), (54, 0x62, 0xb), (55, 0x240000006c, 0x4900000001), (56, 0x5e00000018, 0xf00000055), (57, 0x2500000037, 0x4800000036), (58, 0x5b0000000f00000058, 0x120000005e00000015), (59, 0xc000000000000001800000012, 0x6100000000000000550000005b), (60, 0x3d, 0x30), (61, 0x6, 0x67), (62, 0x58, 0x15), (63, 0x6600000048, 0x700000025), (64, 0x51, 0x1c), (65, 0x2c00000062, 0x410000000b), (66, 0x3300000039, 0x3a00000034), (67, 0x47000000340000000c, 0x260000003900000061), (68, 0x1c0000002b, 0x5100000042), (69, 0xd00000002, 0x600000006b), (70, 0x5c0000006800000050, 0x11000000050000001d), (71, 0xb000000340000003c, 0x620000003900000031), (72, 0x6300000053000000690000002a, 0xa0000001a0000000400000043), (73, 0x4100000048, 0x2c00000025), (74, 0x5f0000005b, 0xe00000012), (75, 0x2e0000005500000037, 0x3f0000001800000036), (76, 0x160000000f00000009, 0x570000005e00000064), (77, 0x57000000000000000c00000012, 0x1600000000000000610000005b), (78, 0x46000000000000002f00000000, 0x27000000000000003e00000000), (79, 0x200000000000000000000000000000032, 0x6b0000000000000000000000000000003b)] 2122244)) (.node 1
    (.leaf [(18, 0x2b, 0x42), (22, 0x67, 0x6), (25, 0x4c, 0x21), (26, 0x65, 0x8), (27, 0x3000000003, 0x3d0000006a), (31, 0x14, 0x59), (34, 0x35, 0x38), (35, 0x5e, 0xf), (36, 0x5800000041, 0x150000002c), (39, 0x5a, 0x13), (40, 0x48, 0x25), (41, 0x5700000010, 0x160000005d), (42, 0x500000066, 0x6800000007), (43, 0x410000000d00000016, 0x2c0000006000000057), (44, 0x2f, 0x3e), (45, 0x65, 0x8), (46, 0x59, 0x14), (47, 0x380000002a, 0x3500000043), (48, 0x3d, 0x30), (49, 0x24, 0x49), (50, 0x1a0000003d, 0x5300000030), (51, 0x680000004d, 0x500000020), (52, 0x150000005e00000063, 0x580000000f0000000a), (53, 0x57, 0x16), (54, 0x1b, 0x52), (55, 0x4100000014, 0x2c00000059), (56, 0x520000001f, 0x1b0000004e), (57, 0x20000000510000005f, 0x4d0000001c0000000e), (58, 0x490000002a0000003a, 0x240000004300000033), (59, 0x180000003e000000300000001f, 0x550000002f0000003d0000004e), (60, 0x7, 0x66), (61, 0x1, 0x6c), (62, 0xf, 0x5e), (63, 0x6b00000056, 0x200000017), (64, 0x3d, 0x30), (65, 0x5100000017, 0x1c00000056), (66, 0x5100000020, 0x1c0000004d), (67, 0x4b0000004d00000058, 0x220000002000000015), (68, 0x6000000018, 0xd00000055), (69, 0x3900000030, 0x340000003d), (70, 0x6b0000000400000048, 0x20000006900000025), (71, 0x4a0000004d00000015, 0x230000002000000058), (72, 0x23000000100000003e0000003c, 0x4a0000005d0000002f00000031), (73, 0x1c00000007, 0x5100000066), (74, 0x1300000026, 0x5a00000047), (75, 0x6a0000004400000014, 0x30000002900000059), (76, 0x2a0000002a0000005a, 0x430000004300000013), (77, 0x440000003e0000004b0000001f, 0x290000002f000000220000004e), (78, 0x30000000000000005800000000, 0x3d000000000000001500000000), (79, 0x49000000000000004e000000000000004a, 0x24000000000000001f0000000000000023)] 156180)
    (.leaf [(18, 0x52, 0x1b), (22, 0x68, 0x5), (25, 0x57, 0x16), (26, 0x3b, 0x32), (27, 0x660000003b, 0x700000032), (31, 0x5, 0x68), (34, 0x57, 0x16), (35, 0x4f, 0x1e), (36, 0x5f0000001c, 0xe00000051), (39, 0x8, 0x65), (40, 0x35, 0x38), (41, 0x590000005b, 0x1400000012), (42, 0x2a0000000f, 0x430000005e), (43, 0x70000000e00000051, 0x660000005f0000001c), (44, 0x48, 0x25), (45, 0xc, 0x61), (46, 0x12, 0x5b), (47, 0x3000000003, 0x3d0000006a), (48, 0x42, 0x2b), (49, 0x1e, 0x4f), (50, 0xf00000045, 0x5e00000028), (51, 0x2900000016, 0x4400000057), (52, 0xc0000004e00000047, 0x610000001f00000026), (53, 0x38, 0x35), (54, 0x23, 0x4a), (55, 0x2c00000031, 0x410000003c), (56, 0x4600000066, 0x2700000007), (57, 0x30000001500000060, 0x6a000000580000000d), (58, 0x570000004b0000002f, 0x16000000220000003e), (59, 0x33000000460000006600000035, 0x3a000000270000000700000038), (60, 0x5d, 0x10), (61, 0x50, 0x1d), (62, 0x65, 0x8), (63, 0x2400000058, 0x4900000015), (64, 0x6b, 0x2), (65, 0x4e00000018, 0x1f00000055), (66, 0x590000006a, 0x1400000003), (67, 0x180000000300000035, 0x550000006a00000038), (68, 0x5100000065, 0x1c00000008), (69, 0x1c00000037, 0x5100000036), (70, 0x40000000390000000d, 0x2d0000003400000060), (71, 0x2a000000030000005c, 0x430000006a00000011), (72, 0x4300000035000000460000000f, 0x2a00000038000000270000005e), (73, 0x1f00000011, 0x4e0000005c), (74, 0x5800000057, 0x1500000016), (75, 0x4f0000000700000066, 0x1e0000006600000007), (76, 0x270000004b0000000b, 0x460000002200000062), (77, 0x46000000460000003300000035, 0x27000000270000003a00000038), (78, 0x5f000000000000001100000000, 0xe000000000000005c00000000), (79, 0x41000000000000004a000000000000000e, 0x2c0000000000000023000000000000005f)] 33316)
    (.leaf [] 0)
    (.leaf [] 0))
    (.leaf [] 0)
    (.leaf [] 0))
    (.leaf [] 0)
    (.leaf [] 0)
    (.leaf [] 0))
    (.leaf [] 0)
    (.leaf [] 0))

def column (n : Fin 70) : Column := (SeedData.lookup data n.val).1

def info (n : Fin 70) : Nat := (SeedData.lookup data n.val).2

def degree (n : Fin 70) : Nat := info n % 16

def parent (n : Fin 70) : Fin 70 := Fin.ofNat 70 ((info n / 16) % 128)

def coordinate (n : Fin 70) : Fin 4 := Fin.ofNat 4 ((info n / 2048) % 4)

def exponents (n : Fin 70) : Nat := info n / 8192

def shapeCheck : Bool :=
  (List.finRange 70).all (fun n ↦ Nat.ble (degree n) 4 &&
    fastBoundsCheck SeedData.degrees (degree n) (column n))

def stepCheck (n : Fin 70) : Bool :=
  Nat.beq n.val 0 ||
    (Nat.blt (parent n).val n.val && Nat.beq (degree n) (degree (parent n) + 1) &&
      QcrSeedTraceCert.allZeroLand1 (QcrSeedTraceCert.limbMask 32 25 880)
        (packedAction SeedData.hints (coordinate n) (column (parent n)) false +
          packSigned (column n) true))

def allSteps : Bool := (List.finRange 70).all stepCheck

theorem shape_ok : shapeCheck = true := by decide +kernel

theorem steps_ok : allSteps = true := by decide +kernel

theorem bounds (n : Fin 70) : VectorBounds SeedData.degrees (degree n) (column n) := by
  have h := shape_ok
  simp only [shapeCheck, List.all_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  exact fastBoundsCheck_sound SeedData.degrees (degree n) (column n) (h n (List.mem_finRange n)).2

theorem degree_le (n : Fin 70) : degree n ≤ 4 := by
  have h := shape_ok
  simp only [shapeCheck, List.all_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  exact (h n (List.mem_finRange n)).1

theorem step_valid (n : Fin 70) (hn : n ≠ 0) :
    (parent n).val < n.val ∧ degree n = degree (parent n) + 1 ∧
      QcrSeedTraceCert.allZeroLand1 (QcrSeedTraceCert.limbMask 32 25 880)
        (packedAction SeedData.hints (coordinate n) (column (parent n)) false +
          packSigned (column n) true) = true := by
  have h := List.all_eq_true.mp steps_ok n (List.mem_finRange n)
  have hn0 : n.val ≠ 0 := fun he ↦ hn (Fin.ext he)
  simp only [stepCheck, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with h | h
  · exact False.elim (hn0 (Nat.eq_of_beq_eq_true h))
  · exact ⟨h.1.1, Nat.eq_of_beq_eq_true h.1.2, h.2⟩

abbrev V (n : Fin 70) : PolyVector := reduceVector (columnVector (column n) false)

theorem action (n : Fin 70) (hn : n ≠ 0) :
    SeedData.U (coordinate n) *ᵥ V (parent n) = V n := by
  have hs := step_valid n hn
  exact action_of_check SeedData.cols SeedData.degrees SeedData.bounds SeedData.hints
    SeedData.hints_eq (coordinate n) (degree (parent n)) (column (parent n)) (column n)
    (le_trans (degree_le (parent n)) (by decide)) (bounds (parent n))
    (by rw [← hs.2.1]; exact bounds n) hs.2.2

abbrev W (n : Fin 70) : Fin 80 → P := liftVector SeedData.degrees (degree n) (V n)

theorem lifted_action (n : Fin 70) (hn : n ≠ 0) :
    SeedData.T (coordinate n) *ᵥ W (parent n) = W n := by
  have hs := step_valid n hn
  rw [← liftVector_mulVec SeedData.degrees (degree (parent n))
    (SeedData.U (coordinate n)) (V (parent n))
    (univariateMatrix_graded SeedData.cols SeedData.degrees SeedData.bounds (coordinate n))
    ((bounds (parent n)).gradedVector false), action n hn, ← hs.2.1]

end SeedVectors

namespace SeedVectors

open BinaryPacked

def exponent (n : Fin 70) (i : Fin 4) : Nat := (exponents n / 16 ^ i.val) % 16

def monomialCheck : Bool := (List.finRange 70).all (fun n ↦ Nat.beq n.val 0 ||
  (List.finRange 4).all (fun i ↦ Nat.beq (exponent n i)
    (exponent (parent n) i + if i = coordinate n then 1 else 0)))

theorem monomial_ok : monomialCheck = true := by decide +kernel

theorem exponent_step (n : Fin 70) (hn : n ≠ 0) (i : Fin 4) :
    exponent n i = exponent (parent n) i + if i = coordinate n then 1 else 0 := by
  have h := List.all_eq_true.mp monomial_ok n (List.mem_finRange n)
  simp only [Bool.or_eq_true] at h
  rcases h with hz | h
  · exact False.elim (hn (Fin.ext (Nat.eq_of_beq_eq_true hz)))
  · exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

def polynomial (n : Fin 70) : P := retainedMonomial (exponent n)

theorem polynomial_step (n : Fin 70) (hn : n ≠ 0) :
    polynomial n = X (Fin.ofNat 6 ((coordinate n).val + 2)) * polynomial (parent n) :=
  retainedMonomial_step (exponent (parent n)) (exponent n) (coordinate n) (exponent_step n hn)

theorem column_zero : column 0 = [(79, 1, 108)] := by decide +kernel

theorem degree_zero : degree 0 = 0 := by decide +kernel

theorem basis_degree_unit : SeedData.degrees 79 = 0 := by decide +kernel

theorem V_zero : V 0 = Pi.single 79 1 := by
  change reduceVector (columnVector (column 0) false) = _
  rw [column_zero, columnVector_cons, columnVector_nil, map_add, map_zero, add_zero,
    reduceVector_single]
  change (Pi.single (79 : Fin 80) ((decode 32 10 1).map (Nat.castRingHom k)) : PolyVector) = _
  rw [decode_one, Polynomial.map_one]

theorem W_zero : W 0 = Pi.single 79 1 := by
  change liftVector SeedData.degrees (degree 0) (V 0) = _
  rw [degree_zero, V_zero, liftVector_single, basis_degree_unit, Nat.sub_zero,
    binaryLift_one, pow_zero]

theorem polynomial_zero : polynomial 0 = 1 := by
  have h : exponents 0 = 0 := by decide +kernel
  simp only [polynomial, retainedMonomial, exponent, h, Nat.zero_div, Nat.zero_mod, pow_zero,
    Finset.prod_const_one]

/-- The concrete polynomial action used in the finite matrix model. -/
def evaluation : P →ₐ[k] Matrix (Fin 80) (Fin 80) P :=
  sixEvaluation SeedData.T SeedData.lifted_commute

theorem evaluation_retained (i : Fin 4) :
    evaluation (X (Fin.ofNat 6 (i.val + 2))) = SeedData.T i := by
  rw [evaluation, sixEvaluation_X]
  fin_cases i <;> rfl

/-- All 70 low-degree retained monomials have the certified homogeneous vector. -/
theorem evaluate_polynomial (n : Fin 70) :
    evaluation (polynomial n) *ᵥ Pi.single 79 1 = W n := by
  induction n using Fin.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [polynomial_zero, map_one, Matrix.one_mulVec, W_zero]
    · rw [polynomial_step n hn, map_mul, ← Matrix.mulVec_mulVec,
        ih (parent n) (step_valid n hn).1, evaluation_retained, lifted_action n hn]

end SeedVectors

namespace SeedGenerators
open BinaryPacked
open QcrSeedTraceST (Expr)
structure Term where
  c : Nat
  a : Nat
  b : Nat
  node : Fin 70
  deriving DecidableEq

noncomputable def terms0 : List Term := [⟨108, 0, 0, 69⟩, ⟨104, 0, 0, 68⟩, ⟨23, 0, 0, 65⟩, ⟨95, 0, 0, 59⟩, ⟨91, 0, 0, 49⟩, ⟨28, 0, 0, 67⟩, ⟨81, 0, 0, 64⟩, ⟨102, 0, 0, 58⟩, ⟨91, 0, 0, 48⟩, ⟨27, 0, 0, 62⟩, ⟨77, 0, 0, 56⟩, ⟨82, 0, 0, 46⟩, ⟨89, 0, 0, 53⟩, ⟨91, 0, 0, 43⟩, ⟨91, 0, 0, 39⟩, ⟨108, 0, 0, 66⟩, ⟨11, 0, 0, 63⟩, ⟨89, 0, 0, 57⟩, ⟨57, 0, 0, 47⟩, ⟨96, 0, 0, 61⟩, ⟨59, 0, 0, 55⟩, ⟨87, 0, 0, 45⟩, ⟨99, 0, 0, 52⟩, ⟨62, 0, 0, 42⟩, ⟨105, 0, 0, 38⟩, ⟨99, 0, 0, 60⟩, ⟨94, 0, 0, 54⟩, ⟨95, 0, 0, 44⟩, ⟨107, 0, 0, 51⟩, ⟨89, 0, 0, 41⟩, ⟨10, 0, 0, 37⟩, ⟨103, 0, 0, 50⟩, ⟨22, 0, 0, 40⟩, ⟨100, 0, 0, 36⟩, ⟨7, 0, 0, 35⟩, ⟨99, 0, 1, 33⟩, ⟨12, 0, 1, 30⟩, ⟨52, 0, 1, 24⟩, ⟨7, 0, 1, 32⟩, ⟨51, 0, 1, 29⟩, ⟨22, 0, 1, 23⟩, ⟨2, 0, 1, 27⟩, ⟨47, 0, 1, 21⟩, ⟨4, 0, 1, 18⟩, ⟨99, 0, 1, 31⟩, ⟨22, 0, 1, 28⟩, ⟨100, 0, 1, 22⟩, ⟨56, 0, 1, 26⟩, ⟨30, 0, 1, 20⟩, ⟨52, 0, 1, 17⟩, ⟨10, 0, 1, 25⟩, ⟨26, 0, 1, 19⟩, ⟨15, 0, 1, 16⟩, ⟨87, 0, 1, 15⟩, ⟨5, 0, 2, 14⟩, ⟨103, 0, 2, 13⟩, ⟨59, 0, 2, 10⟩, ⟨81, 0, 2, 12⟩, ⟨94, 0, 2, 9⟩, ⟨83, 0, 2, 7⟩, ⟨104, 0, 2, 11⟩, ⟨37, 0, 2, 8⟩, ⟨100, 0, 2, 6⟩, ⟨96, 0, 2, 5⟩, ⟨24, 0, 3, 3⟩, ⟨3, 0, 3, 2⟩, ⟨24, 0, 3, 1⟩, ⟨103, 0, 4, 0⟩, ⟨81, 1, 0, 34⟩, ⟨21, 1, 0, 33⟩, ⟨12, 1, 0, 30⟩, ⟨14, 1, 0, 24⟩, ⟨65, 1, 0, 32⟩, ⟨50, 1, 0, 29⟩, ⟨7, 1, 0, 23⟩, ⟨4, 1, 0, 27⟩, ⟨32, 1, 0, 21⟩, ⟨20, 1, 0, 18⟩, ⟨6, 1, 0, 31⟩, ⟨55, 1, 0, 28⟩, ⟨12, 1, 0, 22⟩, ⟨8, 1, 0, 26⟩, ⟨51, 1, 0, 20⟩, ⟨2, 1, 0, 17⟩, ⟨2, 1, 0, 25⟩, ⟨5, 1, 0, 19⟩, ⟨2, 1, 0, 16⟩, ⟨53, 1, 1, 13⟩, ⟨97, 1, 1, 10⟩, ⟨107, 1, 1, 12⟩, ⟨58, 1, 1, 9⟩, ⟨107, 1, 1, 7⟩, ⟨53, 1, 1, 11⟩, ⟨97, 1, 1, 8⟩, ⟨53, 1, 1, 6⟩, ⟨28, 1, 2, 4⟩, ⟨6, 1, 2, 3⟩, ⟨28, 1, 2, 2⟩, ⟨22, 2, 0, 14⟩, ⟨85, 2, 0, 13⟩, ⟨103, 2, 0, 10⟩, ⟨24, 2, 0, 12⟩, ⟨84, 2, 0, 9⟩, ⟨107, 2, 0, 7⟩, ⟨106, 2, 0, 11⟩, ⟨81, 2, 0, 8⟩, ⟨108, 2, 0, 6⟩, ⟨108, 2, 0, 5⟩, ⟨28, 2, 1, 3⟩, ⟨1, 2, 1, 2⟩, ⟨28, 2, 1, 1⟩, ⟨95, 2, 2, 0⟩, ⟨101, 3, 0, 4⟩, ⟨8, 3, 0, 3⟩, ⟨101, 3, 0, 2⟩, ⟨2, 4, 0, 0⟩]
noncomputable def terms1 : List Term := [⟨9, 0, 0, 69⟩, ⟨108, 0, 0, 68⟩, ⟨60, 0, 0, 65⟩, ⟨11, 0, 0, 59⟩, ⟨6, 0, 0, 49⟩, ⟨73, 0, 0, 67⟩, ⟨16, 0, 0, 64⟩, ⟨71, 0, 0, 58⟩, ⟨9, 0, 0, 48⟩, ⟨24, 0, 0, 62⟩, ⟨23, 0, 0, 56⟩, ⟨3, 0, 0, 46⟩, ⟨75, 0, 0, 53⟩, ⟨9, 0, 0, 43⟩, ⟨6, 0, 0, 39⟩, ⟨104, 0, 0, 66⟩, ⟨47, 0, 0, 63⟩, ⟨5, 0, 0, 57⟩, ⟨58, 0, 0, 47⟩, ⟨104, 0, 0, 61⟩, ⟨108, 0, 0, 55⟩, ⟨4, 0, 0, 45⟩, ⟨104, 0, 0, 52⟩, ⟨44, 0, 0, 42⟩, ⟨107, 0, 0, 38⟩, ⟨79, 0, 0, 60⟩, ⟨9, 0, 0, 54⟩, ⟨87, 0, 0, 44⟩, ⟨108, 0, 0, 51⟩, ⟨105, 0, 0, 41⟩, ⟨26, 0, 0, 37⟩, ⟨62, 0, 0, 40⟩, ⟨100, 0, 0, 36⟩, ⟨106, 0, 0, 35⟩, ⟨62, 0, 1, 33⟩, ⟨97, 0, 1, 30⟩, ⟨51, 0, 1, 24⟩, ⟨102, 0, 1, 32⟩, ⟨105, 0, 1, 23⟩, ⟨107, 0, 1, 27⟩, ⟨65, 0, 1, 21⟩, ⟨2, 0, 1, 18⟩, ⟨62, 0, 1, 31⟩, ⟨99, 0, 1, 28⟩, ⟨48, 0, 1, 22⟩, ⟨106, 0, 1, 26⟩, ⟨6, 0, 1, 20⟩, ⟨61, 0, 1, 17⟩, ⟨2, 0, 1, 25⟩, ⟨44, 0, 1, 19⟩, ⟨15, 0, 1, 16⟩, ⟨47, 0, 1, 15⟩, ⟨78, 0, 2, 14⟩, ⟨6, 0, 2, 13⟩, ⟨85, 0, 2, 10⟩, ⟨2, 0, 2, 12⟩, ⟨106, 0, 2, 9⟩, ⟨24, 0, 2, 7⟩, ⟨108, 0, 2, 11⟩, ⟨59, 0, 2, 8⟩, ⟨100, 0, 2, 6⟩, ⟨87, 0, 2, 5⟩, ⟨53, 0, 3, 3⟩, ⟨3, 0, 3, 2⟩, ⟨53, 0, 3, 1⟩, ⟨14, 0, 4, 0⟩, ⟨36, 1, 0, 34⟩, ⟨100, 1, 0, 33⟩, ⟨34, 1, 0, 30⟩, ⟨98, 1, 0, 24⟩, ⟨108, 1, 0, 32⟩, ⟨77, 1, 0, 29⟩, ⟨38, 1, 0, 23⟩, ⟨106, 1, 0, 27⟩, ⟨86, 1, 0, 21⟩, ⟨34, 1, 0, 18⟩, ⟨12, 1, 0, 31⟩, ⟨105, 1, 0, 28⟩, ⟨97, 1, 0, 22⟩, ⟨10, 1, 0, 26⟩, ⟨107, 1, 0, 17⟩, ⟨98, 1, 0, 19⟩, ⟨4, 1, 1, 13⟩, ⟨12, 1, 1, 10⟩, ⟨2, 1, 1, 12⟩, ⟨2, 1, 1, 7⟩, ⟨4, 1, 1, 11⟩, ⟨12, 1, 1, 8⟩, ⟨4, 1, 1, 6⟩, ⟨107, 1, 2, 4⟩, ⟨103, 1, 2, 3⟩, ⟨107, 1, 2, 2⟩, ⟨55, 2, 0, 14⟩, ⟨15, 2, 0, 13⟩, ⟨92, 2, 0, 10⟩, ⟨1, 2, 0, 12⟩, ⟨16, 2, 0, 9⟩, ⟨56, 2, 0, 7⟩, ⟨103, 2, 0, 11⟩, ⟨2, 2, 0, 8⟩, ⟨1, 2, 0, 6⟩, ⟨107, 2, 1, 3⟩, ⟨108, 2, 1, 2⟩, ⟨107, 2, 1, 1⟩, ⟨1, 2, 2, 0⟩, ⟨36, 3, 0, 4⟩, ⟨104, 3, 0, 3⟩, ⟨36, 3, 0, 2⟩, ⟨100, 4, 0, 0⟩]
noncomputable def terms2 : List Term := [⟨7, 0, 0, 69⟩, ⟨1, 0, 0, 68⟩, ⟨63, 0, 0, 65⟩, ⟨12, 0, 0, 59⟩, ⟨29, 0, 0, 49⟩, ⟨51, 0, 0, 67⟩, ⟨20, 0, 0, 64⟩, ⟨2, 0, 0, 58⟩, ⟨12, 0, 0, 48⟩, ⟨20, 0, 0, 62⟩, ⟨26, 0, 0, 56⟩, ⟨58, 0, 0, 46⟩, ⟨2, 0, 0, 53⟩, ⟨12, 0, 0, 43⟩, ⟨29, 0, 0, 39⟩, ⟨106, 0, 0, 66⟩, ⟨71, 0, 0, 63⟩, ⟨10, 0, 0, 57⟩, ⟨5, 0, 0, 47⟩, ⟨1, 0, 0, 61⟩, ⟨81, 0, 0, 55⟩, ⟨10, 0, 0, 45⟩, ⟨5, 0, 0, 42⟩, ⟨9, 0, 0, 60⟩, ⟨11, 0, 0, 54⟩, ⟨3, 0, 0, 44⟩, ⟨58, 0, 0, 51⟩, ⟨4, 0, 0, 41⟩, ⟨43, 0, 0, 37⟩, ⟨2, 0, 0, 50⟩, ⟨23, 0, 0, 40⟩, ⟨106, 0, 0, 36⟩, ⟨60, 0, 0, 35⟩, ⟨34, 0, 1, 33⟩, ⟨97, 0, 1, 30⟩, ⟨104, 0, 1, 24⟩, ⟨102, 0, 1, 32⟩, ⟨19, 0, 1, 29⟩, ⟨99, 0, 1, 23⟩, ⟨107, 0, 1, 27⟩, ⟨104, 0, 1, 21⟩, ⟨34, 0, 1, 31⟩, ⟨95, 0, 1, 28⟩, ⟨75, 0, 1, 22⟩, ⟨24, 0, 1, 26⟩, ⟨103, 0, 1, 20⟩, ⟨104, 0, 1, 17⟩, ⟨107, 0, 1, 25⟩, ⟨57, 0, 1, 19⟩, ⟨5, 0, 1, 16⟩, ⟨86, 0, 1, 15⟩, ⟨92, 0, 2, 14⟩, ⟨6, 0, 2, 13⟩, ⟨17, 0, 2, 10⟩, ⟨45, 0, 2, 12⟩, ⟨3, 0, 2, 9⟩, ⟨57, 0, 2, 7⟩, ⟨1, 0, 2, 11⟩, ⟨98, 0, 2, 8⟩, ⟨106, 0, 2, 6⟩, ⟨26, 0, 2, 5⟩, ⟨40, 0, 3, 3⟩, ⟨1, 0, 3, 2⟩, ⟨40, 0, 3, 1⟩, ⟨99, 0, 4, 0⟩, ⟨58, 1, 0, 34⟩, ⟨96, 1, 0, 33⟩, ⟨107, 1, 0, 30⟩, ⟨97, 1, 0, 24⟩, ⟨35, 1, 0, 32⟩, ⟨71, 1, 0, 29⟩, ⟨107, 1, 0, 23⟩, ⟨84, 1, 0, 27⟩, ⟨83, 1, 0, 21⟩, ⟨107, 1, 0, 18⟩, ⟨6, 1, 0, 31⟩, ⟨23, 1, 0, 28⟩, ⟨97, 1, 0, 22⟩, ⟨4, 1, 0, 26⟩, ⟨19, 1, 0, 20⟩, ⟨107, 1, 0, 17⟩, ⟨46, 1, 0, 25⟩, ⟨100, 1, 0, 19⟩, ⟨46, 1, 0, 16⟩, ⟨90, 1, 1, 13⟩, ⟨12, 1, 1, 10⟩, ⟨2, 1, 1, 12⟩, ⟨90, 1, 1, 9⟩, ⟨2, 1, 1, 7⟩, ⟨90, 1, 1, 11⟩, ⟨12, 1, 1, 8⟩, ⟨90, 1, 1, 6⟩, ⟨64, 1, 2, 4⟩, ⟨103, 1, 2, 3⟩, ⟨64, 1, 2, 2⟩, ⟨37, 2, 0, 14⟩, ⟨18, 2, 0, 13⟩, ⟨1, 2, 0, 10⟩, ⟨89, 2, 0, 12⟩, ⟨19, 2, 0, 9⟩, ⟨67, 2, 0, 7⟩, ⟨106, 2, 0, 11⟩, ⟨45, 2, 0, 8⟩, ⟨1, 2, 0, 6⟩, ⟨86, 2, 0, 5⟩, ⟨64, 2, 1, 3⟩, ⟨108, 2, 1, 2⟩, ⟨64, 2, 1, 1⟩, ⟨77, 2, 2, 0⟩, ⟨43, 3, 0, 4⟩, ⟨103, 3, 0, 3⟩, ⟨43, 3, 0, 2⟩, ⟨71, 4, 0, 0⟩]
noncomputable def terms3 : List Term := [⟨14, 0, 0, 69⟩, ⟨96, 0, 0, 68⟩, ⟨42, 0, 0, 65⟩, ⟨99, 0, 0, 59⟩, ⟨4, 0, 0, 49⟩, ⟨46, 0, 0, 67⟩, ⟨70, 0, 0, 64⟩, ⟨26, 0, 0, 58⟩, ⟨89, 0, 0, 48⟩, ⟨53, 0, 0, 62⟩, ⟨65, 0, 0, 56⟩, ⟨11, 0, 0, 46⟩, ⟨22, 0, 0, 53⟩, ⟨89, 0, 0, 43⟩, ⟨4, 0, 0, 39⟩, ⟨7, 0, 0, 66⟩, ⟨33, 0, 0, 63⟩, ⟨108, 0, 0, 57⟩, ⟨103, 0, 0, 47⟩, ⟨19, 0, 0, 55⟩, ⟨93, 0, 0, 45⟩, ⟨94, 0, 0, 52⟩, ⟨105, 0, 0, 42⟩, ⟨99, 0, 0, 38⟩, ⟨26, 0, 0, 60⟩, ⟨102, 0, 0, 54⟩, ⟨86, 0, 0, 44⟩, ⟨22, 0, 0, 51⟩, ⟨97, 0, 0, 41⟩, ⟨102, 0, 0, 37⟩, ⟨73, 0, 0, 40⟩, ⟨102, 0, 0, 36⟩, ⟨91, 0, 0, 35⟩, ⟨73, 0, 1, 33⟩, ⟨107, 0, 1, 30⟩, ⟨6, 0, 1, 24⟩, ⟨4, 0, 1, 32⟩, ⟨87, 0, 1, 29⟩, ⟨16, 0, 1, 23⟩, ⟨12, 0, 1, 27⟩, ⟨4, 0, 1, 21⟩, ⟨10, 0, 1, 18⟩, ⟨73, 0, 1, 31⟩, ⟨8, 0, 1, 28⟩, ⟨38, 0, 1, 22⟩, ⟨89, 0, 1, 26⟩, ⟨22, 0, 1, 20⟩, ⟨6, 0, 1, 17⟩, ⟨10, 0, 1, 25⟩, ⟨68, 0, 1, 19⟩, ⟨15, 0, 1, 16⟩, ⟨36, 0, 1, 15⟩, ⟨18, 0, 2, 14⟩, ⟨1, 0, 2, 13⟩, ⟨90, 0, 2, 10⟩, ⟨10, 0, 2, 12⟩, ⟨98, 0, 2, 9⟩, ⟨106, 0, 2, 7⟩, ⟨104, 0, 2, 11⟩, ⟨61, 0, 2, 8⟩, ⟨97, 0, 2, 6⟩, ⟨75, 0, 2, 5⟩, ⟨16, 0, 3, 3⟩, ⟨4, 0, 3, 2⟩, ⟨16, 0, 3, 1⟩, ⟨105, 0, 4, 0⟩, ⟨63, 1, 0, 34⟩, ⟨35, 1, 0, 33⟩, ⟨85, 1, 0, 30⟩, ⟨10, 1, 0, 24⟩, ⟨39, 1, 0, 32⟩, ⟨78, 1, 0, 29⟩, ⟨83, 1, 0, 23⟩, ⟨63, 1, 0, 27⟩, ⟨44, 1, 0, 21⟩, ⟨87, 1, 0, 18⟩, ⟨105, 1, 0, 31⟩, ⟨92, 1, 0, 28⟩, ⟨107, 1, 0, 22⟩, ⟨8, 1, 0, 26⟩, ⟨87, 1, 0, 20⟩, ⟨12, 1, 0, 17⟩, ⟨87, 1, 0, 25⟩, ⟨106, 1, 0, 19⟩, ⟨87, 1, 0, 16⟩, ⟨20, 1, 1, 13⟩, ⟨2, 1, 1, 10⟩, ⟨97, 1, 1, 12⟩, ⟨22, 1, 1, 9⟩, ⟨97, 1, 1, 7⟩, ⟨20, 1, 1, 11⟩, ⟨2, 1, 1, 8⟩, ⟨20, 1, 1, 6⟩, ⟨99, 1, 2, 4⟩, ⟨108, 1, 2, 3⟩, ⟨99, 1, 2, 2⟩, ⟨35, 2, 0, 14⟩, ⟨76, 2, 0, 13⟩, ⟨12, 2, 0, 10⟩, ⟨36, 2, 0, 12⟩, ⟨70, 2, 0, 9⟩, ⟨23, 2, 0, 7⟩, ⟨2, 2, 0, 11⟩, ⟨10, 2, 0, 8⟩, ⟨103, 2, 0, 6⟩, ⟨11, 2, 0, 5⟩, ⟨99, 2, 1, 3⟩, ⟨6, 2, 1, 2⟩, ⟨99, 2, 1, 1⟩, ⟨5, 2, 2, 0⟩, ⟨97, 3, 0, 4⟩, ⟨11, 3, 0, 3⟩, ⟨97, 3, 0, 2⟩, ⟨3, 4, 0, 0⟩]
noncomputable def terms4 : List Term := [⟨8, 0, 0, 69⟩, ⟨101, 0, 0, 68⟩, ⟨36, 0, 0, 65⟩, ⟨97, 0, 0, 59⟩, ⟨62, 0, 0, 49⟩, ⟨48, 0, 0, 67⟩, ⟨78, 0, 0, 64⟩, ⟨32, 0, 0, 58⟩, ⟨93, 0, 0, 48⟩, ⟨11, 0, 0, 62⟩, ⟨73, 0, 0, 56⟩, ⟨12, 0, 0, 46⟩, ⟨33, 0, 0, 53⟩, ⟨93, 0, 0, 43⟩, ⟨62, 0, 0, 39⟩, ⟨5, 0, 0, 66⟩, ⟨24, 0, 0, 63⟩, ⟨102, 0, 0, 57⟩, ⟨106, 0, 0, 47⟩, ⟨108, 0, 0, 61⟩, ⟨9, 0, 0, 55⟩, ⟨97, 0, 0, 45⟩, ⟨102, 0, 0, 52⟩, ⟨101, 0, 0, 42⟩, ⟨105, 0, 0, 38⟩, ⟨10, 0, 0, 60⟩, ⟨97, 0, 0, 54⟩, ⟨2, 0, 0, 44⟩, ⟨65, 0, 0, 51⟩, ⟨94, 0, 0, 41⟩, ⟨61, 0, 0, 37⟩, ⟨1, 0, 0, 50⟩, ⟨64, 0, 0, 40⟩, ⟨102, 0, 0, 36⟩, ⟨22, 0, 0, 35⟩, ⟨85, 0, 1, 33⟩, ⟨4, 0, 1, 30⟩, ⟨3, 0, 1, 24⟩, ⟨3, 0, 1, 32⟩, ⟨103, 0, 1, 29⟩, ⟨12, 0, 1, 23⟩, ⟨4, 0, 1, 27⟩, ⟨8, 0, 1, 21⟩, ⟨4, 0, 1, 18⟩, ⟨85, 0, 1, 31⟩, ⟨12, 0, 1, 28⟩, ⟨16, 0, 1, 22⟩, ⟨99, 0, 1, 26⟩, ⟨16, 0, 1, 20⟩, ⟨7, 0, 1, 17⟩, ⟨8, 0, 1, 25⟩, ⟨58, 0, 1, 19⟩, ⟨11, 0, 1, 16⟩, ⟨45, 0, 1, 15⟩, ⟨12, 0, 2, 14⟩, ⟨107, 0, 2, 13⟩, ⟨101, 0, 2, 10⟩, ⟨58, 0, 2, 12⟩, ⟨101, 0, 2, 9⟩, ⟨51, 0, 2, 7⟩, ⟨105, 0, 2, 11⟩, ⟨35, 0, 2, 8⟩, ⟨103, 0, 2, 6⟩, ⟨80, 0, 2, 5⟩, ⟨61, 0, 3, 3⟩, ⟨2, 0, 3, 2⟩, ⟨61, 0, 3, 1⟩, ⟨12, 0, 4, 0⟩, ⟨61, 1, 0, 34⟩, ⟨28, 1, 0, 33⟩, ⟨76, 1, 0, 30⟩, ⟨12, 1, 0, 24⟩, ⟨2, 1, 0, 32⟩, ⟨64, 1, 0, 29⟩, ⟨77, 1, 0, 23⟩, ⟨17, 1, 0, 27⟩, ⟨36, 1, 0, 21⟩, ⟨76, 1, 0, 18⟩, ⟨107, 1, 0, 31⟩, ⟨102, 1, 0, 28⟩, ⟨4, 1, 0, 22⟩, ⟨2, 1, 0, 26⟩, ⟨103, 1, 0, 20⟩, ⟨4, 1, 0, 17⟩, ⟨47, 1, 0, 25⟩, ⟨4, 1, 0, 19⟩, ⟨47, 1, 0, 16⟩, ⟨7, 1, 1, 13⟩, ⟨105, 1, 1, 10⟩, ⟨105, 1, 1, 12⟩, ⟨6, 1, 1, 9⟩, ⟨105, 1, 1, 7⟩, ⟨7, 1, 1, 11⟩, ⟨105, 1, 1, 8⟩, ⟨7, 1, 1, 6⟩, ⟨51, 1, 2, 4⟩, ⟨2, 1, 2, 3⟩, ⟨51, 1, 2, 2⟩, ⟨108, 2, 0, 14⟩, ⟨79, 2, 0, 13⟩, ⟨71, 2, 0, 10⟩, ⟨34, 2, 0, 12⟩, ⟨77, 2, 0, 9⟩, ⟨46, 2, 0, 7⟩, ⟨1, 2, 0, 11⟩, ⟨58, 2, 0, 8⟩, ⟨107, 2, 0, 6⟩, ⟨31, 2, 0, 5⟩, ⟨51, 2, 1, 3⟩, ⟨2, 2, 1, 2⟩, ⟨51, 2, 1, 1⟩, ⟨29, 2, 2, 0⟩, ⟨25, 3, 0, 4⟩, ⟨10, 3, 0, 3⟩, ⟨25, 3, 0, 2⟩, ⟨21, 4, 0, 0⟩]
noncomputable def terms5 : List Term := [⟨1, 0, 0, 14⟩, ⟨1, 0, 0, 10⟩, ⟨2, 0, 0, 12⟩, ⟨108, 0, 0, 7⟩, ⟨4, 0, 0, 8⟩, ⟨2, 0, 0, 5⟩, ⟨105, 0, 1, 3⟩, ⟨105, 0, 1, 1⟩, ⟨2, 0, 2, 0⟩, ⟨107, 1, 0, 4⟩, ⟨107, 1, 0, 2⟩, ⟨1, 2, 0, 0⟩]
def terms : Fin 6 → List Term := ![terms0, terms1, terms2, terms3, terms4, terms5]

def retainedExpr (n : Fin 70) : Expr :=
  .var 2 ^ SeedVectors.exponent n 0 * .var 3 ^ SeedVectors.exponent n 1 *
    .var 4 ^ SeedVectors.exponent n 2 * .var 5 ^ SeedVectors.exponent n 3

def termExpr (t : Term) : Expr :=
  .num t.c * (.var 0 ^ t.a * .var 1 ^ t.b * retainedExpr t.node)

def listExpr : List Term → Expr
  | [] => 0
  | t :: ts => termExpr t + listExpr ts

def shiftVar : Fin 6 → Expr :=
  ![.var 0 - .var 2 - .var 4, .var 1 - .var 3 - .var 5, .var 2, .var 3, .var 4, .var 5]

def shiftExpr : Expr → Expr
  | .num n => .num n
  | .var i => shiftVar i
  | .add p q => shiftExpr p + shiftExpr q
  | .mul p q => shiftExpr p * shiftExpr q
  | .neg p => -shiftExpr p
  | .pow p n => shiftExpr p ^ n

theorem shiftExpr_sound (e : Expr) :
    Expr.denote (shiftExpr e) = QcrSeedTraceCert.shiftAlg (Expr.denote e) := by
  induction e with
  | num n => simp [shiftExpr, Expr.denote]
  | var i => fin_cases i <;> simp [shiftExpr, shiftVar, Expr.denote, QcrSeedTraceCert.shiftAlg]
  | add p q hp hq => simp only [shiftExpr, Expr.denote, map_add, hp, hq]
  | mul p q hp hq => simp only [shiftExpr, Expr.denote, map_mul, hp, hq]
  | neg p hp => simp only [shiftExpr, Expr.denote, map_neg, hp]
  | pow p n hp => simp only [shiftExpr, Expr.denote, Expr.denote_pow, map_pow, hp]

def sourceCheck (i : Fin 6) : Bool :=
  QcrSeedTraceST.checkZero6 (QcrSeedTraceST.mergeAdd6
    (Expr.sparse (listExpr (terms i)))
    (QcrSeedTraceST.sparseNeg6 (Expr.sparse (shiftExpr (QcrSeedTraceST.curveExpr i)))))

section FastSource

open QcrSeedTraceST

/-! The term side of `sourceCheck` is a sum of monomials. Its sparse normal form is computed
by a direct sorted insertion, proved equal to the generic sparse evaluator. -/

private def norm6 (l : Sparse6) : Sparse6 :=
  (l.map (fun t ↦ (t.1, t.2 % 109))).filter (fun t ↦ t.2 != 0)

private def Canon (l : Sparse6) : Prop := ∀ x ∈ l, x.2 % 109 = x.2 ∧ x.2 ≠ 0

private theorem norm6_canon (l : Sparse6) : Canon (norm6 l) := by
  intro x hx
  simp only [norm6, List.mem_filter, List.mem_map, bne_iff_ne, ne_eq] at hx
  obtain ⟨⟨t, _, rfl⟩, h0⟩ := hx
  exact ⟨Nat.mod_mod _ _, h0⟩

private theorem norm6_of_canon {l : Sparse6} (h : Canon l) : norm6 l = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    have hl := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    simp only [norm6] at hl ⊢
    simp only [List.map_cons, h1, List.filter_cons, bne_iff_ne, ne_eq, h2, not_false_eq_true,
      ↓reduceIte, hl]

private theorem norm6_cons (x : Monomial6 × ℕ) (l : Sparse6) :
    norm6 (x :: l) = if x.2 % 109 = 0 then norm6 l else (x.1, x.2 % 109) :: norm6 l := by
  by_cases h : x.2 % 109 = 0 <;> simp [norm6, h]

private theorem mergeAdd6_nil_left (q : Sparse6) : mergeAdd6 [] q = q :=
  (mergeAdd6.eq_def _ _).trans rfl

private theorem mergeAdd6_nil_right (p : Sparse6) : mergeAdd6 p [] = p := by
  cases p <;> exact (mergeAdd6.eq_def _ _).trans rfl

private theorem mergeAdd6_cons (a c b d : ℕ) (p q : Sparse6) :
    mergeAdd6 ((a, c) :: p) ((b, d) :: q) =
      if a = b then (a, c + d) :: mergeAdd6 p q
      else if a ≤ b then (a, c) :: mergeAdd6 p ((b, d) :: q)
      else (b, d) :: mergeAdd6 ((a, c) :: p) q :=
  (mergeAdd6.eq_def _ _).trans rfl

private def insF (a c : ℕ) (acc : Sparse6) : Sparse6 :=
  List.rec (motive := fun _ ↦ Sparse6) [(a, c)]
    (fun x q ih ↦
      Bool.rec (motive := fun _ ↦ Sparse6)
        (Bool.rec (motive := fun _ ↦ Sparse6) (x :: ih) ((a, c) :: x :: q) (Nat.ble a x.1))
        (Bool.rec (motive := fun _ ↦ Sparse6) ((a, Nat.mod (Nat.add c x.2) 109) :: q) q
          (Nat.beq (Nat.mod (Nat.add c x.2) 109) 0))
        (Nat.beq a x.1)) acc

private theorem natBeq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a
private theorem natBeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [← Bool.not_eq_true]; exact fun e ↦ h (Nat.eq_of_beq_eq_true e)
private theorem natBle_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  rw [← Bool.not_eq_true, Nat.ble_eq]; exact h

private theorem insF_cons (a c b d : ℕ) (q : Sparse6) :
    insF a c ((b, d) :: q) =
      if a = b then (if (c + d) % 109 = 0 then q else (a, (c + d) % 109) :: q)
      else if a ≤ b then (a, c) :: (b, d) :: q
      else (b, d) :: insF a c q := by
  change Bool.rec (motive := fun _ ↦ Sparse6)
      (Bool.rec (motive := fun _ ↦ Sparse6) ((b, d) :: insF a c q) ((a, c) :: (b, d) :: q)
        (Nat.ble a b))
      (Bool.rec (motive := fun _ ↦ Sparse6) ((a, (c + d) % 109) :: q) q
        (Nat.beq ((c + d) % 109) 0))
      (Nat.beq a b) = _
  by_cases h1 : a = b
  · rw [natBeq_true h1, ite_eq_left h1]
    by_cases h3 : (c + d) % 109 = 0
    · rw [natBeq_true h3, ite_eq_left h3]
    · rw [natBeq_false h3, ite_eq_right h3]
  · rw [natBeq_false h1, ite_eq_right h1]
    by_cases h2 : a ≤ b
    · rw [Nat.ble_eq_true_of_le h2, ite_eq_left h2]
    · rw [natBle_false h2, ite_eq_right h2]

private theorem smartAdd6_single (a c : ℕ) (hc : c % 109 = c ∧ c ≠ 0) (acc : Sparse6)
    (hacc : Canon acc) : smartAdd6 [(a, c)] acc = insF a c acc := by
  induction acc with
  | nil =>
    change norm6 (mergeAdd6 [(a, c)] []) = [(a, c)]
    rw [mergeAdd6_nil_right]
    exact norm6_of_canon (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hc)
  | cons x q ih =>
    obtain ⟨b, d⟩ := x
    have hx := hacc (b, d) List.mem_cons_self
    have hq : Canon q := fun y hy ↦ hacc y (List.mem_cons_of_mem _ hy)
    change norm6 (mergeAdd6 [(a, c)] ((b, d) :: q)) = _
    rw [mergeAdd6_cons, insF_cons]
    by_cases h1 : a = b
    · rw [ite_eq_left h1, ite_eq_left h1, mergeAdd6_nil_left, norm6_cons, norm6_of_canon hq]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : a ≤ b
      · rw [ite_eq_left h2, ite_eq_left h2, mergeAdd6_nil_left]
        exact norm6_of_canon (fun y hy ↦ by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hc
          · exact hacc y hy)
      · have hd1 : d % 109 = d := hx.1
        have hd2 : d ≠ 0 := hx.2
        rw [ite_eq_right h2, ite_eq_right h2, norm6_cons, ite_eq_right (by rw [hd1]; exact hd2)]
        change (b, d % 109) :: smartAdd6 [(a, c)] q = _
        rw [hd1, ih hq]

private def powKey (v : ℕ) : ℕ → ℕ
  | 0 => zeroMonomial6
  | n + 1 => addExp6 v (powKey v n)

private def termKey (t : Term) : ℕ :=
  addExp6 zeroMonomial6
    (addExp6 (addExp6 (powKey (variableMonomial6 0) t.a) (powKey (variableMonomial6 1) t.b))
      (addExp6 (addExp6 (addExp6
        (powKey (variableMonomial6 2) (SeedVectors.exponent t.node 0))
        (powKey (variableMonomial6 3) (SeedVectors.exponent t.node 1)))
        (powKey (variableMonomial6 4) (SeedVectors.exponent t.node 2)))
        (powKey (variableMonomial6 5) (SeedVectors.exponent t.node 3))))

private theorem smartMul6_single (a c b d : ℕ) :
    smartMul6 [(a, c)] [(b, d)] =
      if (c * d) % 109 = 0 then [] else [(addExp6 a b, (c * d) % 109)] := by
  by_cases h : (c * d) % 109 = 0 <;>
    simp [smartMul6, show ∀ p q, fastMul6 p q = fastMulAux6 16 p q from fun _ _ ↦ rfl,
      fastMulAux6, sparseMul6, h]

private theorem smartMul6_mono (a b : ℕ) : smartMul6 [(a, 1)] [(b, 1)] = [(addExp6 a b, 1)] := by
  rw [smartMul6_single]; rfl

private theorem sparsePow6_single (v n : ℕ) : sparsePow6 [(v, 1)] n = [(powKey v n, 1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change smartMul6 [(v, 1)] (sparsePow6 [(v, 1)] n) = _
    rw [ih, smartMul6_mono]
    rfl

private theorem sparse_termExpr (t : Term) :
    Expr.sparse (termExpr t) =
      if t.c % 109 = 0 then [] else [(termKey t, t.c % 109)] := by
  change smartMul6 [(zeroMonomial6, t.c)]
    (smartMul6 (smartMul6 (sparsePow6 [(variableMonomial6 0, 1)] t.a)
        (sparsePow6 [(variableMonomial6 1, 1)] t.b))
      (smartMul6 (smartMul6 (smartMul6
        (sparsePow6 [(variableMonomial6 2, 1)] (SeedVectors.exponent t.node 0))
        (sparsePow6 [(variableMonomial6 3, 1)] (SeedVectors.exponent t.node 1)))
        (sparsePow6 [(variableMonomial6 4, 1)] (SeedVectors.exponent t.node 2)))
        (sparsePow6 [(variableMonomial6 5, 1)] (SeedVectors.exponent t.node 3)))) = _
  simp only [sparsePow6_single, smartMul6_mono]
  rw [smartMul6_single, Nat.mul_one]
  rfl

private def listF (ts : List Term) : Sparse6 :=
  List.rec (motive := fun _ ↦ Sparse6) []
    (fun t _ ih ↦ Bool.rec (motive := fun _ ↦ Sparse6)
      (insF (termKey t) (Nat.mod t.c 109) ih) ih (Nat.beq (Nat.mod t.c 109) 0)) ts

private theorem smartAdd6_single' (a c : ℕ) (hc : c % 109 = c ∧ c ≠ 0) (acc : Sparse6)
    (hacc : acc = [(zeroMonomial6, 0)] ∨ Canon acc) :
    smartAdd6 [(a, c)] acc = insF a c (norm6 acc) := by
  rcases hacc with rfl | hacc
  · change norm6 (mergeAdd6 [(a, c)] [(zeroMonomial6, 0)]) = [(a, c)]
    rw [mergeAdd6_cons]
    by_cases h1 : a = zeroMonomial6
    · rw [ite_eq_left h1, mergeAdd6_nil_left]
      exact norm6_of_canon (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact ⟨hc.1, hc.2⟩)
    · have h2 : ¬ a ≤ zeroMonomial6 := fun h ↦ h1 (Nat.le_zero.mp h)
      rw [ite_eq_right h1, ite_eq_right h2, mergeAdd6_nil_right, norm6_cons]
      exact norm6_of_canon (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hc)
  · rw [norm6_of_canon hacc]
    exact smartAdd6_single a c hc acc hacc

private theorem sparse_listExpr (ts : List Term) :
    norm6 (Expr.sparse (listExpr ts)) = listF ts ∧
      (ts ≠ [] → Canon (Expr.sparse (listExpr ts))) := by
  induction ts with
  | nil => exact ⟨rfl, fun h ↦ absurd rfl h⟩
  | cons t ts ih =>
    have hA : Expr.sparse (listExpr (t :: ts)) =
        smartAdd6 (Expr.sparse (termExpr t)) (Expr.sparse (listExpr ts)) := rfl
    have hC : Canon (Expr.sparse (listExpr (t :: ts))) := hA ▸ norm6_canon _
    refine ⟨?_, fun _ ↦ hC⟩
    rw [norm6_of_canon hC, hA, sparse_termExpr]
    change _ = Bool.rec (motive := fun _ ↦ Sparse6)
      (insF (termKey t) (t.c % 109) (listF ts)) (listF ts) (Nat.beq (t.c % 109) 0)
    by_cases h0 : t.c % 109 = 0
    · rw [ite_eq_left h0, natBeq_true h0]
      change norm6 (mergeAdd6 [] _) = _
      rw [mergeAdd6_nil_left]
      exact ih.1
    · rw [ite_eq_right h0, natBeq_false h0, ← ih.1]
      refine smartAdd6_single' _ _ ⟨Nat.mod_mod _ _, h0⟩ _ ?_
      cases ts with
      | nil => exact Or.inl rfl
      | cons u us => exact Or.inr (ih.2 (List.cons_ne_nil _ _))

private def listFast (ts : List Term) : Sparse6 :=
  List.rec (motive := fun _ ↦ Sparse6) [(zeroMonomial6, 0)] (fun _ _ _ ↦ listF ts) ts

private theorem sparse_listExpr_eq (ts : List Term) : Expr.sparse (listExpr ts) = listFast ts := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    have h := sparse_listExpr (t :: ts)
    rw [norm6_of_canon (h.2 (List.cons_ne_nil _ _))] at h
    exact h.1

private def sourceCheckF (i : Fin 6) : Bool :=
  checkZero6 (mergeAdd6 (listFast (terms i))
    (sparseNeg6 (Expr.sparse (shiftExpr (curveExpr i)))))

private theorem sourceCheck_eq : sourceCheck = sourceCheckF := by
  funext i
  unfold sourceCheck sourceCheckF
  rw [sparse_listExpr_eq]

end FastSource

theorem sources_ok : (List.finRange 6).all sourceCheck = true := by
  rw [sourceCheck_eq]
  decide +kernel

theorem source_eq (i : Fin 6) : Expr.denote (listExpr (terms i)) = shiftedGenerators i := by
  have hc := List.all_eq_true.mp sources_ok i (List.mem_finRange i)
  have he := QcrSeedTraceST.sparseEq6_sound _ _ hc
  rw [Expr.sparse_sound, Expr.sparse_sound, shiftExpr_sound, QcrSeedTraceST.curveExpr_eq] at he
  exact he

end SeedGenerators

namespace SeedGenerators

open BinaryPacked

def totalDegree (i : Fin 6) : Nat := if i = 5 then 2 else 4

def termShape (D : Nat) (t : Term) : Bool :=
  Nat.ble t.c 127 && Nat.beq (SeedVectors.degree t.node + t.a + t.b) D

def shapesCheck : Bool := (List.finRange 6).all (fun i ↦
  Nat.ble (terms i).length 1000 && (terms i).all (termShape (totalDegree i)))

theorem shapes_ok : shapesCheck = true := by decide +kernel

theorem shape (i : Fin 6) : (terms i).length ≤ 1000 ∧
    ∀ t ∈ terms i, t.c ≤ 127 ∧ SeedVectors.degree t.node + t.a + t.b = totalDegree i := by
  have h := List.all_eq_true.mp shapes_ok i (List.mem_finRange i)
  simp only [Nat.ble_eq, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  intro t ht
  have hh := List.all_eq_true.mp h.2 t ht
  simp only [termShape, Bool.and_eq_true, Nat.ble_eq] at hh
  exact ⟨hh.1, Nat.eq_of_beq_eq_true hh.2⟩

def naturalTerm (t : Term) : NatVector :=
  (Polynomial.C t.c * Polynomial.X ^ t.a) • columnVector (SeedVectors.column t.node) false

def naturalSum : List Term → NatVector
  | [] => 0
  | t :: ts => naturalTerm t + naturalSum ts

def naturalCode : List Term → Nat
  | [] => 0
  | t :: ts => t.c * Nat.shiftLeft (packColumn (SeedVectors.column t.node)) (32 * t.a) +
    naturalCode ts

theorem naturalTerm_mass (t : Term) (hc : t.c ≤ 127) (r : Fin 80) :
    (naturalTerm t r).eval 1 ≤ 161290 := by
  have h := (SeedVectors.bounds t.node).row_mass false r
  dsimp only [naturalTerm, Pi.smul_apply, smul_eq_mul]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]
  exact Nat.mul_le_mul hc h

theorem naturalSum_mass (ts : List Term) (hc : ∀ t ∈ ts, t.c ≤ 127) (r : Fin 80) :
    (naturalSum ts r).eval 1 ≤ ts.length * 161290 := by
  induction ts with
  | nil => simp [naturalSum]
  | cons t ts ih =>
    have ht := naturalTerm_mass t (hc t (by simp)) r
    have hh := ih (fun u hu ↦ hc u (by simp [hu]))
    simp only [naturalSum, Pi.add_apply, Polynomial.eval_add, List.length_cons]
    omega

theorem naturalTerm_degree (D : Nat) (t : Term)
    (ht : SeedVectors.degree t.node + t.a + t.b = D) (r : Fin 80) :
    (naturalTerm t r).natDegree ≤ D := by
  have hv := (SeedVectors.bounds t.node).row_degree false r
  have hc : (Polynomial.C t.c * Polynomial.X ^ t.a : Polynomial Nat).natDegree ≤ t.a := by
    apply le_trans Polynomial.natDegree_mul_le
    simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add, le_refl]
  have hm := Polynomial.natDegree_mul_le
    (p := Polynomial.C t.c * Polynomial.X ^ t.a)
    (q := columnVector (SeedVectors.column t.node) false r)
  dsimp only [naturalTerm, Pi.smul_apply, smul_eq_mul]
  omega

theorem naturalSum_degree (D : Nat) (ts : List Term)
    (ht : ∀ t ∈ ts, SeedVectors.degree t.node + t.a + t.b = D) (r : Fin 80) :
    (naturalSum ts r).natDegree ≤ D := by
  induction ts with
  | nil => simp [naturalSum]
  | cons t ts ih =>
    have hh := ih (fun u hu ↦ ht u (by simp [hu]))
    rw [naturalSum, Pi.add_apply]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (naturalTerm_degree D t (ht t (by simp)) r) hh)

theorem naturalCode_sound (ts : List Term) :
    (rowPack (naturalSum ts)).eval (2 ^ 32) = naturalCode ts := by
  induction ts with
  | nil => simp [naturalSum, rowPack, naturalCode]
  | cons t ts ih =>
    have hv := SeedVectors.bounds t.node
    have hp := packColumn_sound (SeedVectors.column t.node) hv.rows_lt (by
      intro u hu
      exact (BinaryPacked.signedColumn_shape _ hv.signed u hu).1)
    simp only [naturalSum, rowPack_add, Polynomial.eval_add, ih, naturalCode]
    rw [naturalTerm, rowPack_smul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hp]
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, ← pow_mul]
    ring

def zeroCheck (i : Fin 6) : Bool :=
  QcrSeedTraceCert.allZeroLand1 (QcrSeedTraceCert.limbMask 32 25 880) (naturalCode (terms i))

theorem zeros_ok : (List.finRange 6).all zeroCheck = true := by decide +kernel

/-- The six shifted generators have zero normal vector over the univariate coefficient ring. -/
theorem naturalSum_zero (i : Fin 6) : reduceVector (naturalSum (terms i)) = 0 := by
  have hs := shape i
  have hD : totalDegree i ≤ 4 := by simp [totalDegree]; split_ifs <;> omega
  have hd : ∀ r, (naturalSum (terms i) r).natDegree < 11 := by
    intro r
    have h := naturalSum_degree (totalDegree i) (terms i) (fun t ht ↦ (hs.2 t ht).2) r
    omega
  have hm : ∀ r, (naturalSum (terms i) r).eval 1 < 2 ^ 32 := by
    intro r
    have h := naturalSum_mass (terms i) (fun t ht ↦ (hs.2 t ht).1) r
    omega
  exact funext (rowPack_check (naturalSum (terms i)) hd hm (naturalCode (terms i))
    (naturalCode_sound (terms i)).symm
    (List.all_eq_true.mp zeros_ok i (List.mem_finRange i)))

end SeedGenerators

namespace SeedGenerators

open BinaryPacked

/-- Restore the coefficient field in a packed generator summand. -/
theorem reduce_naturalTerm (t : Term) :
    reduceVector (naturalTerm t) =
      (t.c : k) • ((Polynomial.X : Polynomial k) ^ t.a • SeedVectors.V t.node) := by
  rw [naturalTerm, reduceVector_smul]
  funext r
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, Polynomial.C_mul']
  rfl

/-- The same summand in the homogeneous six-variable polynomial ring. -/
def termPolynomial (t : Term) : P :=
  (t.c : k) • ((X 0 ^ t.a * X 1 ^ t.b) * SeedVectors.polynomial t.node)

theorem retainedExpr_sound (n : Fin 70) :
    QcrSeedTraceST.Expr.denote (retainedExpr n) = SeedVectors.polynomial n := by
  simp only [retainedExpr, QcrSeedTraceST.Expr.denote_mul, QcrSeedTraceST.Expr.denote_pow,
    QcrSeedTraceST.Expr.denote_var, SeedVectors.polynomial, retainedMonomial,
    Fin.prod_univ_four]
  rfl

theorem termExpr_sound (t : Term) :
    QcrSeedTraceST.Expr.denote (termExpr t) = termPolynomial t := by
  simp only [termExpr, QcrSeedTraceST.Expr.denote_mul, QcrSeedTraceST.Expr.denote_pow,
    QcrSeedTraceST.Expr.denote_var, QcrSeedTraceST.Expr.denote_num, retainedExpr_sound,
    termPolynomial, smul_eq_C_mul]

theorem evaluation_parameters (a b : Nat) (p : P) :
    SeedVectors.evaluation ((X 0 ^ a * X 1 ^ b) * p) *ᵥ Pi.single 79 1 =
      ((X 0 : P) ^ a * X 1 ^ b) • (SeedVectors.evaluation p *ᵥ Pi.single 79 1) := by
  have h0 : SeedVectors.evaluation (X 0) = (X 0 : P) • 1 := by
    rw [SeedVectors.evaluation, sixEvaluation_X]
    rfl
  have h1 : SeedVectors.evaluation (X 1) = (X 1 : P) • 1 := by
    rw [SeedVectors.evaluation, sixEvaluation_X]
    rfl
  rw [map_mul, map_mul, map_pow, map_pow, h0, h1, smul_pow, smul_pow,
    one_pow, one_pow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]

theorem term_evaluation (D : Nat) (t : Term)
    (hD : SeedVectors.degree t.node + t.a + t.b = D) :
    SeedVectors.evaluation (termPolynomial t) *ᵥ Pi.single 79 1 =
      liftVector SeedData.degrees D (reduceVector (naturalTerm t)) := by
  rw [termPolynomial, map_smul, Matrix.smul_mulVec, evaluation_parameters,
    SeedVectors.evaluate_polynomial, reduce_naturalTerm, liftVector_smul, ← hD,
    liftVector_binary_smul SeedData.degrees (SeedVectors.degree t.node)
      (SeedVectors.V t.node) ((SeedVectors.bounds t.node).gradedVector false) t.a t.b]

theorem list_evaluation (D : Nat) (ts : List Term)
    (hD : ∀ t ∈ ts, SeedVectors.degree t.node + t.a + t.b = D) :
    SeedVectors.evaluation (QcrSeedTraceST.Expr.denote (listExpr ts)) *ᵥ Pi.single 79 1 =
      liftVector SeedData.degrees D (reduceVector (naturalSum ts)) := by
  induction ts with
  | nil => simp [listExpr, naturalSum]
  | cons t ts ih =>
    have hh := ih (fun u hu ↦ hD u (by simp [hu]))
    rw [listExpr, QcrSeedTraceST.Expr.denote_add, termExpr_sound,
      map_add, Matrix.add_mulVec, term_evaluation D t (hD t (by simp)), hh,
      naturalSum, map_add, liftVector_add]

/-- The concrete matrix action annihilates each frozen shifted curve equation. -/
theorem generators (i : Fin 6) :
    SeedVectors.evaluation (shiftedGenerators i) *ᵥ Pi.single 79 1 = 0 := by
  rw [← source_eq i, list_evaluation (totalDegree i) (terms i)
    (fun t ht ↦ ((shape i).2 t ht).2), naturalSum_zero i, liftVector_zero]

end SeedGenerators

end QcrSeedRegularPair

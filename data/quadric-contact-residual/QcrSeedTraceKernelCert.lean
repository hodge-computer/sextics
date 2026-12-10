import Proposal.QcrSeedTraceKernelData

/-!
# Arithmetic identities and a preliminary quotient representation

The closed arithmetic results culminate in `trace_of_matrix_preimage`.
The `Model` namespace constructs a representation of the actual affine
curve using the frozen commuting matrices and their cyclic monomials.
Identifying the arithmetic tables with the actual Jacobian, cleared
numerator, and basis traces remains unfinished. This module does not
export the final candidate identity or the concrete seed binding.
-/

set_option autoImplicit false

noncomputable section

namespace QcrSeedTraceKernelCert

open QcrTraceFormInstance QcrSeedSpecialization QcrSeedTraceBinding QcrSeedTraceFinal
open QcrSeedTraceComplete QcrSeedTraceTheorem QcrSeedTraceCert28
open QcrSeedTraceKernelData
open scoped BigOperators Matrix

abbrev Poly := Polynomial SeedField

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
    have hm : 2 ^ (W * (L + 1)) = 2 ^ (W * L) * 2 ^ W := by rw [Nat.mul_add, mul_one, pow_add]
    have hsub : 2 ^ (W * L) * (2 ^ W - 1) = 2 ^ (W * L) * 2 ^ W - 2 ^ (W * L) := by
      rw [Nat.mul_sub, mul_one]
    have hle : 2 ^ (W * L) ≤ 2 ^ (W * L) * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
    omega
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
    have h3 : 1 ≤ 2 ^ (W - b) := Nat.one_le_pow _ _ (by decide)
    have h4 : 2 ^ U ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hUb
    have h5 : (2 ^ (W - b) - 1) * 2 ^ b = 2 ^ (W - b) * 2 ^ b - 2 ^ b := by rw [Nat.sub_mul, one_mul]
    rw [h1, mul_comm (2 ^ b)] at *
    have h6 : 2 ^ b ≤ 2 ^ (W - b) * 2 ^ b := Nat.le_mul_of_pos_left _ (by omega)
    omega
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

def rawNatural (r : Raw) : Polynomial ℕ := QcrSeedRegularPair.BinaryPacked.decode 40 200 r.large

def rawPoly (r : Raw) : Poly := (rawNatural r).map (Nat.castRingHom SeedField)

private theorem raw_bounds (r : Raw) (h : r.valid = true) :
    r.large < 2 ^ (40 * 200) ∧ (rawNatural r).eval 1 ≤ 25400 := by
  simp only [Raw.valid, Bool.and_eq_true, Nat.blt_eq] at h
  have hmask := Nat.eq_of_beq_eq_true h.2
  rw [validMask_eq] at hmask
  have hlimit : validLimit = 2 ^ (40 * 200) := validLimit_eq
  refine ⟨hlimit ▸ h.1, ?_⟩
  apply QcrSeedRegularPair.BinaryPacked.mass_decode 40 200 r.large 127
  intro j hj
  set c := (r.large / 2 ^ (40 * j)) % 2 ^ 40
  have hc : c < 2 ^ 40 := Nat.mod_lt _ (by positivity)
  have hu : c < 2 ^ 7 := by
    apply Nat.lt_pow_two_of_testBit
    intro b hb
    by_cases hbw : b < 40
    · have hm := limbMask_testBit 40 7 200 (by decide) (by decide) hj hb hbw
      have hz : (r.large &&& QcrSeedTraceCert.limbMask 40 7 200).testBit (40 * j + b) = false := by
        change (Nat.land r.large (QcrSeedTraceCert.limbMask 40 7 200)).testBit (40 * j + b) = false
        rw [hmask]
        simp
      rw [Nat.testBit_and, hm, Bool.and_true] at hz
      have he : c.testBit b = r.large.testBit (40 * j + b) := by
        simp only [c, Nat.testBit_mod_two_pow, hbw, decide_true, Bool.true_and,
          Nat.testBit_div_two_pow, add_comm]
      rw [he, hz]
    · exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

def pairingCheck (a b : Fin 80 → Raw) (d r : Raw) : Bool :=
  QcrSeedTraceCert.allZeroLand1 (QcrSeedTraceCert.limbMask 40 33 401)
    ((∑ j, (a j).large * (b j).large) + 108 * d.large * r.large)

theorem pairing_sound (a b : Fin 80 → Raw) (d r : Raw)
    (ha : ∀ i, (a i).valid = true) (hb : ∀ i, (b i).valid = true)
    (hd : d.valid = true) (hr : r.valid = true)
    (h : pairingCheck a b d r = true) :
    (∑ j, rawPoly (a j) * rawPoly (b j)) = rawPoly d * rawPoly r := by
  let p : Polynomial ℕ := (∑ j, rawNatural (a j) * rawNatural (b j)) +
    Polynomial.C 108 * (rawNatural d * rawNatural r)
  have he (z : Raw) (hz : z.valid = true) : (rawNatural z).eval (2 ^ 40) = z.large :=
    QcrSeedRegularPair.BinaryPacked.eval_decode 40 200 z.large (raw_bounds z hz).1
  have hlarge : p.eval (2 ^ 40) =
      (∑ j, (a j).large * (b j).large) + 108 * d.large * r.large := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, he d hd, he r hr, fun i ↦ he (a i) (ha i),
      fun i ↦ he (b i) (hb i), mul_assoc]
  have hdeg (z : Raw) : (rawNatural z).natDegree ≤ 200 :=
    Nat.le_of_lt (QcrSeedRegularPair.BinaryPacked.degree_decode 40 200 z.large (by decide))
  have hdegree : p.natDegree < 401 := by
    apply Nat.lt_succ_of_le
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      exact Polynomial.natDegree_mul_le_of_le (hdeg (a i)) (hdeg (b i))
    · exact Polynomial.natDegree_mul_le_of_le (by simp :
        (Polynomial.C 108 : Polynomial ℕ).natDegree ≤ 0)
        (Polynomial.natDegree_mul_le_of_le (hdeg d) (hdeg r))
  have hmass : p.eval 1 < 2 ^ 40 := by
    have hs : (∑ j : Fin 80, (rawNatural (a j)).eval 1 * (rawNatural (b j)).eval 1) ≤
        80 * (25400 * 25400) := by
      calc
        _ ≤ ∑ _j : Fin 80, (25400 * 25400) := Finset.sum_le_sum fun i _ ↦
          Nat.mul_le_mul (raw_bounds (a i) (ha i)).2 (raw_bounds (b i) (hb i)).2
        _ = _ := by simp
    simp only [p, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    have hprod := Nat.mul_le_mul (raw_bounds d hd).2 (raw_bounds r hr).2
    have htotal := Nat.add_le_add hs (Nat.mul_le_mul_left 108 hprod)
    exact lt_of_le_of_lt htotal (by decide)
  have hz := QcrSeedRegularPair.BinaryPacked.map_zero_of_check 40 33 401
    ((∑ j, (a j).large * (b j).large) + 108 * d.large * r.large) p
    (by decide) (by decide) (by decide) hdegree hmass hlarge.symm h
  simp only [p, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C] at hz
  change (∑ j, rawPoly (a j) * rawPoly (b j)) +
    Polynomial.C (108 : SeedField) * (rawPoly d * rawPoly r) = 0 at hz
  have h108 : (108 : SeedField) = -1 := by decide +kernel
  rw [h108, map_neg, map_one, neg_one_mul] at hz
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hz)

private theorem matrix_valid_at (i j : Fin 80) : (jac i j).valid = true :=
  List.all_eq_true.mp (List.all_eq_true.mp matrix_valid i (List.mem_finRange i))
    j (List.mem_finRange j)

private theorem vectors_valid_at (i : Fin 80) :
    (numerator i).valid = true ∧ (traces i).valid = true ∧ (w1 i).valid = true ∧
      (w2 i).valid = true ∧ (w3 i).valid = true := by
  have h := vectors_valid
  simp only [vectorsValid, Bool.and_eq_true] at h
  have hi := List.all_eq_true.mp h.1.1 i (List.mem_finRange i)
  simpa only [Bool.and_eq_true, and_assoc] using hi

private theorem denominator_valid : denominator.valid = true := by
  have h := vectors_valid
  simp only [vectorsValid, Bool.and_eq_true] at h
  exact h.1.2

private theorem candidate_valid : candidate.valid = true := by
  have h := vectors_valid
  simp only [vectorsValid, Bool.and_eq_true] at h
  exact h.2

private theorem one_valid : QcrSeedTraceKernelData.one.valid = true := by decide +kernel

theorem rawPoly_one : rawPoly QcrSeedTraceKernelData.one = 1 := by
  have h : QcrSeedRegularPair.BinaryPacked.decode 40 200 1 = 1 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    cases j with
    | zero => norm_num [QcrSeedRegularPair.BinaryPacked.coeff_decode]
    | succ j =>
      have hp : 1 < 2 ^ (40 * (j + 1)) := one_lt_pow₀ (by decide) (by omega)
      have hcoeff : (1 : Polynomial ℕ).coeff (j + 1) = 0 := by
        rw [Polynomial.coeff_one]
        simp
      rw [QcrSeedRegularPair.BinaryPacked.coeff_decode, hcoeff]
      simp [Nat.div_eq_of_lt hp]
  change (QcrSeedRegularPair.BinaryPacked.decode 40 200 1).map (Nat.castRingHom SeedField) = 1
  rw [h, Polynomial.map_one]

def jacobianMatrix : Matrix (Fin 80) (Fin 80) Poly := fun i j ↦ rawPoly (jac i j)

def vector (v : Fin 80 → Raw) : Fin 80 → Poly := fun i ↦ rawPoly (v i)

theorem first_identity : jacobianMatrix *ᵥ vector w1 = vector numerator := by
  funext i
  have hc := List.all_eq_true.mp first_check i (List.mem_finRange i)
  have he := pairing_sound (jac i) w1 QcrSeedTraceKernelData.one (numerator i)
    (matrix_valid_at i) (fun j ↦ (vectors_valid_at j).2.2.1) one_valid
    (vectors_valid_at i).1 (by simpa only [pairingCheck, actionCheck, resultMask_eq] using hc)
  simpa only [rawPoly_one, one_mul, Matrix.mulVec, dotProduct, jacobianMatrix, vector] using he

theorem second_identity : jacobianMatrix *ᵥ vector w2 = vector w1 := by
  funext i
  have hc := List.all_eq_true.mp second_check i (List.mem_finRange i)
  have he := pairing_sound (jac i) w2 QcrSeedTraceKernelData.one (w1 i)
    (matrix_valid_at i) (fun j ↦ (vectors_valid_at j).2.2.2.1) one_valid
    (vectors_valid_at i).2.2.1 (by simpa only [pairingCheck, actionCheck, resultMask_eq] using hc)
  simpa only [rawPoly_one, one_mul, Matrix.mulVec, dotProduct, jacobianMatrix, vector] using he

theorem dual_identity : jacobianMatrix.transpose *ᵥ vector w3 = rawPoly denominator • vector traces := by
  funext i
  have hc := List.all_eq_true.mp third_check i (List.mem_finRange i)
  exact pairing_sound (fun j ↦ jac j i) w3 denominator (traces i)
    (fun j ↦ matrix_valid_at j i) (fun j ↦ (vectors_valid_at j).2.2.2.2)
    denominator_valid (vectors_valid_at i).2.1
    (by simpa only [pairingCheck, dualCheck, resultMask_eq] using hc)

theorem cleared_pairing_identity :
    (∑ i, rawPoly (w3 i) * rawPoly (w2 i)) = rawPoly denominator * rawPoly candidate :=
  pairing_sound w3 w2 denominator candidate
    (fun j ↦ (vectors_valid_at j).2.2.2.2) (fun j ↦ (vectors_valid_at j).2.2.2.1)
    denominator_valid candidate_valid
    (by simpa only [pairingCheck, traceCheck, resultMask_eq] using trace_check)

theorem denominator_ne_zero : rawPoly denominator ≠ 0 := by
  have h0 : (rawPoly denominator).coeff 0 = 1 := by
    simp only [rawPoly, Polynomial.coeff_map, rawNatural,
      QcrSeedRegularPair.BinaryPacked.coeff_decode]
    decide +kernel
  intro h
  have he := congrArg (fun p : Poly ↦ p.coeff 0) h
  rw [h0, Polynomial.coeff_zero] at he
  exact one_ne_zero he

private theorem quotient_zero_of_larger_power (a b c : ℕ) (hab : a < 2 ^ b)
    (hbc : b ≤ c) : a / 2 ^ c = 0 :=
  Nat.div_eq_of_lt (hab.trans_le (Nat.pow_le_pow_right (by decide) hbc))

theorem rawPoly_candidate : rawPoly candidate = seedTraceCandidateNumerator := by
  let cs : Dense := [106, 53, 108, 82, 1, 67, 40, 4, 69, 20, 47, 27, 101, 18, 33, 46, 28]
  have he : ∀ j : Fin 17, (candidate.large / 2 ^ (40 * j.val)) % 2 ^ 40 = cs[j.val]?.getD 0 := by
    decide +kernel
  have hb : candidate.large < 2 ^ (40 * 17) := by decide +kernel
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  change (rawPoly candidate).coeff j = (densePoly cs).coeff j
  simp only [rawPoly, Polynomial.coeff_map, rawNatural,
    QcrSeedRegularPair.BinaryPacked.coeff_decode, densePoly_coeff]
  by_cases hj : j < 17
  · have hj' : j < 200 := by omega
    simp only [hj', ↓reduceIte]
    exact congrArg (fun n : ℕ ↦ (n : SeedField)) (he ⟨j, hj⟩)
  · have hdiv : candidate.large / 2 ^ (40 * j) = 0 :=
      quotient_zero_of_larger_power candidate.large (40 * 17) (40 * j) hb
        (Nat.mul_le_mul_left 40 (Nat.le_of_not_gt hj))
    have hcs : cs[j]?.getD 0 = 0 := by
      rw [List.getElem?_eq_none (by change 17 ≤ j; omega)]
      rfl
    simp only [hdiv, Nat.zero_mod, ite_self, hcs]
    rfl

theorem cleared_trace_identity :
    (∑ i, rawPoly (w3 i) * rawPoly (w2 i)) = rawPoly denominator * seedTraceCandidateNumerator := by
  rw [← rawPoly_candidate]
  exact cleared_pairing_identity

def functionFieldMatrix : Matrix (Fin 80) (Fin 80) SeedFunctionField :=
  (algebraMap Poly SeedFunctionField).mapMatrix jacobianMatrix

def functionFieldVector (v : Fin 80 → Raw) : Fin 80 → SeedFunctionField :=
  fun i ↦ algebraMap Poly SeedFunctionField (rawPoly (v i))

private theorem dot_transpose_mulVec (M : Matrix (Fin 80) (Fin 80) SeedFunctionField)
    (y x : Fin 80 → SeedFunctionField) :
    (∑ i, (M.transpose *ᵥ y) i * x i) = ∑ i, y i * (M *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The certified dual functional computes the trace pairing of any matrix preimage. -/
theorem trace_of_matrix_preimage (x : Fin 80 → SeedFunctionField)
    (hx : functionFieldMatrix *ᵥ x = functionFieldVector w2) :
    (∑ i, functionFieldVector traces i * x i) =
      algebraMap Poly SeedFunctionField seedTraceCandidateNumerator := by
  let d := algebraMap Poly SeedFunctionField (rawPoly denominator)
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero denominator_ne_zero
  have hy : functionFieldMatrix.transpose *ᵥ functionFieldVector w3 =
      d • functionFieldVector traces := by
    funext i
    have he := congrArg (algebraMap Poly SeedFunctionField) (congrFun dual_identity i)
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum, map_mul,
      functionFieldMatrix, functionFieldVector, jacobianMatrix, vector,
      RingHom.mapMatrix_apply, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, d] using he
  have hp : (∑ i, functionFieldVector w3 i * functionFieldVector w2 i) =
      d * algebraMap Poly SeedFunctionField seedTraceCandidateNumerator := by
    simpa only [functionFieldVector, map_sum, map_mul, d] using
      congrArg (algebraMap Poly SeedFunctionField) cleared_trace_identity
  apply mul_left_cancel₀ hd
  calc
    d * (∑ i, functionFieldVector traces i * x i) =
        ∑ i, (d * functionFieldVector traces i) * x i := by
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    _ = ∑ i, (functionFieldMatrix.transpose *ᵥ functionFieldVector w3) i * x i := by rw [hy]; rfl
    _ = ∑ i, functionFieldVector w3 i * (functionFieldMatrix *ᵥ x) i :=
      dot_transpose_mulVec _ _ _
    _ = d * algebraMap Poly SeedFunctionField seedTraceCandidateNumerator := by rw [hx]; exact hp

namespace Model
open QcrSeedRegularPair QcrSeedRegularPair.BinaryPacked MvPolynomial

abbrev P := QcrSeedTraceST.P

def dehom : P →ₐ[SeedField] Poly := MvPolynomial.aeval ![Polynomial.X, 1, 0, 0, 0, 0]

theorem dehom_binaryLift (D : Nat) (p : Poly) (hp : p.natDegree ≤ D) :
    dehom (binaryLift D p) = p := by
  unfold binaryLift
  have he : dehom.comp (MvPolynomial.aeval ![X 0, X 1]) =
      MvPolynomial.aeval ![Polynomial.X, 1] := by
    ext i
    fin_cases i <;> simp [dehom]
  change (dehom.comp (MvPolynomial.aeval ![X 0, X 1])) (p.homogenize D) = p
  rw [he, Polynomial.aeval_homogenize_X_one p hp]

theorem dehom_lifted (i : Fin 4) :
    dehom.toRingHom.mapMatrix (SeedData.T i) = SeedData.U i := by
  funext r c
  exact dehom_binaryLift _ _ (univariateMatrix_graded SeedData.cols SeedData.degrees
    SeedData.bounds i r c).2

def rhoShift : P →+* Matrix (Fin 80) (Fin 80) Poly :=
  dehom.toRingHom.mapMatrix.comp SeedVectors.evaluation.toRingHom

theorem rhoShift_retained (i : Fin 4) :
    rhoShift (X (Fin.ofNat 6 (i.val + 2))) = SeedData.U i := by
  change dehom.toRingHom.mapMatrix (SeedVectors.evaluation _) = _
  rw [SeedVectors.evaluation_retained, dehom_lifted]

theorem map_mulVec (M : Matrix (Fin 80) (Fin 80) P) (v : Fin 80 → P) :
    dehom.toRingHom.mapMatrix M *ᵥ (fun i ↦ dehom (v i)) =
      fun i ↦ dehom ((M *ᵥ v) i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
  rfl

theorem rhoShift_generators (i : Fin 6) :
    rhoShift (shiftedGenerators i) *ᵥ Pi.single 79 1 = 0 := by
  have h := congrArg (fun v : Fin 80 → P ↦ fun j ↦ dehom (v j)) (SeedGenerators.generators i)
  rw [← map_mulVec] at h
  have he : (fun j ↦ dehom ((Pi.single (79 : Fin 80) (1 : P) : Fin 80 → P) j)) = Pi.single 79 (1 : Poly) := by
    funext j
    simp only [Pi.single_apply, apply_ite, map_one, map_zero]
    split <;> rfl
  have hz : (fun j ↦ dehom ((0 : Fin 80 → P) j)) = 0 := by
    funext j
    exact map_zero _
  rw [he, hz] at h
  exact h

def parentCode : Fin 80 → Nat := ![1, 5, 5, 5, 5, 9, 9, 9, 9, 18, 13, 13, 13, 18, 16, 16, 18, 18, 27, 22, 22, 22, 27, 25, 25, 27, 27, 43, 31, 31, 31, 36, 34, 34, 36, 36, 43, 39, 39, 41, 41, 43, 43, 59, 47, 47, 47, 52, 50, 50, 52, 52, 59, 55, 55, 57, 57, 59, 59, 79, 63, 63, 63, 67, 65, 67, 67, 72, 70, 70, 72, 72, 79, 75, 75, 77, 77, 79, 79, 79]
def variableCode : Fin 80 → Nat := ![3, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 2, 1, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 0]
def exponentCode : Fin 80 → Nat := ![32768, 28672, 24832, 24592, 24577, 24576, 20736, 20496, 20481, 20480, 16896, 16656, 16641, 16640, 16416, 16401, 16400, 16385, 16384, 12800, 12560, 12545, 12544, 12320, 12305, 12304, 12289, 12288, 8960, 8720, 8705, 8704, 8480, 8465, 8464, 8449, 8448, 8240, 8225, 8224, 8209, 8208, 8193, 8192, 4864, 4624, 4609, 4608, 4384, 4369, 4368, 4353, 4352, 4144, 4129, 4128, 4113, 4112, 4097, 4096, 1024, 784, 769, 768, 544, 528, 513, 512, 288, 273, 272, 257, 256, 48, 33, 32, 17, 16, 1, 0]

def parent (i : Fin 80) : Fin 80 := Fin.ofNat 80 (parentCode i)
def coordinate (i : Fin 80) : Fin 4 := Fin.ofNat 4 (variableCode i)
def exponent (i : Fin 80) (j : Fin 4) : Nat := exponentCode i / 16 ^ j.val % 16
def degree (i : Fin 80) : Nat := ∑ j, exponent i j

def basisCheck : Bool := (List.finRange 80).all (fun i ↦ if i = 79 then
    decide (∀ j, exponent i j = 0) else
    decide (degree (parent i) < degree i ∧
      (∀ j, exponent i j = exponent (parent i) j + if j = coordinate i then 1 else 0) ∧
      SeedData.cols (coordinate i) (parent i) = [(i.val, 1, 108)]))

theorem basis_check : basisCheck = true := by decide +kernel

def basisPolynomial (i : Fin 80) : P := retainedMonomial (exponent i)

theorem basis_unit : basisPolynomial 79 = 1 := by
  have h : ∀ j, exponent 79 j = 0 := by decide +kernel
  simp only [basisPolynomial, retainedMonomial, h, pow_zero, Finset.prod_const_one]

theorem basis_step (i : Fin 80) (hi : i ≠ 79) :
    degree (parent i) < degree i ∧
    basisPolynomial i = X (Fin.ofNat 6 ((coordinate i).val + 2)) * basisPolynomial (parent i) ∧
    SeedData.U (coordinate i) *ᵥ Pi.single (parent i) 1 = Pi.single i 1 := by
  have h := List.all_eq_true.mp basis_check i (List.mem_finRange i)
  simp only [hi, ↓reduceIte, decide_eq_true_eq] at h
  refine ⟨h.1, retainedMonomial_step _ _ _ h.2.1, ?_⟩
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  change reduceVector (columnVector (SeedData.cols (coordinate i) (parent i)) false) = _
  rw [h.2.2, columnVector_cons, columnVector_nil, map_add, map_zero, add_zero,
    reduceVector_single]
  change (Pi.single (Fin.ofNat 80 i.val) ((decode 32 10 1).map (Nat.castRingHom SeedField)) : Fin 80 → Poly) = _
  rw [decode_one, Polynomial.map_one]
  simp

theorem rhoShift_basis (i : Fin 80) :
    rhoShift (basisPolynomial i) *ᵥ Pi.single 79 1 = Pi.single i 1 := by
  suffices ∀ n, ∀ i : Fin 80, degree i = n →
      rhoShift (basisPolynomial i) *ᵥ Pi.single 79 1 = Pi.single i 1 from this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hdegree
    by_cases hi : i = 79
    · subst i
      rw [basis_unit, map_one, Matrix.one_mulVec]
    · obtain ⟨hd, hp, hc⟩ := basis_step i hi
      rw [hp, map_mul, ← Matrix.mulVec_mulVec, rhoShift_retained,
        ih (degree (parent i)) (hdegree ▸ hd) (parent i) rfl, hc]

theorem rhoShift_generators_matrix (i : Fin 6) : rhoShift (shiftedGenerators i) = 0 := by
  funext r c
  have he : rhoShift (shiftedGenerators i) *ᵥ Pi.single c 1 = 0 := by
    calc
      _ = rhoShift (shiftedGenerators i) *ᵥ
          (rhoShift (basisPolynomial c) *ᵥ Pi.single 79 1) := by rw [rhoShift_basis]
      _ = rhoShift (basisPolynomial c) *ᵥ
          (rhoShift (shiftedGenerators i) *ᵥ Pi.single 79 1) := by
        rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm (shiftedGenerators i),
          map_mul, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [rhoShift_generators, Matrix.mulVec_zero]
  have h := congrFun he r
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

def quotientRepresentation : (P ⧸ Ideal.span (Set.range shiftedGenerators)) →+*
    Matrix (Fin 80) (Fin 80) Poly :=
  Ideal.Quotient.lift _ rhoShift (by
    intro p hp
    have hle : Ideal.span (Set.range shiftedGenerators) ≤ RingHom.ker rhoShift := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact rhoShift_generators_matrix i
    exact hle hp)

def curveRepresentation : QcrSeedTraceST.SeedCurve →+* Matrix (Fin 80) (Fin 80) Poly :=
  quotientRepresentation.comp shiftedQuotientEquiv.symm.toRingHom

theorem curveRepresentation_mk (p : P) :
    curveRepresentation (QcrSeedTraceST.curveMap p) = rhoShift (QcrSeedTraceCert.shiftAlg p) := rfl

theorem rhoShift_X0 : rhoShift (X 0) = (Polynomial.X : Poly) • (1 : Matrix (Fin 80) (Fin 80) Poly) := by
  change dehom.toRingHom.mapMatrix (SeedVectors.evaluation (X 0)) = _
  rw [SeedVectors.evaluation, sixEvaluation_X]
  funext r c
  by_cases hrc : r = c <;>
    simp [sixMatrices, dehom, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      hrc]

theorem rhoShift_X1 : rhoShift (X 1) = 1 := by
  change dehom.toRingHom.mapMatrix (SeedVectors.evaluation (X 1)) = _
  rw [SeedVectors.evaluation, sixEvaluation_X]
  funext r c
  by_cases hrc : r = c <;>
    simp [sixMatrices, dehom, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply, hrc]

theorem curveRepresentation_ell1 : curveRepresentation seedEll1 = 1 := by
  rw [seedEll1, curveRepresentation_mk]
  have he : QcrSeedTraceCert.shiftAlg (QcrSeedTrace.ell1 : P) = X 1 := by
    simp [QcrSeedTraceCert.shiftAlg, QcrSeedTrace.ell1]
    ring
  rw [he, rhoShift_X1]

theorem curveRepresentation_ell0 : curveRepresentation seedEll0 =
    (Polynomial.X : Poly) • (1 : Matrix (Fin 80) (Fin 80) Poly) := by
  rw [seedEll0, curveRepresentation_mk]
  have he : QcrSeedTraceCert.shiftAlg (QcrSeedTrace.ell0 : P) = X 0 := by
    simp [QcrSeedTraceCert.shiftAlg, QcrSeedTrace.ell0]
    ring
  rw [he, rhoShift_X0]

def affineRepresentation : SeedCurveAffine0 →+* Matrix (Fin 80) (Fin 80) Poly :=
  Ideal.Quotient.lift seedAffineIdeal curveRepresentation (by
    intro p hp
    have hle : seedAffineIdeal ≤ RingHom.ker curveRepresentation := by
      rw [seedAffineIdeal, Ideal.map_le_iff_le_comap, affineParameterIdeal, Ideal.span_le]
      rintro _ ⟨⟩
      change curveRepresentation (algebraMap SeedParameterRing QcrSeedTraceST.SeedCurve
        (X 1 - 1)) = 0
      rw [map_sub, map_one, seedParameterMap_X1, map_sub,
        curveRepresentation_ell1, map_one, sub_self]
    exact hle hp)

theorem rhoShift_C (c : SeedField) :
    rhoShift (C c) = (Polynomial.C c : Poly) • (1 : Matrix (Fin 80) (Fin 80) Poly) := by
  change dehom.toRingHom.mapMatrix (SeedVectors.evaluation (C c)) = _
  rw [show SeedVectors.evaluation (C c) = algebraMap SeedField _ c from
    SeedVectors.evaluation.commutes c]
  funext r j
  by_cases hrj : r = j <;>
    simp [dehom, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.algebraMap_eq_diagonal, hrj]

theorem affineRepresentation_C (c : SeedField) :
    affineRepresentation (algebraMap Poly SeedCurveAffine0 (Polynomial.C c)) =
      algebraMap Poly (Matrix (Fin 80) (Fin 80) Poly) (Polynomial.C c) := by
  rw [seedAffine_algebraMap_C]
  change curveRepresentation (QcrSeedTraceST.curveMap (C c)) = _
  rw [curveRepresentation_mk, show QcrSeedTraceCert.shiftAlg (C c) = C c from
    QcrSeedTraceCert.shiftAlg.commutes c, rhoShift_C]
  rw [Algebra.algebraMap_eq_smul_one]

end Model

end QcrSeedTraceKernelCert

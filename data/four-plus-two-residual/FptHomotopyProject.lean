import Proposal.FptSymbols
import Proposal.FptNormContactFamily
import HodgeComputer.Constructions.DoubleOctic.Homotopy
import HodgeComputer.Constructions.DoubleOctic.Movement
import HodgeComputer.Constructions.DoubleOctic.SeedRelation

/-!
# Constant-`F` six-variable homotopy and elementary `u`-projection to `twistedDiv`

Runs the constant-`(u³ + H)` polynomial homotopy in `T₄[u][s]` using the
`Bezout K (A + B) Q₂` relation, descends along the `d`-killing functional
`m : L →ₗ[K] K` to obtain a tangent current `(T₀, …, T₃, Tᵤ) ∈ F[u]⁵`, and
applies the exact finite rational `u`-projection (using `f(m + 1) =
(3m + 1)/(5 - 3m) · f(m)`, `f(0) = 5/9`) to produce `w : Fin 4 → F` with
`FptSymbols.twistedDiv H w = (10/9) * P₀ * H⁻¹`.
-/

set_option autoImplicit false

namespace FptHomotopyProject

open MvPolynomial Matrix
  DoubleOctic.Directions DoubleOctic.Euler DoubleOctic.Projection DoubleOctic.Homotopy
  DoubleOctic.Transfer DoubleOctic.Movement DoubleOctic.SeedRelation
  KoszulTrace.KoszulMatrix KoszulTrace.GradedChart
  FptSexticNormal FptNormContactData FptNormContactFamily

open scoped Polynomial

noncomputable section

section Homotopy6

variable {R : Type*} [CommRing R]

/-- Linear path killing entry `0` at `s = 0` while preserving `qform Y`. -/
def ncPath (Y : Fin 6 → R) (U V s : R) : Fin 6 → R :=
  ![s * Y 0, Y 1, Y 2, Y 3 + (1 - s) * (Y 0 * Y 1) * U, Y 4, Y 5 + (1 - s) * (Y 0 * Y 1) * V]

theorem ncPath_qform (Y : Fin 6 → R) {U V : R} (s : R) (h : U * Y 2 + V * Y 4 = 1) :
    qform (ncPath Y U V s) = qform Y := by
  have H : qform (ncPath Y U V s) =
      qform Y + (1 - s) * (Y 0 * Y 1) * (U * Y 2 + V * Y 4 - 1) := by
    simp [qform, ncPath]; ring
  rw [H, h, sub_self, mul_zero, add_zero]

theorem ncPath_one (Y : Fin 6 → R) (U V : R) : ncPath Y U V 1 = Y := by
  funext i; fin_cases i <;> simp [ncPath]

theorem ncPath_zero (Y : Fin 6 → R) (U V : R) : ncPath Y U V 0 0 = 0 := by
  simp [ncPath]

def qformGrad (Y : Fin 6 → R) : Fin 6 → R :=
  ![Y 1, Y 0, Y 3, Y 2, Y 5, Y 4]

theorem qform_chain (D : Derivation ℤ R R) (Y : Fin 6 → R) :
    qformGrad Y ⬝ᵥ (fun i => D (Y i)) = D (qform Y) := by
  simp [qformGrad, qform, dotProduct, Fin.sum_univ_six, Derivation.leibniz]
  ring

theorem current6_tangent (D : Fin 6 → Derivation ℤ R R) (T : Derivation ℤ R R)
    (Y : Fin 6 → R) (hT : T (qform Y) = 0) :
    ∑ i, D i (qform Y) * current D T Y i = 0 := by
  have h : (fun i => D i (qform Y)) = qformGrad Y ᵥ* jac D Y :=
    funext fun i => (qform_chain (D i) Y).symm
  change (fun i => D i (qform Y)) ⬝ᵥ current D T Y = _
  rw [h, current_pairing, qform_chain, hT, mul_zero]

def ncTransport (Y : Fin 6 → R) (U V : R) : Fin 6 → R[X] :=
  ncPath (fun i => Polynomial.C (Y i)) (Polynomial.C U) (Polynomial.C V) Polynomial.X

theorem ncTransport_qform (Y : Fin 6 → R) {U V : R} (h : U * Y 2 + V * Y 4 = 1) :
    qform (ncTransport Y U V) = Polynomial.C (qform Y) := by
  have e := congrArg (Polynomial.C : R →+* R[X]) h
  simp only [map_add, map_mul, map_one] at e
  unfold ncTransport
  rw [ncPath_qform (fun i => Polynomial.C (Y i)) (U := Polynomial.C U) (V := Polynomial.C V)
    Polynomial.X e]
  simp [qform]

theorem ncTransport_eval (Y : Fin 6 → R) (U V : R) (i : Fin 6) (s : R) :
    (Polynomial.evalRingHom s) (ncTransport Y U V i) = ncPath Y U V s i := by
  fin_cases i
  · simp [ncTransport, ncPath]; ring
  · simp [ncTransport, ncPath]
  · simp [ncTransport, ncPath]
  · simp [ncTransport, ncPath]
  · simp [ncTransport, ncPath]
  · simp [ncTransport, ncPath]

theorem eval_jac6 (D : Fin 6 → Derivation ℤ R R) (Y : Fin 6 → R)
    (U V s : R) (h : ∀ i, D i s = 0) :
    (Polynomial.evalRingHom s) (jac (fun i => extend (D i)) (ncTransport Y U V)).det =
      (jac D (ncPath Y U V s)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  apply congrArg Matrix.det
  ext i j
  simp only [jac, Matrix.map_apply, Matrix.of_apply]
  exact (eval_extend _ (ncTransport Y U V i) _ (h j)).trans
    (congrArg (D j) (ncTransport_eval Y U V i s))

/-- Six-variable integrated homotopy current with constant `qform Y`. -/
theorem exists_current6 [Algebra ℚ R] (D : Fin 6 → Derivation ℤ R R)
    (hD : ∀ i j a, D i (D j a) = D j (D i a))
    (Y : Fin 6 → R) {U V : R} (h : U * Y 2 + V * Y 4 = 1) :
    ∃ W : Fin 6 → R, (∑ j, D j (W j)) = (jac D Y).det ∧
      ∑ j, D j (qform Y) * W j = 0 := by
  let E := fun j => extend (D j)
  let Z := ncTransport Y U V
  let ds := Derivation.restrictScalars ℤ (Polynomial.derivative' (R := R))
  let W := current E ds Z
  refine ⟨fun j => integrate (W j), ?_, ?_⟩
  · have v : Polynomial.derivative (jac E Z).det = ∑ j, extend (D j) (W j) :=
      det_variation E ds Z
        (fun i j k => extend_commute _ _ (hD i j) (Z k))
        (fun j k => extend_derivative (D j) (Z k))
    have atOne : Polynomial.evalRingHom 1 (jac E Z).det = (jac D Y).det :=
      (eval_jac6 D Y U V 1 (fun j => by simp)).trans (by rw [ncPath_one])
    have atZero : Polynomial.evalRingHom 0 (jac E Z).det = 0 := by
      refine (eval_jac6 D Y U V 0 (fun j => map_zero _)).trans ?_
      exact Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by simp [jac, ncPath_zero]
    have e := congrArg integrate v
    rw [integrate_derivative, atOne, atZero, sub_zero, map_sum] at e
    exact (Finset.sum_congr rfl fun j _ => (integrate_extend (D j) (W j)).symm).trans e.symm
  · have hq : qform Z = Polynomial.C (qform Y) := ncTransport_qform Y h
    have t : ∑ j, extend (D j) (qform Z) * W j = 0 :=
      current6_tangent E ds Z
        (by change Polynomial.derivative (qform Z) = 0; rw [hq, Polynomial.derivative_C])
    have e := congrArg integrate t
    simpa only [hq, extend_C, map_sum, integrate_C_mul, map_zero] using e

end Homotopy6

section UProjection

/-- Rational weights `f(m, 3)` for the `u`-projection into `twistedDiv` (pole order 3):
`f(0) = 5/9`, `f(m + 1) = ((3m + 1) / (5 - 3m)) * f(m)`. -/
def fCoeff : ℕ → ℚ
  | 0 => 5 / 9
  | m + 1 => ((3 * (m : ℚ) + 1) / (5 - 3 * (m : ℚ))) * fCoeff m

theorem fCoeff_zero : fCoeff 0 = 5 / 9 := rfl

private theorem five_sub_three_mul_ne_zero (m : ℕ) : (5 - 3 * (m : ℚ)) ≠ 0 := by
  intro h
  have hz : (5 - 3 * (m : ℤ) : ℤ) = 0 := by exact_mod_cast h
  omega

theorem fCoeff_step (m : ℕ) :
    fCoeff (m + 1) * (5 - 3 * (m : ℚ)) = fCoeff m * (3 * (m : ℚ) + 1) := by
  rw [fCoeff, mul_comm _ (fCoeff m), mul_assoc, div_mul_cancel₀ _ (five_sub_three_mul_ne_zero m)]

private theorem deriv_zpow_sub_one_gen {F : Type*} [Field F]
    (D : Derivation ℤ F F) (h : F) (hh : h ≠ 0) (m : ℕ) :
    D (h ^ ((m : ℤ) - 1)) = (((m : ℤ) - 1 : ℤ) : F) * h ^ ((m : ℤ) - 2) * D h := by
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, zpow_neg_one, Int.cast_neg, Int.cast_one,
      Derivation.leibniz_inv, smul_eq_mul]
    have h2 : h ^ (-(2 : ℤ)) = (h ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    rw [h2]; field_simp [hh]
  | succ k =>
    have heq : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    rw [heq, zpow_natCast, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    cases k with
    | zero => simp
    | succ j =>
      have heq2 : (((j + 1 + 1 : ℕ) : ℤ) - 2) = (j : ℤ) := by omega
      rw [heq2, zpow_natCast]
      push_cast; ring

private theorem deriv_ratCast_gen {F : Type*} [Field F] [CharZero F]
    (D : Derivation ℤ F F) (q : ℚ) : D (q : F) = 0 := by
  rw [Rat.cast_def, Derivation.leibniz_div, Derivation.map_intCast, Derivation.map_natCast]
  simp

/-- Elementary `u`-projection: converts a 5-variable tangent current `(T, Tᵤ) ∈ F[u]⁵`
for `u³ + H` with `deg_u R ≤ 1` into a 4-variable vector `w : Fin 4 → F`
satisfying the twisted-divergence equation with `(10 / 9) * R(0) * H⁻¹`. -/
theorem u_project {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F]
    (ι : Poly K →+* F) (hι : Function.Injective ι)
    (δ : Fin 4 → Derivation ℤ F F)
    (hδ : ∀ i (p : Poly K), δ i (ι p) = ι (pderiv i p))
    (H : Poly K) (hH : H ≠ 0)
    (T : Fin 4 → F[X]) (Tu : F[X])
    (R : F[X]) (hdeg : R.natDegree ≤ 1)
    (hdiv : (∑ i : Fin 4, extend (δ i) (T i)) + Polynomial.derivative Tu = R)
    (htan : (∑ i : Fin 4, Polynomial.C (ι (pderiv i H)) * T i) +
      (3 * Polynomial.X ^ 2) * Tu = 0) :
    ∃ w : Fin 4 → F,
      (∑ i : Fin 4, δ i (w i)) - (5 / (3 * ι H)) * (∑ i : Fin 4, w i * ι (pderiv i H)) =
        (10 / 9 : F) * R.coeff 0 * (ι H)⁻¹ := by
  let h : F := ι H
  have hh : h ≠ 0 := fun hz => hH (hι (hz.trans (map_zero ι).symm))
  let N : ℕ := Tu.natDegree + 1
  let w : Fin 4 → F := fun i =>
    2 * ∑ m ∈ Finset.range (N + 1), (fCoeff m : F) * (T i).coeff (3 * m) * h ^ ((m : ℤ) - 1)
  refine ⟨w, ?_⟩
  have hcsum : ∀ (f : Fin 4 → F[X]) (k : ℕ), (∑ i : Fin 4, f i).coeff k = ∑ i : Fin 4, (f i).coeff k := by
    intro f k
    simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff F k) f Finset.univ
  have hdiv_c (m : ℕ) :
      (∑ i : Fin 4, δ i ((T i).coeff (3 * m))) +
        ((3 * m + 1 : ℕ) : F) * Tu.coeff (3 * m + 1) = R.coeff (3 * m) := by
    have hc := congrArg (fun p : F[X] => p.coeff (3 * m)) hdiv
    simp only [Polynomial.coeff_add, hcsum, extend_coeff, Polynomial.coeff_derivative] at hc
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm (Tu.coeff (3 * m + 1))] using hc
  have htan_0 : ∑ i : Fin 4, (T i).coeff 0 * ι (pderiv i H) = 0 := by
    have hc := congrArg (fun p : F[X] => p.coeff 0) htan
    simp only [Polynomial.coeff_add, hcsum, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hc
    have h3 : ((3 * Polynomial.X ^ 2 : F[X]) * Tu).coeff 0 = 0 := by
      rw [show (3 * Polynomial.X ^ 2 : F[X]) * Tu = Polynomial.C (3 : F) * (Polynomial.X ^ 2 * Tu)
        by rw [map_ofNat, mul_assoc], Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp
    rw [h3, add_zero] at hc
    simpa only [mul_comm] using hc
  have htan_succ (j : ℕ) :
      ∑ i : Fin 4, (T i).coeff (3 * (j + 1)) * ι (pderiv i H) = -3 * Tu.coeff (3 * j + 1) := by
    have hc := congrArg (fun p : F[X] => p.coeff (3 * (j + 1))) htan
    simp only [Polynomial.coeff_add, hcsum, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hc
    have h3 : ((3 * Polynomial.X ^ 2 : F[X]) * Tu).coeff (3 * (j + 1)) = 3 * Tu.coeff (3 * j + 1) := by
      rw [show (3 * Polynomial.X ^ 2 : F[X]) * Tu = Polynomial.C (3 : F) * (Polynomial.X ^ 2 * Tu)
        by rw [map_ofNat, mul_assoc], Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      have hge : 2 ≤ 3 * (j + 1) := by omega
      rw [ite_eq_left hge, show 3 * (j + 1) - 2 = 3 * j + 1 by omega]
    rw [h3] at hc
    have hsum : ∑ i : Fin 4, (T i).coeff (3 * (j + 1)) * ι (pderiv i H) =
        ∑ i : Fin 4, ι (pderiv i H) * (T i).coeff (3 * (j + 1)) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum]
    linear_combination hc
  have hterm (i : Fin 4) (m : ℕ) :
      δ i ((fCoeff m : F) * (T i).coeff (3 * m) * h ^ ((m : ℤ) - 1)) -
      (5 / (3 * h)) * ((fCoeff m : F) * (T i).coeff (3 * m) * h ^ ((m : ℤ) - 1) * ι (pderiv i H)) =
      (fCoeff m : F) * δ i ((T i).coeff (3 * m)) * h ^ ((m : ℤ) - 1) +
      (fCoeff m : F) * (((m : F) - 8 / 3) * ((T i).coeff (3 * m) * ι (pderiv i H))) *
        h ^ ((m : ℤ) - 2) := by
    have hd : δ i h = ι (pderiv i H) := hδ i H
    rw [(δ i).leibniz, (δ i).leibniz, deriv_ratCast_gen, deriv_zpow_sub_one_gen _ h hh m, hd]
    simp only [smul_eq_mul, mul_zero]
    have hpow : h ^ ((m : ℤ) - 1) = h * h ^ ((m : ℤ) - 2) := by
      rw [← zpow_one_add₀ hh]; congr 1; omega
    have h3 : (3 : F) ≠ 0 := by norm_num
    rw [hpow]
    push_cast
    field_simp [hh, h3]
    ring
  have htw : (∑ i : Fin 4, δ i (w i)) - (5 / (3 * h)) * (∑ i : Fin 4, w i * ι (pderiv i H)) =
      2 * ∑ m ∈ Finset.range (N + 1),
        ((fCoeff m : F) * (∑ i : Fin 4, δ i ((T i).coeff (3 * m))) * h ^ ((m : ℤ) - 1) +
         (fCoeff m : F) * (((m : F) - 8 / 3) *
           (∑ i : Fin 4, (T i).coeff (3 * m) * ι (pderiv i H))) * h ^ ((m : ℤ) - 2)) := by
    have hs1 : ∑ i : Fin 4, δ i (w i) =
        2 * ∑ m ∈ Finset.range (N + 1), ∑ i : Fin 4,
          δ i ((fCoeff m : F) * (T i).coeff (3 * m) * h ^ ((m : ℤ) - 1)) := by
      have h2 : ∀ i : Fin 4, δ i (w i) =
          2 * ∑ m ∈ Finset.range (N + 1),
            δ i ((fCoeff m : F) * (T i).coeff (3 * m) * h ^ ((m : ℤ) - 1)) := by
        intro i
        dsimp only [w]
        have hd2 : δ i (2 : F) = 0 := by
          have := deriv_ratCast_gen (δ i) 2
          rwa [Rat.cast_ofNat] at this
        rw [(δ i).leibniz, hd2, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, map_sum]
      simp_rw [h2]
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hs2 : (5 / (3 * h)) * (∑ i : Fin 4, w i * ι (pderiv i H)) =
        2 * ∑ m ∈ Finset.range (N + 1), ∑ i : Fin 4,
          (5 / (3 * h)) * ((fCoeff m : F) * (T i).coeff (3 * m) * h ^ ((m : ℤ) - 1) * ι (pderiv i H)) := by
      have h2 : ∀ i : Fin 4, w i * ι (pderiv i H) =
          2 * ∑ m ∈ Finset.range (N + 1),
            ((fCoeff m : F) * (T i).coeff (3 * m) * h ^ ((m : ℤ) - 1) * ι (pderiv i H)) := by
        intro i; dsimp only [w]; rw [mul_assoc, Finset.sum_mul]
      simp_rw [h2]
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (5 / (3 * h)) 2, mul_assoc,
        Finset.mul_sum, Finset.sum_comm]
      congr 1; apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
    rw [hs1, hs2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [htw]
  have hsum_eq :
      (∑ m ∈ Finset.range (N + 1),
        ((fCoeff m : F) * (∑ i : Fin 4, δ i ((T i).coeff (3 * m))) * h ^ ((m : ℤ) - 1) +
         (fCoeff m : F) * (((m : F) - 8 / 3) *
           (∑ i : Fin 4, (T i).coeff (3 * m) * ι (pderiv i H))) * h ^ ((m : ℤ) - 2))) =
      (∑ m ∈ Finset.range (N + 1), (fCoeff m : F) * R.coeff (3 * m) * h ^ ((m : ℤ) - 1)) -
      (∑ m ∈ Finset.range (N + 1), (fCoeff m : F) * ((3 * m + 1 : ℕ) : F) *
        Tu.coeff (3 * m + 1) * h ^ ((m : ℤ) - 1)) +
      (∑ j ∈ Finset.range N, (fCoeff (j + 1) : F) * (5 - 3 * (j : F)) *
        Tu.coeff (3 * j + 1) * h ^ ((j : ℤ) - 1)) := by
    rw [Finset.sum_add_distrib]
    have hA : ∑ m ∈ Finset.range (N + 1),
        (fCoeff m : F) * (∑ i : Fin 4, δ i ((T i).coeff (3 * m))) * h ^ ((m : ℤ) - 1) =
        (∑ m ∈ Finset.range (N + 1), (fCoeff m : F) * R.coeff (3 * m) * h ^ ((m : ℤ) - 1)) -
        (∑ m ∈ Finset.range (N + 1), (fCoeff m : F) * ((3 * m + 1 : ℕ) : F) *
          Tu.coeff (3 * m + 1) * h ^ ((m : ℤ) - 1)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      have hm := eq_sub_of_add_eq (hdiv_c m)
      rw [hm]; ring
    have hB : ∑ m ∈ Finset.range (N + 1),
        (fCoeff m : F) * (((m : F) - 8 / 3) *
          (∑ i : Fin 4, (T i).coeff (3 * m) * ι (pderiv i H))) * h ^ ((m : ℤ) - 2) =
        ∑ j ∈ Finset.range N, (fCoeff (j + 1) : F) * (5 - 3 * (j : F)) *
          Tu.coeff (3 * j + 1) * h ^ ((j : ℤ) - 1) := by
      rw [Finset.sum_range_succ']
      rw [htan_0, mul_zero, mul_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro j _
      rw [htan_succ j]
      have hexp : (((j + 1 : ℕ) : ℤ) - 2) = (j : ℤ) - 1 := by omega
      rw [hexp]
      push_cast
      ring
    rw [hA, hB]
  rw [hsum_eq]
  have htop : Tu.coeff (3 * N + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [N]; omega)
  have hcancel :
      (∑ m ∈ Finset.range (N + 1), (fCoeff m : F) * ((3 * m + 1 : ℕ) : F) *
        Tu.coeff (3 * m + 1) * h ^ ((m : ℤ) - 1)) =
      (∑ j ∈ Finset.range N, (fCoeff (j + 1) : F) * (5 - 3 * (j : F)) *
        Tu.coeff (3 * j + 1) * h ^ ((j : ℤ) - 1)) := by
    rw [Finset.sum_range_succ, htop, mul_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    have hf : (fCoeff (j + 1) : F) * (5 - 3 * (j : F)) =
        (fCoeff j : F) * ((3 * j + 1 : ℕ) : F) := by
      have hq := congrArg (fun q : ℚ => (q : F)) (fCoeff_step j)
      simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast,
        Rat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hq
    rw [hf]
  rw [hcancel, sub_add_cancel]
  have hRsum : (∑ m ∈ Finset.range (N + 1), (fCoeff m : F) * R.coeff (3 * m) * h ^ ((m : ℤ) - 1)) =
      (5 / 9 : F) * R.coeff 0 * h⁻¹ := by
    rw [Finset.sum_range_succ']
    have hrest : ∑ j ∈ Finset.range N,
        (fCoeff (j + 1) : F) * R.coeff (3 * (j + 1)) * h ^ ((((j + 1 : ℕ) : ℤ) - 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < 3 * (j + 1)),
        mul_zero, zero_mul]
    rw [hrest, zero_add, fCoeff_zero]
    simp only [mul_zero, Nat.cast_zero, zero_sub, zpow_neg_one, Rat.cast_div, Rat.cast_ofNat]
  rw [hRsum]
  ring

end UProjection

section FullRelation

private def mapPolyAdd {A B : Type*} [CommRing A] [CommRing B] (f : A →+ B) :
    A[X] →+ B[X] where
  toFun p := p.sum (fun n a => Polynomial.monomial n (f a))
  map_zero' := Polynomial.sum_zero_index _
  map_add' p q := Polynomial.sum_add_index p q _ (fun _ => by simp) (fun _ _ _ => by simp [map_add])

@[simp] private theorem mapPolyAdd_coeff {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+ B) (p : A[X]) (n : ℕ) : (mapPolyAdd f p).coeff n = f (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, map_add, hp, hq]
  | monomial m a =>
    dsimp only [mapPolyAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hs : (Polynomial.monomial m a).sum (fun k b => Polynomial.monomial k (f b)) =
        Polynomial.monomial m (f a) := by
      by_cases ha : a = 0
      · subst ha; simp [Polynomial.sum_zero_index]
      · rw [Polynomial.sum_def, Polynomial.support_monomial m ha, Finset.sum_singleton,
          Polynomial.coeff_monomial, Finsupp.single_eq_same]
    rw [hs, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp
    · simp [h]

private theorem mapPolyAdd_derivative {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+ B) (p : A[X]) :
    mapPolyAdd f (Polynomial.derivative p) = Polynomial.derivative (mapPolyAdd f p) := by
  ext n
  rw [mapPolyAdd_coeff, Polynomial.coeff_derivative, Polynomial.coeff_derivative, mapPolyAdd_coeff,
    ← Nat.cast_succ, ← Nat.cast_succ, ← nsmul_eq_mul', ← nsmul_eq_mul', map_nsmul]

private theorem mapPolyAdd_extend {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+ B) (D : Derivation ℤ A A) (E : Derivation ℤ B B)
    (h : ∀ a, f (D a) = E (f a)) (p : A[X]) :
    mapPolyAdd f (extend D p) = extend E (mapPolyAdd f p) := by
  ext n
  simp only [mapPolyAdd_coeff, extend_coeff, h]

private theorem mapPolyAdd_C_mul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+ B) (c : A) (c' : B) (h : ∀ a, f (c * a) = c' * f a) (p : A[X]) :
    mapPolyAdd f (Polynomial.C c * p) = Polynomial.C c' * mapPolyAdd f p := by
  ext n
  simp only [mapPolyAdd_coeff, Polynomial.coeff_C_mul, h]

private theorem mapPolyAdd_3X2_mul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+ B) (p : A[X]) :
    mapPolyAdd f ((3 * Polynomial.X ^ 2 : A[X]) * p) =
      (3 * Polynomial.X ^ 2 : B[X]) * mapPolyAdd f p := by
  ext n
  have hL : (3 * Polynomial.X ^ 2 : A[X]) * p = 3 • (Polynomial.X ^ 2 * p) := by
    rw [nsmul_eq_mul, mul_assoc]; simp
  have hR : (3 * Polynomial.X ^ 2 : B[X]) * mapPolyAdd f p =
      3 • (Polynomial.X ^ 2 * mapPolyAdd f p) := by
    rw [nsmul_eq_mul, mul_assoc]; simp
  have hcnA (q : A[X]) : (3 • q).coeff n = 3 • q.coeff n :=
    map_nsmul (Polynomial.lcoeff A n) 3 q
  have hcnB (q : B[X]) : (3 • q).coeff n = 3 • q.coeff n :=
    map_nsmul (Polynomial.lcoeff B n) 3 q
  rw [hL, hR, mapPolyAdd_coeff, hcnA, hcnB, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_X_pow_mul']
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn, ite_eq_left hn, map_nsmul, mapPolyAdd_coeff]
  · rw [ite_eq_right hn, ite_eq_right hn, smul_zero, smul_zero, map_zero]

private theorem finSuccEquivLast_coeff_monomial {R' : Type*} [Field R']
    (a : Fin 5 →₀ ℕ) (r : R') (n : ℕ) :
    ((finSuccEquivLast R' 4) (monomial a r)).coeff n =
      if a (Fin.last 4) = n then
        monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => a i.castSucc)) r
      else 0 := by
  have hm : (monomial a r : Poly5 R') =
      embed4 R' (monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => a i.castSucc)) r) *
        MvPolynomial.X (Fin.last 4) ^ a (Fin.last 4) := by
    rw [monomial_eq, monomial_eq, map_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp),
      Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_castSucc, ← mul_assoc]
    have hC : embed4 R' (MvPolynomial.C r) = MvPolynomial.C r := by simp [embed4]
    have hprod : (∏ i : Fin 4, embed4 R' (MvPolynomial.X i ^ (Finsupp.equivFunOnFinite.symm
        (fun j : Fin 4 => a j.castSucc)) i)) =
        ∏ i : Fin 4, (MvPolynomial.X i.castSucc : Poly5 R') ^ a i.castSucc :=
      Finset.prod_congr rfl fun i _ => by simp [map_pow, embed4_X]
    rw [hC, hprod, mul_assoc]
  have hemb (p : Poly R') : (finSuccEquivLast R' 4) (embed4 R' p) = Polynomial.C p := by
    induction p using MvPolynomial.induction_on with
    | C x => simp [embed4, finSuccEquivLast_C]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | mul_X x i hx =>
      rw [map_mul, map_mul, hx, embed4_X, finSuccEquivLast_X_castSucc, map_mul]
  rw [hm, map_mul, hemb, map_pow, finSuccEquivLast_X_last,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]

private theorem descend_twistedDiv_gen
    (K : Type) [Field K] [CharZero K]
    [Algebra (MvPolynomial NCBase ℚ) K] [IsFractionRing (MvPolynomial NCBase ℚ) K]
    (sp : SeparatedPresentation K)
    [Algebra (Poly K) (Poly sp.L)]
    (hAlgKL : ∀ p : Poly K, algebraMap (Poly K) (Poly sp.L) p = MvPolynomial.map (algebraMap K sp.L) p)
    (T₄ : Type*) [CommRing T₄] [Algebra ℚ T₄]
    [Algebra (Poly K) T₄] [Algebra (Poly sp.L) T₄] [IsScalarTower (Poly K) (Poly sp.L) T₄]
    [IsLocalization (Algebra.algebraMapSubmonoid (Poly sp.L) (nonZeroDivisors (Poly K))) T₄]
    (F : Type*) [Field F] [CharZero F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F] :
    let H := univSextic K
    let P₀ := evalU0 K (project sp.m (jac (six (sp.d.restrictScalars ℤ)) (ncY6 sp.P)).det)
    let δ₄ : Fin 4 → Derivation ℤ F F := fun i =>
      DoubleOctic.LocalCalculus.extend (nonZeroDivisors (Poly K)) F (partialD K i)
    ∃ w : Fin 4 → F,
      (∑ i : Fin 4, δ₄ i (w i)) -
        (5 / (3 * algebraMap (Poly K) F H)) *
          (∑ i : Fin 4, w i * algebraMap (Poly K) F (pderiv i H)) =
        (10 / 9 : F) * algebraMap (Poly K) F P₀ * (algebraMap (Poly K) F H)⁻¹ := by
  let H := univSextic K
  let L := sp.L
  let M := nonZeroDivisors (Poly K)
  let N := Algebra.algebraMapSubmonoid (Poly L) M
  let pr : Poly L →ₗ[Poly K] Poly K :=
    { toFun := project sp.m
      map_add' := map_add _
      map_smul' := fun p q => by
        rw [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, hAlgKL]
        exact project_mul sp.m p q }
  let D₅ := five (sp.d.restrictScalars ℤ)
  have hsp (i : Fin 4) (p : Poly K) :
      D₅ i.castSucc (algebraMap (Poly K) (Poly L) p) =
        algebraMap (Poly K) (Poly L) (partialD K i p) := by
    unfold D₅; rw [five_spatial, hAlgKL, hAlgKL]; exact pderiv_map
  have hv (p : Poly K) : D₅ (Fin.last 4) (algebraMap (Poly K) (Poly L) p) = 0 := by
    unfold D₅; rw [five_last, hAlgKL]
    exact vertical_map_zero (sp.d.restrictScalars ℤ) (fun x => sp.d.map_algebraMap x) p
  have hp (i : Fin 4) (a : Poly L) : pr (D₅ i.castSucc a) = partialD K i (pr a) := by
    unfold D₅; rw [five_spatial]; exact project_partial sp.m i a
  have hk (a : Poly L) : pr (D₅ (Fin.last 4) a) = 0 := by
    unfold D₅; rw [five_last]; exact project_vertical _ sp.m sp.kills a
  let E₅ : Fin 5 → Derivation ℤ T₄ T₄ := fun j => DoubleOctic.LocalCalculus.extend N T₄ (D₅ j)
  have hE₅_map (j : Fin 5) (q : Poly L) :
      E₅ j (algebraMap (Poly L) T₄ q) = algebraMap (Poly L) T₄ (D₅ j q) :=
    DoubleOctic.LocalCalculus.extend_map N T₄ (D₅ j) q
  let δ₄ : Fin 4 → Derivation ℤ F F := fun i => DoubleOctic.LocalCalculus.extend M F (partialD K i)
  let φ₄ := transfer M T₄ F pr
  have hφ_comm (i : Fin 4) (a : T₄) : φ₄ (E₅ i.castSucc a) = δ₄ i (φ₄ a) :=
    transfer_derivative M pr _ _ (hsp i) (hp i) a
  have hφ_kill (a : T₄) : φ₄ (E₅ (Fin.last 4) a) = 0 :=
    transfer_vertical M pr _ hv hk a
  let D₆ : Fin 6 → Derivation ℤ T₄[X] T₄[X] :=
    Fin.lastCases (extend (E₅ (Fin.last 4)))
      (Fin.lastCases (Derivation.restrictScalars ℤ (Polynomial.derivative' (R := T₄)))
        (fun i : Fin 4 => extend (E₅ i.castSucc)))
  have hE₅_comm (i j : Fin 5) : Function.Commute (E₅ i) (E₅ j) :=
    commute N (D₅ i) (D₅ j) (five_commute _ i j)
  have hD₆_comm : ∀ i j a, D₆ i (D₆ j a) = D₆ j (D₆ i a) := by
    intro i j a
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j' =>
        cases j' using Fin.lastCases with
        | last =>
          simp only [D₆, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (extend_derivative _ a).symm
        | cast j'' =>
          simp only [D₆, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact extend_commute _ _ (hE₅_comm (Fin.last 4) j''.castSucc) a
    | cast i' =>
      cases i' using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last =>
          simp only [D₆, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact extend_derivative _ a
        | cast j' =>
          cases j' using Fin.lastCases with
          | last => rfl
          | cast j'' =>
            simp only [D₆, Fin.lastCases_last, Fin.lastCases_castSucc]
            exact extend_derivative _ a
      | cast i'' =>
        cases j using Fin.lastCases with
        | last =>
          simp only [D₆, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact extend_commute _ _ (hE₅_comm i''.castSucc (Fin.last 4)) a
        | cast j' =>
          cases j' using Fin.lastCases with
          | last =>
            simp only [D₆, Fin.lastCases_last, Fin.lastCases_castSucc]
            exact (extend_derivative _ a).symm
          | cast j'' =>
            simp only [D₆, Fin.lastCases_castSucc]
            exact extend_commute _ _ (hE₅_comm i''.castSucc j''.castSucc) a
  let i₄ : Poly L →+* T₄ := algebraMap (Poly L) T₄
  let embL : Poly5 L →+* T₄[X] :=
    (Polynomial.mapRingHom i₄).comp (finSuccEquivLast L 4).toRingHom
  have hemb_deriv (j : Fin 6) (p : Poly5 L) :
      D₆ j (embL p) = embL (six (sp.d.restrictScalars ℤ) j p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc (r : L) : embL (MvPolynomial.C r) = Polynomial.C (i₄ (MvPolynomial.C r)) := by
        simp [embL, finSuccEquivLast_C]
      rw [hc c]
      cases j using Fin.lastCases with
      | last =>
        simp only [D₆, Fin.lastCases_last, extend_C, six_last, vertical_C]
        change Polynomial.C (E₅ (Fin.last 4) (algebraMap (Poly L) T₄ (MvPolynomial.C c))) = _
        rw [hE₅_map]
        have hd : D₅ (Fin.last 4) (MvPolynomial.C c) = MvPolynomial.C ((sp.d.restrictScalars ℤ) c) := by
          simp only [D₅, five_last, vertical_C]
        rw [hd, hc]
      | cast j' =>
        cases j' using Fin.lastCases with
        | last =>
          simp only [D₆, Fin.lastCases_castSucc, Fin.lastCases_last, six_spatial, partialD_C,
            map_zero]
          change Polynomial.derivative (Polynomial.C _) = 0
          exact Polynomial.derivative_C
        | cast j'' =>
          simp only [D₆, Fin.lastCases_castSucc, extend_C, six_spatial, partialD_C, map_zero]
          change Polynomial.C (E₅ j''.castSucc (algebraMap (Poly L) T₄ (MvPolynomial.C c))) = 0
          rw [hE₅_map]
          have hd : D₅ j''.castSucc (MvPolynomial.C c) = 0 := by
            simp only [D₅, five_spatial, partialD_C]
          rw [hd, map_zero, map_zero]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, map_add, map_mul, map_mul, hp]
      suffices h : D₆ j (embL (MvPolynomial.X k)) =
          embL (six (sp.d.restrictScalars ℤ) j (MvPolynomial.X k)) by
        rw [h]
      cases k using Fin.lastCases with
      | last =>
        have hX : embL (MvPolynomial.X (Fin.last 4)) = Polynomial.X := by
          change Polynomial.map i₄ ((finSuccEquivLast L 4) (MvPolynomial.X (Fin.last 4))) = Polynomial.X
          rw [finSuccEquivLast_X_last, Polynomial.map_X]
        rw [hX]
        cases j using Fin.lastCases with
        | last =>
          simp only [D₆, Fin.lastCases_last, extend_X, six_last, vertical_X, map_zero]
        | cast j' =>
          cases j' using Fin.lastCases with
          | last =>
            simp only [D₆, Fin.lastCases_castSucc, Fin.lastCases_last, six_spatial, partialD_X,
              ite_true, map_one]
            change Polynomial.derivative (Polynomial.X : T₄[X]) = 1
            exact Polynomial.derivative_X
          | cast j'' =>
            simp only [D₆, Fin.lastCases_castSucc, extend_X, six_spatial, partialD_X,
              ite_eq_right (Fin.castSucc_ne_last j'').symm, map_zero]
      | cast k' =>
        have hX : embL (MvPolynomial.X k'.castSucc) = Polynomial.C (i₄ (MvPolynomial.X k')) := by
          simp [embL, finSuccEquivLast_X_castSucc]
        rw [hX]
        cases j using Fin.lastCases with
        | last =>
          simp only [D₆, Fin.lastCases_last, extend_C, six_last, vertical_X, map_zero]
          change Polynomial.C (E₅ (Fin.last 4) (algebraMap (Poly L) T₄ (MvPolynomial.X k'))) = 0
          rw [hE₅_map]
          have hd : D₅ (Fin.last 4) (MvPolynomial.X k') = 0 := by
            simp only [D₅, five_last, vertical_X]
          rw [hd, map_zero, map_zero]
        | cast j' =>
          cases j' using Fin.lastCases with
          | last =>
            simp only [D₆, Fin.lastCases_castSucc, Fin.lastCases_last, six_spatial, partialD_X,
              ite_eq_right (Fin.castSucc_ne_last k'), map_zero]
            change Polynomial.derivative (Polynomial.C _) = 0
            exact Polynomial.derivative_C
          | cast j'' =>
            simp only [D₆, Fin.lastCases_castSucc, extend_C, six_spatial, partialD_X]
            change Polynomial.C (E₅ j''.castSucc (algebraMap (Poly L) T₄ (MvPolynomial.X k'))) = _
            rw [hE₅_map]
            by_cases hkj : k' = j''
            · subst hkj
              have hd : D₅ k'.castSucc (MvPolynomial.X k') = 1 := by
                simp only [D₅, five_spatial, partialD_X, ite_true]
              rw [hd, map_one, map_one, ite_eq_left rfl, map_one]
            · have hne : k'.castSucc ≠ j''.castSucc := fun e => hkj (Fin.castSucc_injective _ e)
              have hd : D₅ j''.castSucc (MvPolynomial.X k') = 0 := by
                simp only [D₅, five_spatial, partialD_X, ite_eq_right hkj]
              rw [hd, map_zero, map_zero, ite_eq_right hne, map_zero]
  have hembL_embed4 (p : Poly L) : embL (embed4 L p) = Polynomial.C (i₄ p) := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [embL, embed4, finSuccEquivLast_C]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | mul_X x k hx =>
      rw [map_mul, map_mul, map_mul, map_mul, hx, embed4_X]
      simp [embL, finSuccEquivLast_X_castSucc]
  obtain ⟨p, hp₀, a, c, hac⟩ := sp.bezout
  have hden : Denominator M (sp.P 3 + sp.P 4) (sp.P 1) :=
    ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp₀, a, c, hac.trans (hAlgKL p).symm⟩
  obtain ⟨U, V, hUV⟩ := inverse_pair M T₄ hden
  let YT : Fin 6 → T₄[X] := embL ∘ ncY6 sp.P
  have hYT2 : YT 2 = Polynomial.C (i₄ (sp.P 1)) := hembL_embed4 (sp.P 1)
  have hYT4 : YT 4 = Polynomial.C (i₄ (sp.P 3 + sp.P 4)) := by
    change embL (embed4 L (sp.P 3) + embed4 L (sp.P 4)) = _
    rw [← map_add]; exact hembL_embed4 _
  have hUV6 : Polynomial.C U * YT 2 + Polynomial.C V * YT 4 = 1 := by
    rw [hYT2, hYT4, ← map_mul, ← map_mul, ← map_add, hUV, map_one]
  let D₆' : Fin 6 → @Derivation ℤ T₄[X] T₄[X] _ _ _ (Ring.toIntAlgebra _) _ _ :=
    fun j => FptSymbols.retagIntDeriv (i2 := Ring.toIntAlgebra _) (D₆ j)
  obtain ⟨W, hWdiv', hWtan'⟩ := exists_current6 D₆' hD₆_comm YT hUV6
  have hWdiv : (∑ j : Fin 6, D₆ j (W j)) = (Matrix.of fun r j => D₆ j (YT r)).det := by
    simpa only [D₆', FptSymbols.retagIntDeriv_apply, jac] using hWdiv'
  have hWtan : (∑ j : Fin 6, D₆ j (qform YT) * W j) = 0 := by
    simpa only [D₆', FptSymbols.retagIntDeriv_apply] using hWtan'
  have hjac : (Matrix.of fun r j => D₆ j (YT r)).det =
      embL (jac (six (sp.d.restrictScalars ℤ)) (ncY6 sp.P)).det := by
    rw [RingHom.map_det]
    congr 1
    exact Matrix.ext fun r j => hemb_deriv j (ncY6 sp.P r)
  have hqf : qform YT = Polynomial.X ^ 3 + Polynomial.C (i₄ (algebraMap (Poly K) (Poly L) H)) := by
    have h1 : qform YT = embL (qform (ncY6 sp.P)) := by simp [qform, YT]
    have hXlast : embL (MvPolynomial.X (Fin.last 4)) = Polynomial.X := by
      change Polynomial.map i₄ ((finSuccEquivLast L 4) (MvPolynomial.X (Fin.last 4))) = Polynomial.X
      rw [finSuccEquivLast_X_last, Polynomial.map_X]
    rw [h1, qform_ncY6, sp.equation, cubicCover, map_add, map_pow, hAlgKL, hXlast, hembL_embed4]
  let φ₅ : T₄[X] →+ F[X] := mapPolyAdd φ₄.toAddMonoidHom
  let T : Fin 4 → F[X] := fun i => φ₅ (W i.castSucc.castSucc)
  let Tu : F[X] := φ₅ (W 4)
  let R : F[X] := (finSuccEquivLast K 4
    (project sp.m (jac (six (sp.d.restrictScalars ℤ)) (ncY6 sp.P)).det)).map (algebraMap (Poly K) F)
  have hφ₅_emb (q : Poly5 L) :
      φ₅ (embL q) = (finSuccEquivLast K 4 (project sp.m q)).map (algebraMap (Poly K) F) := by
    induction q using MvPolynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial a c =>
      ext n
      rw [project_monomial, mapPolyAdd_coeff, Polynomial.coeff_map]
      change φ₄ ((Polynomial.map i₄ ((finSuccEquivLast L 4) (monomial a c))).coeff n) = _
      rw [Polynomial.coeff_map, finSuccEquivLast_coeff_monomial a c n,
        finSuccEquivLast_coeff_monomial a (sp.m c) n]
      by_cases h4 : a (Fin.last 4) = n
      · rw [ite_eq_left h4, ite_eq_left h4]
        change φ₄ (algebraMap (Poly L) T₄ _) = _
        rw [transfer_apply]
        simp [pr, project_monomial]
      · rw [ite_eq_right h4, ite_eq_right h4, map_zero, map_zero, map_zero]
  have hdiv_F : (∑ i : Fin 4, extend (δ₄ i) (T i)) + Polynomial.derivative Tu = R := by
    have hkill5 : φ₅ (D₆ (Fin.last 5) (W (Fin.last 5))) = 0 := by
      simp only [D₆, Fin.lastCases_last]
      ext n; rw [mapPolyAdd_coeff, extend_coeff]; exact hφ_kill _
    have hdu4 : φ₅ (D₆ (Fin.last 4).castSucc (W (Fin.last 4).castSucc)) = Polynomial.derivative Tu := by
      simp only [D₆, Fin.lastCases_castSucc, Fin.lastCases_last]
      exact mapPolyAdd_derivative φ₄.toAddMonoidHom (W 4)
    have hsp4 (i : Fin 4) :
        φ₅ (D₆ i.castSucc.castSucc (W i.castSucc.castSucc)) = extend (δ₄ i) (T i) := by
      simp only [D₆, Fin.lastCases_castSucc]
      exact mapPolyAdd_extend φ₄.toAddMonoidHom (E₅ i.castSucc) (δ₄ i) (hφ_comm i) _
    calc (∑ i : Fin 4, extend (δ₄ i) (T i)) + Polynomial.derivative Tu
        = (∑ i : Fin 4, φ₅ (D₆ i.castSucc.castSucc (W i.castSucc.castSucc))) +
            φ₅ (D₆ (Fin.last 4).castSucc (W (Fin.last 4).castSucc)) +
            φ₅ (D₆ (Fin.last 5) (W (Fin.last 5))) := by
          rw [hkill5, add_zero, hdu4]
          exact congrArg (· + Polynomial.derivative Tu)
            (Finset.sum_congr rfl fun i _ => (hsp4 i).symm)
      _ = φ₅ (∑ j : Fin 6, D₆ j (W j)) := by
          symm
          rw [map_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      _ = φ₅ ((Matrix.of fun r j => D₆ j (YT r)).det) := congrArg φ₅ hWdiv
      _ = R := by rw [hjac, hφ₅_emb]
  have htan_F :
      (∑ i : Fin 4, Polynomial.C (algebraMap (Poly K) F (pderiv i H)) * T i) +
        (3 * Polynomial.X ^ 2) * Tu = 0 := by
    have hd5 : D₆ (Fin.last 5) (Polynomial.X ^ 3 + Polynomial.C (i₄ (algebraMap (Poly K) (Poly L) H))) = 0 := by
      simp only [D₆, Fin.lastCases_last]
      rw [map_add, Derivation.leibniz_pow, extend_X, smul_zero, smul_zero, zero_add, extend_C]
      have : E₅ (Fin.last 4) (i₄ (algebraMap (Poly K) (Poly L) H)) = 0 := by
        change E₅ (Fin.last 4) (algebraMap (Poly L) T₄ (algebraMap (Poly K) (Poly L) H)) = 0
        rw [hE₅_map, hv, map_zero]
      rw [this, map_zero]
    have hd4 : D₆ (Fin.last 4).castSucc (Polynomial.X ^ 3 + Polynomial.C (i₄ (algebraMap (Poly K) (Poly L) H))) =
        3 * Polynomial.X ^ 2 := by
      simp only [D₆, Fin.lastCases_castSucc, Fin.lastCases_last]
      change Polynomial.derivative (Polynomial.X ^ 3 + Polynomial.C _) = _
      rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_pow,
        Polynomial.derivative_X, mul_one]
      simp [map_ofNat]
    have hdsp (i : Fin 4) :
        D₆ i.castSucc.castSucc (Polynomial.X ^ 3 + Polynomial.C (i₄ (algebraMap (Poly K) (Poly L) H))) =
          Polynomial.C (i₄ (algebraMap (Poly K) (Poly L) (partialD K i H))) := by
      simp only [D₆, Fin.lastCases_castSucc]
      rw [map_add, Derivation.leibniz_pow, extend_X, smul_zero, smul_zero, zero_add, extend_C]
      congr 1
      change E₅ i.castSucc (algebraMap (Poly L) T₄ (algebraMap (Poly K) (Poly L) H)) = _
      rw [hE₅_map]
      exact congrArg (algebraMap (Poly L) T₄) (hsp i H)
    have hmul_sp (i : Fin 4) :
        φ₅ (D₆ i.castSucc.castSucc (Polynomial.X ^ 3 + Polynomial.C (i₄ (algebraMap (Poly K) (Poly L) H))) *
          W i.castSucc.castSucc) =
          Polynomial.C (algebraMap (Poly K) F (pderiv i H)) * T i := by
      rw [hdsp i]
      exact mapPolyAdd_C_mul φ₄.toAddMonoidHom _ _ (fun a => transfer_mul M pr (partialD K i H) a) _
    calc (∑ i : Fin 4, Polynomial.C (algebraMap (Poly K) F (pderiv i H)) * T i) +
          (3 * Polynomial.X ^ 2) * Tu
        = (∑ i : Fin 4, φ₅ (D₆ i.castSucc.castSucc (qform YT) * W i.castSucc.castSucc)) +
            φ₅ (D₆ (Fin.last 4).castSucc (qform YT) * W (Fin.last 4).castSucc) +
            φ₅ (D₆ (Fin.last 5) (qform YT) * W (Fin.last 5)) := by
          rw [hqf, hd5, zero_mul, map_zero, add_zero, hd4, mapPolyAdd_3X2_mul]
          exact congrArg (· + (3 * Polynomial.X ^ 2) * Tu)
            (Finset.sum_congr rfl fun i _ => (hmul_sp i).symm)
      _ = φ₅ (∑ j : Fin 6, D₆ j (qform YT) * W j) := by
          symm
          rw [map_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      _ = 0 := by rw [hWtan, map_zero]
  have hdegR : R.natDegree ≤ 1 := by
    refine Polynomial.natDegree_map_le.trans ?_
    have hproj_deg : (finSuccEquivLast K 4
        (project sp.m (jac (six (sp.d.restrictScalars ℤ)) (ncY6 sp.P)).det)).natDegree ≤
        (finSuccEquivLast L 4
          (jac (six (sp.d.restrictScalars ℤ)) (ncY6 sp.P)).det).natDegree := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      have hzero : ((finSuccEquivLast L 4)
          (jac (six (sp.d.restrictScalars ℤ)) (ncY6 sp.P)).det).coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt hn
      have hcomm (q : Poly5 L) :
          ((finSuccEquivLast K 4) (project sp.m q)).coeff n =
            project sp.m (((finSuccEquivLast L 4) q).coeff n) := by
        induction q using MvPolynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial a c =>
          rw [project_monomial, finSuccEquivLast_coeff_monomial a (sp.m c) n,
            finSuccEquivLast_coeff_monomial a c n]
          by_cases h4 : a (Fin.last 4) = n
          · rw [ite_eq_left h4, ite_eq_left h4, project_monomial]
          · rw [ite_eq_right h4, ite_eq_right h4, map_zero]
      rw [hcomm, hzero, map_zero]
    exact hproj_deg.trans (natDegree_u_jac6_det (sp.d.restrictScalars ℤ) sp.P)
  have hR0 : R.coeff 0 = algebraMap (Poly K) F
      (evalU0 K (project sp.m (jac (six (sp.d.restrictScalars ℤ)) (ncY6 sp.P)).det)) := by
    rw [Polynomial.coeff_map]
    congr 1
    have hcoeff0 (q : Poly5 K) : ((finSuccEquivLast K 4) q).coeff 0 = evalU0 K q := by
      induction q using MvPolynomial.induction_on with
      | C c => simp [evalU0, finSuccEquivLast_C]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a k ha =>
        rw [map_mul, map_mul, Polynomial.mul_coeff_zero]
        cases k using Fin.lastCases with
        | last => rw [finSuccEquivLast_X_last, evalU0_X_last, Polynomial.coeff_X_zero, mul_zero, mul_zero]
        | cast k' => simp [finSuccEquivLast_X_castSucc, evalU0_X_castSucc, ha]
    exact hcoeff0 _
  have hH_ne : H ≠ 0 := by
    let t := DoubleOctic.Specializes.Test.atPoint (DoubleOctic.Differential.free (ι := NCBase) (F := K)) 0
    have ht : t.Poly H (fermat6 ℚ) := ncFamily_at_zero (DoubleOctic.Differential.free (ι := NCBase) (F := K))
    refine t.poly_nonzero ht ?_
    intro hz
    have hc := congrArg (fun p : Poly ℚ => p.coeff (Finsupp.single 0 6)) hz
    have hne (k : Fin 4) (hk : k ≠ 0) : Finsupp.single k 6 ≠ Finsupp.single 0 6 := fun e => by
      have := DFunLike.congr_fun e 0; simp [hk] at this
    simp [fermat6, X_pow_eq_monomial, C_mul_monomial, Fin.sum_univ_four,
      hne 1 (by decide), hne 2 (by decide), hne 3 (by decide)] at hc
  have hδ_map (i : Fin 4) (q : Poly K) :
      δ₄ i (algebraMap (Poly K) F q) = algebraMap (Poly K) F (pderiv i q) :=
    DoubleOctic.LocalCalculus.extend_map M F (partialD K i) q
  obtain ⟨w, hw⟩ := u_project (algebraMap (Poly K) F) (IsFractionRing.injective (Poly K) F)
    δ₄ hδ_map H hH_ne T Tu R hdegR hdiv_F htan_F
  rw [hR0] at hw
  exact ⟨w, hw⟩

private theorem unique_deriv_on_frac {K F : Type*} [Field K] [Field F]
    [Algebra (Poly K) F] [IsFractionRing (Poly K) F]
    (δ₁ δ₂ : F → F)
    (h1 : ∀ a b, δ₁ (a * b) = a * δ₁ b + b * δ₁ a)
    (h2 : ∀ a b, δ₂ (a * b) = a * δ₂ b + b * δ₂ a)
    (hmap : ∀ p : Poly K, δ₁ (algebraMap (Poly K) F p) = δ₂ (algebraMap (Poly K) F p))
    (x : F) : δ₁ x = δ₂ x := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hprod⟩ := IsLocalization.surj (nonZeroDivisors (Poly K)) x
  have hb0 : algebraMap (Poly K) F b ≠ 0 :=
    fun hz => mem_nonZeroDivisors_iff_ne_zero.mp hb
      (IsFractionRing.injective (Poly K) F (hz.trans (map_zero _).symm))
  have e1 := congrArg δ₁ hprod
  have e2 := congrArg δ₂ hprod
  rw [h1, hmap a, hmap b] at e1
  rw [h2] at e2
  exact mul_right_cancel₀ hb0 (by linear_combination e1 - e2)

private theorem descend_twistedDiv_spatial
    (K : Type) [Field K] [CharZero K]
    [Algebra (MvPolynomial NCBase ℚ) K] [IsFractionRing (MvPolynomial NCBase ℚ) K]
    (sp : SeparatedPresentation K)
    [Algebra (Poly K) (Poly sp.L)]
    (hAlgKL : ∀ p : Poly K, algebraMap (Poly K) (Poly sp.L) p = MvPolynomial.map (algebraMap K sp.L) p)
    (T₄ : Type*) [CommRing T₄] [Algebra ℚ T₄]
    [Algebra (Poly K) T₄] [Algebra (Poly sp.L) T₄] [IsScalarTower (Poly K) (Poly sp.L) T₄]
    [IsLocalization (Algebra.algebraMapSubmonoid (Poly sp.L) (nonZeroDivisors (Poly K))) T₄]
    (F : Type*) [Field F] [CharZero F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]
    (δs : Fin 4 → F → F)
    (hleib : ∀ i a b, δs i (a * b) = a * δs i b + b * δs i a)
    (hmap : ∀ i (p : Poly K), δs i (algebraMap (Poly K) F p) = algebraMap (Poly K) F (pderiv i p)) :
    let H := univSextic K
    let P₀ := evalU0 K (project sp.m (jac (six (sp.d.restrictScalars ℤ)) (ncY6 sp.P)).det)
    ∃ w : Fin 4 → F,
      (∑ i : Fin 4, δs i (w i)) -
        (5 / (3 * algebraMap (Poly K) F H)) *
          (∑ i : Fin 4, w i * algebraMap (Poly K) F (pderiv i H)) =
        (10 / 9 : F) * algebraMap (Poly K) F P₀ * (algebraMap (Poly K) F H)⁻¹ := by
  obtain ⟨w, hw⟩ := descend_twistedDiv_gen K sp hAlgKL T₄ F
  refine ⟨w, ?_⟩
  have heq (i : Fin 4) (x : F) :
      DoubleOctic.LocalCalculus.extend (nonZeroDivisors (Poly K)) F (partialD K i) x = δs i x :=
    unique_deriv_on_frac _ (δs i)
      (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
      (hleib i)
      (fun p => (DoubleOctic.LocalCalculus.extend_map _ _ _ p).trans (hmap i p).symm) x
  simpa only [← heq] using hw

/-- From a `SeparatedPresentation K`, produce a rational vector `w : Fin 4 → FractionRing (Poly K)`
realizing `(10/9) * P₀ * H⁻¹` as `FptSymbols.twistedDiv (univSextic K) w`. -/
theorem exists_twistedDiv_relation
    (K : Type) [Field K] [CharZero K]
    [Algebra (MvPolynomial NCBase ℚ) K] [IsFractionRing (MvPolynomial NCBase ℚ) K]
    (sp : SeparatedPresentation K) :
    let H := univSextic K
    let P₀ := evalU0 K (project sp.m (jac (six (sp.d.restrictScalars ℤ)) (ncY6 sp.P)).det)
    ∃ w : Fin 4 → FractionRing (Poly K),
      FptSymbols.twistedDiv H w =
        (10 / 9 : FractionRing (Poly K)) *
          algebraMap (Poly K) (FractionRing (Poly K)) P₀ *
          (algebraMap (Poly K) (FractionRing (Poly K)) H)⁻¹ := by
  let : Algebra (Poly K) (Poly sp.L) := (MvPolynomial.map (algebraMap K sp.L)).toAlgebra
  let M := nonZeroDivisors (Poly K)
  let T₄ := Localization (Algebra.algebraMapSubmonoid (Poly sp.L) M)
  obtain ⟨w, hw⟩ := descend_twistedDiv_spatial K sp (fun _ => rfl) T₄ (FractionRing (Poly K))
    (fun i x => FptSymbols.spatialPartial K i x)
    (fun i a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
    (fun i p => FptSymbols.spatialPartial_algebraMap K i p)
  exact ⟨w, hw⟩

end FullRelation

end

end FptHomotopyProject

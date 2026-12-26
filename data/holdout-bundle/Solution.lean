import HodgeTarget
import HodgeComputer.CertificateOperations
import HodgeComputer.Constructions.FermatCover.Weighted
import HodgeComputer.Constructions.PolynomialCurves.AmbientPullback

/-!
# Weighted integration for the complementary cyclic quotient

The quotient, density and certificate addition are due to `fqlx` with
OpenAI ChatGPT assistance. The variable-level proof was prepared with
OpenAI Codex assistance for `benediamond`.
-/

noncomputable section
namespace HoldoutBundle

open AmbientCurve ResidueCalculus MvPolynomial VariableLevels

variable {K : Type*} [Field K] [CharZero K]

def parameter (x : Fin 6 → K) (u : K) := x 4 ^ 3 / (x 3 ^ 3 + u * x 5 ^ 3)

def chart (x : Fin 6 → K) (u : K) : Fin 6 → K :=
  ![x 0, x 1, x 2, x 3 * x 4, x 4 * x 5, parameter x u]

def equation (x : Fin 6 → K) :=
  x 0^6 + x 0^3*x 1*x 3*x 4 + x 1^6 + x 1^3*x 2*x 4*x 5 +
    x 2^6 + x 3^6 + x 4^6 + x 5^6

omit [CharZero K] in
private lemma minor {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : ∀ j, M 0 j = if j = 0 then 1 else 0) :
    M.det = (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero]
  simp [h]

omit [CharZero K] in
/-- Expansion along the first three rows leaves the Jacobian of (p, v, λ). -/
theorem jacobian (D : Fin 6 → Derivation ℤ K K) (x : Fin 6 → K) (u : K)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0) (hc : ∀ i, D i u = 0)
    (hn : x 3^3 + u * x 5^3 ≠ 0) :
    (Matrix.of fun i j => D j (chart x u i)).det = -6 * parameter x u * x 4 := by
  rw [minor _ (by intro j; simp [chart, hx, eq_comm])]
  rw [minor _ (by intro j; fin_cases j <;> simp [chart, hx])]
  rw [minor _ (by intro j; fin_cases j <;> simp [chart, hx])]
  norm_num [Matrix.det_fin_three, Matrix.submatrix, chart, parameter, Derivation.leibniz,
    Derivation.leibniz_div, Derivation.leibniz_pow, hx, hc]
  have h (a : K) (ha : a ≠ 0) : (a^2)⁻¹*a = a⁻¹ := by field_simp
  rw [div_eq_mul_inv]
  linear_combination -(6*x 4^4) * h _ hn

def quotient (l u : K) : MvPolynomial (Fin 5) K :=
  X 0^6 + X 1^6 + X 2^6 + X 0^3*X 1*X 3 + X 1^3*X 2*X 4 +
    C (l+l⁻¹)*X 3^3 + C (u*(l-l⁻¹))*X 4^3

/-- Every polynomial density in the five active coordinates can be integrated. -/
theorem exact_quotient (l u : K) (A : MvPolynomial (Fin 5) K) :
    FermatCover.Ambient.Exact (quotient l u) A := by
  apply pole
  refine weighted_tangent ![1,1,1,2,2] _ ?_ _
  unfold quotient
  apply lt_of_le_of_lt
  · with_reducible repeat' first
      | apply Degree.mul | apply Degree.pow | apply Degree.add
      | apply Degree.coord | apply Degree.constant
  · decide

/-- Extend by zero in the λ direction before returning to the original variables. -/
theorem integral (D : Fin 6 → Derivation ℤ K K) (x : Fin 6 → K) (u : K)
    (hD : ∀ i j, Function.Commute (D i) (D j))
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0) (hc : ∀ i, D i u = 0)
    (hu : u^2 = -1) :
    ∃ V, fieldDivergence D V = x 0^3*x 3*x 4^2 / equation x ^ 2 := by
  have ne (i : Fin 6) : x i ≠ 0 := by
    intro h
    have he := hx i i
    simp [h] at he
  have hn : x 3^3 + u * x 5^3 ≠ 0 := by
    intro h
    have he := congrArg (D 3) h
    simp [Derivation.leibniz_pow, Derivation.leibniz, hx, hc, ne] at he
  have hl : parameter x u ≠ 0 := div_ne_zero (pow_ne_zero _ (ne 4)) hn
  let J := Matrix.of fun i j => D j (chart x u i)
  have hj : J.det = -6 * parameter x u * x 4 := jacobian D x u hx hc hn
  have hjn : J.det ≠ 0 := by
    rw [hj]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hl) (ne 4)
  let a := -(x 0^3*(x 3*x 4))/(6 * parameter x u)
  have ha : x 0^3*x 3*x 4^2 / equation x ^ 2 = J.det * (a / equation x ^ 2) := by
    rw [hj, ← mul_div_assoc]
    congr 1
    unfold a
    field_simp
  rw [ha]
  apply reframe D (chart x u) hD J (fun _ _ => rfl) hjn
  intro E _ he hfix
  let T := fun (j : Fin 5) => E j.castSucc
  let b := fun (j : Fin 5) => chart x u j.castSucc
  let c : constants T := ⟨u, fun i => hfix _ u hc⟩
  let l : constants T := ⟨parameter x u, fun i => by
    change E i.castSucc (chart x u 5) = 0
    rw [he]
    fin_cases i <;> rfl⟩
  let U : MvPolynomial (Fin 5) (constants T) := C (-1/(6*l)) * X 0^3 * X 3
  let φ := (constants T).subtype
  have hb (i j) : T i (b j) = if j = i then 1 else 0 := by
    simp [T, b, he]
  have hG : eval₂Hom φ b (quotient l c) = equation x := by
    simp only [quotient, eval₂Hom_X', eval₂Hom_C, map_add, map_mul, map_pow,
      map_inv₀, map_sub]
    change x 0^6 + x 1^6 + x 2^6 + x 0^3*x 1*(x 3*x 4) + x 1^3*x 2*(x 4*x 5) +
        (parameter x u + (parameter x u)⁻¹)*(x 3*x 4)^3 +
        u*(parameter x u - (parameter x u)⁻¹)*(x 4*x 5)^3 = equation x
    unfold equation parameter
    have h : (x 3^3 + u*x 5^3)⁻¹ * (x 3^3 + u*x 5^3) = 1 := inv_mul_cancel₀ hn
    have hf : (x 4^3)⁻¹ * (x 4^3) = 1 := inv_mul_cancel₀ (pow_ne_zero 3 (ne 4))
    rw [inv_div]
    simp only [div_eq_mul_inv]
    linear_combination x 4^6 * h + (x 3^6-u^2*x 5^6)*hf - (x 5)^6 * hu
  have hU : eval₂Hom φ b U = a := by
    simp only [U, eval₂Hom_X', eval₂Hom_C, map_mul, map_pow, map_div₀, map_neg,
      map_one, map_ofNat]
    change -1 / (6 * parameter x u) * x 0^3 * (x 3*x 4) = a
    unfold a
    ring
  obtain ⟨w, hw⟩ := substitute φ b T (fun i t => t.property i) hb U (quotient l c) 2
    (exact_quotient l c U)
  rw [hG, hU] at hw
  refine ⟨Fin.snoc w 0, ?_⟩
  rw [fieldDivergence, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, map_zero, add_zero]
  exact hw

open DoubleOctic.Legal FermatCover

def complementary : R := X 0^3 * X 3 * X 4^2

theorem physical (L : Type) [Field L] [CharZero L] [Algebra R L] [IsFractionRing R L] :
    ∃ w, fieldDivergence (dz L) w =
      algebraMap R L complementary / algebraMap R L (physicalSextic .split)^2 := by
  let x : Fin 6 → L := fun i => algebraMap R L (X i)
  let u := algebraMap R L (C Complex.I)
  have hx (i j) : dz L i (x j) = if j = i then 1 else 0 := by
    simp [x, dz_map, pderiv_X, Pi.single_apply, apply_ite]
  have hc (i) : dz L i u = 0 := by simp [u, dz_map]
  have hu : u^2 = -1 := by
    unfold u
    rw [← map_pow, ← map_pow, Complex.I_sq]
    simp
  simpa only [equation, x, complementary, physicalSextic, map_mul, map_pow, map_add] using
    integral (dz L) x u (mixed L) hx hc hu

theorem second :
    HodgeComputer.HasCertificate (physicalSextic .split) 1 complementary := by
  have hA : complementary.IsHomogeneous 6 :=
    ((isHomogeneous_X_pow (0 : Fin 6) 3).mul (isHomogeneous_X ℂ 3)).mul (isHomogeneous_X_pow 4 2)
  obtain ⟨w, hw⟩ := physical (FractionRing R)
  have hf : Prime (physicalSextic (R := ℂ) .split) := by
    simpa only [Ambient.deformedSextic_zero] using Ambient.deformedSextic_prime 0
  exact DoubleOctic.PoleReduction.certificate (physicalSextic_isHomogeneous .split) hA hf w hw

end HoldoutBundle

open FermatCover FermatCover.Ambient MvPolynomial

theorem Submission.certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  have first : HodgeComputer.HasCertificate (physicalSextic .split) 1 (X 0^3 * X 3^3) := by
    simpa only [deformedSextic_zero] using deformed_certificate 0
  exact first.add HoldoutBundle.second

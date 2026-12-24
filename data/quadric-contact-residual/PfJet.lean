import Proposal.PfRetract
import Proposal.PfFour

/-! # Trace comparison modulo the logarithmic gradient ideal -/
set_option autoImplicit false
namespace PfaffianCurrent.Compare
open Matrix Four
noncomputable section
variable {R T : Type} [CommRing R] [CommRing T]
variable (M : Six R) (h : skew M = M) (D : Fin 8 → Diff R) (w : Fin 8 → R)
  (hb : ∀ i, D i (M 0 2) = (w i + w i)*M 0 2)

def letters (M : Six R) (h : skew M = M) (D : Fin 8 → Diff R) (w : Fin 8 → R)
    (hb : ∀ i, D i (M 0 2) = (w i + w i)*M 0 2) (i : I) : (schurRet M h).Letter :=
  let u := pad w i
  (schurRet M h).jet (pad D i) u (pf M)
    (even 0 (-(u • (1 : Six R)))) (even (left u) (right u))
    (a_square M h) (b_square M h) (chain M h) (by
      change pad D i (M 0 2) = (pad w i + pad w i)*M 0 2
      cases i using Fin.cases
      · simp [pad]
      · exact hb _)

include hb h in
theorem letters_X (i : I) :
    (letters M h D w hb i).X = odd (dm (pad D i) M) (M 0 2 • dm (pad D i) (padj M)) := by
  apply nabla_big
  cases i using Fin.cases
  · simp [pad]
  · exact hb _

def residual (i : Fin 8) := cov (D i) (w i) (minors M)

include hb h in
theorem letters_Y (i : I) :
    (letters M h D w hb i).Y = odd (pad (A ∘ residual M D w) i) (pad (B ∘ residual M D w) i) := by
  change nabla (pad D i) (pad w i) _ (odd (A (minors M)) (B (minors M))) = _
  rw [nabla_small]
  cases i using Fin.cases
  · simp [pad, cov]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [A, B]
  · rfl

def values (q : R) (i : I) := pad D i q

include hb h in
theorem big_trace (q Q : R) :
    alt (values D q) (values D Q) ((schurRet M h).big (letters M h D w hb)) =
      (M 0 2)^3 * theta D M (padj M) q Q := by
  unfold alt theta flux
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split
  · simp only [Retract.big, Retract.tr, letters_X, six_blocks, show (schurRet M h).L =
      grade (Fin 6) R from rfl, grades, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      smul_eq_mul, values, word, pad]
    ring
  · rw [mul_zero]

include hb h in
theorem small_trace (q Q : R) :
    alt (values D q) (values D Q) ((schurRet M h).small (letters M h D w hb)) =
      720 * (columns (residual M D w) (fun i => D i q) (fun i => D i Q)).det := by
  rw [← full_det]
  have hv (p : R) : values D p = pad (fun i => D i p) := by
    funext i
    cases i using Fin.cases <;> rfl
  unfold alt full
  refine Finset.sum_congr rfl fun σ _ => ?_
  split
  · simp only [Retract.small, letters_Y, show (schurRet M h).N = grade (Fin 4) R from rfl,
      Matrix.mul_assoc]
    rw [show ∀ a b c d e f : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R,
      grade (Fin 4) R * (a * (b * (c * (d * (e * f))))) =
        grade (Fin 4) R * (a*b*c*d*e*f) by intros; simp only [Matrix.mul_assoc],
      six_blocks, grades, hv, hv]
    simp only [mul_assoc]
  · rfl

include h hb in
theorem marked (φ : R →+* T) (q Q : R) (hne : IsLeftRegular (M 0 2))
    (hr : ∀ i, φ (D i (pf M + q*Q)) = 0) :
    φ ((M 0 2)^3 * theta D M (padj M) q Q) =
      φ (720 * (columns (residual M D w) (fun i => D i q) (fun i => D i Q)).det) := by
  rw [← big_trace M h D w hb, ← small_trace M h D w hb]
  apply Retract.alternate φ _ _ q Q _ _ hne
  intro j
  change φ (pad D j (pf M) + pad D j q * Q + pad D j Q * q) = 0
  cases j using Fin.cases
  · simp [pad]
  · rename_i i
    simp only [pad, Fin.cons_succ]
    rw [← show D i (pf M + q*Q) = D i (pf M) + D i q * Q + D i Q * q by
      rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring]
    exact hr i

end
end PfaffianCurrent.Compare

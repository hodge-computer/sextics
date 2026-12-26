import HodgeComputer.Constructions.ResidueCalculus.Piola
import HodgeComputer.Constructions.TwistedDeRham.Specialization

/-!
# Removing a parameter from a tangent vector field

The constant Laurent coefficient commutes with spatial derivatives and
preserves linear constraints over the base field. We extract this coefficient
by multiplying by a common power of the parameter and differentiating at zero,
using the regularity calculus of `TwistedDeRham.Specialization`.
Prepared with OpenAI Codex.
-/

set_option autoImplicit false

namespace AmbientCurve

open Polynomial ResidueCalculus TwistedDeRham.Specialization

variable {ι σ B L : Type*} [Fintype ι] [Field B] [CharZero B] [Field L]
  [Algebra B[X] L] [IsFractionRing B[X] L]

omit [CharZero B] in
private theorem time_constant (b : B) :
    time B L (algebraMap B[X] L (C b)) = 0 := by
  exact (extendRingDerivation_apply (L := L) (P := B[X])
    (timePolynomialDerivation (E := B)) (C b)).trans (by
      change algebraMap B[X] L (derivative (C b)) = 0
      rw [derivative_C, map_zero])

private theorem extract (D : ι → Derivation ℤ B B) (f : σ → ι → B)
    (n : ℕ) (A : B) (T : ι → L) (hreg : ∀ i, ∃ b : B, At (T i) b)
    (htan : ∀ j, ∑ i, T i * algebraMap B[X] L (C (f j i)) = 0)
    (hdiv : fieldDivergence (fun i => space B L (D i)) T =
      s B L ^ n * algebraMap B[X] L (C A)) :
    ∃ V : ι → B, (∀ j, ∑ i, V i * f j i = 0) ∧ fieldDivergence D V = A := by
  induction n generalizing A T with
  | zero =>
    rw [pow_zero, one_mul, fieldDivergence] at hdiv
    choose V hV using hreg
    have hc (b : B) : At (algebraMap B[X] L (C b)) b := by
      simpa using At.polynomial L (C b)
    refine ⟨V, fun j => ?_, ?_⟩
    · have h := At.sum Finset.univ fun i => (hV i).mul (hc (f j i))
      rw [htan] at h
      exact h.zero
    · have h := At.sum Finset.univ fun i => (hV i).spatial (D i)
      rw [hdiv] at h
      exact h.unique (hc A)
  | succ n ih =>
    have hr (i : ι) : ∃ b : B, At (time B L (T i)) b := by
      obtain ⟨b, hb⟩ := hreg i
      exact hb.parameter
    have ht (j : σ) : ∑ i, time B L (T i) * algebraMap B[X] L (C (f j i)) = 0 := by
      have h := congrArg (time B L) (htan j)
      simpa only [map_sum, map_zero, Derivation.leibniz, time_constant, mul_zero,
        zero_add, smul_eq_mul, mul_comm] using h
    have he := congrArg (time B L) hdiv
    rw [fieldDivergence, map_sum, Derivation.leibniz, time_constant, smul_zero, zero_add,
      Derivation.leibniz_pow, time_s, Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul,
      mul_one, nsmul_eq_mul] at he
    simp_rw [fun i => commute B L (D i) (T i)] at he
    rw [show algebraMap B[X] L (C A) * _ =
      s B L ^ n * algebraMap B[X] L (C (((n + 1 : ℕ) : B) * A)) by
        rw [map_mul, map_natCast, map_mul, map_natCast]
        ring] at he
    obtain ⟨V, hv, hd⟩ := ih _ _ hr ht he
    refine ⟨fun i => ((n + 1 : ℕ) : B)⁻¹ * V i, fun j => ?_, ?_⟩
    · simp only [mul_assoc, ← Finset.mul_sum, hv, mul_zero]
    · rw [fieldDivergence_smul, hd]
      simp only [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero, mul_zero,
        Finset.sum_const_zero, zero_add]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) _

/-- A tangent field with prescribed divergence over `B(s)` descends to `B`
when the linear constraints and the divergence are defined over `B`.
The components may have arbitrary poles at the specialization point. -/
theorem specialize (D : ι → Derivation ℤ B B) (f : σ → ι → B) (A : B) (T : ι → L)
    (htan : ∀ j, ∑ i, T i * algebraMap B[X] L (C (f j i)) = 0)
    (hdiv : fieldDivergence (fun i => space B L (D i)) T = algebraMap B[X] L (C A)) :
    ∃ V : ι → B, (∀ j, ∑ i, V i * f j i = 0) ∧ fieldDivergence D V = A := by
  obtain ⟨n, hn⟩ := regularize (B := B) T
  refine extract D f n A (fun i => s B L ^ n * T i) hn (fun j => ?_) ?_
  · simp only [mul_assoc, ← Finset.mul_sum, htan, mul_zero]
  · rw [fieldDivergence_smul, hdiv]
    simp only [Derivation.leibniz_pow, space_s, smul_zero, mul_zero,
      Finset.sum_const_zero, zero_add]

end AmbientCurve

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

/-! Specialization of a cohomology identity along a smooth parameter.
Multiplication by the parameter and a regular connection satisfy the Leibniz
rule. An identity after clearing any polynomial denominator then holds under
any specialization that kills the parameter. -/

namespace CycleQ2MovingCurveSpecialization
open Polynomial
variable {k V W : Type} [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [Module k[X] V] [IsScalarTower k k[X] V]
  [AddCommGroup W] [Module k W]
  (D : V →ₗ[k] V) (hD : ∀ v : V, D ((X : k[X]) • v) = v + (X : k[X]) • D v)
  (sp : V →ₗ[k] W) (hsp : ∀ v : V, sp ((X : k[X]) • v) = 0)

omit [CharZero k] [IsScalarTower k k[X] V] in
include hD in
private theorem leibniz_power (n : ℕ) (v : V) :
    D ((X^(n+1) : k[X]) • v) =
      (n+1) • ((X^n : k[X]) • v) + (X^(n+1) : k[X]) • D v := by
  induction n with
  | zero => simpa using hD v
  | succ n ih =>
    rw [pow_succ' (X : k[X]) (n+1), mul_smul, hD, ih, smul_add]
    have h (x : V) : (X : k[X]) • ((X^n : k[X]) • x) = (X^(n+1) : k[X]) • x := by
      rw [← mul_smul, ← pow_succ']
    rw [smul_comm (X : k[X]) (n+1), h, mul_smul]
    simp only [add_nsmul, one_nsmul]
    abel

omit [IsScalarTower k k[X] V] in
include hD hsp in
private theorem sp_of_power (n : ℕ) (v : V) (hn : (X^n : k[X]) • v = 0) : sp v = 0 := by
  induction n generalizing v with
  | zero => simpa using congrArg sp (by simpa using hn : v = 0)
  | succ n ih =>
    have h := congrArg D hn
    rw [leibniz_power D hD, map_zero] at h
    have H : (X^n : k[X]) • ((n+1) • v + (X : k[X]) • D v) = 0 := by
      simpa only [smul_add, smul_comm (X^n : k[X]) (n+1), ← mul_smul, ← pow_succ] using h
    have e := ih _ H
    rw [map_add, map_nsmul, hsp, add_zero, ← Nat.cast_smul_eq_nsmul k] at e
    exact (smul_eq_zero.mp e).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

omit [CharZero k] in
include hsp in
private theorem specialize_polynomial (p : k[X]) (v : V) : sp (p • v) = p.eval 0 • sp v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_smul, hp, hq]
  | monomial n a =>
    cases n with
    | zero =>
      change sp (Polynomial.C a • v) = _
      rw [show Polynomial.C a = algebraMap k k[X] a from rfl, IsScalarTower.algebraMap_smul, map_smul]
      simp
    | succ n =>
      rw [← C_mul_X_pow_eq_monomial, pow_succ' (X : k[X]) n,
        show C a * (X * X^n) = X * (C a * X^n) by ring, mul_smul, hsp]
      simp

include hD hsp in
/-- Equality in generic relative cohomology specializes across t=0 when the
two classes have regular representatives in a module with connection. Even a
denominator divisible by t is allowed. -/
theorem specialize_of_generic_equality (x y : V)
    (hxy : ∃ p : k[X], p ≠ 0 ∧ p • (x-y) = 0) : sp x = sp y := by
  obtain ⟨p, hp, he⟩ := hxy
  obtain ⟨q, hq, hunit⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero, X_dvd_iff] at hq hunit
  rw [hq, mul_smul] at he
  have hs := sp_of_power D hD sp hsp _ _ he
  rw [specialize_polynomial sp hsp, ← Polynomial.coeff_zero_eq_eval_zero, map_sub] at hs
  exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_left hunit)

end CycleQ2MovingCurveSpecialization

#print axioms CycleQ2MovingCurveSpecialization.specialize_of_generic_equality

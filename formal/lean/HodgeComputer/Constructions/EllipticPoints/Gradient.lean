import HodgeComputer.Constructions.EllipticPoints.FirstOrder
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# From the analytic smoothness estimate to the Jacobian ideal

The multivariable partials are identified with the one-variable partials
used in the norm estimate. The Nullstellensatz upgrades the estimate on
complex points to a statement valid at every scheme point.
-/

noncomputable section
namespace EllipticPoints.Projective
open MvPolynomial

private def line (x : Index → ℂ) (i j : Index) : Polynomial ℂ :=
  if j = i then Polynomial.X else Polynomial.C (x j)

private theorem line_eval (x : Index → ℂ) (i j : Index) :
    Polynomial.eval (x i) (line x i j) = x j := by
  unfold line
  split <;> simp_all

private theorem eval_line (x : Index → ℂ) (i : Index) (p : P) :
    Polynomial.eval (x i) (aeval (line x i) p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, line_eval]

private theorem derivative_line (x : Index → ℂ) (i : Index) (p : P) :
    Polynomial.derivative (aeval (line x i) p) = aeval (line x i) (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [pderiv_mul, map_add, map_mul (aeval (line x i)), map_mul (aeval (line x i)),
      map_mul (aeval (line x i)), aeval_X, Polynomial.derivative_mul, hp]
    by_cases h : j = i
    · subst j
      simp [line]
    · simp [line,h]

private theorem derivative_test (x : Index → ℂ) (i : Index) (h : grad x F i = 0) :
    Polynomial.eval (x i) (Polynomial.derivative (Smooth.F false
      (line x i 0) (line x i 1) (line x i 2) (line x i 3) (line x i 4) (line x i 5))) = 0 := by
  rw [← seven_equation (line x i), ← eval_F, Polynomial.derivative_mul, derivative_line,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, eval_line, eval_line,
    show aeval x (pderiv i F) = 0 from h]
  simp

theorem critical_point (x : Index → ℂ) (h : ∀ i, grad x F i = 0) (i : Index) : x i = 0 := by
  have e := Smooth.smooth false (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (derivative_test x 0 (h 0)) (derivative_test x 1 (h 1)) (derivative_test x 2 (h 2))
    (derivative_test x 3 (h 3)) (derivative_test x 4 (h 4)) (derivative_test x 5 (h 5))
  fin_cases i <;> tauto

def jacobian : Ideal P := Ideal.span (Set.range fun i => pderiv i F)

theorem variable_in_radical (i : Index) : MvPolynomial.X i ∈ jacobian.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
  intro x hx
  rw [aeval_X]
  exact critical_point x (fun k => hx _ (Ideal.subset_span ⟨k,rfl⟩)) i

theorem gradient_prime (J : Ideal Cone) [J.IsPrime] (h : ∀ i, q (pderiv i F) ∈ J)
    (k : Index) : c k ∈ J := by
  have hp : jacobian ≤ J.comap q.toRingHom := Ideal.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact h i)
  have hrad := Ideal.radical_mono hp (variable_in_radical k)
  obtain ⟨n,hn⟩ := hrad
  change q ((MvPolynomial.X k)^n) ∈ J at hn
  rw [map_pow] at hn
  exact (inferInstance : J.IsPrime).mem_of_pow_mem n hn

end EllipticPoints.Projective

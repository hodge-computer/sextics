import Proposal.PfLocalAction
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Data.ZMod.Basic

/-!
# The parity projection of an exact numerator

The coefficient filter for one sign character is the half sum or
half difference under a diagonal sign change. If the equation is even
under that sign change, rational exactness passes to either component.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent
open MvPolynomial
noncomputable section

variable {K : Type*} [Field K]

abbrev Parity := ZMod 2

private def sign (K : Type*) [Field K] (z : Parity) : K := if z = 0 then 1 else -1

private theorem sign_add (x y : Parity) :
    sign K (x + y) = sign K x * sign K y := by
  have cases (z : Parity) : z = 0 ∨ z = 1 := by revert z; decide
  rcases cases x with rfl | rfl <;> rcases cases y with rfl | rfl <;>
    simp [sign, show (1 : Parity) + 1 = 0 by decide]

private theorem sign_sq (x : Parity) : sign K x * sign K x = 1 := by
  unfold sign
  split <;> simp

variable (w : Fin 6 → Parity)

private def spinFun (p : Poly K) : Poly K :=
  ∑ a ∈ p.support, monomial a (sign K (Finsupp.weight w a) * p.coeff a)

private theorem coeff_spinFun (p : Poly K) (a : Fin 6 →₀ ℕ) :
    (spinFun w p).coeff a = sign K (Finsupp.weight w a) * p.coeff a := by
  rw [spinFun, coeff_sum, Finset.sum_eq_single a]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro b _ h
    rw [coeff_monomial, ite_eq_right h]
  · intro ha
    rw [mem_support_iff, not_ne_iff] at ha
    simp [ha]

private def spin : Poly K →+* Poly K where
  toFun := spinFun w
  map_zero' := by ext; simp [coeff_spinFun]
  map_one' := by
    ext a
    rw [coeff_spinFun, coeff_one]
    split
    · subst a; simp [sign]
    · rw [mul_zero]
  map_add' := by
    intro p q
    ext a
    rw [coeff_spinFun, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, coeff_spinFun, coeff_spinFun, mul_add]
  map_mul' := by
    intro p q
    ext a
    rw [coeff_spinFun, coeff_mul, coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [coeff_spinFun, coeff_spinFun, ← Finset.mem_antidiagonal.mp hb, map_add, sign_add]
    ring

private theorem coeff_spin (p : Poly K) (a : Fin 6 →₀ ℕ) :
    (spin w p).coeff a = sign K (Finsupp.weight w a) * p.coeff a :=
  coeff_spinFun w p a

private theorem spin_injective : Function.Injective (spin (K := K) w) := by
  have h : Function.LeftInverse (spin w) (spin (K := K) w) := by
    intro p
    ext a
    rw [coeff_spin, coeff_spin, ← mul_assoc, sign_sq, one_mul]
  exact h.injective

private theorem spin_deriv (i : Fin 6) (p : Poly K) :
    C (sign K (w i)) * pderiv i (spin w p) = spin w (pderiv i p) := by
  ext a
  rw [coeff_C_mul, coeff_pderiv, coeff_spin, map_add, Finsupp.weight_single, one_smul,
    sign_add, coeff_spin, coeff_pderiv]
  generalize p.coeff _ = z
  rw [← one_mul (sign K (Finsupp.weight w a) * (z * _)), ← sign_sq (K := K) (w i)]
  ring

private theorem spin_even {f : Poly K} (hf : f.IsWeightedHomogeneous w 0) : spin w f = f := by
  ext a
  rw [coeff_spin]
  by_cases ha : f.coeff a = 0
  · rw [ha, mul_zero]
  · rw [hf ha]
    simp [sign]

variable [CharZero K]

private theorem parity_filter (z : Parity) (p : Poly K) :
    weightedHomogeneousComponent w z p =
      C (2 : K)⁻¹ * (p + C (sign K z) * spin w p) := by
  ext a
  rw [coeff_weightedHomogeneousComponent, coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_spin]
  generalize Finsupp.weight w a = y
  have cases (b : Parity) : b = 0 ∨ b = 1 := by revert b; decide
  rcases cases z with rfl | rfl <;> rcases cases y with rfl | rfl <;>
    simp [sign] <;> ring

theorem Exact.parity {f g : Poly K} (hg : Exact f g)
    {w : Fin 6 → Parity} (hf : f.IsWeightedHomogeneous w 0) (z : Parity) :
    Exact f (weightedHomogeneousComponent w z g) := by
  have h := hg.change (Equiv.refl _) (fun i => sign K (w i)) (spin w)
    (spin_injective w) (spin_even w hf) (spin_deriv w)
  rw [parity_filter]
  exact (hg.add (h.C_mul _)).C_mul _
/-- The gradient ideal over any presentation field. -/
abbrev Jacobian (f : Poly K) : Ideal (Poly K) :=
  Ideal.span (Set.range fun i : Fin 6 => pderiv i f)

theorem parity_mem_jacobian {f g : Poly K} (hg : g ∈ Jacobian f)
    {w : Fin 6 → Parity} (hf : f.IsWeightedHomogeneous w 0) (z : Parity) :
    weightedHomogeneousComponent w z g ∈ Jacobian f := by
  have hs : Jacobian f ≤ Ideal.comap (spin w) (Jacobian f) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change spin w (pderiv i f) ∈ Jacobian f
    rw [← spin_deriv, spin_even w hf]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  rw [parity_filter]
  exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ hg (Ideal.mul_mem_left _ _ (hs hg)))

omit [CharZero K] in
theorem rename_mem_jacobian {f g : Poly K} (hg : g ∈ Jacobian f)
    (τ : Equiv.Perm (Fin 6)) (hf : rename τ f = f) : rename τ g ∈ Jacobian f := by
  have hs : Jacobian f ≤ Ideal.comap (rename τ).toRingHom (Jacobian f) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change rename τ (pderiv i f) ∈ Jacobian f
    rw [← pderiv_rename τ.injective, hf]
    exact Ideal.subset_span ⟨τ i, rfl⟩
  exact hs hg

end
end PfaffianCurrent

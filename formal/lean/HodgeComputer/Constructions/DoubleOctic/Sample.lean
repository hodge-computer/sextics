import HodgeComputer.Constructions.DoubleOctic.Rank
import Mathlib.Tactic.LinearCombination

/-!
# An explicit surjective differential

The four monomials in the paper suffice over any characteristic-zero
field. Their reductions hold in an arbitrary commutative quotient,
including nonreduced ones. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Sample

open MvPolynomial DoubleOctic.Labels DoubleOctic.Euler DoubleOctic.Grading DoubleOctic.Rank DoubleOctic.Presentation
  DoubleOctic.Homotopy
noncomputable section

section Reduction

variable {R : Type*} [CommRing R] {x y u v : R}

private theorem pow_kill {a : R} {m n : ℕ} (h : a ^ m = 0) (hm : m ≤ n) : a ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, h, zero_mul]

private theorem reduced (hx : x^2 = 0) (ha : y^3*v = 0) (hu : u^4 = 0) (hv : v^5 = 0)
    (hk : u^2*v^4 + y^2*u*v^3 + x*y*u^3*v = 0) (a b c d : ℕ)
    (ht : a+b+c+d = 8) (hp : (c+d)%2 = 0) (hb : b < 4) :
    x^a*y^b*u^c*v^d = 0 := by
  by_cases h₀ : 2 ≤ a
  · rw [pow_kill hx h₀, zero_mul, zero_mul, zero_mul]
  by_cases h₁ : 4 ≤ c
  · rw [pow_kill hu h₁, mul_zero, zero_mul]
  by_cases h₂ : 5 ≤ d
  · rw [pow_kill hv h₂, mul_zero]
  by_cases h₃ : 3 ≤ b
  · have e : b = 3 := by omega
    have e' : 1 ≤ d := by omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le e'
    rw [e, pow_add, pow_one]
    linear_combination x^a*u^c*v^t * ha
  have h : (a,b,c,d) = (1,1,2,4) ∨ (a,b,c,d) = (0,2,2,4) ∨
      (a,b,c,d) = (0,2,3,3) ∨ (a,b,c,d) = (1,1,3,3) := by
    simp only [Prod.mk.injEq]
    omega
  rcases h with he | he | he | he <;> simp only [Prod.mk.injEq] at he <;>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  · linear_combination x*y*hk - x*u*v^2*ha - y^2*u^3*v*hx
  · linear_combination y^2*hk - (y*u*v^2 + x*u^3)*ha
  · linear_combination u^2*hk - (v^4+x*y*u*v)*hu
  · linear_combination v^2*hk - (u^2*v+y^2*u)*hv

/-- All even octics vanish in the quotient by the five sample entries. -/
theorem reduction (hx : x^2 = 0) (ha : y^3*v = 0) (hu : u^4 = 0) (hc : y^4+v^4 = 0)
    (hk : u^2*v^4 + y^2*u*v^3 + x*y*u^3*v = 0) (a b c d : ℕ)
    (ht : a+b+c+d = 8) (hp : (c+d)%2 = 0) : x^a*y^b*u^c*v^d = 0 := by
  have hv : v^5 = 0 := by linear_combination v*hc - y*ha
  by_cases h : b < 4
  · exact reduced hx ha hu hv hk a b c d ht hp h
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  have hr : x^a*y^b*u^c*v^(4+d) = 0 := by
    by_cases hb : b < 4
    · exact reduced hx ha hu hv hk a b c (4+d) (by omega) (by omega) hb
    · have he : b = 4 := by omega
      rw [he, eq_neg_of_add_eq_zero_left hc]
      have e := pow_kill hv (show 5 ≤ 4 + (4+d) by omega)
      rw [pow_add] at e
      linear_combination -x^a*u^c * e
  rw [pow_add] at hr ⊢
  linear_combination x^a*y^b*u^c*v^d * hc - hr

end Reduction

variable {K : Type*} [Field K]

/-- The five sparse polynomials used in the paper. -/
def sample (K : Type*) [Field K] : Fin 5 → Poly K :=
  let x := X (0 : Fin 4)
  let y := X (1 : Fin 4)
  let u := X (2 : Fin 4)
  let v := X (3 : Fin 4)
  ![y^3*v, u^4, y^4+v^4, x^2, u^2*v^4 + y^2*u*v^3 + x*y*u^3*v]

theorem sample_shape : Shape (sample K) := by
  have hx : Pure (1,0) (X (0 : Fin 4) : Poly K) := by
    simpa [varWt, wt] using (pure_X (K := K) 0)
  have hy : Pure (1,0) (X (1 : Fin 4) : Poly K) := by
    simpa [varWt, wt] using (pure_X (K := K) 1)
  have hu : Pure (1,1) (X (2 : Fin 4) : Poly K) := by
    simpa [varWt, wt] using (pure_X (K := K) 2)
  have hv : Pure (1,1) (X (3 : Fin 4) : Poly K) := by
    simpa [varWt, wt] using (pure_X (K := K) 3)
  intro i
  fin_cases i
  · exact (hy.pow 3).mul hv
  · exact hu.pow 4
  · exact (hy.pow 4).add (hv.pow 4)
  · exact hx.pow 2
  · exact (((hu.pow 2).mul (hv.pow 4)).add (((hy.pow 2).mul hu).mul (hv.pow 3))).add
      (((hx.mul hy).mul (hu.pow 3)).mul hv)

def entriesIdeal (Y : Fin 5 → Poly K) : Ideal (Poly K) :=
  Ideal.span (Set.range (grad Y))

/-- Passing from an ungraded ideal expression to the homogeneous
components of the required degree and sign. -/
theorem preimage {Y : Fin 5 → Poly K} (hy : Shape Y) {p : Poly K} (hp : Pure octic p)
    (hi : p ∈ entriesIdeal Y) : ∃ v, linearization Y (forms column v) = p := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hi
  let z := fun i => cut (column i) (c i)
  have hz : Shape z := fun i => pure_cut _ _
  refine ⟨entries column z, ?_⟩
  rw [forms_entries column z hz]
  change ∑ j, grad Y j * z j = p
  have he := congrArg (cut octic (K := K)) hc
  rw [hp.cut_eq, map_sum] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i _
  rw [mul_comm (c i), (hy.grad_weight i).cut_mul, sub_sub_cancel]

theorem monomial_form (a : Exp) :
    (monomial a 1 : Poly K) = X 0^a 0 * X 1^a 1 * X 2^a 2 * X 3^a 3 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_pow]
  simp [Fin.prod_univ_succ, mul_assoc]

variable [CharZero K]

theorem sample_contains (a : Oct) : monomial a.val 1 ∈ entriesIdeal (sample K) := by
  let I := entriesIdeal (sample K)
  let q := Ideal.Quotient.mk I
  have h (i : Fin 5) : q (grad (sample K) i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have hu : IsUnit (q (-2)) := by
    have ht := (isUnit_iff_ne_zero.mpr (show (-2 : K) ≠ 0 by norm_num)).map
      (q.comp MvPolynomial.C)
    rw [RingHom.comp_apply, map_neg, map_ofNat] at ht
    exact ht
  have h₀ := h 0
  change q ((-2) * sample K 0) = 0 at h₀
  rw [map_mul, hu.mul_right_eq_zero] at h₀
  have h₁ := h 2
  have h₂ := h 1
  have h₃ := h 4
  have h₄ := h 3
  simp only [grad, sample, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_add, map_mul, map_pow] at h₀ h₁ h₂ h₃ h₄
  have ht := congrArg Prod.fst a.property
  have hp := congrArg (fun g : Grade => g.2.val) a.property
  change (a.val 0 : ℤ) + a.val 1 + a.val 2 + a.val 3 = 8 at ht
  change ((a.val 2 : ZMod 2) + a.val 3).val = 0 at hp
  rw [← Nat.cast_add, ZMod.val_natCast] at hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [monomial_form]
  change q _ = 0
  simp only [map_mul, map_pow]
  exact reduction h₃ h₀ h₁ h₂ h₄ (a.val 0) (a.val 1) (a.val 2) (a.val 3) (by omega) hp

theorem octic_mem {p : Poly K} (h : Pure octic p) : p ∈ entriesIdeal (sample K) := by
  rw [p.as_sum]
  apply Ideal.sum_mem
  intro a ha
  have hi := sample_contains (K := K) ⟨a, h.of_mem ha⟩
  have he := Ideal.mul_mem_left _ (MvPolynomial.C (p.coeff a)) hi
  rwa [C_mul_monomial, mul_one] at he

/-- The 85-by-104 differential is onto at the explicit rational sample. -/
theorem onto : Function.Surjective (tangent (sample K)) := by
  intro v
  have h := pure_assemble (g := octic) v
  obtain ⟨w, hw⟩ := preimage sample_shape h (octic_mem h)
  refine ⟨w, ?_⟩
  change coefficients octic (linearization (sample K) (forms column w)) = v
  rw [hw]
  exact funext (coeff_assemble v)

end
end DoubleOctic.Sample

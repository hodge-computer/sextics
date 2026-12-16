import HodgeComputer.Constructions.StrictCertificate.CoeffMap
import Mathlib.RingTheory.Algebraic.Integral

/-!
# A rational homogeneous multiple of the denominator

Start with an arbitrary nonzero rational multiple obtained by
algebraicity. Its last nonzero directional derivative is still divisible
by the original denominator. Extract the part corresponding to one
nonzero homogeneous component of the multiplier.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.Multiple

open MvPolynomial StrictCertificate.CoeffMap StrictCertificate.Division StrictCertificate.DirectionalOrder StrictCertificate.Axis

variable (K : Type*) [Field K] [Algebra ℚ K]

theorem axis_extend (x : P ℚ) :
    extend K (axis ℚ x) = axis K (extend K x) := by
  rw [StrictCertificate.Axis.apply, StrictCertificate.Axis.apply, extend, map_add, pderiv_map, pderiv_map]

theorem iter_extend (x : P ℚ) (n : ℕ) :
    extend K ((axis ℚ)^[n] x) = (axis K)^[n] (extend K x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', axis_extend, ih, Function.iterate_succ_apply']

theorem part_extend (x : P ℚ) (n : ℕ) :
    extend K (homogeneousComponent n x) = homogeneousComponent n (extend K x) := by
  classical
  ext a
  simp only [extend, coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

variable {K} {D : P K} {j : ℕ}

theorem fixed_multiple [Algebra.IsAlgebraic ℚ K] (hd : Fixed (axis K) D) :
    ∃ (p : P ℚ) (q : P K), Fixed (axis ℚ) p ∧ extend K p = D*q := by
  obtain ⟨p, hp, q, hq⟩ := MvPolynomial.exists_dvd_map_of_isAlgebraic (R := ℚ) hd.ne
  obtain ⟨n, hn⟩ := (finite ℚ).exists_degree hp
  refine ⟨(axis ℚ)^[n] p, (axis K)^[n] q, ⟨hn.top, hn.bound.top⟩, ?_⟩
  rw [iter_extend, show extend K p = D*q from hq, iter_mul_of_left hd.zero]

theorem homogeneous_multiple [Algebra.IsAlgebraic ℚ K] (hd : Fixed (axis K) D)
    (hD : D.IsHomogeneous j) :
    ∃ (s : ℕ) (E : P ℚ) (H : P K), Fixed (axis ℚ) E ∧ E.IsHomogeneous (j+s) ∧
      H.IsHomogeneous s ∧ extend K E = D*H := by
  obtain ⟨p, q, hp, he⟩ := fixed_multiple hd
  have hn : extend K p ≠ 0 := (map_ne_zero_iff _ (injective K)).mpr hp.ne
  rw [he] at hn
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero (right_ne_zero_of_mul hn)
  let s := a.degree
  let H := homogeneousComponent s q
  let E := homogeneousComponent (j+s) p
  have hh : H ≠ 0 := by
    intro h
    have hv := congrArg (fun r : P K => r.coeff a) h
    exact ha (by simpa [H, s, coeff_homogeneousComponent] using hv)
  have hEq : extend K E = D*H := by
    unfold E H
    rw [part_extend, he, ResidueCalculus.component_mul_homogeneous hD]
  have hE : E ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hEq
    exact (mul_ne_zero hd.ne hh) hEq.symm
  exact ⟨s, E, H, ⟨hE, component (n := 1) hp.zero _⟩,
    homogeneousComponent_isHomogeneous _ _, homogeneousComponent_isHomogeneous _ _, hEq⟩

end StrictCertificate.Multiple
end

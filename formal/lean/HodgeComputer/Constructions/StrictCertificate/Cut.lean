import HodgeComputer.Constructions.StrictCertificate.Axis
import HodgeTestbed.Algebra
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Taking remainders and keeping homogeneous data

First make the denominator constant in the direction (1,1,0,0,0,0),
then reduce all six numerators modulo the sextic. Extracting one
nonzero homogeneous part preserves the resulting congruences.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.Cut

open MvPolynomial StrictCertificate.DirectionalOrder StrictCertificate.Division StrictCertificate.Axis ResidueCalculus

variable {k : Type*} [Field k] {F D E R N : P k} {m n : ℕ}

theorem factor_component (hF : F.IsHomogeneous 6) (h : F ∣ R) (j : ℕ) :
    F ∣ homogeneousComponent j R := by
  obtain ⟨Q, rfl⟩ := h
  by_cases hj : j < 6
  · have ho : HasOrder 6 (F*Q) :=
      (isHomogeneous_hasOrder hF).mul (hasOrder_zero_degree Q)
    rw [ho.component_eq_zero hj]
    exact dvd_zero _
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
  rw [component_mul_homogeneous hF]
  exact dvd_mul_right _ _

theorem congruent (hF : F.IsHomogeneous 6) (hD : D.IsHomogeneous m)
    (hN : N.IsHomogeneous (m+1)) (h : F ∣ D*R - E*N) (j : ℕ) :
    F ∣ D*homogeneousComponent (j+1) R - homogeneousComponent j E*N := by
  have h' := factor_component hF h (m+(j+1))
  rw [map_sub, component_mul_homogeneous hD, mul_comm E, show m+(j+1) = m+1+j by omega,
    component_mul_homogeneous hN, mul_comm N] at h'
  exact h'

variable [CharZero k]

theorem cut (hF : F.IsHomogeneous 6) (hdeg : Degree (axis k) F 6)
    (hD : D.IsHomogeneous m) (hd : D ≠ 0) (hp : IsRelPrime F D)
    {N : I → P k} (hN : ∀ i, (N i).IsHomogeneous (m+1)) :
    ∃ (j : ℕ) (E : P k) (R : I → P k), Fixed (axis k) E ∧ E.IsHomogeneous j ∧
      ∀ i, (R i).IsHomogeneous (j+1) ∧ Bound (axis k) (R i) 5 ∧ F ∣ D*R i - E*N i := by
  obtain ⟨u, v, hv⟩ := eliminate (finite k) (parameter k) hp hd
  obtain ⟨a, r, ha, hr⟩ := simultaneous (finite k) (parameter k) hdeg (by decide)
    (fun i => v*N i)
  let e := a*(u*F+v*D)
  have he : Fixed (axis k) e := ha.mul hv
  obtain ⟨j, hj⟩ := fixed_component he
  refine ⟨j, _, fun i => homogeneousComponent (j+1) (r i), hj,
    homogeneousComponent_isHomogeneous _ _, fun i => ⟨homogeneousComponent_isHomogeneous _ _,
      component (n := 6) (hr i).1 _, congruent hF hD (hN i) ?_ j⟩⟩
  obtain ⟨b, hb⟩ := (hr i).2
  refine ⟨D*b-a*u*N i, ?_⟩
  unfold e
  linear_combination D * hb

end StrictCertificate.Cut
end

import Proposal.MovingPencil

/-! Nonvanishing of the quadratic leading coefficients follows from the
vertical Jacobian and the nonzero cubic coefficient. -/

noncomputable section
namespace CycleJet.Pencil

variable {K : Type} [Field K] [CharZero K] (w : Pencil K)
variable {D R : Derivation ℤ K K}

private theorem first_leading (hd : w.Vertical D) (ht : D w.t ≠ 0)
    (hb : w.b ≠ 0) : w.A ≠ 0 := by
  intro h
  have hz := congrArg D h
  simp only [A, map_add, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    hd.a, hd.b, hd.d, smul_eq_mul, nsmul_eq_mul] at hz
  have hcrit : w.d + 3*w.b*w.t^2 = 0 := by
    apply (mul_eq_zero.mp (show (w.d + 3*w.b*w.t^2) * D w.t = 0 from ?_)).resolve_right ht
    linear_combination hz
  have hc := congrArg D hcrit
  simp only [map_add, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    hd.b, hd.d, dnum, smul_eq_mul, nsmul_eq_mul] at hc
  apply (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (6 : K) ≠ 0) hb) w.ht) ht)
  linear_combination hc

private theorem constant_second (hd : w.Vertical D) (he : w.E = 0) : D w.Z = 0 := by
  by_cases h : w.Z = 0
  · rw [h, map_zero]
  have hq := congrArg D he
  simp only [E, s₄, D₄, map_add, map_sub, map_zero, Derivation.leibniz,
    Derivation.leibniz_pow, dnum, hd.b, hd.d, hd.e, hd.h, hd.r, smul_eq_mul,
    nsmul_eq_mul] at hq
  apply (mul_eq_zero.mp (show (2*w.Z) * D w.Z = 0 from ?_)).resolve_left
    (mul_ne_zero two_ne_zero h)
  linear_combination hq

theorem nonzero (hd : w.Vertical D) (hr : w.Vertical R)
    (hj : jac D R w.x w.y = 1) (hb : w.b ≠ 0) : w.A ≠ 0 ∧ w.E ≠ 0 := by
  have h₁ : jac D R w.j w.t ≠ 0 := by
    intro h
    rw [w.jac1 hd hr, h, mul_zero] at hj
    exact zero_ne_one hj
  have ha : w.A ≠ 0 := by
    by_cases ht : D w.t = 0
    · have hrt : R w.t ≠ 0 := by
        intro h
        exact h₁ (by rw [jac, ht, h, mul_zero, mul_zero, sub_self])
      exact w.first_leading hr hrt hb
    · exact w.first_leading hd ht hb
  refine ⟨ha, ?_⟩
  intro he
  have hz : jac D R w.Z w.t = 0 := by
    rw [jac, w.constant_second hd he, w.constant_second hr he, zero_mul, zero_mul, sub_self]
  exact (mul_ne_zero (mul_ne_zero two_ne_zero ha) h₁) (by rw [w.jac2 hd hr, hz, mul_zero])

end CycleJet.Pencil
end

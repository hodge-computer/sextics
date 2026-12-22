import Proposal.RootFrame
import Mathlib.Algebra.MvPolynomial.Division

/-!
The coefficient of the radial field initially has an extra factor g downstairs.
Use the directional equation to cancel it without expanding the plane tables.

Prepared with OpenAI ChatGPT assistance.
-/
noncomputable section
namespace Reflection408
open HodgeComputer MvPolynomial HodgeSubmission

private theorem cancel_weight (W : Poly) (h : Homogeneous (g*W) 414) :
    ∃ V : Poly, Homogeneous V 408 ∧ g*W = g*V := by
  refine ⟨homogeneousComponent 408 W,
    Homogeneous.of_isHomogeneous (homogeneousComponent_mem 408 W), ?_⟩
  have hc : homogeneousComponent 414 (g*W) = g*homogeneousComponent 408 W := by
    clear h
    induction W using MvPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
    | monomial u c =>
      have hm := isHomogeneous_monomial (d := u) c rfl
      have h6 : g.IsHomogeneous 6 := hg.isHomogeneous (by decide)
      rw [homogeneousComponent_of_mem (h6.mul hm), homogeneousComponent_of_mem hm]
      split_ifs <;> first | rfl | omega | exact (mul_zero _).symm
  exact (homogeneousComponent_eq_self (h.isHomogeneous (by decide))).symm.trans hc

private def radial : Poly := 18 * X 0^3 * X 1 * X 3 * X 4 + 36*g

private theorem regular : IsRelPrime g radial := by
  have hx (i : Fin 6) (hi : i ≠ 5) : IsRelPrime g (X i) := by
    apply IsRelPrime.symm
    apply (prime_X (i := i) (R := ℂ)).irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have ht := map_dvd (eval (fun j : Fin 6 => if j = 5 then (1 : ℂ) else 0)) h
    simp [g, hi] at ht
  have hu : IsUnit (18 : Poly) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (18 : ℂ) ≠ 0)).map (C : ℂ →+* Poly)
  exact ((((hu.isRelPrime_right.mul_right (hx 0 (by decide)).pow_right).mul_right
    (hx 1 (by decide))).mul_right (hx 3 (by decide))).mul_right (hx 4 (by decide))).add_mul_right_right 36

private theorem radial_eq : φ radial = 6 * E (φ F) := by
  rw [E_map]
  simp [radial, g, F, map_ofNat, pderiv_X, Derivation.leibniz]
  ring

theorem cancel (D M J B T : Poly) (hd : φ D ≠ 0) (hm : Homogeneous M 414)
    (h : φ M / (φ g * φ D) * E (φ F) + φ J / φ D * Y (φ F) +
      φ B / φ D * P (φ F) + φ T / φ D * Q (φ F) - φ F * (φ T / φ D) = φ A) :
    ∃ V : Poly, Homogeneous V 408 ∧ φ M / (φ g * φ D) = φ V / φ D := by
  have hn : φ g ≠ 0 := by
    rw [← neg_ne_zero, ← root_eq]
    exact pow_ne_zero _ root_ne
  have hdiv : g ∣ M * radial := by
    refine ⟨6*A*D + 6*F*T - 6*J*pderiv 1 F -
      B*(2*X 3*pderiv 3 F+4*X 4*pderiv 4 F) -
      T*(3*X 2*pderiv 2 F+2*X 3*pderiv 3 F+X 4*pderiv 4 F), inj ?_⟩
    rw [map_mul, radial_eq]
    simp only [map_mul, map_add, map_sub, map_ofNat]
    rw [Y_map, P_map, Q_map] at h
    field_simp at h
    linear_combination h/6
  obtain ⟨W, hw⟩ := regular.dvd_of_dvd_mul_right hdiv
  rw [hw] at hm ⊢
  obtain ⟨V,hv,he⟩ := cancel_weight W hm
  exact ⟨V,hv,by rw [he, map_mul]; field_simp⟩

end Reflection408

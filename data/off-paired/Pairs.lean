import Proposal.Sheets

/-!
# The incidence of unordered pairs

The sum of the reciprocals of two different roots is a function of
the pair parameter j. Differentiate this identity in the independent
coordinate a twice to recover the sum of the two sheet densities.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Sheets

open Plane

variable {K : Type} [Field K] [CharZero K] {y a q Q p R S k j : K}

theorem sum_identity (hR : Root a q Q p R) (hS : Root a q Q p S) (hp : p ≠ 0)
    (hne : R ≠ S) (hj : j = R*S/p^3 - p^3/(R*S)) :
    p^3*j*(1/R + 1/S) = -Q/2 := by
  have hr := hR.ne hp
  have hs := hS.ne hp
  unfold Root at hR hS
  rw [hj]
  field_simp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination 2*S^2*hR - 2*R^2*hS

theorem on_plane (hR : Root a q Q p R) (hS : Root a q Q p S) (hp : p ≠ 0)
    (hQ : Q ≠ 0) (hne : R ≠ S) :
    ∃ k j, j^2 = k^2-4 ∧ j ≠ 0 ∧ curve a q Q p k j = 0 ∧ p^3*(1/R+1/S) = -Q/(2*j) := by
  let k := R*S/p^3 + p^3/(R*S)
  let j := R*S/p^3 - p^3/(R*S)
  have hr := hR.ne hp
  have hs := hS.ne hp
  have he := sum_identity hR hS hp hne (j := j) rfl
  have hj : j ≠ 0 := by
    intro hz
    rw [hz,mul_zero,zero_mul] at he
    exact div_ne_zero (neg_ne_zero.mpr hQ) two_ne_zero he.symm
  refine ⟨k,j,?_,hj,?_,?_⟩
  · unfold j k; field_simp; ring
  · have hd : base a q Q p = -R^2-Q/2*R-p^6/R^2 := by
      unfold Root at hR
      field_simp
      linear_combination 2*hR
    have hq : Q = -2*p^3*j*(1/R+1/S) := by linear_combination 2*he
    rw [curve,hd,H,hq]
    field_simp
    unfold j k
    field_simp
    ring
  · field_simp at he ⊢
    linear_combination he

section Differentiation

variable (c : Chart K ![y,a,q,Q,p]) (h : j^2 = k^2-4) (hj : j ≠ 0)
  (hc : curve a q Q p k j = 0)

include c h hj hc

theorem dk : c.D 1 k = -base₁ a Q p / normal Q p k j := by
  apply (eq_div_iff (normal_ne c h hj hc)).mpr
  linear_combination da c h hj hc

theorem first :
    c.D 1 (-Q/(2*j)) = base₁ a Q p * (-Q*T k j/(2*normal Q p k j)) := by
  have hn := normal_ne c h hj hc
  simp [Derivation.leibniz_div,Derivation.leibniz,c.d₃,dj _ h hj,dk c h hj hc,dnum _ 2]
  unfold T
  field_simp

theorem second :
    c.D 1 (-Q*T k j/(2*normal Q p k j)) = base₁ a Q p * (source Q p k j/2) := by
  have hn := normal_ne c h hj hc
  have hd : c.D 1 (normal Q p k j) = H'' k j*Q^2*c.D 1 k := by
    simp [normal,Derivation.leibniz,Derivation.leibniz_pow,c.d₃,c.d₄,dH' _ h hj]
    ring
  simp only [Derivation.leibniz_div,Derivation.leibniz,smul_eq_mul,map_neg,
    c.d₃,dnum _ 2,dT _ h hj,hd,dk c h hj hc,source]
  norm_num
  field_simp
  ring

end Differentiation
theorem pair_density (c : Chart K ![y,a,q,Q,p]) (hR : Root a q Q p R) (hS : Root a q Q p S)
    (h : j^2 = k^2-4) (hj : j ≠ 0) (hc : curve a q Q p k j = 0)
    (he : p^3*(1/R+1/S) = -Q/(2*j)) :
    p^3*(density Q p R + density Q p S) = source Q p k j/2 := by
  have hp : c.D 1 (p^3) = 0 := by simp [Derivation.leibniz_pow,c.d₄]
  have h₁ : p^3*(1/slope Q p R + 1/slope Q p S) = -Q*T k j/(2*normal Q p k j) := by
    have hh := congrArg (c.D 1) he
    rw [Derivation.leibniz,map_add,hp,smul_zero,add_zero,smul_eq_mul,reciprocal c hR,
      reciprocal c hS,first c h hj hc] at hh
    apply mul_left_cancel₀ (dbase_ne c)
    linear_combination hh
  have h₂ := congrArg (c.D 1) h₁
  rw [Derivation.leibniz,map_add,hp,smul_zero,add_zero,smul_eq_mul,inverse_slope c hR,
    inverse_slope c hS,second c h hj hc] at h₂
  apply mul_left_cancel₀ (dbase_ne c)
  linear_combination h₂

theorem pair (c : Chart K ![y,a,q,Q,p]) {i : K} (hi : i^2 = -1)
    (hR : Root a q Q p R) (hS : Root a q Q p S) (hne : R ≠ S) :
    Diverges c.D (a^3*p^3/(y*q)*(density Q p R + density Q p S)) := by
  obtain ⟨k,j,h,hj,hc,he⟩ := on_plane hR hS (c.ne 4) (c.ne 3) hne
  have hd := pair_density c hR hS h hj hc he
  have ht := (Plane.solve c hi h hj hc).rat (1/2)
  push_cast at ht
  convert ht using 1
  rw [show a^3*p^3/(y*q) = a^3/(y*q) * p^3 by ring, mul_assoc,hd]
  ring


end OffPaired.Sheets

import Proposal.Plane

/-!
# Completing the square and changing transverse coordinates

Translate p by mQ in the plane equation and replace Q by U = p−mQ
at fixed k. The two consecutive Jacobians multiply to W / normal.
The relative velocity W is the square root on the quartic.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Plane

open Quartic

variable {K : Type} [Field K]

def velocity (a q Q p k j m : K) := alongQ a q Q p j + m*alongP a Q p k

variable [CharZero K] {y a q Q p k j m W U : K}

theorem translate (hb : k*m^3 = q+1/q) (hU : U = p-m*Q)
    (hW : W = velocity a q Q p k j m) :
    curve a q Q p k j = constant (1+a^6) (a^3/2) k U + middle (a^3/2) (a^2/3) k m U*Q +
      leading (a^2/3) (H j) k m U*Q^2 ∧
    W = middle (a^3/2) (a^2/3) k m U + 2*leading (a^2/3) (H j) k m U*Q := by
  unfold curve base
  rw [hW,velocity,alongQ,alongP,hU,← hb]
  unfold constant middle leading
  constructor <;> ring

theorem square (hb : k*m^3 = q+1/q) (hU : U = p-m*Q)
    (hW : W = velocity a q Q p k j m) (hc : curve a q Q p k j = 0) :
    W^2 = t₀ (1+a^6) (a^3/2) (a^2/3) (H j) k m U := by
  obtain ⟨he,hw⟩ := translate hb hU hW
  rw [he] at hc
  rw [hw,t₀]
  linear_combination 4*leading (a^2/3) (H j) k m U*hc

theorem new_derivative (c : Chart K ![y,a,q,Q,k])
    (h : j^2 = k^2-4) (hj : j ≠ 0) (hc : curve a q Q p k j = 0)
    (hb : k*m^3 = q+1/q) (hp : alongP a Q p k ≠ 0) :
    c.D 3 (p-m*Q) = -velocity a q Q p k j m / alongP a Q p k := by
  have he := equation (c.D 3) h hj hc
  simp [c.d₁,c.d₂,c.d₃,c.d₄,Derivation.leibniz_inv] at he
  have hm := (parameters c hb h hj (H := H j) rfl).2.2.1 3 (by decide) (by decide)
  rw [map_sub,Derivation.leibniz,hm,smul_zero,add_zero,c.d₃,ite_eq_left rfl,smul_eq_mul,mul_one]
  apply (eq_div_iff hp).mpr
  unfold velocity
  linear_combination he

theorem jacobian (c : Chart K ![y,a,q,Q,p])
    (h : j^2 = k^2-4) (hj : j ≠ 0) (hc : curve a q Q p k j = 0)
    (hb : k*m^3 = q+1/q) (hW : W = velocity a q Q p k j m) (hw : W ≠ 0)
    {z : K} (hz : ∀ v : Chart K ![y,a,q,p-m*Q,k], Diverges v.D z) :
    Diverges c.D (W/normal Q p k j * z) := by
  have hn := normal_ne c h hj hc
  have hp := alongP_ne c h hj hc
  rw [show W/normal Q p k j * z = (-alongP a Q p k / normal Q p k j) *
    (-W/alongP a Q p k*z) by field_simp]
  refine c.replace (z := ![y,a,q,Q,k]) 4 (dP c h hj hc)
    (div_ne_zero (neg_ne_zero.mpr hp) hn)
    (by intro r hr; fin_cases r <;> first | rfl | exact (hr rfl).elim) ?_
  intro c'
  have hd := new_derivative c' h hj hc hb hp
  rw [← hW] at hd
  exact c'.replace (z := ![y,a,q,p-m*Q,k]) 3 hd (div_ne_zero (neg_ne_zero.mpr hw) hp)
    (by intro r hr; fin_cases r <;> first | rfl | exact (hr rfl).elim) hz

theorem on_curve (c : Chart K ![y,a,q,Q,p]) {i : K} (hi : i^2 = -1)
    (h : j^2 = k^2-4) (hj : j ≠ 0) (hc : curve a q Q p k j = 0)
    (hb : k*m^3 = q+1/q) (hW : W = velocity a q Q p k j m) (hw : W ≠ 0) :
    Diverges c.D (W/normal Q p k j * (a^3*k/(y*q*j^3) *
      (middle (a^3/2) (a^2/3) k m (p-m*Q) / W^3))) :=
  jacobian c h hj hc hb hW hw (fun v => Quartic.solution v hi hb h hj rfl hw
    (square hb rfl hW hc))

end OffPaired.Plane


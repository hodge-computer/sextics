import Proposal.Completion

/-!
# Changing the transverse derivative

Along the plane cubic put L = ∂Q + m ∂p. The residue obtained with
k as normal differs from the one obtained using L by
divergence of a multiple of L. In particular the derivative of m
in the second component of this vector field must be retained.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Plane

open Quartic

variable {K : Type} [Field K] [CharZero K] {y a q Q p k j m W : K}

/-- Logarithmic derivative of the moving cube root along a q-fiber. -/
theorem cube_derivative (d : Diff K) (hk : k ≠ 0) (hm : m ≠ 0) (dq : d q = 0)
    (hb : k*m^3 = q+1/q) : d m = -m/(3*k)*d k := by
  have he := congrArg d hb
  simp [Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_inv,dq] at he
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 2 hm)
  linear_combination he

def flow (c : Chart K ![y,a,q,Q,p]) (m : K) : Diff K := c.D 3 + m • c.D 4

omit [CharZero K] in
theorem flow_apply (c : Chart K ![y,a,q,Q,p]) (m z : K) :
    flow c m z = c.D 3 z + m*c.D 4 z := rfl

omit [CharZero K] in
theorem divergence (c : Chart K ![y,a,q,Q,p]) (m z : K) :
    Diverges c.D (a^3/(y*q)*(flow c m z + c.D 4 m*z)) := by
  have h₁ : c.D 3 (a^3/(y*q)) = 0 := by
    simp [Derivation.leibniz,Derivation.leibniz_div,Derivation.leibniz_pow,c.d₀,c.d₁,c.d₂]
  have h₂ : c.D 4 (a^3/(y*q)) = 0 := by
    simp [Derivation.leibniz,Derivation.leibniz_div,Derivation.leibniz_pow,c.d₀,c.d₁,c.d₂]
  have h := (Diverges.term _ h₁ z).add (Diverges.term _ h₂ (m*z))
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h
  convert h using 1
  rw [flow_apply]
  ring

omit [CharZero K] in
theorem correction (d : Diff K) {t t' n n' α e g r : K}
    (hn : n ≠ 0) (hw : W ≠ 0)
    (dq : d Q = 1) (dt : d t = t'*(-W/n))
    (dn : d n = α + n'*(-W/n))
    (dw : d W = 2*r + α*(-W/n) + e*W)
    (hg : W = g + 2*r*Q) :
    (Q*t'*n - Q*t*n') / n^3 + (d (Q*t/(n*W)) + e*(Q*t/(n*W))) =
      W/n * (t*(g/W^3)) := by
  rw [Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz,
    dq,dt,dn,dw]
  simp only [smul_eq_mul]
  field_simp
  linear_combination n^2*t*hg

theorem dnormal (d : Diff K) (h : j^2 = k^2-4) (hj : j ≠ 0)
    (hq : d Q = 1) (hp : d p = m) :
    d (normal Q p k j) = 2*H' k j*Q - 3*m*p^2 + H'' k j*Q^2*d k := by
  simp [normal,Derivation.leibniz,Derivation.leibniz_pow,dH' d h hj,hq,hp]
  ring

theorem dvelocity (d : Diff K) (h : j^2 = k^2-4) (hj : j ≠ 0)
    (hb : k*m^3 = q+1/q) (ha : d a = 0) (hq : d q = 0)
    (hQ : d Q = 1) (hp : d p = m) :
    d (velocity a q Q p k j m) =
      2*leading (a^2/3) (H j) k m (p-m*Q) + (2*H' k j*Q - 3*m*p^2)*d k +
      d m*alongP a Q p k := by
  simp [velocity,alongQ,alongP,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,Derivation.leibniz_inv,dnum _ 2,dnum _ 3,
    dH d h hj,ha,hq,hQ,hp]
  unfold leading
  rw [one_div] at hb
  rw [← hb]
  ring

theorem along_flow (c : Chart K ![y,a,q,Q,p])
    (h : j^2 = k^2-4) (hj : j ≠ 0) (hc : curve a q Q p k j = 0)
    (hb : k*m^3 = q+1/q) (hW : W = velocity a q Q p k j m) (hw : W ≠ 0) :
    ∃ z, source Q p k j + (flow c m z + c.D 4 m*z) =
      W/normal Q p k j * (T k j * (middle (a^3/2) (a^2/3) k m (p-m*Q)/W^3)) := by
  have hk := k_ne c h hj hc
  have hn := normal_ne c h hj hc
  have hm : m ≠ 0 := by
    have hu : q+1/q ≠ 0 := c.diff_ne 2 (db_ne _ (c.self 2))
    rw [← hb] at hu
    intro e; simp [e] at hu
  let L := flow c m
  have ha : L a = 0 := by simp [L,flow_apply,c.d₁]
  have hq : L q = 0 := by simp [L,flow_apply,c.d₂]
  have hQ : L Q = 1 := by simp [L,flow_apply,c.d₃]
  have hp : L p = m := by simp [L,flow_apply,c.d₄]
  have dk : L k = -W/normal Q p k j := by
    rw [hW,velocity,show L k = _ from flow_apply c m k,dQ c h hj hc,dP c h hj hc]
    ring
  have dm : L m*alongP a Q p k = c.D 4 m*W := by
    rw [cube_derivative L hk hm hq hb,cube_derivative (c.D 4) hk hm
      (show c.D 4 q = 0 from c.other (by decide : (2 : Fin 5) ≠ 4)) hb,dk,dP c h hj hc]
    ring
  have dw : L W = 2*leading (a^2/3) (H j) k m (p-m*Q) +
      (2*H' k j*Q - 3*m*p^2)*(-W/normal Q p k j) + c.D 4 m*W := by
    conv => lhs; rw [hW,dvelocity L h hj hb ha hq hQ hp]
    rw [dm,dk]
  have dt := dT L h hj
  have dn := dnormal L h hj hQ hp
  rw [dk] at dt dn
  exact ⟨_,correction L hn hw hQ dt dn dw (translate hb rfl hW).2⟩

theorem with_root (c : Chart K ![y,a,q,Q,p]) {i : K} (hi : i^2 = -1)
    (h : j^2 = k^2-4) (hj : j ≠ 0) (hc : curve a q Q p k j = 0)
    (hb : k*m^3 = q+1/q) (hw : velocity a q Q p k j m ≠ 0) :
    Diverges c.D (a^3/(y*q)*source Q p k j) := by
  obtain ⟨z,hz⟩ := along_flow c h hj hc hb rfl hw
  have h₁ := on_curve c hi h hj hc hb rfl hw
  have h₂ := divergence c m z
  convert h₁.sub h₂ using 1
  rw [← eq_sub_iff_add_eq] at hz
  rw [hz,T]
  ring


end OffPaired.Plane

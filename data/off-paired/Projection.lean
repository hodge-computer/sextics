import Proposal.Taylor

/-!
# Nondegeneracy and exactness on the quartic chart

The covariant has nonzero derivative. Specialize a and U to zero over
their common constants, using injectivity from the coordinate
derivations. Differentiating the resulting expression in q rules
out vanishing, even on a finite cover.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired

variable {K : Type} [Field K] [CharZero K]

theorem db_ne (d : Diff K) {q : K} (h : d q = 1) : d (q+1/q) ≠ 0 := by
  have hq : q ≠ 0 := by intro e; simp [e] at h
  have hn : q^2 ≠ 1 := by
    intro e
    have he := congrArg d e
    rw [sq,Derivation.leibniz,h,smul_eq_mul,mul_one,← two_mul,Derivation.map_one_eq_zero] at he
    exact mul_ne_zero two_ne_zero hq he
  rw [map_add,h,one_div,Derivation.leibniz_inv,h,smul_eq_mul]
  field_simp
  rw [← sub_eq_add_neg]
  exact div_ne_zero (sub_ne_zero.mpr hn) (pow_ne_zero _ hq)

omit [CharZero K] in
theorem Diverges.term {D : Directions K} (r : Fin 5) {v : K} (hv : D r v = 0) (z : K) :
    Diverges D (v * D r z) := by
  have h := Diverges.single D r (v*z)
  rwa [Derivation.leibniz,hv,smul_zero,add_zero,smul_eq_mul] at h

namespace Quartic

open MvPolynomial

variable {y a q U k m H j W i : K}

theorem constant_term (d : Diff K) (hk : k ≠ 0) (hm : m ≠ 0)
    (dk : d k = 0) (dH : d H = 0) (dm : d m ≠ 0) :
    -(12*k*m^2)^3 - 512*k*H^3 ≠ 0 := by
  intro he
  have h := congrArg d he
  simp [Derivation.leibniz,Derivation.leibniz_pow,dk,dH,dnum _ 12,dnum _ 512] at h
  grind

theorem numerator_ne (c : Chart K ![y,a,q,U,k])
    (hH : ∀ l, l ≠ 4 → c.D l H = 0) (hm : ∀ l, l ≠ 4 → l ≠ 2 → c.D l m = 0)
    (hm' : m ≠ 0) (dm : c.D 2 m ≠ 0) :
    numerator (1+a^6) (a^3/2) (a^2/3) H k m U ≠ 0 := by
  let d : Fin 2 → Diff K := ![c.D 1,c.D 3]
  let L := AmbientCurve.constants d
  have h : ∀ l r : Fin 2, d l (![a,U] r) = if r=l then 1 else 0 := by
    intro l r
    fin_cases l <;> fin_cases r
    · exact c.self 1
    · exact c.other (show (3 : Fin 5) ≠ 1 by decide)
    · exact c.other (show (1 : Fin 5) ≠ 3 by decide)
    · exact c.self 3
  have hi := constant_eval_injective d _ h
  have h₁ : H ∈ L := by
    intro l; fin_cases l
    · exact hH 1 (by decide)
    · exact hH 3 (by decide)
  have h₂ : k ∈ L := by
    intro l; fin_cases l
    · exact c.other (show (4 : Fin 5) ≠ 1 by decide)
    · exact c.other (show (4 : Fin 5) ≠ 3 by decide)
  have h₃ : m ∈ L := by
    intro l; fin_cases l
    · exact hm 1 (by decide) (by decide)
    · exact hm 3 (by decide) (by decide)
  let P : MvPolynomial (Fin 2) L :=
    numerator (1+X 0^6) (X 0^3*C (2⁻¹)) (X 0^2*C (3⁻¹))
      (C ⟨H,h₁⟩) (C ⟨k,h₂⟩) (C ⟨m,h₃⟩) (X 1)
  have he (s t : K) : eval₂Hom L.subtype ![s,t] P =
      numerator (1+s^6) (s^3/2) (s^2/3) H k m t := by
    simp only [P,map_num,map_add,map_one,map_pow,map_mul,eval₂Hom_X',eval₂Hom_C,
      map_inv₀,map_ofNat,div_eq_mul_inv]
    rfl
  intro hn
  have hz : P = 0 := hi ((he a U).trans (hn.trans (map_zero _).symm))
  have h₀ := he 0 0
  rw [hz,map_zero] at h₀
  norm_num [num_zero] at h₀
  exact constant_term (c.D 2) (c.ne 4) hm' (c.other (by decide)) (hH 2 (by decide)) dm h₀.symm

theorem parameters (c : Chart K ![y,a,q,U,k])
    (h : k*m^3 = q+1/q) (hj : j^2 = k^2-4) (hj' : j ≠ 0) (hH : H = 1/(4*j^2)) :
    (∀ l, l ≠ 4 → c.D l j = 0) ∧ (∀ l, l ≠ 4 → c.D l H = 0) ∧
    (∀ l, l ≠ 4 → l ≠ 2 → c.D l m = 0) ∧ m ≠ 0 ∧ c.D 2 m ≠ 0 := by
  have hk : k ≠ 0 := c.ne 4
  have db : c.D 2 (q+1/q) ≠ 0 := db_ne _ (c.self 2)
  rw [← h] at db
  have hm : m ≠ 0 := by intro e; simp [e] at db
  have dj (l : Fin 5) (hl : l ≠ 4) : c.D l j = 0 := by
    have he := congrArg (c.D l) hj
    have dk : c.D l k = 0 := c.other hl.symm
    simp [Derivation.leibniz_pow,dnum _ 4,dk,hj'] at he
    exact he
  refine ⟨dj,?_,?_,hm,?_⟩
  · intro l hl
    rw [hH]
    simp [Derivation.leibniz_inv,Derivation.leibniz,Derivation.leibniz_pow,dj l hl,dnum _ 4]
  · intro l hl hl'
    have he := congrArg (c.D l) h
    have dk : c.D l k = 0 := c.other hl.symm
    have dq : c.D l q = 0 := c.other hl'.symm
    simp [Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_inv,dk,dq,hk,hm] at he
    exact he
  · intro e
    simp [Derivation.leibniz,Derivation.leibniz_pow,c.d₄,e] at db

/-- Exactness after completing the square in Q. -/
theorem solution (c : Chart K ![y,a,q,U,k]) (hi : i^2 = -1)
    (h : k*m^3 = q+1/q) (hj : j^2 = k^2-4) (hj' : j ≠ 0) (hH : H = 1/(4*j^2))
    (hW : W ≠ 0) (hw : W^2 = t₀ (1+a^6) (a^3/2) (a^2/3) H k m U) :
    Diverges c.D (a^3*k/(y*q*j^3) * (middle (a^3/2) (a^2/3) k m U / W^3)) := by
  obtain ⟨dj,dH,dm,hm,hm'⟩ := parameters c h hj hj' hH
  have hn := numerator_ne c dH dm hm hm'
  have hA : c.D 3 (1+a^6) = 0 := by simp [c.d₁,Derivation.leibniz_pow]
  have hD : c.D 3 (a^3/2) = 0 := by
    simp [Derivation.leibniz_div,Derivation.leibniz_pow,c.d₁,dnum _ 2]
  have hE : c.D 3 (a^2/3) = 0 := by
    simp [Derivation.leibniz_div,Derivation.leibniz_pow,c.d₁,dnum _ 3]
  have hk : c.D 3 k = 0 := c.other (by decide : (4 : Fin 5) ≠ 3)
  obtain ⟨ξ,η,z,hη,he,hd,hs⟩ := projected _ _ _ _ _ _ _ (c.D 3) hA hD hE (dH 3 (by decide))
    hk (dm 3 (by decide) (by decide)) (c.self 3) (dj 3 (by decide)) h hW hj' hw hn
  have hx := Weierstrass.source c hi rfl hj hj' hH rfl rfl hη hW he hd
  rw [hs,mul_add] at hx
  have hv : c.D 3 (a^3*k/(y*q*j^3)) = 0 := by
    simp [Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,c.d₀,c.d₁,c.d₂,
      hk,dj 3 (by decide)]
  have ht := hx.sub (Diverges.term _ hv z)
  rwa [add_sub_cancel_right] at ht

end Quartic
end OffPaired

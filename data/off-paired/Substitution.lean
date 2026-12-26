import Proposal.Invariants

/-!
# Pulling the homogeneous solution through the base substitution

The cubic coordinate carries scale y⁴s². The last coordinate is
λ = (sk−2)/(s²−1), which makes sk polynomial in s. This gives the
precise volume factor for the moving map from the quartic.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired

variable {K : Type} [Field K] [CharZero K]

namespace Chart

variable {y a q U k : K} (c : Chart K ![y,a,q,U,k])
omit [CharZero K] in
theorem d₀ (i : Fin 5) : c.D i y = if 0=i then 1 else 0 := c.coord i 0
omit [CharZero K] in
theorem d₁ (i : Fin 5) : c.D i a = if 1=i then 1 else 0 := c.coord i 1
omit [CharZero K] in
theorem d₂ (i : Fin 5) : c.D i q = if 2=i then 1 else 0 := c.coord i 2
omit [CharZero K] in
theorem d₃ (i : Fin 5) : c.D i U = if 3=i then 1 else 0 := c.coord i 3
omit [CharZero K] in
theorem d₄ (i : Fin 5) : c.D i k = if 4=i then 1 else 0 := c.coord i 4

omit [CharZero K] in
/-- Pull back a divergence proved in every chart on the new coordinates. -/
theorem replace {x z : Fin 5 → K} (u : Chart K x) (j : Fin 5) {J b : K}
    (hd : u.D j (z j) = J) (hn : J ≠ 0) (he : ∀ l, l ≠ j → z l = x l)
    (hb : ∀ v : Chart K z, Diverges v.D b) : Diverges u.D (J*b) := by
  have h := hd.trans_ne hn
  rw [← hd]
  exact u.pull_change j h he (hb _)

end Chart

namespace Weierstrass

variable {y a s k b J H i l ξ η I R : K}

/-- On the double cover, hold the new coordinate λ constant. -/
theorem cover (c : Chart K ![y,y*a,s,y^4*(s^2*ξ),l])
    (hi : i^2 = -1) (hk : s*k = l*s^2+(2-l)) (hb : (s^2-1)*b = 4*i*s)
    (hj : J = k^2-4) (hJ : J ≠ 0) (hH : H = 1/(4*J))
    (hI : I = invI (1+a^6) (a^3/2) (a^2/3) H k b)
    (hR : R = invK (1+a^6) (a^3/2) (a^2/3) H k b)
    (hη : η ≠ 0) (he : η^2 = cubic J I R ξ) :
    Diverges c.D (a^3*k/(y^6*s^3*J*η^3) *
      linear J (dotI (a^3/2) (a^2/3) H k b) (dotK (1+a^6) (a^3/2) (a^2/3) H k b) ξ) := by
  let x := ![y,y*a,s,y^4*(s^2*ξ),l]
  let d := fun r : Fin 4 => c.D r.castSucc
  let L := AmbientCurve.constants d
  have hl : l ∈ L := fun r => c.other (Fin.castSucc_ne_last r).symm
  have hi' : i ∈ L := fun _ => d_i _ hi
  have u := Blocks.build (φ := L.subtype) (x := x) (a := a) (s := s) rfl rfl
    (Rep.coeff (⟨l,hl⟩ : L)) (Rep.coeff (⟨i,hi'⟩ : L)) hk hj hb
  have hv : Rep L.subtype x 4 4 0 (s^2*ξ) := Rep.fiber rfl
  obtain ⟨f,hf,df,pf,ef⟩ := (u.equation hJ hH hv).unpack
  obtain ⟨g,hg,dg,pg,eg⟩ := (u.variation hJ hH hv).unpack
  have hy : y ≠ 0 := c.ne 0
  have hs : s ≠ 0 := c.ne 2
  have hY : y^6*s^3*η ≠ 0 := by positivity
  have eq : value L.subtype x f = (y^6*s^3*η)^2 := by
    rw [ef,← hI,← hR,← he]
    change y^12 * _ = _
    ring
  have ha := absorb c L.subtype (fun j z => z.property j) hf df pf hg dg pg hY eq
  change Diverges c.D (value L.subtype x g / _) at ha
  rw [eg] at ha
  convert ha using 1
  change _ = y^12 * _ / _
  field_simp

variable {q U W j : K}

theorem fractional (c : Chart K ![y,a,q,U,k]) (hi : i^2 = -1)
    (hs : s = (q+i)/(q-i)) :
    s ≠ 0 ∧ s^2-1 ≠ 0 ∧ (s^2-1)*(q+1/q) = 4*i*s ∧
      ∀ r, c.D r s = -(s^2-1)/(2*q) * c.D r q := by
  have hq : q ≠ 0 := c.ne 2
  have hi' : i ≠ 0 := by intro h; simp [h] at hi
  have h₁ : q-i ≠ 0 := c.diff_ne 2 (by rw [map_sub,d_i _ hi,c.d₂]; simp)
  have h₂ : q+i ≠ 0 := c.diff_ne 2 (by rw [map_add,d_i _ hi,c.d₂]; simp)
  have hv : s^2-1 = 4*i*q/(q-i)^2 := by
    rw [hs]
    field_simp
    ring
  refine ⟨hs.symm ▸ div_ne_zero h₂ h₁,by
    rw [hv]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hi') hq) (pow_ne_zero _ h₁),?_,?_⟩
  · rw [hv,hs]
    field_simp
    linear_combination hi
  · intro r
    rw [hv,hs,Derivation.leibniz_div,map_add,map_sub,d_i _ hi]
    simp only [smul_eq_mul,add_zero,sub_zero]
    field_simp
    ring

theorem jacobian (c : Chart K ![y,a,q,U,k]) (hi : i^2 = -1)
    (hs : s = (q+i)/(q-i)) (hl : l = (s*k-2)/(s^2-1)) (hd : c.D 3 ξ ≠ 0)
    {z : K} (hz : ∀ v : Chart K ![y,y*a,s,y^4*(s^2*ξ),l], Diverges v.D z) :
    Diverges c.D (-y^5*s^3*c.D 3 ξ/(2*q)*z) := by
  obtain ⟨hs',hv,_,ds⟩ := fractional c hi hs
  have hy : y ≠ 0 := c.ne 0
  have hq : q ≠ 0 := c.ne 2
  have hx : c.D 3 (y^4*(s^2*ξ)) = y^4*s^2*c.D 3 ξ := by
    simp [Derivation.leibniz,Derivation.leibniz_pow,ds,c.d₀,c.d₂,mul_assoc]
  rw [show -y^5*s^3*c.D 3 ξ/(2*q)*z =
      (y^4*s^2*c.D 3 ξ)*(y*(-(s^2-1)/(2*q)*(s/(s^2-1)*z))) by field_simp]
  let X := y^4*(s^2*ξ)
  refine c.replace (z := ![y,a,q,X,k]) 3 hx (by positivity)
    (by intro r hr; fin_cases r <;> first | rfl | exact (hr rfl).elim) ?_
  intro c₁
  refine c₁.replace (z := ![y,y*a,q,X,k]) 1 ?_ hy
    (by intro r hr; fin_cases r <;> first | rfl | exact (hr rfl).elim) ?_
  · change c₁.D 1 (y*a) = y
    simp [Derivation.leibniz,c₁.d₀,c₁.d₁]
  intro c₂
  have h₂ : c₂.D 2 s = -(s^2-1)/(2*q) := by
    rw [(fractional c₂ hi hs).2.2.2,show c₂.D 2 q = 1 from c₂.self 2,mul_one]
  refine c₂.replace (z := ![y,y*a,s,X,k]) 2 h₂ (div_ne_zero (neg_ne_zero.mpr hv) (mul_ne_zero two_ne_zero hq))
    (by intro r hr; fin_cases r <;> first | rfl | exact (hr rfl).elim) ?_
  intro c₃
  refine c₃.replace (z := ![y,y*a,s,X,l]) 4 ?_ (div_ne_zero hs' hv)
    (by intro r hr; fin_cases r <;> first | rfl | exact (hr rfl).elim) hz
  change c₃.D 4 l = _
  rw [hl]
  simp [Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,c₃.d₂,c₃.d₄,dnum _ 2]
  field_simp

/-- The coefficient obtained by the moving quartic-to-cubic map. -/
theorem source (c : Chart K ![y,a,q,U,k]) (hi : i^2 = -1) (hb : b = q+1/q)
    (hj : j^2 = k^2-4) (hJ : j ≠ 0) (hH : H = 1/(4*j^2))
    (hI : I = invI (1+a^6) (a^3/2) (a^2/3) H k b)
    (hR : R = invK (1+a^6) (a^3/2) (a^2/3) H k b)
    (hη : η ≠ 0) (hW : W ≠ 0) (he : η^2 = cubic (j^2) I R ξ)
    (hd : c.D 3 ξ = η/(3*j*W)) :
    Diverges c.D (a^3*k/(y*q*j^3) *
      (linear (j^2) (dotI (a^3/2) (a^2/3) H k b) (dotK (1+a^6) (a^3/2) (a^2/3) H k b) ξ /
        (2*η^2*W))) := by
  let s := (q+i)/(q-i)
  let l := (s*k-2)/(s^2-1)
  obtain ⟨hs,hv,hm,_⟩ := fractional c hi (s := s) rfl
  have hk : s*k = l*s^2+(2-l) := by unfold l; field_simp; ring
  rw [← hb] at hm
  have hn : c.D 3 ξ ≠ 0 := by
    rw [hd]
    exact div_ne_zero hη (mul_ne_zero (mul_ne_zero (by norm_num) hJ) hW)
  have hp := (jacobian c hi (s := s) (l := l) rfl rfl hn
    (fun v => cover v hi hk hm hj (pow_ne_zero _ hJ) hH hI hR hη he)).rat (-3)
  push_cast at hp
  rw [hd] at hp
  have hy : y ≠ 0 := c.ne 0
  have hq : q ≠ 0 := c.ne 2
  convert hp using 1
  field_simp

end Weierstrass
end OffPaired

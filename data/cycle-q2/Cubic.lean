import Proposal.Coordinates
import Proposal.Nonzero
import Proposal.Roots
import Proposal.TracePole

/-! A primitive on the actual moving cubic after descent from the two auxiliary roots. -/
noncomputable section
namespace CycleJet
open ResidueCalculus
variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]

def form (p q z v h x y : K) :=
  cubic (p^6+(z^3)^2) (q^6+(z^3)^2) (1+v^6) (z*(z^3*p*q/2))
    (z*(q^3*v/2)) (z*(p*v/2)) h x y

structure Frame (D : Fin 5 → Derivation ℤ K K) (p q z x y : K) : Prop where
  comm : ∀ i j, Function.Commute (D i) (D j)
  dp : ∀ i, D i p = if i = 0 then 1 else 0
  dq : ∀ i, D i q = if i = 1 then 1 else 0
  dm : ∀ i, D i (z^3) = if i = 2 then 1 else 0
  dx : ∀ i, D i x = if i = 3 then 1 else 0
  dy : ∀ i, D i y = if i = 4 then 1 else 0

theorem cube_const (D : Derivation ℤ K K) (z : K) (hz : D (z^3) = 0) :
    D z = 0 := by
  by_cases h : z = 0
  · rw [h,map_zero]
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, ← mul_assoc] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ h))

set_option maxHeartbeats 1400000 in
theorem split_exact (φ : k →+* K) (e : CycleWeierstrass.Passive →+* k) (hi : Function.Injective e)
    (v h : k) (hv : e (MvPolynomial.X 0) = v) (hh : e (MvPolynomial.X 1) = h)
    (p q z x y : K) (D : Fin 5 → Derivation ℤ K K) (g : Frame D p q z x y)
    (hc : ∀ i c, D i (φ c) = 0)
    (ha : p^6+(z^3)^2 ≠ 0) (hb : q^6+(z^3)^2 ≠ 0)
    (hΔ : delta (p^6+(z^3)^2) (1+(φ v)^6) (z*(p*(φ v)/2)) ≠ 0)
    (r β : K) (hr : 1+(φ v)^6 = -(p^6+(z^3)^2)*r^3-z*(p*(φ v)/2)*r)
    (hβ : D₀ (p^6+(z^3)^2) (z*(p*(φ v)/2)) r = β^2) :
    ∃ V : Fin 5 → K, fieldDivergence D V = p^2*q^2*z^3 / form p q z (φ v) (φ h) x y := by
  have hhoriz (i : Fin 5) (h3 : i = 3 ∨ i = 4) :
      D i p = 0 ∧ D i q = 0 ∧ D i z = 0 := by
    have ht : D i (z^3) = 0 := by rcases h3 with rfl | rfl <;> rw [g.dm] <;> rfl
    refine ⟨?_,?_,cube_const _ _ ht⟩ <;> rcases h3 with rfl | rfl <;> simp [g.dp,g.dq]
  have dy := g.dy 4
  have hy : y ≠ 0 := fun he => one_ne_zero ((show D 4 y = 1 from dy).symm.trans (by rw [he,map_zero]))
  obtain ⟨w,wa,wb,wc,wd,we,wf,wh,wx,wy⟩ := coordinates (p^6+(z^3)^2) (q^6+(z^3)^2)
    (1+(φ v)^6) (z*(z^3*p*q/2)) (z*(q^3*(φ v)/2)) (z*(p*(φ v)/2)) (φ h) r β x y ha hΔ
    hr hβ (D 3) (g.dx 3) (by
      obtain ⟨hp,_,hz⟩ := hhoriz 3 (Or.inl rfl)
      simp [Derivation.leibniz_pow,hp,hz]) (by simp [Derivation.leibniz_pow,hc]) (by
      obtain ⟨hp,_,hz⟩ := hhoriz 3 (Or.inl rfl)
      simp [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,hp,hz,hc,Pencil.dnum]) hy
  have hwa : w.a ≠ 0 := wa ▸ ha
  have hws : delta w.a w.c w.f ≠ 0 := by rw [wa,wc,wf]; exact hΔ
  have hvis (i : Fin 5) (h3 : i = 3 ∨ i = 4) : w.Vertical (D i) := by
    obtain ⟨hp,hq,hz⟩ := hhoriz i h3
    apply vertical w _ hwa hws <;>
      simp [wa,wb,wc,wd,we,wf,wh,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_pow,
        Derivation.leibniz_inv,Pencil.dnum,hp,hq,hz,hc]
  have h3 := hvis 3 (Or.inl rfl)
  have h4 := hvis 4 (Or.inr rfl)
  have hj : Pencil.jac (D 3) (D 4) w.x w.y = 1 := by simp [Pencil.jac,wx,wy,g.dx,g.dy]
  have hn := (root_data _ _ _ _ _ hwa hws w.root w.sq).1
  obtain ⟨na,ne⟩ := w.nonzero h3 h4 hj (by rw [wb]; exact hb)
  have hu : w.U = form p q z (φ v) (φ h) x y := by
    unfold Pencil.U
    rw [wa,wb,wc,wd,we,wf,wh,wx,wy]
    rfl
  rw [← hu]
  exact w.simple_pole p q z v h φ ⟨wa,wb,wc,wd,we,wf,wh⟩ D g.comm hc g.dp g.dq g.dm h3 h4
    hj na hn ne e hi hv hh

variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]

theorem Frame.map {D : Fin 5 → Derivation ℤ K K} {p q z x y : K}
    (g : Frame D p q z x y) :
    Frame (fun i => extendFiniteDerivation (D i)) (algebraMap K L p) (algebraMap K L q)
      (algebraMap K L z) (algebraMap K L x) (algebraMap K L y) := by
  constructor
  · exact fun i j => extendFiniteDerivation_commute _ _ (g.comm i j)
  · intro i; rw [extendFiniteDerivation_apply, g.dp, apply_ite (algebraMap K L), map_zero,map_one]
  · intro i; rw [extendFiniteDerivation_apply, g.dq, apply_ite (algebraMap K L), map_zero,map_one]
  · intro i; rw [← map_pow, extendFiniteDerivation_apply, g.dm, apply_ite (algebraMap K L), map_zero,map_one]
  · intro i; rw [extendFiniteDerivation_apply, g.dx, apply_ite (algebraMap K L), map_zero,map_one]
  · intro i; rw [extendFiniteDerivation_apply, g.dy, apply_ite (algebraMap K L), map_zero,map_one]

theorem cubic_exact (φ : k →+* K) (e : CycleWeierstrass.Passive →+* k) (hi : Function.Injective e)
    (v h : k) (hv : e (MvPolynomial.X 0) = v) (hh : e (MvPolynomial.X 1) = h)
    (p q z x y : K) (D : Fin 5 → Derivation ℤ K K) (g : Frame D p q z x y)
    (hc : ∀ i c, D i (φ c) = 0)
    (ha : p^6+(z^3)^2 ≠ 0) (hb : q^6+(z^3)^2 ≠ 0)
    (hΔ : delta (p^6+(z^3)^2) (1+(φ v)^6) (z*(p*(φ v)/2)) ≠ 0) :
    ∃ V : Fin 5 → K, fieldDivergence D V = p^2*q^2*z^3 / form p q z (φ v) (φ h) x y := by
  apply with_roots _ (1+(φ v)^6) (z*(p*(φ v)/2)) ha
  intro M _ _ _ _ r β hr hβ
  let ρ := algebraMap K M
  have hφ (i c) : extendFiniteDerivation (D i) ((ρ.comp φ) c) = 0 := by
    rw [RingHom.comp_apply, show ρ = algebraMap K M from rfl, extendFiniteDerivation_apply,hc,map_zero]
  have h₁ := (map_ne_zero_iff ρ ρ.injective).mpr ha
  have h₂ := (map_ne_zero_iff ρ ρ.injective).mpr hb
  have h₃ := (map_ne_zero_iff ρ ρ.injective).mpr hΔ
  simp only [ρ, delta, map_ofNat, map_mul, map_pow, map_add, map_one, map_div₀] at h₁ h₂ h₃ hr hβ
  have hsol := split_exact (ρ.comp φ) e hi v h hv hh _ _ _ _ _ _ (g.map (L := M)) hφ h₁ h₂ h₃ r β hr hβ
  apply trace_pole (L := M)
  simpa only [ρ, form, cubic, RingHom.comp_apply, map_ofNat, map_pow, map_mul, map_div₀,
    map_add, map_one] using hsol
end CycleJet

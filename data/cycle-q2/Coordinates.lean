import Proposal.MovingPencil

noncomputable section
namespace CycleJet
open ResidueCalculus
variable {K : Type} [Field K] [CharZero K]

def delta (a c f : K) := 27*a*c^2+4*f^3

omit [CharZero K] in
theorem root_data (a c f r b : K) (ha : a ≠ 0) (hd : delta a c f ≠ 0)
    (hr : c = -a*r^3-f*r) (hb : D₀ a f r = b^2) :
    b ≠ 0 ∧ 3*a*r^2+f ≠ 0 := by
  have h : -D₀ a f r*(3*a*r^2+f)^2 ≠ 0 := by
    have heq : -D₀ a f r*(3*a*r^2+f)^2 = a*delta a c f := by
      rw [hr]
      unfold D₀ delta
      ring
    rw [heq]
    exact mul_ne_zero ha hd
  rw [hb] at h
  exact ⟨fun he => h (by simp [he]),fun he => h (by simp [he])⟩

omit [CharZero K] in
theorem root_constant (D : Derivation ℤ K K) (a c f r : K)
    (hr : c = -a*r^3-f*r) (hs : 3*a*r^2+f ≠ 0)
    (ha : D a = 0) (hc : D c = 0) (hf : D f = 0) : D r = 0 := by
  have h := congrArg D hr
  simp only [hc, ha, hf, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp (show (3*a*r^2+f)*D r = 0 by linear_combination h)).resolve_left hs

theorem aux_constant (D : Derivation ℤ K K) (a d f h r b l : K)
    (hb : D₀ a f r = b^2) (hn : b ≠ 0) (hl : D₁ a d f h r = 2*b*l)
    (ha : D a = 0) (hd : D d = 0) (hf : D f = 0) (hh : D h = 0) (hr : D r = 0) :
    D b = 0 ∧ D l = 0 := by
  have h₁ := congrArg D hb
  have h₂ := congrArg D hl
  have hdb : D b = 0 := by
    simp only [D₀, map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, ha, hr, hf,
      Pencil.dnum, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, sub_zero] at h₁
    exact (mul_eq_zero.mp (show (2*b)*D b = 0 by linear_combination -h₁)).resolve_left
      (mul_ne_zero two_ne_zero hn)
  refine ⟨hdb,?_⟩
  simp only [D₁, map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, ha, hr, hf, hd, hh, hdb,
    Pencil.dnum, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, sub_zero] at h₂
  exact (mul_eq_zero.mp h₂.symm).resolve_left (mul_ne_zero two_ne_zero hn)

theorem coordinates (a b c d e f h r β x y : K)
    (ha : a ≠ 0) (hΔ : delta a c f ≠ 0)
    (hr : c = -a*r^3-f*r) (hβ : D₀ a f r = β^2)
    (D : Derivation ℤ K K) (hx : D x = 1) (hd : D a = 0)
    (hc : D c = 0) (hf : D f = 0) (hy : y ≠ 0) :
    ∃ w : Pencil K, w.a = a ∧ w.b = b ∧ w.c = c ∧ w.d = d ∧ w.e = e ∧ w.f = f ∧
      w.h = h ∧ w.x = x ∧ w.y = y := by
  obtain ⟨hn,hs⟩ := root_data a c f r β ha hΔ hr hβ
  have h₁ := root_constant D _ _ _ _ hr hs hd hc hf
  let l := D₁ a d f h r/(2*β)
  let j := x-r
  have hj : j ≠ 0 := fun he =>
    one_ne_zero (hx.symm.trans (by rw [sub_eq_zero.mp he]; exact h₁))
  let t := y/j
  have ht : t ≠ 0 := div_ne_zero hy hj
  let B := 2*(a+d*t+b*t^3)*j+(3*a*r+(2*d*r+h)*t+e*t^2)
  let Z := (B-(β+l*t))/t^2
  have hl : D₁ a d f h r = 2*β*l := (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hn)).symm
  have hg : B = β+l*t+Z*t^2 := by
    unfold Z
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 ht)]
    ring
  exact ⟨⟨a,b,c,d,e,f,h,r,β,l,j,t,Z,hr,hβ,hl,hg,ht,hj⟩, rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    show r+(x-r) = x by ring,div_mul_cancel₀ _ hj⟩

theorem vertical (w : Pencil K) (D : Derivation ℤ K K)
    (hn : w.a ≠ 0) (hs : delta w.a w.c w.f ≠ 0)
    (ha : D w.a = 0) (hb : D w.b = 0) (hc : D w.c = 0) (hd : D w.d = 0)
    (he : D w.e = 0) (hf : D w.f = 0) (hh : D w.h = 0) :
    w.Vertical D := by
  obtain ⟨hn',hs'⟩ := root_data _ _ _ _ _ hn hs w.root w.sq
  have hr := root_constant D _ _ _ _ w.root hs' ha hc hf
  obtain ⟨hβ,hl⟩ := aux_constant D _ _ _ _ _ _ _ w.sq hn' w.lin ha hd hf hh hr
  exact ⟨ha,hb,hd,he,hf,hh,hr,hβ,hl⟩
end CycleJet

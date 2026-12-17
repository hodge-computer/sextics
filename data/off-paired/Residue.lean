import Proposal.Input
import Proposal.Normal
import HodgeComputer.Constructions.ResidueCalculus.ResidueClearing
import HodgeComputer.Constructions.ResidueCalculus.ResidueDerivatives

/-!
# The residue equation for the fixed input

Use ∂r as the ambient normal, with the remaining coordinates ordered
y, x, v, z, u. The point (i,1,0,0,0,0) witnesses nonvanishing for
both choices of normal.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Residue

open HodgeSubmission MvPolynomial ResidueCalculus Sextic
open HodgeComputer.Sextic (Poly)

def axis : Fin 5 → Fin 6 := ![4,0,5,2,3]

theorem axis_ne (i : Fin 5) : axis i ≠ 1 := by fin_cases i <;> decide

theorem axis_injective : Function.Injective axis := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

variable {K : Type} [Field K] (ρ : Poly →+* K)

theorem scalar (a : ℂ) : ρ (C a) = (ρ.comp C) a := rfl

theorem half : ρ (C (1/2)) = 1/2 := by rw [scalar,map_div₀,map_one,map_ofNat]
theorem third : ρ (C (1/3)) = 1/3 := by rw [scalar,map_div₀,map_one,map_ofNat]

variable [CharZero K]

omit [CharZero K] in
theorem F_value :
    ρ F = equation (ρ (X 0)) (ρ (X 1)) (ρ (X 2)) (ρ (X 3)) (ρ (X 4)) (ρ (X 5)) := by
  simp only [F,equation,map_add,map_mul,map_pow,scalar,map_div₀,map_ofNat,map_one]

theorem F_r :
    ρ (pderiv 1 F) = fr (ρ (X 0)) (ρ (X 1)) (ρ (X 2)) (ρ (X 3)) (ρ (X 4)) (ρ (X 5)) := by
  simp [F,fr,Derivation.leibniz,Derivation.leibniz_pow,pderiv_X,map_ofNat,half,third,-one_div]
  ring

theorem F_u :
    ρ (pderiv 3 F) = fu (ρ (X 0)) (ρ (X 1)) (ρ (X 2)) (ρ (X 3)) (ρ (X 4)) (ρ (X 5)) := by
  simp [F,fu,Derivation.leibniz,Derivation.leibniz_pow,pderiv_X,map_ofNat,half,third,-one_div]
  ring

theorem F_rr :
    ρ (pderiv 1 (pderiv 1 F)) = frr (ρ (X 1)) (ρ (X 2)) (ρ (X 4)) (ρ (X 5)) := by
  have h₃ : pderiv 1 (3 : Poly) = 0 := (pderiv 1).map_natCast 3
  have h₆ : pderiv 1 (6 : Poly) = 0 := (pderiv 1).map_natCast 6
  simp [F,frr,Derivation.leibniz,Derivation.leibniz_pow,pderiv_X,map_ofNat,half,h₃,h₆,-one_div]
  ring

def point : Poly →+* ℂ := eval ![Complex.I,1,0,0,0,0]

theorem point_zero : point F = 0 := by
  simp [point,F,sixth_I]

theorem point_fr : point (pderiv 1 F) = 6 := by
  rw [F_r]
  simp [point,fr]

theorem A_r : pderiv 1 A = 0 := by
  simp [A,Derivation.leibniz,Derivation.leibniz_pow,pderiv_X]

def Compatible (ρ : Poly →+* K) (E : Directions K) :=
  ∀ (i : Fin 5) (p : Poly), E i (ρ p) =
    ρ (pderiv (axis i) p) - ρ (pderiv (axis i) F) / ρ (pderiv 1 F) * ρ (pderiv 1 p)

omit [CharZero K] in
theorem coords (E : Directions K) (he : Compatible ρ E) (i j : Fin 5) :
    E i (ρ (X (axis j))) = if j=i then 1 else 0 := by
  rw [he, pderiv_X_of_ne (axis_ne j), map_zero,mul_zero,sub_zero]
  by_cases h : j=i
  · subst j; simp
  rw [pderiv_X_of_ne (axis_injective.ne h),map_zero,ite_eq_right h]

variable (kernel : ∀ p, ρ p = 0 ↔ F ∣ p)

include kernel in
omit [CharZero K] in
theorem nonzero {p : Poly} (hp : point p ≠ 0) : ρ p ≠ 0 := by
  intro he
  obtain ⟨g,hg⟩ := (kernel p).mp he
  exact hp (by rw [hg,map_mul,point_zero,zero_mul])

include kernel in
omit [CharZero K] in
theorem normal_ne : ρ (pderiv 1 F) ≠ 0 :=
  nonzero ρ kernel (by rw [point_fr]; norm_num)

include kernel in
theorem exact_residue (E : Directions K) (he : Compatible ρ E)
    (hd : ∀ i j, Function.Commute (E i) (E j)) :
    Diverges E (-ρ A * ρ (pderiv 1 (pderiv 1 F)) / ρ (pderiv 1 F)^3) := by
  have hx : (fun j => ρ (X (axis j))) =
      ![ρ (X 4),ρ (X 0),ρ (X 5),ρ (X 2),ρ (X 3)] := by
    funext t; fin_cases t <;> rfl
  let c : Chart K ![ρ (X 4),ρ (X 0),ρ (X 5),ρ (X 2),ρ (X 3)] :=
    ⟨E,by rw [← hx]; exact coords ρ E he,hd⟩
  have hi : (ρ (C Complex.I))^2 = -1 := by
    rw [← map_pow,← map_pow,Complex.I_sq,map_neg,map_one,map_neg,map_one]
  have hp := (kernel F).mpr (dvd_refl _)
  rw [F_value] at hp
  have hr : ρ (X 1) ≠ 0 := nonzero ρ kernel (by simp [point])
  have hf := normal_ne ρ kernel
  rw [F_r] at hf
  have hh : drift (ρ (X 1)) (ρ (X 2)) (ρ (X 3)) (ρ (X 4)) (ρ (X 5)) ≠ 0 := by
    rw [drift_identity (ρ (X 0)),← F_r,← F_u,← map_mul,← map_mul,← map_sub]
    apply nonzero ρ kernel
    rw [map_sub,map_mul,map_mul,point_fr]
    norm_num [point]
  have h₄ : E 4 (ρ (X 1)) = -ρ (pderiv 3 F) / ρ (pderiv 1 F) := by
    rw [he,show axis 4 = 3 from rfl]
    simp [pderiv_X,neg_div]
  rw [F_u,F_r] at h₄
  simp only [F_r,F_rr,A,map_mul,map_pow]
  exact Sextic.residue c hi hp hr hf hh h₄

omit [CharZero K] in
theorem weighted {D : Directions K} {f g m : K}
    (hf : f ≠ 0) (h : Diverges D (-m*g/f^3)) :
    ∃ w : Fin 5 → K, (0*f-m*g)/f^2 +
      ∑ i, (D i (w i) - w i * D i f / f) = 0 := by
  obtain ⟨v,hv⟩ := h
  refine ⟨fun i => -f * v i,?_⟩
  have he (i : Fin 5) : D i (-f*v i) - -f*v i*D i f/f = -f*D i (v i) := by
    rw [Derivation.leibniz,map_neg,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  simp only [he,← Finset.mul_sum]
  rw [← fieldDivergence,hv]
  field_simp
  ring


end OffPaired.Residue

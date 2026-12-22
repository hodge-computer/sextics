import Proposal.PencilChart
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The three simple roots of the pencil and their nondegeneracy. -/

noncomputable section
namespace SymmetricSexticResidual.Pencil

open K5Field MvPolynomial ThreeConics

namespace Sample

def z : Fin 5 → ℂ := ![1,0,1,-1,0]

private theorem on_conic : eval z F5 = 0 := by
  simp [z,F5,H0_5,H0_4,H0_3,poly4ToPoly5,poly3ToPoly4,tanIdx,map_ofNat]
  norm_num

def units : Submonoid Poly5 := (nonZeroDivisors ℂ).comap (eval z)
abbrev Local := Localization units

theorem ne (p : units) : eval z (p : Poly5) ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero.mp p.property

def spec : Local →+* ℂ :=
  IsLocalization.lift (M := units) (g := eval z)
    (fun p => isUnit_iff_ne_zero.mpr (ne p))

def generic : Local →+* K5 :=
  IsLocalization.lift (M := units) (g := toK5)
    (fun p => isUnit_iff_ne_zero.mpr
      (Slope.chart_nonzero z (by simp [z]) on_conic _ (ne p)))

theorem nonzero (w : Local) (h : spec w ≠ 0) : generic w ≠ 0 := by
  obtain ⟨⟨p,q⟩,hpq⟩ := IsLocalization.surj units w
  have hw := congrArg spec hpq
  have hg := congrArg generic hpq
  rw [map_mul, spec, IsLocalization.lift_eq,IsLocalization.lift_eq] at hw
  rw [map_mul, generic, IsLocalization.lift_eq,IsLocalization.lift_eq] at hg
  have hp := Slope.chart_nonzero z (by simp [z]) on_conic p
    (hw ▸ mul_ne_zero h (ne q))
  rw [← hg] at hp
  exact left_ne_zero_of_mul hp

def lift : Data Local :=
  let i := algebraMap Poly5 Local
  let c : units := ⟨27, mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num)⟩
  let d : units := ⟨DY2_5, mem_nonZeroDivisors_iff_ne_zero.mpr
      (by norm_num [z,DY2_5,v3_5])⟩
  ⟨i (X 0),i (X 2),i (X 3),i (X 4),IsLocalization.mk' Local (5*(5*X 0-9*X 1)) c,
    IsLocalization.mk' Local (5*(5*X 2-9)) c,IsLocalization.mk' Local (-DX2_5) d⟩

theorem lift_generic : lift.map generic = point := by
  simp only [Data.map,lift,generic,IsLocalization.lift_eq,point,Data.mk.injEq]
  refine ⟨by simp [toK5],by simp [toK5],by simp [toK5],by simp [toK5],?_,?_,?_⟩
  · rw [IsLocalization.lift_mk'_spec]
    simp [R,toK5]
    ring
  · rw [IsLocalization.lift_mk'_spec]
    simp [N,toK5]
    ring
  · rw [IsLocalization.lift_mk'_spec]
    change toK5 (-DX2_5) = DY2_K * k
    rw [map_neg,← DX2_K,k]
    field_simp [DY2_K_ne_zero]

theorem lift_spec : lift.map spec = ⟨1,1,-1,0,25/27,-20/27,-25/4⟩ := by
  simp only [Data.map,lift,spec,IsLocalization.lift_eq,Data.mk.injEq]
  refine ⟨by simp [z],by simp [z],by simp [z],by simp [z],?_,?_,?_⟩ <;>
    rw [IsLocalization.lift_mk'_spec] <;> norm_num [z,DX2_5,DY2_5,u3_5,v3_5]

end Sample

def cubic {R : Type*} [CommRing R] (p : Data R) : Cubic R :=
  ⟨p.h₃,p.h₂,p.h₁,p.P⟩

theorem map_cubic {R K : Type*} [CommRing R] [CommRing K] (p : Data R) (φ : R →+* K) :
    cubic (p.map φ) = Cubic.map φ (cubic p) := by
  simp [map_ofNat,cubic,Cubic.map,Data.map,Data.h₃,Data.h₂,Data.h₁,Data.P,Data.α,Data.β,Data.γ]

theorem map_discr {R K : Type*} [CommRing R] [CommRing K] (p : Data R) (φ : R →+* K) :
    (cubic (p.map φ)).discr = φ (cubic p).discr := by
  simp [map_ofNat,map_cubic,Cubic.discr,Cubic.map]

theorem h₃_ne : point.h₃ ≠ 0 := by
  suffices (cubic point).a ≠ 0 from this
  rw [← Sample.lift_generic,map_cubic]
  change Sample.generic (cubic Sample.lift).a ≠ 0
  apply Sample.nonzero
  change (Cubic.map Sample.spec (cubic Sample.lift)).a ≠ 0
  rw [← map_cubic,Sample.lift_spec]
  norm_num [cubic,Data.h₃,Data.α,Data.β]

theorem discr_ne : (cubic point).discr ≠ 0 := by
  rw [← Sample.lift_generic,map_discr]
  apply Sample.nonzero
  rw [← map_discr,Sample.lift_spec]
  norm_num [Cubic.discr,cubic,Data.h₃,Data.h₂,Data.h₁,Data.α,Data.β,Data.γ,Data.P]

theorem R_ne : R ≠ 0 := by
  change point.R₀ ≠ 0
  rw [← Sample.lift_generic]
  apply Sample.nonzero
  change (Sample.lift.map Sample.spec).R₀ ≠ 0
  rw [Sample.lift_spec]
  norm_num

theorem N_ne : N ≠ 0 := by
  change point.N ≠ 0
  rw [← Sample.lift_generic]
  apply Sample.nonzero
  change (Sample.lift.map Sample.spec).N ≠ 0
  rw [Sample.lift_spec]
  norm_num

section
variable {L : Type*} [Field L] (φ : K5 →+* L)

theorem regular_root {r : L} (hr : (point.map φ).h r = 0) :
    r ≠ 0 ∧ 1+r ≠ 0 ∧ (point.map φ).V r ≠ 0 := by
  have S : φ S_K ≠ 0 := (map_ne_zero φ).mpr S_K_ne_zero
  have T : φ T_K ≠ 0 := (map_ne_zero φ).mpr T_K_ne_zero
  have hR : φ R ≠ 0 := (map_ne_zero φ).mpr R_ne
  have hN : φ N ≠ 0 := (map_ne_zero φ).mpr N_ne
  refine ⟨?_,?_⟩
  · rintro rfl
    have hp := (map_ne_zero φ).mpr P₀_ne
    simp [P₀] at hp
    simp [Data.h,Data.V,Data.l,Data.n,Data.map,point] at hr
    exact hp hr
  change (1+φ k*r)*φ S_K*(φ x_K+r*(φ x_K-φ R))^2 +
    (1+r)*φ T_K*(φ y_K+φ k*r*(φ y_K-φ N))^2 = 0 at hr
  have hu : 1+r ≠ 0 := by
    intro e
    have eq : r = -1 := by linear_combination e
    have h := (map_ne_zero φ).mpr one_sub_k_ne
    rw [map_sub,map_one] at h
    rw [e,eq,zero_mul,zero_mul,add_zero] at hr
    rw [show 1+φ k*(-1) = 1-φ k by ring,show φ x_K+ -1*(φ x_K-φ R) = φ R by ring] at hr
    exact (mul_ne_zero (mul_ne_zero h S) (pow_ne_zero 2 hR)) hr
  refine ⟨hu,?_⟩
  intro e
  change 1+φ k*r = 0 at e
  rw [e,zero_mul,zero_mul,zero_add,show φ k*r = -1 by linear_combination e,
    show φ y_K+ -1*(φ y_K-φ N) = φ N by ring] at hr
  exact (mul_ne_zero (mul_ne_zero hu T) (pow_ne_zero 2 hN)) hr

theorem roots [IsAlgClosed L] :
    let p := point.map φ
    p.h₃ ≠ 0 ∧ ∃ r : Fin 3 → L, Function.Injective r ∧
      ∀ i, p.h (r i) = 0 ∧ r i ≠ 0 ∧ 1 + r i ≠ 0 ∧ p.V (r i) ≠ 0 ∧ p.g' (r i) ≠ 0 := by
  let p := point.map φ
  have h : (cubic point).a ≠ 0 := h₃_ne
  have ha : p.h₃ ≠ 0 := by
    change (cubic (point.map φ)).a ≠ 0
    rw [map_cubic]
    exact (map_ne_zero φ).mpr h
  obtain ⟨x,y,z,hz⟩ := (Cubic.splits_iff_roots_eq_three (φ := φ) h).mp (IsAlgClosed.splits _)
  obtain ⟨hxy,hxz,hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne h hz).mp discr_ne
  have eq := Cubic.eq_sum_three_roots h hz
  rw [← map_cubic] at eq
  have h₃ : φ (cubic point).a = p.h₃ := (congrArg Cubic.a (map_cubic point φ)).symm
  rw [h₃] at eq
  have h₂ : p.h₂ = p.h₃ * -(x + y + z) := congrArg Cubic.b eq
  have h₁ : p.h₁ = p.h₃ * (x * y + x * z + y * z) := congrArg Cubic.c eq
  have h₀ : p.P = p.h₃ * -(x * y * z) := congrArg Cubic.d eq
  let r : Fin 3 → L := ![x,y,z]
  refine ⟨ha,r,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [r,hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm]
  · intro i
    have hr : p.h (r i) = 0 := by
      rw [Data.expand,h₂,h₁,h₀]
      fin_cases i <;> simp [r] <;> ring
    obtain ⟨hr₀,hu,hv⟩ := regular_root φ hr
    refine ⟨hr,hr₀,hu,hv,?_⟩
    change p.g' (r i) ≠ 0
    rw [Data.g',h₂,h₁]
    fin_cases i
    · change -(p.h₃ * _ + 2 * (p.h₃ * _) * x + 3 * p.h₃ * x^2) ≠ 0
      convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hxy))
        (sub_ne_zero.mpr hxz)) using 1
      ring
    · change -(p.h₃ * _ + 2 * (p.h₃ * _) * y + 3 * p.h₃ * y^2) ≠ 0
      convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hxy.symm))
        (sub_ne_zero.mpr hyz)) using 1
      ring
    · change -(p.h₃ * _ + 2 * (p.h₃ * _) * z + 3 * p.h₃ * z^2) ≠ 0
      convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hxz.symm))
        (sub_ne_zero.mpr hyz.symm)) using 1
      ring

end
end SymmetricSexticResidual.Pencil

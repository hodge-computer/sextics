import HodgeComputer.Constructions.EllipticPoints.AmbientCoordinates

/-!
# The algebra map for the branch-free ambient chart

Its coordinate t = (x₀⁶/F)(x₅⁶/F) is invertible. Every algebra map
from O making t invertible factors uniquely through the chart algebra B.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace
open MvPolynomial Chart Chart.Ambient Forms HodgeComputer.CechDeRham
attribute [local instance] MvPolynomial.gradedAlgebra

def t := S 0 * S 5

theorem z_diag (i : Index) : z i i = S i := by
  apply val_injective
  rw [← Function.comp_apply (f := val),val_z,Pi.smul_apply,smul_eq_mul,scale,val_S]
  ring

theorem z_pow (i j : Index) : (z i j)^6 = S i^5 * S j := by
  apply val_injective
  rw [map_pow,← Function.comp_apply (f := val),val_z,Pi.smul_apply,smul_eq_mul,
    mul_pow,scale_six,map_mul,map_pow,val_S j]
  ring

variable (χ : ℂ) (hχ : χ^6 = -1)

def toOpen : O →ₐ[ℂ] B := pull (coordinates χ) (-s) (invF_eq χ hχ xb fs)

theorem toOpen_part {n : ℕ} {p : P} (hp : p.IsHomogeneous (n*6)) :
    toOpen χ hχ (part hp) = aeval (coordinates χ) p * (-s)^n :=
  pull_part _ _ _ hp

theorem toOpen_S (i : Index) :
    toOpen χ hχ (S i) = coordinates χ i ^ 6 * (-s) := by
  rw [S,divF,toOpen_part,map_pow,aeval_X,pow_one]

theorem toOpen_z (i : Index) :
    toOpen χ hχ (z 0 i) = coordinates χ i * (-s) := by
  rw [z,divF,toOpen_part,map_mul,map_pow,aeval_X,aeval_X,pow_one,
    show coordinates χ 0 = 1 from rfl,one_pow,one_mul]

theorem s_unit : IsUnit (-s) :=
  (isUnit_of_mul_isUnit_right (fs.symm ▸ isUnit_one)).neg

theorem toOpen_t : IsUnit (toOpen χ hχ t) := by
  rw [t,map_mul,toOpen_S,toOpen_S,show coordinates χ 0 = 1 from rfl,one_pow,one_mul]
  have hw : IsUnit wb := isUnit_of_mul_isUnit_left (wb_rb.symm ▸ isUnit_one)
  have hv : IsUnit (coordinates χ 5) := ((root_ne hχ).isUnit.map (algebraMap ℂ B)).mul hw
  exact s_unit.mul ((hv.pow 6).mul s_unit)

variable {T : Type} [CommRing T] [Algebra ℂ T]

theorem toOpen_ext (φ ψ : B →ₐ[ℂ] T)
    (he : φ.comp (toOpen χ hχ) = ψ.comp (toOpen χ hχ)) : φ = ψ := by
  have h (i : Index) := AlgHom.congr_fun he (z 0 i)
  simp only [AlgHom.comp_apply,toOpen_z,map_mul] at h
  have h₀ : φ (-s) = ψ (-s) := by
    simpa only [show coordinates χ 0 = 1 from rfl,map_one,one_mul] using h 0
  apply coord_ext (root_ne hχ)
  funext i
  apply (s_unit.map ψ).mul_left_inj.mp
  exact h₀ ▸ h i

theorem toOpen_factor (φ : O →ₐ[ℂ] T) (ht : IsUnit (φ t)) :
    ∃ ψ : B →ₐ[ℂ] T, ψ.comp (toOpen χ hχ) = φ := by
  rw [t,map_mul] at ht
  have ha := isUnit_of_mul_isUnit_left ht
  have hv := isUnit_of_mul_isUnit_right ht
  obtain ⟨r,hr⟩ := ha.exists_right_inv
  let y := r • (φ ∘ z 0)
  have hy : y 0 = 1 := by
    rw [show y 0 = r * φ (z 0 0) from rfl,z_diag,mul_comm,hr]
  have hv' : IsUnit (y 5) := by
    have hu : IsUnit (φ (z 0 5)) := by
      rw [← isUnit_pow_iff (by decide : 6 ≠ 0),← map_pow,z_pow,map_mul,map_pow]
      exact (ha.pow _).mul hv
    exact (isUnit_of_mul_isUnit_right (hr.symm ▸ isUnit_one)).mul hu
  have hf : aeval y F * φ (S 0) = 1 := by
    change aeval (r • (φ ∘ z 0)) F * _ = _
    rw [eval_scale homogeneous,← eval_map,F_z,map_pow,mul_assoc,← pow_succ,← mul_pow,
      mul_comm r,hr,one_pow]
  obtain ⟨ψ,hψ⟩ := atOne_exists χ hχ y hy hv' (isUnit_of_mul_isUnit_left (hf.symm ▸ isUnit_one))
  have he : ψ (-s) = φ (S 0) := by
    have h := congrArg ψ (invF_eq χ hχ xb fs)
    change ψ (aeval (coordinates χ) F * (-s)) = _ at h
    rw [map_mul,eval_map,hψ,map_one] at h
    exact left_inv_eq_right_inv ((mul_comm _ _).trans h) hf
  refine ⟨ψ,AlgHom.ext fun a => ?_⟩
  obtain ⟨n,p,hp,rfl⟩ := exists_part a
  rw [AlgHom.comp_apply,toOpen_part,map_mul,eval_map,hψ,map_pow,he]
  change aeval (r • (φ ∘ z 0)) p * _ = _
  rw [eval_scale hp,← eval_map,scale_eval hp,map_mul,map_pow]
  calc
    _ = (φ (S 0) * r)^(n*6) * φ (part hp) := by
      rw [mul_pow,show n*6 = 5*n + n by omega,pow_add,pow_add]
      ring
    _ = _ := by rw [hr,one_pow,one_mul]

end EllipticPoints.Projective.AmbientSpace

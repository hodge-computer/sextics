import HodgeComputer.Constructions.EllipticPoints.AmbientPatch

/-!
# The localized quotient and the normal derivative

The kernel after inverting w is exactly (J). The derivation
(6w⁵)⁻¹ ∂/dw sends J to one and is defined on this entire patch.
-/

noncomputable section
namespace EllipticPoints.Projective.Chart.Ambient
open EllipticPoints.Affine HodgeComputer.CechDeRham Forms Poincare MvPolynomial

theorem cut_surjective : Function.Surjective cut := by
  intro t
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj W t
  change t * (j W)^n = j b at hb
  obtain ⟨a,rfl⟩ := quotient_surj b
  refine ⟨ρ a * r^n,?_⟩
  rw [map_mul,map_pow,cut_r,cut_ρ,← hb,mul_assoc,← mul_pow,mul_invW,one_pow,mul_one]

theorem j_injective : Function.Injective j :=
  fun _ _ h => embed_injective (by rw [← toField_j,← toField_j, h])

theorem cut_zero (a : A) : cut a = 0 ↔ f ∣ a := by
  constructor
  · intro ha
    obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj Z a
    change a * w^n = ρ b at hb
    have e : quotient b = 0 := j_injective (by rw [← cut_ρ,← hb,map_mul,ha,zero_mul,map_zero])
    have h := map_dvd ρ ((quotient_zero b).mp e)
    rw [f_eq,← hb] at h
    have h' := dvd_mul_of_dvd_left h (r^n)
    rwa [mul_assoc,← mul_pow,wr,one_pow,mul_one] at h'
  · rintro ⟨b,rfl⟩
    rw [map_mul,cut_f,zero_mul]

theorem ker_cut : RingHom.ker cut = Ideal.span {f} := by
  ext a
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,cut_zero]

def divisorIso : (A ⧸ Ideal.span {f}) ≃ₐ[ℂ] U :=
  (Ideal.quotientEquivAlgOfEq ℂ ker_cut.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective cut_surjective)

def dw : Derivation ℂ A A := partialD Z 0

theorem dw_w : dw w = 1 := by
  change partialD Z 0 (away ℂ Z (MvPolynomial.X 0)) = 1
  rw [partialD_X,ite_eq_left rfl]

theorem dw_x (i : Fin 4) : dw (x i) = 0 := by
  change partialD Z 0 (away ℂ Z (MvPolynomial.X i.succ)) = 0
  rw [partialD_X,ite_eq_right (Fin.succ_ne_zero _)]

theorem dw_f : dw f = 6 * w^5 := by
  have h : dw (aeval x g) = 0 := kills_poly (aeval x) dw (by
    intro i
    rw [aeval_X,dw_x]) _
  rw [f,Chart.J,map_sub,h,sub_zero,Derivation.leibniz_pow,dw_w,← Nat.cast_smul_eq_nsmul A,
    smul_eq_mul,smul_eq_mul,mul_one,Nat.cast_ofNat]

def normalD : Derivation ℂ A A := (algebraMap ℂ A (1/6) * r^5) • dw

theorem normalD_f : normalD f = 1 := by
  change (algebraMap ℂ A (1/6) * r^5) * dw f = 1
  rw [dw_f, mul_mul_mul_comm, mul_comm (r^5), ← mul_pow,wr,one_pow,mul_one,
    ← map_ofNat (algebraMap ℂ A) 6,← map_mul,show (1:ℂ)/6 * 6 = 1 by norm_num,map_one]

abbrev B := Localization.Away f

def patch : Patch A B := fromLocalization f normalD normalD_f B

def restrict : A →ₐ[ℂ] B := patch.j

theorem patch_cut : cut patch.f = 0 := cut_f

def res : Poincare.H B 5 →ₗ[ℂ] Poincare.H U 4 := patch.residue cut patch_cut 3

end EllipticPoints.Projective.Chart.Ambient

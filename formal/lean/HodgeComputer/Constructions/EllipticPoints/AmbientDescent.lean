import HodgeComputer.Constructions.EllipticPoints.AmbientProj
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# Detecting regular forms on the complement after passage to the cone

The opens xᵢ⁶/F ≠ 0 cover Spec O. On each of them zᵢⱼ = xᵢ⁵xⱼ/F
defines a lift to the cone. Consequently the map on differential forms
from O to L is injective in every degree.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace
open Forms MvPolynomial HodgeComputer.CechDeRham

attribute [local instance] MvPolynomial.gradedAlgebra

def weight (i : Index) := divF ((isHomogeneous_X ℂ i).mul
  (homogeneous.pderiv (i := i)))

theorem weight_power (i : Index) :
    weight i ^ 6 = S i * part (n := 5) ((homogeneous.pderiv (i := i)).pow 6) := by
  apply val_injective
  rw [map_pow,weight,val_divF,map_mul,aeval_X,map_mul,val_S,val_part,map_pow]
  ring

theorem weights : ∑ i, weight i = 6 := by
  apply val_injective
  rw [map_sum,map_ofNat]
  simp only [weight,val_divF,map_mul,aeval_X,← Finset.sum_mul]
  change (∑ i, x i * grad x F i) * u = 6
  rw [euler _ _ homogeneous,mul_assoc,Fu,mul_one,Nat.cast_ofNat]

theorem cover_one (I : Ideal O) (hi : ∀ i, ∃ n : ℕ, S i ^ n ∈ I) : 1 ∈ I := by
  by_contra h
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal I ((mt (Ideal.eq_top_iff_one I).mp) h)
  have hw (i : Index) : weight i ∈ M := by
    obtain ⟨n,hn⟩ := hi i
    apply hM.isPrime.mem_of_pow_mem 6
    rw [weight_power]
    exact M.mul_mem_right _ (hM.isPrime.mem_of_pow_mem n (hle hn))
  have h₆ : (6 : O) ∈ M := weights ▸ M.sum_mem fun i _ => hw i
  have hu : IsUnit (6 : O) := by
    simpa only [map_ofNat] using (show IsUnit (6:ℂ) from (by norm_num : (6:ℂ) ≠ 0).isUnit).map
      (algebraMap ℂ O)
  exact M.notMem_of_isUnit hu h₆

variable {B : Type} [CommRing B] [Algebra ℂ B]
  (y : Index → B) (r : B) (hr : aeval y F * r = 1)

def substitute : L →ₐ[ℂ] B :=
  awayLift (aeval y) F (isUnit_of_mul_isUnit_left (hr.symm ▸ isUnit_one))

theorem subst_eval (p : P) : substitute y r hr (aeval x p) = aeval y p := by
  rw [ax,substitute]
  exact AlgHom.congr_fun (awayLift_comp _ _ (isUnit_of_mul_isUnit_left (hr.symm ▸ isUnit_one))) p

theorem subst_u : substitute y r hr u = r := by
  have h := congrArg (substitute y r hr) Fu
  rw [map_mul,subst_eval,map_one] at h
  exact left_inv_eq_right_inv ((mul_comm _ _).trans h) hr

theorem subst_x : substitute y r hr ∘ x = y := by
  funext i
  have h := subst_eval y r hr (MvPolynomial.X i)
  rwa [aeval_X,aeval_X] at h

def pull : O →ₐ[ℂ] B := (substitute y r hr).comp val

theorem pull_part {p : P} {n : ℕ} (hp : p.IsHomogeneous (n*6)) :
    pull y r hr (part hp) = aeval y p * r^n := by
  rw [pull,AlgHom.comp_apply,val_part,map_mul,subst_eval,map_pow,subst_u]

variable (i : Index)

theorem local_factor (φ : O →ₐ[ℂ] B) (t : B) (ht : φ (S i) * t = 1) :
    ∃ ψ : L →ₐ[ℂ] B, ψ.comp val = φ := by
  have hv : aeval (φ ∘ z i) F * t ^ 5 = 1 := by
    rw [← eval_map,F_z,map_pow,← mul_pow,ht,one_pow]
  refine ⟨substitute _ _ hv,?_⟩
  apply AlgHom.ext
  intro a
  obtain ⟨n,p,hp,rfl⟩ := exists_part a
  change pull _ _ hv (part hp) = _
  rw [pull_part,← eval_map,scale_eval hp,map_mul,map_pow,pow_mul,mul_right_comm,
    ← mul_pow,← mul_pow,ht,one_pow,one_pow,one_mul]

theorem injective (p : ℕ) : Function.Injective (deRhamMap val p) := by
  intro a b h
  suffices (1 : O) ∈ Module.eqIdeal O a b by
    change (1 : O) • a = (1 : O) • b at this
    simpa using this
  apply cover_one
  intro i
  let φ := away ℂ (S i)
  obtain ⟨ψ,hψ⟩ := local_factor i φ (IsLocalization.Away.invSelf (S i))
    (IsLocalization.Away.mul_invSelf _)
  have e : deRhamMap φ p a = deRhamMap φ p b := by
    rw [← hψ,deRhamMap_comp,LinearMap.comp_apply,LinearMap.comp_apply,h]
  have := isLocalizedModule_deRhamModule ℂ O (Localization.Away (S i))
    (Submonoid.powers (S i)) p
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers (S i))
    (deRhamMapA ℂ O (Localization.Away (S i)) p)).mp e
  obtain ⟨n,hn⟩ := s.property
  change S i ^ n = (s : O) at hn
  exact ⟨n,by rw [hn]; exact hs⟩

end EllipticPoints.Projective.AmbientSpace

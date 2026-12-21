import HodgeComputer.Constructions.DoubleOctic.MovingLift
import Proposal.KleinMatch

/-!
# From a regular chart to the certificate

Apply the two field embeddings from the double-octic construction.
The squared Jacobian ensures the octic is nonzero. The two explicit
first-order remainders are regular along the prime sextic.
Prepared with OpenAI Codex.
-/

namespace KleinCriterion

open DoubleOctic.Legal DoubleOctic.Pullback DoubleOctic.Tower DoubleOctic.LocalVanish
  MvPolynomial DoubleOctic.Euler DoubleOctic.Grading DoubleOctic.SeedRelation
  KleinBranch KleinExpansion

noncomputable section
variable {F A : R} {K : Type*} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  {U : I → K}

omit [CharZero K] in
theorem nonzero (hf : Prime F) (hU : U 0 = algebraMap R K F)
    (hj : (jac U).det ≠ 0) (hi : (jac U).det⁻¹ ∈ localRing K hf)
    {r y : K} (hr : r ∈ localRing K hf)
    (h : (jac U).det ^ 2 = y + U 0 * r) : y ≠ 0 := by
  intro hy
  apply unit_outside (pow_ne_zero 2 hj) (hf := hf)
    (by rw [← inv_pow]; exact (localRing K hf).pow_mem hi _)
  refine ⟨r, hr, ?_⟩
  rw [h, hy, hU, zero_add]

theorem of_branch (k : Type) [Field k] [CharZero k] [Algebra Line k] [IsFractionRing Line k]
    (B : Type*) [Field B] [CharZero B] [Algebra (Poly k) B] [IsFractionRing (Poly k) B]
    (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 6) (hf : Prime F)
    (i : I) (hi : ¬ F ∣ pderiv i F)
    (hU : U 0 = algebraMap R K F) (hu : ∀ j, U j ∈ localRing K hf)
    (hj : (jac U).det ≠ 0) (hinv : (jac U).det⁻¹ ∈ localRing K hf)
    (r s : K) (hr : r ∈ localRing K hf) (hs : s ∈ localRing K hf)
    (hb : (jac U).det ^ 2 = H (U 1) 8⁻¹ (tail U) + U 0 * r)
    (ha : algebraMap R K A * r + 2 * (G (U 1) 8⁻¹ (tail U) -
      H (U 1) 8⁻¹ (tail U) * der U 0 (algebraMap R K A)) = U 0 * s) :
    HodgeComputer.HasCertificate F 1 A := by
  obtain ⟨ψ, hψ, h₀, hx, hℓ, ht, hp⟩ := embed k B hU hu hj hinv
  let ℓ : Poly k := C (parameter k)
  let t : Poly k := C (8 : k)⁻¹
  let p : Fin 4 → Poly k := X
  let f := ψ.comp (algebraMap (Poly k) B)
  have h₁ : f ℓ = U 1 := hℓ
  have h₂ : f t = 8⁻¹ := ht
  have h₃ : f ∘ p = tail U := funext hp
  obtain ⟨hh, hg⟩ := maps ℓ t p f
  rw [h₁, h₂, h₃] at hh hg
  rw [← hh] at hb
  rw [← hh, ← hg] at ha
  have hn : H ℓ t p ≠ 0 := by
    intro he
    exact nonzero hf hU hj hinv hr hb (by rw [he, map_zero])
  obtain ⟨hH, hG⟩ := parity (parameter k) (8 : k)⁻¹
  exact DoubleOctic.MovingLift.of_chart hF hA hf i hi hU hu hj hinv ψ hψ h₀ hx
    (H ℓ t p) (G ℓ t p) hH hn hG r s hr hs hb ha

open PolynomialEncoding.SignedExpressions KleinDiscriminant

theorem certificate (p : ℕ → K)
    (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 6) (hf : Prime F)
    (i : I) (hi : ¬ F ∣ pderiv i F)
    (hU : ringEval p KleinAngular.F = algebraMap R K F)
    (ha : algebraMap R K A = ringEval p KleinAngular.Q * ringEval p KleinCross.mark)
    (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hz : p 1 ≠ 0)
    (hl : ringEval p KleinAngular.x ≠ 0) (hc : ringEval p KleinAngular.c ≠ 0)
    (hd : ∀ j i, ringEval p (KleinMinor.inc j i) = dz K j (p i))
    (hu : ∀ j, chart p j ∈ localRing K hf) (hj : (jac (chart p)).det ≠ 0)
    (hinv : (jac (chart p)).det⁻¹ ∈ localRing K hf)
    (he : ∀ e : KleinRadix.E, ringEval p e ∈ localRing K hf)
    (hn : (32 : K)⁻¹ ∈ localRing K hf) : HodgeComputer.HasCertificate F 1 A := by
  let k := FractionRing Line
  let S := localRing K hf
  have h₂ : (2 : K) ∈ S := by simp
  have h₃ : (256*14^3 : K) ∈ S := S.mul_mem (by simp) (S.pow_mem (by simp) _)
  have h₄ : (1101463552 : K) ∈ S := by simp
  have hD : ringEval p KleinAngular.D / 32 ∈ S := by
    rw [div_eq_mul_inv]
    exact S.mul_mem (he _) hn
  have hr : remJ (chart p 0) (ringEval p KleinAngular.D) (ringEval p KleinAngular.polyP) ∈ S :=
    S.mul_mem hD (S.sub_mem (S.mul_mem (S.pow_mem h₃ _) (hu 0))
      (S.mul_mem (S.mul_mem h₂ h₃) (he _)))
  have hreg := DoubleOctic.Tower.regular hu hinv 0 (algebraMap R K A) (S.algebraMap_mem A)
  refine of_branch k (FractionRing (Poly k)) hF hA hf i hi (U := chart p)
    hU hu hj hinv _ _ hr ?_ (determinant_eq p hh hz hl (dz K) hd hc)
    (source_eq p hh hz hl (dz K) hd hj _ ha)
  exact S.add_mem (S.mul_mem (S.mul_mem hD (he _)) (S.sub_mem
    (S.mul_mem (S.pow_mem h₃ _) (he _)) (S.mul_mem (S.mul_mem h₂ h₄) (he _))))
    (S.mul_mem (S.mul_mem h₂ hr) hreg)

end
end KleinCriterion

import HodgeComputer.Constructions.DoubleOctic.Tower
import Proposal.KleinMatch

/-!
# Reduction to the input and an open set on the sextic

The branch octic is automatically nonzero, since otherwise the
Jacobian would vanish along the prime sextic. Use the two consecutive
rational field embeddings to apply the lift with the branch polynomials.
Prepared with OpenAI Codex.
-/

namespace KleinCriterion

open DoubleOctic.Legal DoubleOctic.Pullback DoubleOctic.Tower DoubleOctic.LocalVanish KleinMatch
  MvPolynomial DoubleOctic.Euler DoubleOctic.Grading DoubleOctic.SeedRelation KleinBranch

noncomputable section
variable {F A : R} {K : Type*} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  {U : I → K}

omit [CharZero K] in
theorem nonzero (hf : Prime F) (hU : U 0 = algebraMap R K F)
    (hj : (jac U).det ≠ 0) (hi : (jac U).det⁻¹ ∈ localRing K hf)
    {z q y : K} (hz : z ∈ localRing K hf) (hq : q ∈ localRing K hf)
    (h : (jac U).det ^ 2 = y + z * ((256 * U 0 - q) ^ 2 - q ^ 2)) : y ≠ 0 := by
  intro hy
  apply unit_outside (pow_ne_zero 2 hj) (hf := hf)
    (by rw [← inv_pow]; exact (localRing K hf).pow_mem hi _)
  let S := localRing K hf
  have h₁ : (65536 : K) ∈ S := by simp
  have h₂ : (512 : K) ∈ S := by simp
  refine ⟨z * (65536 * U 0 - 512 * q), S.mul_mem hz (S.sub_mem
    (S.mul_mem h₁ (hU.symm ▸ S.algebraMap_mem _)) (S.mul_mem h₂ hq)), ?_⟩
  rw [h, hy, hU]
  ring

theorem of_branch (k : Type) [Field k] [CharZero k] [Algebra Line k] [IsFractionRing Line k]
    (B : Type*) [Field B] [CharZero B] [Algebra (Poly k) B] [IsFractionRing (Poly k) B]
    (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 6) (hf : Prime F)
    (i : I) (hi : ¬ F ∣ pderiv i F)
    (hU : U 0 = algebraMap R K F) (hu : ∀ j, U j ∈ localRing K hf)
    (hj : (jac U).det ≠ 0) (hinv : (jac U).det⁻¹ ∈ localRing K hf)
    (ha : algebraMap R K A = T 8⁻¹ (tail U) ^ 3)
    (hb : (jac U).det ^ 2 = H (U 1) 8⁻¹ (tail U) + d (U 1) 8⁻¹ (tail U) *
       ((256 * U 0 - P (U 1) (tail U)) ^ 2 - P (U 1) (tail U) ^ 2)) :
    HodgeComputer.HasCertificate F 1 A := by
  obtain ⟨ψ, hψ, h₀, hx, hℓ, ht, hp⟩ := embed k B hU hu hj hinv
  let ℓ : Poly k := C (parameter k)
  let t : Poly k := C (8 : k)⁻¹
  let p : Fin 4 → Poly k := X
  let g := algebraMap (Poly k) B
  let f := ψ.comp g
  have h₁ : f ℓ = U 1 := hℓ
  have h₂ : f t = 8⁻¹ := ht
  have h₃ : f ∘ p = tail U := funext hp
  obtain ⟨hh, -, hd, hP, hT⟩ := maps ℓ t p f
  rw [h₁, h₂, h₃] at hh hd
  rw [h₁, h₃] at hP
  rw [h₂, h₃] at hT
  rw [← hh, ← hd, ← hP] at hb
  have hn : H ℓ t p ≠ 0 := by
    intro he
    exact nonzero hf hU hj hinv (hψ _) (hψ _) hb (by rw [he, map_zero])
  obtain ⟨hH, hG⟩ := parity (parameter k) (8 : k)⁻¹
  refine DoubleOctic.Lift.of_chart hF hA hf i hi hU hu hj hinv ψ hψ h₀ hx
    (H ℓ t p) (G ℓ t p) hH hn hG (g (d ℓ t p)) (g (P ℓ p)) (g (T t p)) ?_ ?_ hb
  · rw [map_pow, ha, ← hT]; rfl
  · simp only [G, map_mul, map_ofNat, map_pow, g]

open PolynomialEncoding.SignedExpressions KleinDiscriminant

/-- The four-variable equation, the pullback, and the determinant identity
are all discharged. The hypotheses left concern the original input. -/
theorem certificate (p : ℕ → K)
    (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 6) (hf : Prime F)
    (i : I) (hi : ¬ F ∣ pderiv i F)
    (hU : ringEval p KleinAngular.F = algebraMap R K F)
    (ha : algebraMap R K A = ringEval p KleinAngular.Q ^ 3)
    (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hz : p 1 ≠ 0)
    (hl : ringEval p KleinAngular.L ≠ 0) (hc : ringEval p KleinAngular.c ≠ 0)
    (hd : ∀ j i, ringEval p (KleinMinor.inc j i) = dz K j (p i))
    (hu : ∀ j, chart p j ∈ localRing K hf) (hj : (jac (chart p)).det ≠ 0)
    (hinv : (jac (chart p)).det⁻¹ ∈ localRing K hf) :
    HodgeComputer.HasCertificate F 1 A := by
  let k := FractionRing Line
  refine of_branch k (FractionRing (Poly k)) hF hA hf i hi (U := chart p)
    hU hu hj hinv ?_ (branch p hh hz hl (dz K) hd hc)
  rw [ha, pairing]

end
end KleinCriterion

import Proposal.Residue

/-!
# Certificate for the off-paired sextic

Clear the residue vector, restore the six original coordinate
labels and use homogeneous extraction. All fields and derivations
used to construct the primitive are internal to the proof.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Residue

open HodgeSubmission MvPolynomial ResidueCalculus
open HodgeComputer.Sextic (Poly)

def component (i : Fin 5) : Derivation ℤ Poly Poly := integerPartial (axis i)

def assembleVector (w : Poly) (v : Fin 5 → Poly) : Fin 6 → Poly :=
  ![v 1,w,v 3,v 4,v 0,v 2]

theorem directional (p w : Poly) (v : Fin 5 → Poly) :
    HodgeTestbed.directional p (assembleVector w v) =
      w * integerPartial 1 p + ∑ i, v i * component i p := by
  simp [HodgeTestbed.directional,assembleVector,Fin.sum_univ_succ,component,axis]
  ring

theorem divergence (w : Poly) (v : Fin 5 → Poly) :
    HodgeTestbed.divergence (assembleVector w v) =
      integerPartial 1 w + ∑ i, component i (v i) := by
  simp [HodgeTestbed.divergence,assembleVector,Fin.sum_univ_succ,component,axis]
  ring

theorem clear {B : Type} [CommRing B] [IsDomain B]
    (K : Type) [Field K] [Algebra B K] [IsFractionRing B K]
    (π : Poly →+* B) (hπ : Function.Surjective π)
    (hker : ∀ p, π p = 0 ↔ F ∣ p) : HodgeComputer.HasCertificate F 1 A := by
  let ρ := (algebraMap B K).comp π
  have : CharZero K := charZero_of_injective_ringHom (f := ρ.comp C) (ρ.comp C).injective
  have ker : ∀ p, ρ p = 0 ↔ F ∣ p := residue_fractionMap_kernel π F hker
  have hf := normal_ne ρ ker
  let E : Directions K := fun i => residueTangent π hπ (integerPartial 1) (component i) F hker hf
  have he : Compatible ρ E := fun i p =>
    residueTangent_apply π hπ (integerPartial 1) (component i) F hker hf p
  have hd (i j : Fin 5) : Function.Commute (E i) (E j) :=
    residueTangent_commute π hπ (integerPartial 1) (component i) (component j) F hker hf
      (integerPartial_commute _ _) (integerPartial_commute _ _) (integerPartial_commute _ _)
  obtain ⟨w,hw⟩ := weighted hf (exact_residue ρ ker E he hd)
  obtain ⟨D,N₀,N,Q,_,hlegal,hn,hdiv,_⟩ :=
    residue_solution_clearing ρ (integerPartial 1) component E F A w prime_F.irreducible ker hf
      (fun i => integerPartial_commute _ _ _) he (residue_common_representatives π hπ w)
      (by
        have ha : ρ (pderiv 1 A) = 0 := (congrArg ρ A_r).trans (map_zero ρ)
        nth_rw 1 [← ha] at hw
        exact hw)
  apply hasCertificate_of_normalized F A D (assembleVector N₀ N) Q degree_F degree_A
    prime_F hlegal _ _ 0 transverse
  · rw [directional]; exact hn
  · rw [HodgeTestbed.divergenceNumerator,directional,divergence]; exact hdiv

end OffPaired.Residue

namespace Submission

open HodgeSubmission OffPaired

/-- The protected off-paired instance at pole order one. -/
theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  let I := Ideal.span ({F} : Set HodgeComputer.Sextic.Poly)
  have : I.IsPrime := (Ideal.span_singleton_prime prime_F.ne_zero).mpr prime_F
  apply Residue.clear (FractionRing (HodgeComputer.Sextic.Poly ⧸ I))
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  intro p
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

end Submission

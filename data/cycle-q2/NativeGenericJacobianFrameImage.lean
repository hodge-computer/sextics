import Proposal.GenericJacobianFrameImage
import Proposal.GenericMonicGradientCertificate

/-!
# The original 33-column frame over the actual generic geometric field

The coefficient field and specialization here are the exact `K` and `coeff`
used by the generic weighted threefold. The determinant is proved a unit
directly by its original Fermat specialization, before applying the checked
image and evaluation bounds. No scalar extension of a fixed fiber is used.

These bounds remain conditional on the indicated linear maps and their
original gradient identities; they do not supply the native Hodge comparison.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeGenericJacobianFrameImage

open MvPolynomial Module
open CycleQ2GenericSexticGradient (CoeffRing seedEvaluation)
open CycleQ2MonicGenericAmbientChart (K Raw rawPoint)
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing rawToMonic)
open CycleQ2MonicGenericSmooth (coeff fermatMonic fermat_factor)
open CycleQ2HiggsJacobianFrames (frameDet seed_frameDet Index Standard)
open CycleQ2IncidenceNormalForm (fullGrading)
open CycleQ2IncidenceEquations (HG)
open CycleQ2GenericJacobianFrameImage

private theorem rawPoint_identity : (rawPoint : CoeffRing →+* Raw) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change (aeval _ : CoeffRing →ₐ[ℂ] Raw) (C c) = C c
    simp
  · intro c
    change (aeval _ : CoeffRing →ₐ[ℂ] Raw) (X c) = X c
    rw [aeval_X]
    rfl

/-- The same universal frame determinant is invertible over the geometric K. -/
theorem frame_unit (n : ℕ) (χ : ZMod 3) : IsUnit (coeff (frameDet n χ)) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  change algebraMap MonicRing K (rawToMonic (rawPoint (frameDet n χ))) = 0 at h
  have hz := (IsFractionRing.injective MonicRing K)
    (h.trans (map_zero (algebraMap MonicRing K)).symm)
  have hs := congrArg fermatMonic hz
  rw [rawPoint_identity, RingHom.id_apply, ← RingHom.comp_apply, fermat_factor,
    seed_frameDet, map_zero] at hs
  exact one_ne_zero hs

variable {W U : Type*} [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

theorem image_finite_finrank_le (f : Source (K := K) →ₗ[K] W)
    (hkill : ∀ (i : Fin 5) (P : MvPolynomial (Fin 5) K)
      (hP : HG P ((fullGrading i).1, (1 : ZMod 3) + (fullGrading i).2)),
        f (gradientPolynomial coeff i P hP) = 0) :
    Module.Finite K (LinearMap.range f) ∧ Module.finrank K (LinearMap.range f) ≤ 33 :=
  CycleQ2GenericJacobianFrameImage.image_finite_finrank_le coeff (frame_unit 6 1) f hkill

theorem finite_finrank_le_of_surjective (f : Source (K := K) →ₗ[K] W)
    (hkill : ∀ (i : Fin 5) (P : MvPolynomial (Fin 5) K)
      (hP : HG P ((fullGrading i).1, (1 : ZMod 3) + (fullGrading i).2)),
        f (gradientPolynomial coeff i P hP) = 0)
    (hs : Function.Surjective f) :
    Module.Finite K W ∧ Module.finrank K W ≤ 33 :=
  CycleQ2GenericJacobianFrameImage.finite_finrank_le_of_surjective
    coeff (frame_unit 6 1) f hkill hs

theorem dual_finite_finrank_le
    (pairing : U →ₗ[K] Module.Dual K (Source (K := K)))
    (hkill : ∀ (u : U) (e : Index 6 1), ¬ Standard e →
      pairing u (framePolynomial coeff e) = 0)
    (hinj : Function.Injective pairing) :
    Module.Finite K U ∧ Module.finrank K U ≤ 33 :=
  CycleQ2GenericJacobianFrameImage.dual_finite_finrank_le
    coeff (frame_unit 6 1) pairing hkill hinj

end CycleQ2NativeGenericJacobianFrameImage

#print axioms CycleQ2NativeGenericJacobianFrameImage.frame_unit
#print axioms CycleQ2NativeGenericJacobianFrameImage.finite_finrank_le_of_surjective
#print axioms CycleQ2NativeGenericJacobianFrameImage.dual_finite_finrank_le

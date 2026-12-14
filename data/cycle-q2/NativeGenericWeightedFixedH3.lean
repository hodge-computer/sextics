import Proposal.GenericJacobianFrameImage
import Proposal.GenericMonicGradientCertificate
import Proposal.NativeFixedWeightedH3
import Proposal.GenericOriginalPrimitiveRoot

/-!
# The Jacobian frame and fixed-space bound on the generic weighted model

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The original 33-column frame over the actual generic geometric field

The coefficient field and specialization here are the exact `K` and `coeff`
used by the generic weighted threefold. The determinant is proved a unit
directly by its original Fermat specialization, before applying the checked
image and evaluation bounds. No scalar extension of a fixed fiber is used.

These bounds remain conditional on the indicated linear maps and their
original gradient identities; they do not supply the native Hodge comparison.
-/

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

end

/-! Actual generic chart-gradient and vertex certificates for the original
coefficient point. Prepared with OpenAI ChatGPT assistance. -/
noncomputable section
namespace CycleQ2GenericNativeCanonicalTwoHOne
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff gradientOpen_unit)
theorem chartGradientUnit (i : Fin 4) :
    Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap coeff i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F coeff i)))) = ⊤ :=
  CycleQ2GeometricHodgeThreefold.chartGradient_span coeff gradientOpen_unit i

theorem vertexUnit :
    IsUnit (coeff CycleQ2GeometricHodgeThreefold.vertexCoefficient) := by
  rw [CycleQ2MonicGenericAmbientChart.genericCoeff_vertex]
  exact isUnit_one

end CycleQ2GenericNativeCanonicalTwoHOne

end

/-! # The fixed bound for the original generic weighted sextic and marked root

All certificates here are the original proved generic certificates.
-/
noncomputable section
namespace CycleQ2NativeGenericWeightedFixedH3

open AlgebraicGeometry CategoryTheory Module
open HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GenericNativeCanonicalTwoHOne (chartGradientUnit vertexUnit)
open CycleQ2NativeGenericJacobianFrameImage (frame_unit)
open CycleQ2GenericOrbitAction (modelIso model_over primitive primitive_root primitive_ne_one)

attribute [local instance 2000] Field.toCommRing

local instance modelSeparated : (threefold coeff).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

theorem finite_finrank_le (coverM : Nonempty (FinAffineCover (threefold coeff))) :
    Module.Finite K
      (LinearMap.ker (H_dR_pullback (K := K) (X := threefold coeff) (Y := threefold coeff)
        (sX := toBase coeff) (sY := toBase coeff)
        (f := (modelIso coeff primitive primitive_root.pow_eq_one).hom)
        (model_over coeff primitive primitive_root.pow_eq_one)
        coverM coverM 3 - LinearMap.id)) ∧
      finrank K
        (LinearMap.ker (H_dR_pullback (K := K) (X := threefold coeff) (Y := threefold coeff)
          (sX := toBase coeff) (sY := toBase coeff)
          (f := (modelIso coeff primitive primitive_root.pow_eq_one).hom)
          (model_over coeff primitive primitive_root.pow_eq_one)
          coverM coverM 3 - LinearMap.id)) ≤ 66 :=
  CycleQ2NativeFixedWeightedH3.finite_finrank_le (K := K) coeff vertexUnit chartGradientUnit
    primitive primitive_root.pow_eq_one primitive_ne_one (frame_unit 6 1) coverM

end CycleQ2NativeGenericWeightedFixedH3
end

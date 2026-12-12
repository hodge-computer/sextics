import Proposal.SharedNativeConormalFaces

/-!
# Ordinary one-form transport under the actual section-ring pullback

The shared Sec carrier and the ordinary Gamma carrier are related by the
original secToGamma algebra equivalence. The original ordinary differential
pullback commutes with that equivalence. This applies to the original cyclic
scheme pullback on any invariant open, without a comparison premise.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeOneCarrierPullback

open AlgebraicGeometry CategoryTheory Module
open HodgeComputer.CechDeRham
open CycleQ2ExactFrameThreeDeRham (onePullback exteriorPullback)
open CycleQ2NativeRelativeCarrier (canonicalRingEquiv lift exteriorPullback_eq)
open CycleQ2SharedNativeConormalFaces (ordinaryToSharedOne ordinaryToSharedOne_symm)
open scoped KaehlerDifferential

section Algebra

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]

/-- The degree-one exterior equivalence commutes with the original
ordinary algebra pullback on every one-form. -/
theorem oneEquiv_deRhamMap (f : A →ₐ[K] B) (ω : deRhamModule K A 1) :
    exteriorPower.oneEquiv B Ω[B⁄K] (deRhamMap f 1 ω) =
      onePullback f (exteriorPower.oneEquiv A Ω[A⁄K] ω) := by
  rw [← exteriorPullback_eq]
  have hω : ω ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A 1)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    rw [exteriorPullback, CycleQ2GeometricExteriorSheaf.exteriorMap_wedge,
      exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]
  | zero => simp only [map_zero]
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy]
  | smul a x hx ih => simp only [map_smulₛₗ, RingHom.id_apply, ih]

end Algebra

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2NativeRelativeCotangentFrames (Form)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (W : (threefold φ).Opens)

/-- The actual Sec pullback, written through the original Gamma carrier.
No independent section action is chosen. -/
def gammaPullback (τ : Sec (toBase φ) W →ₐ[K] Sec (toBase φ) W) :
    Γ(threefold φ,W) →ₐ[K] Γ(threefold φ,W) :=
  (canonicalRingEquiv (toBase φ) W).toAlgHom.comp
    (τ.comp (canonicalRingEquiv (toBase φ) W).symm.toAlgHom)

theorem lift_pullback (τ : Sec (toBase φ) W →ₐ[K] Sec (toBase φ) W)
    (n : ℕ) (ω : deRhamSec (toBase φ) W n) :
    lift (toBase φ) n W (deRhamMap τ n ω) =
      deRhamMap (gammaPullback φ W τ) n (lift (toBase φ) n W ω) := by
  have he : (gammaPullback φ W τ).comp (canonicalRingEquiv (toBase φ) W).toAlgHom =
      (canonicalRingEquiv (toBase φ) W).toAlgHom.comp τ := by
    ext a
    exact congrArg (fun b => canonicalRingEquiv (toBase φ) W (τ b))
      ((canonicalRingEquiv (toBase φ) W).symm_apply_apply a)
  change deRhamMap (canonicalRingEquiv (toBase φ) W).toAlgHom n
      (deRhamMap τ n ω) =
    deRhamMap (gammaPullback φ W τ) n
      (deRhamMap (canonicalRingEquiv (toBase φ) W).toAlgHom n ω)
  rw [← LinearMap.comp_apply, ← deRhamMap_comp,
    ← LinearMap.comp_apply, ← deRhamMap_comp, he]

/-- Original ordinary one-form pullback agrees on the entire shared
degree-one carrier, using the actual secToGamma equivalence. -/
theorem ordinaryToSharedOne_pullback
    (τ : Sec (toBase φ) W →ₐ[K] Sec (toBase φ) W) (ω : Form φ W) :
    deRhamMap τ 1 (ordinaryToSharedOne φ W ω) =
      ordinaryToSharedOne φ W (onePullback (gammaPullback φ W τ) ω) := by
  apply (ordinaryToSharedOne φ W).symm.injective
  rw [LinearEquiv.symm_apply_apply, ordinaryToSharedOne_symm, lift_pullback,
    oneEquiv_deRhamMap, ← ordinaryToSharedOne_symm, LinearEquiv.symm_apply_apply]

end CycleQ2NativeOneCarrierPullback

#print axioms CycleQ2NativeOneCarrierPullback.ordinaryToSharedOne_pullback

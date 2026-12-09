import Proposal.NativeRelativeConormalFaces
import Proposal.NativeModuleCech
import Proposal.NativeRelativeCarrier

/-!
# The actual generic conormal presentation on the shared Čech carrier

SOURCE-ONLY: not yet elaborated or kernel checked.

The preceding files constructed the genuine Γ-ring presentation.  Here the
actual secToΓ algebra equivalence and exterior-degree-one equivalence put it
on deRhamSec, the carrier used by the shared native Čech-de Rham bicomplex.
The map is K-linear for the genuine structural scalar action on Euler-kernel
sections.  No Hodge dimension or residue-comparison premise is assumed.

These are degreewise maps and exactness statements.  The separate NativeConormalCechConnecting draft assembles these into the
actual ordered cochain sequence. Its elaboration and the subsequent
cohomological injectivity and equivariance checks remain pending.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2SharedNativeConormalFaces

open AlgebraicGeometry CategoryTheory Opposite
open HodgeComputer.CechDeRham
open scoped KaehlerDifferential
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeCotangentEulerSheaf (ambient conormalMap)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2NativeRelativeCotangentFrames
open CycleQ2NativeRelativeConormalFaces (intersection_exact intersection_surjective)
open CycleQ2ExactFrameThreeDeRham (onePullback exteriorPullback)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2SeedSectionSheafLocal (moduleRes)
open Module

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra

attribute [local instance] structuralModule

/-- The coefficient-module linearity is the actual structural K action. -/
def nativeKLinear (i : Fin 4) (W : (threefold φ).Opens) (hi : W ≤ coordinateOpen φ i) :
    Γ(ambient φ,W) →ₗ[K] Form φ W where
  toFun := nativeForm φ i W hi
  map_add' := nativeForm_add φ i W hi
  map_smul' a s := by
    change nativeForm φ i W hi (sectionCoefficients (toBase φ) W a • s) =
      a • nativeForm φ i W hi s
    rw [nativeForm_smul]
    exact IsScalarTower.algebraMap_smul Γ(threefold φ,W) a (nativeForm φ i W hi s)

private def exteriorLinearEquiv {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) :
    deRhamModule K A p ≃ₗ[K] deRhamModule K B p where
  toFun := deRhamMap e.toAlgHom p
  invFun := deRhamMap e.symm.toAlgHom p
  left_inv ω := by
    change ((deRhamMap e.symm.toAlgHom p).comp (deRhamMap e.toAlgHom p)) ω = ω
    rw [← deRhamMap_comp, AlgEquiv.symm_comp, deRhamMap_id]
    rfl
  right_inv ω := by
    change ((deRhamMap e.toAlgHom p).comp (deRhamMap e.symm.toAlgHom p)) ω = ω
    rw [← deRhamMap_comp, AlgEquiv.comp_symm, deRhamMap_id]
    rfl
  map_add' := (deRhamMap e.toAlgHom p).map_add
  map_smul' := (deRhamMap e.toAlgHom p).map_smul

/-- Actual ordinary Γ one-forms and actual shared Sec one-forms, with all
scalar structures retained. -/
def ordinaryToSharedOne (W : (threefold φ).Opens) :
    Form φ W ≃ₗ[K] deRhamSec (toBase φ) W 1 :=
  ((exteriorPower.oneEquiv Γ(threefold φ,W) Ω[Γ(threefold φ,W)⁄K]).symm.restrictScalars K).trans
    (exteriorLinearEquiv (CycleQ2NativeRelativeCarrier.canonicalRingEquiv (toBase φ) W).symm 1)

theorem ordinaryToSharedOne_symm (W : (threefold φ).Opens)
    (ω : deRhamSec (toBase φ) W 1) :
    (ordinaryToSharedOne φ W).symm ω =
      exteriorPower.oneEquiv Γ(threefold φ,W) Ω[Γ(threefold φ,W)⁄K]
        (CycleQ2NativeRelativeCarrier.lift (toBase φ) 1 W ω) := rfl

private theorem one_equiv_pullback {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (ω : deRhamModule K A 1) :
    exteriorPower.oneEquiv B Ω[B⁄K] (exteriorPullback f 1 ω) =
      onePullback f (exteriorPower.oneEquiv A Ω[A⁄K] ω) := by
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

/-- The degree-one carrier change commutes with the exact section
restrictions used in the shared Čech differential. -/
theorem ordinaryToSharedOne_restrict {V W : (threefold φ).Opens}
    (hW : W ≤ V) (ω : Form φ V) :
    deRhamSecRes (toBase φ) hW 1 (ordinaryToSharedOne φ V ω) =
      ordinaryToSharedOne φ W (onePullback (restrict (toBase φ) hW) ω) := by
  apply (ordinaryToSharedOne φ W).symm.injective
  rw [LinearEquiv.symm_apply_apply, ordinaryToSharedOne_symm]
  rw [← CycleQ2NativeRelativeCarrier.lift_restrict]
  change exteriorPower.oneEquiv Γ(threefold φ,W) Ω[Γ(threefold φ,W)⁄K]
      (exteriorPullback (restrict (toBase φ) hW) 1
        (CycleQ2NativeRelativeCarrier.lift (toBase φ) 1 V
          (ordinaryToSharedOne φ V ω))) =
    onePullback (restrict (toBase φ) hW) ω
  rw [one_equiv_pullback, ← ordinaryToSharedOne_symm, LinearEquiv.symm_apply_apply]

def nativeToSharedOne (i : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) :
    Γ(ambient φ,W) →ₗ[K] deRhamSec (toBase φ) W 1 :=
  (ordinaryToSharedOne φ W).toLinearMap.comp (nativeKLinear φ i W hi)

theorem nativeToSharedOne_apply (i : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (s : Γ(ambient φ,W)) :
    nativeToSharedOne φ i W hi s =
      ordinaryToSharedOne φ W (nativeForm φ i W hi s) := rfl

theorem nativeToSharedOne_change (i j : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (hj : W ≤ coordinateOpen φ j) (s : Γ(ambient φ,W)) :
    nativeToSharedOne φ i W hi s = nativeToSharedOne φ j W hj s := by
  rw [nativeToSharedOne_apply, nativeToSharedOne_apply, nativeForm_change φ i j W hi hj]

theorem nativeToSharedOne_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ coordinateOpen φ i) (hW : W ≤ V) (s : Γ(ambient φ,V)) :
    deRhamSecRes (toBase φ) hW 1 (nativeToSharedOne φ i V hi s) =
      nativeToSharedOne φ i W (hW.trans hi) (moduleRes (ambient φ) hW s) := by
  rw [nativeToSharedOne_apply, ordinaryToSharedOne_restrict,
    nativeForm_restrict, nativeToSharedOne_apply]

theorem shared_intersection_exact (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S) :
    Function.Exact ((conormalMap φ).app (S.inf (coordinateOpen φ)))
      (nativeToSharedOne φ i (S.inf (coordinateOpen φ)) (Finset.inf_le hi)) := by
  intro a
  change ordinaryToSharedOne φ (S.inf (coordinateOpen φ))
      (nativeForm φ i (S.inf (coordinateOpen φ)) (Finset.inf_le hi) a) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact intersection_exact φ i S hi a

theorem shared_intersection_surjective (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S) :
    Function.Surjective
      (nativeToSharedOne φ i (S.inf (coordinateOpen φ)) (Finset.inf_le hi)) :=
  (ordinaryToSharedOne φ (S.inf (coordinateOpen φ))).surjective.comp
    (intersection_surjective φ i S hi)

end CycleQ2SharedNativeConormalFaces


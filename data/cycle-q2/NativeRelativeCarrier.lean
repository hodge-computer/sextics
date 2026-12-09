import Proposal.GenericRelativeSectionAlgebra
import Proposal.GenericOrdinaryExteriorPullback
import HodgeComputer.Constructions.CechDeRham.Local

/-!
# Exact ordinary carrier transport without the incidence construction

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The ring equivalence is the original secToΓ; the exterior map is the original
shared deRhamMap. The restriction identity identifies it with the original
ordinary exterior pullback over Γ. No smoothness, cohomology, or acyclicity
premise is used.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeRelativeCarrier

open AlgebraicGeometry CategoryTheory Opposite
open HodgeComputer.CechDeRham
open CycleQ2ExactFrameThreeDeRham
open CycleQ2GeometricExteriorSheaf
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)

section Algebra
variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]

private theorem shared_wedge (φ : A →ₐ[K] B) (n : ℕ) (v : Fin n → KaehlerDifferential K A) :
    deRhamAlgMap φ (ExteriorAlgebra.ιMulti A n v) =
      ExteriorAlgebra.ιMulti B n (fun i => kaehlerMap φ (v i)) := by
  induction n with
  | zero => simp [ExteriorAlgebra.ιMulti_apply]
  | succ n ih =>
    have succ_wedge {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
        (w : Fin (n + 1) → M) :
        ExteriorAlgebra.ιMulti R (n + 1) w =
          ExteriorAlgebra.ι R (w 0) * ExteriorAlgebra.ιMulti R n (Fin.tail w) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    rw [succ_wedge, succ_wedge, map_mul, deRhamAlgMap_ι, ih]
    rfl

/-- The two ordinary pullbacks agree on the entire exterior power. -/
theorem exteriorPullback_eq (φ : A →ₐ[K] B) (n : ℕ) (ω : deRhamModule K A n) :
    exteriorPullback φ n ω = deRhamMap φ n ω := by
  have hx : ω ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [exteriorPullback, exteriorMap_wedge]
    apply Subtype.ext
    exact (shared_wedge φ n v).symm
  | zero => exact ((exteriorPullback φ n).map_zero).trans (deRhamMap φ n).map_zero.symm
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx =>
    rw [LinearMap.map_smulₛₗ, deRhamMap_smul, hx]
    rfl

end Algebra

variable {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k))

def canonicalRingEquiv (U : X.Opens) :
    letI : Algebra k Γ(X,U) := (sectionCoefficients f U).toAlgebra
    Sec f U ≃ₐ[k] Γ(X,U) := by
  letI : Algebra k Γ(X,U) := (sectionCoefficients f U).toAlgebra
  exact AlgEquiv.ofRingEquiv (f := secToΓ f U) (fun _ => rfl)

def lift (n : ℕ) (U : X.Opens) :
    letI : Algebra k Γ(X,U) := (sectionCoefficients f U).toAlgebra
    deRhamSec f U n →ₗ[k] deRhamModule k Γ(X,U) n := by
  letI : Algebra k Γ(X,U) := (sectionCoefficients f U).toAlgebra
  exact deRhamMap (canonicalRingEquiv f U).toAlgHom n

/-- The original carrier map is invertible in every exterior degree. The
inverse is induced by the inverse of the very same section-ring equivalence. -/
def liftEquiv (n : ℕ) (U : X.Opens) :
    letI : Algebra k Γ(X,U) := (sectionCoefficients f U).toAlgebra
    deRhamSec f U n ≃ₗ[k] deRhamModule k Γ(X,U) n := by
  letI : Algebra k Γ(X,U) := (sectionCoefficients f U).toAlgebra
  exact
    { lift f n U with
      invFun := deRhamMap (canonicalRingEquiv f U).symm.toAlgHom n
      left_inv := by
        intro ω
        change deRhamMap (canonicalRingEquiv f U).symm.toAlgHom n
          (deRhamMap (canonicalRingEquiv f U).toAlgHom n ω) = ω
        rw [← LinearMap.comp_apply, ← deRhamMap_comp, AlgEquiv.symm_comp,
          deRhamMap_id, LinearMap.id_apply]
      right_inv := by
        intro ω
        change deRhamMap (canonicalRingEquiv f U).toAlgHom n
          (deRhamMap (canonicalRingEquiv f U).symm.toAlgHom n ω) = ω
        rw [← LinearMap.comp_apply, ← deRhamMap_comp, AlgEquiv.comp_symm,
          deRhamMap_id, LinearMap.id_apply] }

theorem lift_bijective (n : ℕ) (U : X.Opens) :
    Function.Bijective (lift f n U) := (liftEquiv f n U).bijective

theorem lift_restrict {V W : X.Opens} (h : V ≤ W) (n : ℕ)
    (x : deRhamSec f W n) :
    letI : Algebra k Γ(X,W) := (sectionCoefficients f W).toAlgebra
    letI : Algebra k Γ(X,V) := (sectionCoefficients f V).toAlgebra
    exteriorPullback (restrict f h) n (lift f n W x) =
      lift f n V (deRhamSecRes f h n x) := by
  letI : Algebra k Γ(X,W) := (sectionCoefficients f W).toAlgebra
  letI : Algebra k Γ(X,V) := (sectionCoefficients f V).toAlgebra
  let w : Sec f W →ₐ[k] Γ(X,W) := (canonicalRingEquiv f W).toAlgHom
  let v : Sec f V →ₐ[k] Γ(X,V) := (canonicalRingEquiv f V).toAlgHom
  let ρ := restrict f h
  let σ := secRes f h
  have hs : ρ.comp w = v.comp σ := by ext a; rfl
  have h₁ := LinearMap.congr_fun (deRhamMap_comp ρ w n) x
  have h₂ := LinearMap.congr_fun (deRhamMap_comp v σ n) x
  change exteriorPullback ρ n (deRhamMap w n x) = deRhamMap v n (deRhamMap σ n x)
  exact (exteriorPullback_eq ρ n _).trans
    (h₁.symm.trans ((congrArg (fun g : Sec f W →ₐ[k] Γ(X,V) => deRhamMap g n x) hs).trans h₂))

end CycleQ2NativeRelativeCarrier

#print axioms CycleQ2NativeRelativeCarrier.canonicalRingEquiv
#print axioms CycleQ2NativeRelativeCarrier.exteriorPullback_eq
#print axioms CycleQ2NativeRelativeCarrier.liftEquiv
#print axioms CycleQ2NativeRelativeCarrier.lift_restrict

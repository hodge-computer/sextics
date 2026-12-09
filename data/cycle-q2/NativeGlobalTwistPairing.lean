import Proposal.GenericGlobalTwistCoordinates
import Proposal.NativeTorusCubicTraceBridge

/-!
# The actual global-section pairing with negative top twist classes

SOURCE-ONLY: not yet elaborated or kernel checked.

A genuine global section of O(n), obtained by the existing sheaf gluing map,
acts by a genuine morphism O(-n) → O(0).  Naturality preserves the original
four-open boundary.  The pairing here is therefore the original native trace
of an actual product of sections, descended to the original top quotient.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeGlobalTwistPairing

open AlgebraicGeometry CategoryTheory Opposite
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient coordinateOpen)
open CycleQ2HodgeAtlasLine (component component_injective component_add component_smul)
open CycleQ2HodgeThreefoldTwist (twist cocycle product product_component product_frame
  product_restrict chartFrame)
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_comp)
open CycleQ2HodgeTwistAnchor (torus torus_le commonCoefficient)
open CycleQ2HodgeTwistTorusChart (nativeLaurentSections globalSections)
open CycleQ2HodgeTwistCoordinates (nativeTopBoundary nativeTopSectionTrace)
open CycleQ2HodgeTwistCech (sections restrict)
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2NativeNegativeTwistPairing
open CycleQ2NativeTorusCubicTraceBridge

variable {R : Type} [CommRing R]
    (φ : CoeffRing →+* R)

/-- Actual multiplication by the restriction of a fixed global twist section. -/
def globalMultiplySection (n k m : ℤ) (hm : n + k = m)
    (p : Γ(twist φ n,⊤)) (V : (threefold φ).Opens) :
    Γ(twist φ k,V) →ₗ[Γ(threefold φ,V)] Γ(twist φ m,V) where
  toFun s := product φ n k m hm V (moduleRes (twist φ n) le_top p) s
  map_add' s t := by
    apply component_injective (cocycle φ m) V
    intro i
    let u := moduleRes (twist φ n) (show V ≤ ⊤ from le_top) p
    calc
      component (cocycle φ m) i V (product φ n k m hm V u (s + t)) =
          component (cocycle φ n) i V u * component (cocycle φ k) i V (s + t) :=
        product_component φ n k m hm i V u (s + t)
      _ = component (cocycle φ n) i V u *
          (component (cocycle φ k) i V s + component (cocycle φ k) i V t) :=
        congrArg (fun x => component (cocycle φ n) i V u * x)
          (component_add (cocycle φ k) i V s t)
      _ = component (cocycle φ n) i V u * component (cocycle φ k) i V s +
          component (cocycle φ n) i V u * component (cocycle φ k) i V t :=
        mul_add _ _ _
      _ = component (cocycle φ m) i V (product φ n k m hm V u s) +
          component (cocycle φ m) i V (product φ n k m hm V u t) :=
        congrArg₂ (· + ·) (product_component φ n k m hm i V u s).symm
          (product_component φ n k m hm i V u t).symm
      _ = component (cocycle φ m) i V
          (product φ n k m hm V u s + product φ n k m hm V u t) :=
        (component_add (cocycle φ m) i V _ _).symm
  map_smul' a s := by
    apply component_injective (cocycle φ m) V
    intro i
    let u := moduleRes (twist φ n) (show V ≤ ⊤ from le_top) p
    let a₀ := CycleQ2HodgeAtlasLine.restrictRing (X := threefold φ)
      (show V ⊓ coordinateOpen φ i ≤ V from inf_le_left) a
    calc
      component (cocycle φ m) i V (product φ n k m hm V u (a • s)) =
          component (cocycle φ n) i V u * component (cocycle φ k) i V (a • s) :=
        product_component φ n k m hm i V u (a • s)
      _ = component (cocycle φ n) i V u * (a₀ * component (cocycle φ k) i V s) :=
        congrArg (fun x => component (cocycle φ n) i V u * x)
          (component_smul (cocycle φ k) i V a s)
      _ = a₀ * (component (cocycle φ n) i V u * component (cocycle φ k) i V s) :=
        mul_left_comm _ _ _
      _ = a₀ * component (cocycle φ m) i V (product φ n k m hm V u s) :=
        congrArg (fun x => a₀ * x) (product_component φ n k m hm i V u s).symm
      _ = component (cocycle φ m) i V (a • product φ n k m hm V u s) :=
        (component_smul (cocycle φ m) i V a _).symm

/-- This multiplication is a morphism of the original sheaves of modules. -/
def globalMultiply (n k m : ℤ) (hm : n + k = m) (p : Γ(twist φ n,⊤)) :
    twist φ k ⟶ twist φ m where
  val.app O := ModuleCat.ofHom (globalMultiplySection φ n k m hm p O.unop)
  val.naturality {O P} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change Γ(twist φ k, O.unop) at s
    change product φ n k m hm P.unop
        (moduleRes (twist φ n) le_top p)
        (moduleRes (twist φ k) (leOfHom f.unop) s) =
      moduleRes (twist φ m) (leOfHom f.unop)
        (product φ n k m hm O.unop (moduleRes (twist φ n) le_top p) s)
    rw [product_restrict, moduleRes_comp]

theorem globalMultiply_frame (n k m : ℤ) (hm : n + k = m)
    (p : Γ(twist φ n,⊤)) (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ coordinateOpen φ i) (s : Γ(twist φ k,V)) :
    chartFrame φ m i V hi ((globalMultiply φ n k m hm p).app V s) =
      chartFrame φ n i V hi (moduleRes (twist φ n) le_top p) *
        chartFrame φ k i V hi s :=
  product_frame φ n k m hm i V hi _ _

/-- The scalar action is the existing structural coefficient action on the torus. -/
def globalMultiplyLinear (n k m : ℤ) (hm : n + k = m)
    (p : Γ(twist φ n,⊤)) :
    Γ(twist φ k,torus φ) →ₗ[R] Γ(twist φ m,torus φ) where
  toFun := (globalMultiply φ n k m hm p).app (torus φ)
  map_add' := ((globalMultiply φ n k m hm p).app (torus φ)).hom.map_add
  map_smul' := by
    intro a s
    change (globalMultiply φ n k m hm p).app (torus φ)
        (commonCoefficient φ a • s) =
      commonCoefficient φ a • (globalMultiply φ n k m hm p).app (torus φ) s
    exact Scheme.Modules.Hom.app_smul (globalMultiply φ n k m hm p) _ _

variable [Nontrivial R] (h : IsUnit (φ vertexCoefficient))

def globalPairedSection (n : ℤ) (p : Γ(twist φ n,⊤)) :
    Γ(twist φ (-n),torus φ) →ₗ[R] R :=
  (nativeTraceLinear φ h).comp (globalMultiplyLinear φ n (-n) 0 (by omega) p)

/-- Boundary annihilation is proved using the actual multiplication morphism. -/
theorem globalPairedSection_boundary (n : ℤ) (p : Γ(twist φ n,⊤))
    (s : Γ(twist φ (-n),torus φ))
    (hs : s ∈ nativeBoundarySubmodule φ h (-n)) :
    globalPairedSection φ h n p s = 0 := by
  have hs' : s ∈ (nativeTopBoundary
      (F := CycleQ2HodgeTwistTorusChart.F φ (-n))
      (U := coordinateOpen φ)).range := by
    change s ∈ (nativeBoundarySubmodule φ h (-n)).toAddSubgroup at hs
    rw [nativeBoundarySubmodule_toAddSubgroup] at hs
    exact hs
  obtain ⟨c, rfl⟩ := hs'
  change nativeTopSectionTrace (nativeLaurentSections φ h 0)
    ((globalMultiply φ n (-n) 0 (by omega) p).app (torus φ)
      (nativeTopBoundary c)) = 0
  rw [moduleHom_nativeTopBoundary]
  exact (CycleQ2HodgeTwistCoordinates.native_top_mem_boundary_iff_trace_zero
    (nativeLaurentSections φ h 0) _).mp ⟨_, rfl⟩

/-- The original native negative-twist top quotient paired with an actual
global section. No unspecified boundary or trace compatibility is assumed. -/
def globalPairing (n : ℤ) (p : Γ(twist φ n,⊤)) :
    NativeTopLinearQuotient φ h (-n) →ₗ[R] R :=
  (nativeBoundarySubmodule φ h (-n)).liftQ (globalPairedSection φ h n p)
    (by intro s hs; exact globalPairedSection_boundary φ h n p s hs)

@[simp] theorem globalPairing_mk (n : ℤ) (p : Γ(twist φ n,⊤))
    (s : Γ(twist φ (-n),torus φ)) :
    globalPairing φ h n p ((nativeBoundarySubmodule φ h (-n)).mkQ s) =
      globalPairedSection φ h n p s := rfl

/-- The pairing is computed in the very same native localized cubic. -/
theorem globalPairedSection_cubic (n : ℤ) (p : Γ(twist φ n,⊤))
    (s : Γ(twist φ (-n),torus φ)) :
    globalPairedSection φ h n p s =
      CycleQ2TorusCubicTrace.residueTrace φ 0 h fullInverted
        (nativeToCubic φ h n (moduleRes (twist φ n) le_top p) *
          nativeToCubic φ h (-n) s) := by
  change nativeTraceLinear φ h
      (product φ n (-n) 0 (by omega) (torus φ)
        (moduleRes (twist φ n) le_top p) s) = _
  rw [← nativeToCubic_trace, nativeToCubic_product]

end CycleQ2NativeGlobalTwistPairing

#print axioms CycleQ2NativeGlobalTwistPairing.globalPairing
#print axioms CycleQ2NativeGlobalTwistPairing.globalPairedSection_cubic

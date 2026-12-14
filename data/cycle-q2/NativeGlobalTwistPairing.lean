import Proposal.GeometricHodgeTwistTorus
import Proposal.NativeNegativeTwistPairing
import Proposal.GenericGlobalTwistCoordinates

/-!
# The trace pairing between opposite twists on the cubic chart

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Bind the homogeneous native top trace to the same localized cubic trace

This compares actual maps: the four-coordinate homogeneous Laurent coefficient
and the three-coordinate residue coefficient of the original localized cubic.
It also computes the negative-twist pairing through the original polynomial
multiplication map. The next global perfection step can therefore use the
explicit cubic dual elements without substituting a different trace.
-/

noncomputable section

namespace CycleQ2NativeTorusCubicTraceBridge

open AlgebraicGeometry CategoryTheory Module
open CycleQ2HodgeTwistCech
open CycleQ2HodgeTwistDehom
open CycleQ2HodgeTwistLocalization
open CycleQ2SeedCechLocalization (coordinateLocalization localizationToLaurent)
open CycleQ2HodgeTwistFaces (face_inf sectionsEquiv)
open CycleQ2HodgeTwistCubicFaces (faceStage structureCoordinates twistCoordinates)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient cone grade)
open CycleQ2HodgeThreefoldTwist (twist chartFrame product multiply)
open CycleQ2HodgeTwistAnchor (torus torus_le)
open CycleQ2HodgeTwistTorusChart (nativeLaurentSections)
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2NativeNegativeTwistPairing
open CycleQ2TorusCubicTrace (Cubic powerBasis residueTrace)

variable {R : Type} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
/-- Dehomogenizing a homogeneous exponent reads the identical coefficient
in the actual localization of the polynomial base. -/
theorem intersectionCoordinates_allowed_coeff
    (i : Vertex) (S : Finset Vertex) (hi : i ∈ S) (k : ℤ)
    (p : sections R k S) (j : Fin 3) (e : Exp) (he : Allowed k S j e) :
    (localizationToLaurent R (inverted i S)
      (intersectionCoordinates R i S k hi p j)).coeff
        (fun q => e (i.succAbove q)) = p.val j e := by
  let a : {e : Exp // Allowed k S j e} := ⟨e, he⟩
  let b := exponentEquiv k j i S hi a
  change localizationOffset R i S
      (intersectionCoordinates R i S k hi p j) b = p.val j e
  change localizationOffset R i S
      ((localizationOffset R i S).symm (chartCoordinates k i S hi p j)) b =
    p.val j e
  rw [AddEquiv.apply_symm_apply]
  change (p.val j).subtypeDomain (Allowed k S j)
      ((exponentEquiv k j i S hi).symm
        (exponentEquiv k j i S hi a)) = p.val j e
  rw [Equiv.symm_apply_apply]
  rfl

variable (φ : CoeffRing →+* R) (h : IsUnit (φ vertexCoefficient))

abbrev fullInverted : Finset (Fin 3) := inverted 0 (Finset.univ : Finset Vertex)

/-- The original ring equivalences on the full projective torus. -/
def frameToCubic :
    Γ(threefold φ, torus φ) ≃+* Cubic φ 0 h fullInverted :=
  (CycleQ2GeometricProjectiveCurve.Twisted.resEquiv (threefold φ).sheaf
    (face_inf φ 0 Finset.univ (Finset.mem_univ 0)).le
    (face_inf φ 0 Finset.univ (Finset.mem_univ 0)).ge).trans
      ((sectionsEquiv φ 0 fullInverted).symm.trans (faceStage φ 0 h fullInverted))

/-- A twisted section is evaluated in the zeroth homogeneous frame and then
in the exact localized cubic of that frame. -/
def nativeToCubic (k : ℤ) :
    Γ(twist φ k, torus φ) ≃+ Cubic φ 0 h fullInverted :=
  (chartFrame φ k 0 (torus φ) (torus_le φ 0)).toAddEquiv.trans
    (frameToCubic φ h).toAddEquiv

theorem nativeToCubic_coordinates (k : ℤ)
    (s : Γ(twist φ k, torus φ)) (j : Fin 3) :
    (powerBasis φ 0 h fullInverted).repr (nativeToCubic φ h k s) j =
      intersectionCoordinates R 0 Finset.univ k (Finset.mem_univ 0)
        (torusCoordinates φ h k s) j := by
  exact (congrFun
    ((intersectionCoordinates R 0 Finset.univ k (Finset.mem_univ 0)).apply_symm_apply
      ((powerBasis φ 0 h fullInverted).equivFun (nativeToCubic φ h k s))) j).symm

/-- The actual cubic residue trace equals the original homogeneous native
top trace, including the three Laurent exponents -1. -/
theorem nativeToCubic_trace (s : Γ(twist φ 0, torus φ)) :
    residueTrace φ 0 h fullInverted (nativeToCubic φ h 0 s) =
      nativeTraceLinear φ h s := by
  let p := torusCoordinates φ h 0 s
  have he : Allowed 0 (Finset.univ : Finset Vertex) (2 : Fin 3) negativeExponent := by
    constructor
    · norm_num [Fin.sum_univ_four, negativeExponent]
    · intro i hi
      exact Finset.mem_univ i
  have hc := intersectionCoordinates_allowed_coeff
    0 Finset.univ (Finset.mem_univ 0) 0 p 2 negativeExponent he
  rw [← nativeToCubic_coordinates φ h 0 s 2] at hc
  change (localizationToLaurent R fullInverted
      ((powerBasis φ 0 h fullInverted).repr (nativeToCubic φ h 0 s) 2)).coeff
        (fun _ => -1) =
    (CycleQ2HodgeTwistCoordinates.nativeTopCoordinates
      (nativeLaurentSections φ h 0) s).val 2 negativeExponent
  rw [← torusCoordinates_eq_nativeTopCoordinates φ h 0 s]
  exact hc

omit [Nontrivial R] in
/-- Multiplication of native twist sections is multiplication in the same
localized cubic after the original chart-frame maps. -/
theorem nativeToCubic_product (k l m : ℤ) (hm : k + l = m)
    (s : Γ(twist φ k, torus φ)) (t : Γ(twist φ l, torus φ)) :
    nativeToCubic φ h m (product φ k l m hm (torus φ) s t) =
      nativeToCubic φ h k s * nativeToCubic φ h l t := by
  change frameToCubic φ h
      (chartFrame φ m 0 (torus φ) (torus_le φ 0)
        (product φ k l m hm (torus φ) s t)) =
    frameToCubic φ h (chartFrame φ k 0 (torus φ) (torus_le φ 0) s) *
      frameToCubic φ h (chartFrame φ l 0 (torus φ) (torus_le φ 0) t)
  rw [CycleQ2HodgeThreefoldTwist.product_frame, map_mul]

/-- The actual homogeneous polynomial in the same normalized chart ring. -/
def polynomialInCubic {n : ℕ} (p : cone φ) (hp : p ∈ grade φ n) :
    Cubic φ 0 h fullInverted :=
  frameToCubic φ h
    (CycleQ2HodgeTwistRatios.normalized φ 0 p hp (torus φ) (torus_le φ 0))

omit [Nontrivial R] in
theorem nativeToCubic_multiply {n : ℕ} (p : cone φ) (hp : p ∈ grade φ n)
    (s : Γ(twist φ (-(n : ℤ)), torus φ)) :
    nativeToCubic φ h 0
        ((multiply φ p hp (-(n : ℤ)) 0 (by omega)).app (torus φ) s) =
      polynomialInCubic φ h p hp * nativeToCubic φ h (-(n : ℤ)) s := by
  change frameToCubic φ h
      (chartFrame φ 0 0 (torus φ) (torus_le φ 0)
        ((multiply φ p hp (-(n : ℤ)) 0 (by omega)).app (torus φ) s)) =
    polynomialInCubic φ h p hp *
      frameToCubic φ h
        (chartFrame φ (-(n : ℤ)) 0 (torus φ) (torus_le φ 0) s)
  rw [CycleQ2HodgeThreefoldTwist.multiply_frame, map_mul]
  rfl

/-- Source-bound evaluation of the constructed global quotient pairing:
the original polynomial, original cubic, and original residue trace all agree. -/
theorem pairedNativeSection_cubic {n : ℕ} (p : cone φ) (hp : p ∈ grade φ n)
    (s : Γ(twist φ (-(n : ℤ)), torus φ)) :
    pairedNativeSection φ h p hp s =
      residueTrace φ 0 h fullInverted
        (polynomialInCubic φ h p hp * nativeToCubic φ h (-(n : ℤ)) s) := by
  change nativeTraceLinear φ h
      ((multiply φ p hp (-(n : ℤ)) 0 (by omega)).app (torus φ) s) = _
  rw [← nativeToCubic_trace, nativeToCubic_multiply]

end CycleQ2NativeTorusCubicTraceBridge
end

/-!
## The actual global-section pairing with negative top twist classes

A genuine global section of O(n), obtained by the existing sheaf gluing map,
acts by a genuine morphism O(-n) → O(0).  Naturality preserves the original
four-open boundary.  The pairing here is therefore the original native trace
of an actual product of sections, descended to the original top quotient.
-/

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

end

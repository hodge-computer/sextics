import Proposal.GeometricHodgeTwistTorus
import Proposal.NativeNegativeTwistPairing

/-!
# Bind the homogeneous native top trace to the same localized cubic trace

SOURCE-ONLY: not yet elaborated or kernel checked.

This compares actual maps: the four-coordinate homogeneous Laurent coefficient
and the three-coordinate residue coefficient of the original localized cubic.
It also computes the negative-twist pairing through the original polynomial
multiplication map. The next global perfection step can therefore use the
explicit cubic dual elements without substituting a different trace.
-/

set_option autoImplicit false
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
  change (powerBasis φ 0 h fullInverted).repr (nativeToCubic φ h k s) j =
    intersectionCoordinates R 0 Finset.univ k (Finset.mem_univ 0)
      ((intersectionCoordinates R 0 Finset.univ k (Finset.mem_univ 0)).symm
        ((powerBasis φ 0 h fullInverted).equivFun (nativeToCubic φ h k s))) j
  rw [AddEquiv.apply_symm_apply]
  rfl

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

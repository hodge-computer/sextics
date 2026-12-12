import Proposal.NativeGlobalTwistPairing
import Proposal.NativeStructureTraceLinear
import Proposal.NativeSixTwistAction
import Proposal.NativeTwistPolynomialAction
import Proposal.NativeStructureTraceAction

/-!
# The actual sixth-twist quotient and its trace character

SOURCE-ONLY: elaboration and independent kernel replay are pending.

The action below is induced by the original scheme pullback on the four
coordinate intersections. Its preservation of the original top boundary is
proved using the actual restriction maps. The original product trace then
shows that a fixed negative-sixth class pairs to zero with every homogeneous
sextic whose original polynomial character differs from the structure-trace
character. No replacement diagonal action or compatibility premise is used.

This is a statement about the original twist quotient. The conormal map
from the shared one-form cohomology into this quotient is a separate step.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeSixTwistPairingEquivariance

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham (secStrHom)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
  (threefold vertexCoefficient coordinateOpen quotient quotient_mem_grade toBase)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2HodgeThreefoldTwist
  (twist chartFrame product product_frame homogeneousSection homogeneousSection_restrict)
open CycleQ2HodgeTwistAnchor (torus torus_le commonCoefficient)
open CycleQ2HodgeTwistCoordinates (NativeTopFaces nativeTopBoundary)
open CycleQ2HodgeTwistTorusChart
  (structureTopSectionTrace structureTopSectionTrace_mul_constant twistTopSectionTrace_frame)
open CycleQ2SeedSectionSheafLocal (moduleRes)
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2NativeNegativeTwistPairing
open CycleQ2NativeGlobalTwistPairing
open CycleQ2NativeStructureTraceLinear (commonCoefficient_eq_structural)
open CycleQ2NativeStructureTraceAction
  (facePull torusPull_constant structureTrace_pullback)
open CycleQ2NativeSixTwistAction
  (positivePull negativePull positivePull_frame negativePull_frame
    negativePull_smul negativePull_restrict positivePull_homogeneous_eigen)

variable {K : Type} [Field K] (φ : CoeffRing →+* K) (z : K) (hz : z^3 = 1)

/-- The original negative-sixth torus pullback is linear for the actual
structural coefficient field, since the scheme automorphism fixes that field. -/
def negativeLinear : Γ(twist φ (-6),torus φ) →ₗ[K] Γ(twist φ (-6),torus φ) where
  toFun := negativePull φ z hz Finset.univ 0 (Finset.mem_univ 0)
  map_add' := (negativePull φ z hz Finset.univ 0 (Finset.mem_univ 0)).map_add
  map_smul' a s := by
    change negativePull φ z hz Finset.univ 0 (Finset.mem_univ 0)
        (commonCoefficient φ a • s) =
      commonCoefficient φ a • negativePull φ z hz Finset.univ 0 (Finset.mem_univ 0) s
    rw [negativePull_smul, torusPull_constant]

private def faceAnchor (i : Fin 4) : Fin 4 := if i = 0 then 1 else 0

private theorem faceAnchor_mem (i : Fin 4) : faceAnchor i ∈ Finset.univ.erase i := by
  by_cases hi : i = 0
  · subst i
    decide
  · simp [faceAnchor, hi, Ne.symm hi]

private theorem boundaryLe (i : Fin 4) :
    torus φ ≤ (Finset.univ.erase i).inf (coordinateOpen φ) :=
  Finset.le_inf (fun j _ => Finset.inf_le (Finset.mem_univ j))

private def negativeFaces
    (c : NativeTopFaces (F := CycleQ2HodgeTwistTorusChart.F φ (-6))
      (U := coordinateOpen φ)) :
    NativeTopFaces (F := CycleQ2HodgeTwistTorusChart.F φ (-6))
      (U := coordinateOpen φ) :=
  fun i => negativePull φ z hz (Finset.univ.erase i) (faceAnchor i) (faceAnchor_mem i) (c i)

/-- The actual pullback of a literal four-face boundary is again that
literal boundary, with each face pulled back on its own original open. -/
theorem negativeLinear_boundary
    (c : NativeTopFaces (F := CycleQ2HodgeTwistTorusChart.F φ (-6))
      (U := coordinateOpen φ)) :
    negativeLinear φ z hz (nativeTopBoundary c) =
      nativeTopBoundary (negativeFaces φ z hz c) := by
  have hr (i : Fin 4) :
      negativeLinear φ z hz (moduleRes (twist φ (-6)) (boundaryLe φ i) (c i)) =
        moduleRes (twist φ (-6)) (boundaryLe φ i) (negativeFaces φ z hz c i) :=
    (negativePull_restrict φ z hz (Finset.univ.erase i) Finset.univ
      (by intro j _; exact Finset.mem_univ j)
      (faceAnchor i) 0 (faceAnchor_mem i) (Finset.mem_univ 0) (c i)).symm
  change negativeLinear φ z hz
      (moduleRes (twist φ (-6)) (boundaryLe φ 0) (c 0) -
        moduleRes (twist φ (-6)) (boundaryLe φ 1) (c 1) +
        moduleRes (twist φ (-6)) (boundaryLe φ 2) (c 2) -
        moduleRes (twist φ (-6)) (boundaryLe φ 3) (c 3)) =
    moduleRes (twist φ (-6)) (boundaryLe φ 0) (negativeFaces φ z hz c 0) -
      moduleRes (twist φ (-6)) (boundaryLe φ 1) (negativeFaces φ z hz c 1) +
      moduleRes (twist φ (-6)) (boundaryLe φ 2) (negativeFaces φ z hz c 2) -
      moduleRes (twist φ (-6)) (boundaryLe φ 3) (negativeFaces φ z hz c 3)
  rw [map_sub, map_add, map_sub, hr, hr, hr, hr]

variable (h : IsUnit (φ vertexCoefficient))

theorem negativeLinear_preserves_boundary (s : Γ(twist φ (-6),torus φ))
    (hs : s ∈ nativeBoundarySubmodule φ h (-6)) :
    negativeLinear φ z hz s ∈ nativeBoundarySubmodule φ h (-6) := by
  change s ∈ (nativeBoundarySubmodule φ h (-6)).toAddSubgroup at hs
  rw [nativeBoundarySubmodule_toAddSubgroup] at hs
  obtain ⟨c, rfl⟩ := hs
  change negativeLinear φ z hz (nativeTopBoundary c) ∈
    (nativeBoundarySubmodule φ h (-6)).toAddSubgroup
  rw [nativeBoundarySubmodule_toAddSubgroup]
  exact ⟨negativeFaces φ z hz c, (negativeLinear_boundary φ z hz c).symm⟩

/-- The quotient action is induced by the original projective automorphism
and the original boundary submodule. -/
def negativeQuotientPull : Module.End K (NativeTopLinearQuotient φ h (-6)) :=
  (nativeBoundarySubmodule φ h (-6)).mapQ (nativeBoundarySubmodule φ h (-6))
    (negativeLinear φ z hz)
    (fun s hs => negativeLinear_preserves_boundary φ z hz h s hs)

@[simp] theorem negativeQuotientPull_mk (s : Γ(twist φ (-6),torus φ)) :
    negativeQuotientPull φ z hz h ((nativeBoundarySubmodule φ h (-6)).mkQ s) =
      (nativeBoundarySubmodule φ h (-6)).mkQ (negativeLinear φ z hz s) := rfl

private theorem productTrace_frame
    (p : Γ(twist φ 6,torus φ)) (s : Γ(twist φ (-6),torus φ)) :
    nativeTraceLinear φ h (product φ 6 (-6) 0 (by decide) (torus φ) p s) =
      structureTopSectionTrace φ h
        (chartFrame φ 6 0 (torus φ) (torus_le φ 0) p *
          chartFrame φ (-6) 0 (torus φ) (torus_le φ 0) s) := by
  rw [nativeTraceLinear_eq, twistTopSectionTrace_frame, product_frame]

/-- Covariance of the actual product, with positive section first as in
the native global pairing. -/
theorem productTrace_pullback
    (p : Γ(twist φ 6,torus φ)) (s : Γ(twist φ (-6),torus φ)) :
    nativeTraceLinear φ h
        (product φ 6 (-6) 0 (by decide) (torus φ)
          (positivePull φ z hz Finset.univ 0 (Finset.mem_univ 0) p)
          (negativeLinear φ z hz s)) =
      z * nativeTraceLinear φ h (product φ 6 (-6) 0 (by decide) (torus φ) p s) := by
  rw [productTrace_frame]
  change structureTopSectionTrace φ h
      (chartFrame φ 6 0 (torus φ) (torus_le φ 0)
          (positivePull φ z hz Finset.univ 0 (Finset.mem_univ 0) p) *
        chartFrame φ (-6) 0 (torus φ) (torus_le φ 0)
          (negativePull φ z hz Finset.univ 0 (Finset.mem_univ 0) s)) = _
  rw [positivePull_frame, negativePull_frame, ← map_mul, structureTrace_pullback,
    productTrace_frame]

private theorem productTrace_smul_left (a : K)
    (p : Γ(twist φ 6,torus φ)) (s : Γ(twist φ (-6),torus φ)) :
    nativeTraceLinear φ h
        (product φ 6 (-6) 0 (by decide) (torus φ) (commonCoefficient φ a • p) s) =
      a * nativeTraceLinear φ h (product φ 6 (-6) 0 (by decide) (torus φ) p s) := by
  rw [productTrace_frame, (chartFrame φ 6 0 (torus φ) (torus_le φ 0)).map_smul]
  change structureTopSectionTrace φ h
      ((commonCoefficient φ a * chartFrame φ 6 0 (torus φ) (torus_le φ 0) p) *
        chartFrame φ (-6) 0 (torus φ) (torus_le φ 0) s) = _
  rw [mul_assoc, structureTopSectionTrace_mul_constant, productTrace_frame]

/-- A homogeneous polynomial's original graded eigencharacter enters the
same native pairing; the structure-trace character appears on the other side. -/
theorem pairedNativeSection_character
    (p : MvPolynomial (Fin 5) K) (hp : p.IsWeightedHomogeneous geometricWeight 6)
    (c : K) (hc : CycleQ2SeedCyclicAction.polynomialAction z p = C c * p)
    (s : Γ(twist φ (-6),torus φ)) :
    c * pairedNativeSection φ h (quotient φ p) (quotient_mem_grade φ p hp)
        (negativeLinear φ z hz s) =
      z * pairedNativeSection φ h (quotient φ p) (quotient_mem_grade φ p hp) s := by
  let t := homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) (torus φ)
  have ht := positivePull_homogeneous_eigen φ z hz p hp c hc
    Finset.univ 0 (Finset.mem_univ 0)
  change positivePull φ z hz Finset.univ 0 (Finset.mem_univ 0) t =
    CycleQ2SmoothRelativeFrames.sectionCoefficients (toBase φ) (torus φ) c • t at ht
  rw [← commonCoefficient_eq_structural φ] at ht
  have he := productTrace_pullback φ z hz h t s
  rw [ht, productTrace_smul_left] at he
  exact he

/-- Fixed classes in the original negative-sixth quotient pair only with
the original positive character equal to z. -/
theorem nativePairing_nonmatching_character
    (p : MvPolynomial (Fin 5) K) (hp : p.IsWeightedHomogeneous geometricWeight 6)
    (c : K) (hc : CycleQ2SeedCyclicAction.polynomialAction z p = C c * p)
    (hne : c ≠ z) (q : NativeTopLinearQuotient φ h (-6))
    (hq : negativeQuotientPull φ z hz h q = q) :
    nativeNegativeTwistPairing φ h (quotient φ p) (quotient_mem_grade φ p hp) q = 0 := by
  obtain ⟨s, rfl⟩ := (nativeBoundarySubmodule φ h (-6)).mkQ_surjective q
  have hs : negativeLinear φ z hz s - s ∈ nativeBoundarySubmodule φ h (-6) := by
    apply (Submodule.Quotient.eq (nativeBoundarySubmodule φ h (-6))).mp
    exact hq
  have hb := pairedNativeSection_boundary φ h (quotient φ p)
    (quotient_mem_grade φ p hp) (negativeLinear φ z hz s - s) hs
  rw [map_sub] at hb
  have he := pairedNativeSection_character φ z hz h p hp c hc s
  rw [sub_eq_zero.mp hb] at he
  have hzv : (c - z) * pairedNativeSection φ h (quotient φ p)
      (quotient_mem_grade φ p hp) s = 0 := by
    rw [sub_mul]
    exact sub_eq_zero.mpr he
  exact (mul_eq_zero.mp hzv).resolve_left (sub_ne_zero.mpr hne)

/-- Covariance for every original weighted homogeneous sextic, using the
original polynomial substitution and the original section action. -/
theorem homogeneousPairing_covariant
    (p : CycleQ2NativeHomogeneousSectionLinear.PolynomialSpace (K := K) 6)
    (q : NativeTopLinearQuotient φ h (-6)) :
    homogeneousPairing φ h 6 (CycleQ2NativeTwistPolynomialAction.polynomialLinear z 6 p)
        (negativeQuotientPull φ z hz h q) =
      z * homogeneousPairing φ h 6 p q := by
  obtain ⟨s, rfl⟩ := (nativeBoundarySubmodule φ h (-6)).mkQ_surjective q
  let t := CycleQ2NativeHomogeneousSectionLinear.sectionLinear φ 6 (torus φ) p
  have ha : positivePull φ z hz Finset.univ 0 (Finset.mem_univ 0) t =
      CycleQ2NativeHomogeneousSectionLinear.sectionLinear φ 6 (torus φ)
        (CycleQ2NativeTwistPolynomialAction.polynomialLinear z 6 p) :=
    (CycleQ2NativeSixTwistAction.twistPull_six φ z hz Finset.univ 0
      (Finset.mem_univ 0) t).symm.trans
        (CycleQ2NativeTwistPolynomialAction.faceLinear_section_action φ z hz 6
          Finset.univ 0 (Finset.mem_univ 0) p.val p.property)
  have he := productTrace_pullback φ z hz h t s
  rw [ha] at he
  exact he

/-- A fixed original native class gives a functional of character one
on the actual entire weighted polynomial space. -/
theorem homogeneousPairing_fixed_covariant
    (p : CycleQ2NativeHomogeneousSectionLinear.PolynomialSpace (K := K) 6)
    (q : NativeTopLinearQuotient φ h (-6))
    (hq : negativeQuotientPull φ z hz h q = q) :
    pairingIntoHomogeneousDual φ h 6 q
        (CycleQ2NativeTwistPolynomialAction.polynomialLinear z 6 p) =
      z • pairingIntoHomogeneousDual φ h 6 q p := by
  have he := homogeneousPairing_covariant φ z hz h p q
  rw [hq] at he
  exact he

/-- The homogeneous specialization is literally the pairing used by the
native global class-separation construction. -/
theorem globalPairing_homogeneous
    (p : MvPolynomial (Fin 5) K) (hp : p.IsWeightedHomogeneous geometricWeight 6)
    (q : NativeTopLinearQuotient φ h (-6)) :
    globalPairing φ h 6
        (homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) ⊤) q =
      nativeNegativeTwistPairing φ h (quotient φ p) (quotient_mem_grade φ p hp) q := by
  obtain ⟨s, rfl⟩ := (nativeBoundarySubmodule φ h (-6)).mkQ_surjective q
  change nativeTraceLinear φ h
      (product φ 6 (-6) 0 (by decide) (torus φ)
        (moduleRes (twist φ 6) le_top
          (homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) ⊤)) s) = _
  exact congrArg (fun t : Γ(twist φ 6,torus φ) =>
    nativeTraceLinear φ h (product φ 6 (-6) 0 (by decide) (torus φ) t s))
      (homogeneousSection_restrict φ (quotient φ p) (quotient_mem_grade φ p hp)
        (show torus φ ≤ ⊤ from le_top))

end CycleQ2NativeSixTwistPairingEquivariance

#print axioms CycleQ2NativeSixTwistPairingEquivariance.negativeQuotientPull
#print axioms CycleQ2NativeSixTwistPairingEquivariance.productTrace_pullback
#print axioms CycleQ2NativeSixTwistPairingEquivariance.nativePairing_nonmatching_character
#print axioms CycleQ2NativeSixTwistPairingEquivariance.globalPairing_homogeneous
#print axioms CycleQ2NativeSixTwistPairingEquivariance.homogeneousPairing_covariant

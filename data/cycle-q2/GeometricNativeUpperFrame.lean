import Proposal.GeometricNativeDoublePoleChartEvaluation
import Proposal.SupportedFrame

/-! # The thirty-three upper columns on the native generic threefold -/

noncomputable section
namespace CycleQ2NativeUpperFrame

open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2NativeDoublePoleVertex (poly generic)
open CycleQ2MonicWeightedAffineEquation (Coeff)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2NativeWeightedCover (ambientToField ambient_separated)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeGenericDoublePoleResidue (hasCover nativeResidue)
open CycleQ2WeightedPoleJets (labelOrder labelExponent labelPolynomial)
open CycleQ2NativeDoublePoleChartEvaluation (patch_over pullback_native_spatial frame_closed)
open CycleQ2NativeNormalResidue (Patch liftedBasis)
open CycleQ2NormalWeightedCotangent (A)
open CycleQ2NativeFrameResidue (spatialNormal frameForm coefficient freeVolume)
open CycleQ2NativeResidueOffGraph (patchInclusion)

local instance : genericAmbient.IsSeparated := ambient_separated

/-- The homogeneous polynomial whose dehomogenization is the original upper label. -/
def upperPolynomial (i : Fin 33) : poly :=
  weightedHomogeneousComponent geometricWeight 6 (monomial (labelExponent (.inl i)) 1)

theorem upperPolynomial_homogeneous (i : Fin 33) :
    (generic (upperPolynomial i)).IsWeightedHomogeneous geometricWeight 6 := by
  have hp : (upperPolynomial i).IsWeightedHomogeneous geometricWeight 6 :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  intro e he
  apply hp
  intro hz
  apply he
  simp only [generic,coeff_map,hz,map_zero]

theorem chart_upperPolynomial (i : Fin 33) :
    CycleQ2MonicWeightedAffineEquation.chart (upperPolynomial i) = labelPolynomial (.inl i) := rfl

/-- A global Čech class on the actual generic ambient scheme for every upper label. -/
def upperClass (i : Fin 33) : H_dR ambientToField hasCover 3 :=
  nativeResidue (generic (upperPolynomial i)) (upperPolynomial_homogeneous i)

/-- Extend all upper columns linearly in their original ordering. -/
def upperFrame : (Fin 33 → K) →ₗ[K] H_dR ambientToField hasCover 3 :=
  ∑ i : Fin 33, (LinearMap.proj i : (Fin 33 → K) →ₗ[K] K).smulRight (upperClass i)

theorem upperFrame_single (i : Fin 33) : upperFrame (Pi.single i 1) = upperClass i := by
  classical
  simp only [upperFrame, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_smul]
  · simp

/-- On a rank-three affine chart, an ordinary residue representative gives
the corresponding value in the quotient by derivatives of two-forms. -/
theorem compare_affine_residue {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {T : Scheme} [T.IsSeparated] (s : T ⟶ Spec (CommRingCat.of k))
    (j : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion j]
    (hj : j ≫ s = CycleQ2AffineResidueEvaluation.specBase k R)
    (hT : Nonempty (FinAffineCover T)) (hU : Nonempty (FinAffineCover j.opensRange.toScheme))
    [j.opensRange.toScheme.IsSeparated] (B : Module.Basis (Fin 3) R Ω[R⁄k])
    (z : H_dR s hT 3) (ω : deRhamModule k R 3) (hω : deRhamDiff k R 3 ω = 0)
    (hz : let U := FinAffineCover.ofAffine (Spec (CommRingCat.of R))
      H_dR_pullback hj ⟨U⟩ hT 3 z = CycleQ2AffineResidueEvaluation.affineClass k R U ⟨U⟩ 3
        ((deRhamComplex k R).mkH 3 ω hω)) :
    CycleQ2AffinePatchComparison.compareOpen s j hj hU B
        (H_dR_pullback (f := j.opensRange.ι) rfl hU hT 3 z) =
      (LinearMap.range (deRhamDiff k R 2)).mkQ ω :=
  CycleQ2AffinePatchComparison.compareOpen_of_affine_class s j hj hT hU B z ω hω
    (CycleQ2AffineResidueEvaluation.sectionAlg k R) (fun _ => rfl) hz

variable (g : A)
local notation "S" => Patch (g * spatialNormal)
local notation "j" => patchInclusion (g * spatialNormal)

/-- Restriction recovers the actual upper residue on the off-graph spatial chart. -/
theorem pullback_upperClass (i : Fin 33) (U : FinAffineCover (Spec (CommRingCat.of S))) :
    H_dR_pullback (patch_over g) ⟨U⟩ hasCover 3 (upperClass i) =
      CycleQ2AffineResidueEvaluation.affineClass K S U ⟨U⟩ 3 ((deRhamComplex K S).mkH 3
        (coefficient g (labelOrder (.inl i)) (labelPolynomial (.inl i)) • freeVolume g)
        (frame_closed g (upperPolynomial i))) :=
  pullback_native_spatial g (upperPolynomial i) (upperPolynomial_homogeneous i) U

private theorem sum_single_smul {ι k R M : Type} [Fintype ι] [DecidableEq ι]
    [CommRing k] [CommRing R] [AddCommMonoid M] [Module R M]
    (φ : k →+* R) (v : ι → M) (i : ι) :
    (∑ l, φ ((Pi.single i (1 : k) : ι → k) l) • v l) = v i := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_smul]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, map_zero, zero_smul]
  · simp

/-- Each coordinate vector selects its native affine residue representative. -/
theorem frameForm_single (i : Fin 33 ⊕ Fin 33) :
    frameForm g (Pi.single i 1) =
      coefficient g (labelOrder i) (labelPolynomial i) • freeVolume g := by
  exact sum_single_smul (algebraMap K S) (fun l =>
    coefficient g (labelOrder l) (labelPolynomial l) • freeVolume g) i

/-- The affine comparison in the certificate proof sends the restriction
of this global column to the prescribed frame vector, modulo exact forms. -/
theorem compare_upperClass (i : Fin 33) (hU : Nonempty (FinAffineCover (j).opensRange.toScheme)) :
    CycleQ2AffinePatchComparison.compareOpen ambientToField j (patch_over g) hU (liftedBasis S)
        (H_dR_pullback (f := (j).opensRange.ι) (sY := ambientToField) rfl hU hasCover 3 (upperClass i)) =
      (LinearMap.range (deRhamDiff K S 2)).mkQ (frameForm g (Pi.single (.inl i) 1)) := by
  rw [frameForm_single]
  let U := FinAffineCover.ofAffine (Spec (CommRingCat.of S))
  exact compare_affine_residue (k := K) (R := S) (T := genericAmbient) ambientToField j
    (patch_over g) hasCover hU (liftedBasis S) (upperClass i)
    (coefficient g (labelOrder (.inl i)) (labelPolynomial (.inl i)) • freeVolume g)
    (frame_closed g (upperPolynomial i)) (pullback_upperClass g i U)

end CycleQ2NativeUpperFrame

#print axioms CycleQ2NativeUpperFrame.compare_upperClass

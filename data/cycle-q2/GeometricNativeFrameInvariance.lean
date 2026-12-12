import Proposal.GeometricFixedCoordinateLocus
import Proposal.GeometricTriplePoleDiagonal
import Proposal.GeometricNativeLowerFrame
import Proposal.GeometricMarkedUpperInvariance

/-! The invariant subspace containing the native upper and lower residue columns. -/

noncomputable section
namespace CycleQ2NativeLowerFrame
open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2GenericOrbitAction
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2GenericDoublePoleResidue (structureMap)
open CycleQ2GeometricHodgeThreefold (equation equation_homogeneous)
open CycleQ2GeometricIncidenceProj (geometricWeight homogeneous_of_character)
open CycleQ2NativeDoublePoleVertex (generic)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2NativeGenericDoublePoleResidue (hasCover)
open CycleQ2NativeWeightedCover (ambientToField ambient_separated)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_inv_over)
open CycleQ2DiagonalResidue (physical physical_eq diagonal markedChartScale character_inFrame marked_chart_characters)
open CycleQ2IncidenceNormalForm (fullGrading)
open CycleQ2WeightedPoleJets (labelExponent)
open CycleQ2GeometricHiggsGradedIndices (lowerIndex)
open CycleQ2MarkedUpperInvariance (marked_coordinate_action generator_intertwines)
local instance : genericAmbient.IsSeparated := ambient_separated

private theorem lower_character (i : Fin 33) (z : K) (hz : z ^ 3 = 1) :
    diagonal (physical z) (generic (lowerPolynomial i)) = C z * generic (lowerPolynomial i) := by
  let e := labelExponent (.inr i)
  have he : Finsupp.weight fullGrading e = (12, (1 : ZMod 3)) := (lowerIndex i).val.property
  have hm {R : Type} [CommRing R] :
      (monomial e (1 : R)).IsWeightedHomogeneous fullGrading (12, (1 : ZMod 3)) :=
    isWeightedHomogeneous_monomial _ _ _ he
  have hP : lowerPolynomial i = monomial e 1 :=
    (homogeneous_of_character hm).weightedHomogeneousComponent_same
  rw [physical_eq, hP]
  have heq : generic (monomial e 1) = monomial e (1 : K) := by simp only [generic,map_monomial,map_one]
  rw [heq]
  simpa only [show (1 : ZMod 3).val = 1 by decide,pow_one] using
    CycleQ2SeedCyclicAction.polynomialAction_homogeneous z hz (monomial e (1 : K)) 12 1 hm

/-- Each degree-twelve residue is fixed on the generic threefold. -/
theorem lower_fixed (i : Fin 33) :
    H_dR_pullback generator_over hasCover hasCover 3 (lowerClass i) = lowerClass i := by
  let z := primitive
  have hz : z ^ 3 = 1 := primitive_root.pow_eq_one
  have hχ := fun a => marked_chart_characters z hz a (equation coeff) (equation_homogeneous coeff)
    (equation_fixed coeff z hz)
  have hP (a : Fin 4) : diagonal (markedChartScale z a) (generic (lowerPolynomial i)) =
      C z * generic (lowerPolynomial i) := by
    apply character_inFrame geometricWeight (physical z) _ _ (lowerPolynomial_homogeneous i) z
      (lower_character i z hz)
    have h : physical z a.castSucc ^ 3 = 1 := coordinateScale_cube z hz a.castSucc
    rw [← pow_mul, show 2 * 12 = 3 * 8 by decide, pow_mul, h, one_pow]
  have fixed := atlas.residueClass_fixed (equation_homogeneous coeff) _ (lowerPolynomial_homogeneous i)
    (modelIso coeff z hz).hom (model_over coeff z hz) (fun n => (primitive_preimage_gradientPatch n).ge)
    (markedChartScale z) z (marked_coordinate_action z hz) (fun a => (hχ a).1) hP (fun a => (hχ a).2.2)
  exact CycleQ2InvariantResidueSections.fixed_pullback structureMap (modelIso coeff z hz).hom (model_over coeff z hz)
    ambientToField genericHodgeIso.inv genericHodgeIso_inv_over generator.hom generator_over generator_intertwines
    hasCover ⟨gradientCover⟩ 3 _ fixed

end CycleQ2NativeLowerFrame

#print axioms CycleQ2NativeLowerFrame.lower_fixed

noncomputable section
namespace CycleQ2FixedCoordinateLocus
open MvPolynomial
open CycleQ2MonicGenericAmbientChart (K rawPoint genericCoeff)
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing rawToMonic)
open CycleQ2GeometricHodgeThreefold (equation)
open CycleQ2MonicGenericSmooth (coeff fermatMonic fermat_factor)
open CycleQ2GenericSexticGradient (CoeffRing universalF universalF_seed seedEvaluation)

/-- The same monic coefficient model specializes to Fermat and gives the
generic equation used by the native residues after adjoining fractions. -/
theorem fixed_family_model :
    ∃ f : MvPolynomial (Fin 5) MonicRing,
      f.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight 6 ∧
      MvPolynomial.map fermatMonic f = CycleQ2FermatJacobian.fermat ∧
      MvPolynomial.map (algebraMap MonicRing K) f = equation coeff := by
  refine ⟨equation (rawToMonic.comp rawPoint),
    CycleQ2GeometricHodgeThreefold.equation_homogeneous _, ?_, ?_⟩
  · have e : rawPoint = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change (aeval _ : CoeffRing →ₐ[ℂ] CoeffRing) (C c) = C c
        simp
      · intro i
        change (aeval _ : CoeffRing →ₐ[ℂ] CoeffRing) (X i) = X i
        rw [aeval_X]
        rfl
    rw [equation,MvPolynomial.map_map,e,RingHom.comp_id,fermat_factor]
    exact universalF_seed
  · rw [equation,MvPolynomial.map_map,equation]
    rfl
/-- The geometric generic sextic has nine nonzero fixed coordinate orbits for
the generator acting on the native residue frame. -/
theorem generic_fixed_points {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (ι : K →+* L) :
    NineFixedOrbits (ι CycleQ2GenericOrbitAction.primitive) (MvPolynomial.map ι (equation coeff)) := by
  obtain ⟨f,hf,hseed,hgeneric⟩ := fixed_family_model
  have hmap : MvPolynomial.map (ι.comp (algebraMap MonicRing K)) f =
      MvPolynomial.map ι (equation coeff) := by rw [← MvPolynomial.map_map,hgeneric]
  have h := nine_fixed fermatMonic (ι.comp (algebraMap MonicRing K))
    (ι.injective.comp (IsFractionRing.injective MonicRing K)) f hf hseed
    (ι CycleQ2GenericOrbitAction.primitive) (CycleQ2GenericOrbitAction.primitive_root.map_of_injective ι.injective)
  rwa [hmap] at h
end CycleQ2FixedCoordinateLocus
end
#print axioms CycleQ2FixedCoordinateLocus.generic_fixed_points

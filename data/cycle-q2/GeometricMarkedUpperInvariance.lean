import Proposal.GeometricDiagonalResidue
import Proposal.GeometricInvariantResidueSections
import Proposal.GeometricGenericDoublePoleResidue
import Proposal.GeometricNativeUpperFrame
import Proposal.GeometricOrbitGradientPatches
import Proposal.GeometricProjectiveCoordinatePullback
import Proposal.GeometricMarkedDoublePole

/-! # The two rows of the global residue on a diagonal-stable gradient cover -/

noncomputable section
namespace CycleQ2MarkedUpperInvariance
open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GenericDoublePoleResidue
open CycleQ2GenericDoublePoleAtlas (chartIndex normalIndex gradientCover gradientPatch gradientPatch_le_chart)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2GeometricHodgeThreefold (threefold toBase equation coordinateOpen)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2DiagonalResidue (moved diagonal vertex_section_fixed edge_section_fixed)
open CycleQ2InvariantResidueSections (inter_maps fixed_of_vertices_edges)

variable (g : threefold coeff ⟶ threefold coeff) (hg : g ≫ toBase coeff = toBase coeff)
  (hs : ∀ i : Fin 16, gradientPatch i ≤ g ⁻¹ᵁ gradientPatch i)
  (t : Fin 4 → Fin 5 → K) (c : K) (p : poly) (hp : p.IsWeightedHomogeneous geometricWeight 6)
  (hxy : ∀ (a : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a) (hW : W ≤ g ⁻¹ᵁ W),
    secPullback hg hW ∘ coordinates a W ha = moved (t a) (coordinates a W ha))
  (hf : ∀ a, diagonal (t a) (equation coeff) = equation coeff)
  (hP : ∀ a, diagonal (t a) p = C c * p) (hDet : ∀ a, c * ∏ j, t a j = 1)

include hs hxy hf hP hDet in
private theorem fixedVertex (α : Fin 1 → Fin gradientCover.m) :
    let row := (residueSections p hp).vertices α
    deRhamMap (secPullback hg (inter_maps gradientCover g hs α)) 3 row = row := by
  let i := α 0
  let a := chartIndex i
  let W := gradientCover.inter α
  let hi : W ≤ gradientPatch i := opensInter_le _ α 0
  let ha := hi.trans (gradientPatch_le_chart i)
  let hW := inter_maps gradientCover g hs α
  exact vertex_section_fixed (secPullback hg hW) (t a) geometricWeight (coordinates a W ha)
    (hxy a W ha hW) (equation coeff) p c (hf a) (hP a) (hDet a) (normalIndex i)
    (normalInverses a W ha (normalIndex i)) (normalInverses_mul i a W ha hi)

include hs hxy hf hP hDet in
private theorem fixedEdge (α : Fin 2 → Fin gradientCover.m) :
    let row := (residueSections p hp).edges α
    deRhamMap (secPullback hg (inter_maps gradientCover g hs α)) 2 row = row := by
  let i := α 0
  let j := α 1
  let a := chartIndex i
  let W := gradientCover.inter α
  let hi : W ≤ gradientPatch i := opensInter_le _ α 0
  let hj : W ≤ gradientPatch j := opensInter_le _ α 1
  let ha := hi.trans (gradientPatch_le_chart i)
  let hW := inter_maps gradientCover g hs α
  exact edge_section_fixed (secPullback hg hW) (t a) geometricWeight (coordinates a W ha)
    (normalInverses a W ha) (hxy a W ha hW) (equation coeff) p c (hf a) (hP a) (hDet a)
    (normalIndex i) (normalIndex j) (normalInverses_mul i a W ha hi) (normalInverses_mul j a W ha hj)

include hs hxy hf hP hDet in
/-- The actual cocycle on the sixteen gradient opens is fixed by a diagonal section action. -/
theorem original_rows_fixed : H_dR_pullback hg ⟨gradientCover⟩ ⟨gradientCover⟩ 3
    (residueClass p hp) = residueClass p hp := by
  let R := residueSections p hp
  have h := fixed_of_vertices_edges (toBase coeff) gradientCover g hg hs ⟨gradientCover⟩
    R.vertices R.edges R.d_vertices R.d_edges R.δ_edges
    (fixedVertex g hg hs t c p hp hxy hf hP hDet)
    (fixedEdge g hg hs t c p hp hxy hf hP hDet)
  have hres : residueClass p hp = CycleQ2DoublePoleCech.globalClass (toBase coeff) gradientCover ⟨gradientCover⟩
      R.vertices R.edges R.d_vertices R.d_edges R.δ_edges := by
    rw [residueClass, CycleQ2DoublePoleCech.ResidueSections.cohomologyClass]
  rw [hres]
  exact h

end CycleQ2MarkedUpperInvariance
end

#print axioms CycleQ2MarkedUpperInvariance.original_rows_fixed

/-!
# The marked global upper residue is fixed by the generator

The first upper column in the native matrix enumeration is the homogeneous marked
numerator. Its character cancels the determinant on each of the sixteen gradient
opens. The resulting fixed class transports under the exact generic Hodge
isomorphism used to define the native upper frame.
-/

noncomputable section
namespace CycleQ2MarkedUpperInvariance
open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GenericOrbitAction
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_inv_over)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2GenericDoublePoleResidue (ambient structureMap residueClass)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2NativeDoublePoleVertex (generic)
open CycleQ2NativeUpperFrame (upperClass upperPolynomial upperPolynomial_homogeneous)
open CycleQ2NativeGenericDoublePoleResidue (hasCover)
open CycleQ2NativeWeightedCover (ambientToField ambient_separated)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
attribute [local instance] CycleQ2NativeGenericDoublePoleResidue.nativeSeparated

/-- The matrix enumeration gives the physical marked monomial as the first upper column. -/
theorem marked_upper_numerator :
    generic (upperPolynomial 0) = (X 2 * X 3^3 * X 4 : MvPolynomial (Fin 5) K) := by
  have h : upperPolynomial 0 = X 2 * X 3^3 * X 4 := by
    unfold upperPolynomial
    rw [CycleQ2WeightedPoleJets.labelExponent, CycleQ2GeometricHiggsGradedIndices.exp_upperIndex]
    exact CycleQ2MarkedDoublePole.first_monomial
  rw [h]
  simp [generic]

/-- The native action is conjugate to the graded projective action under the exact
generic Hodge isomorphism used to define the global upper residue. -/
theorem generator_intertwines :
    generator.hom ≫ genericHodgeIso.inv =
      genericHodgeIso.inv ≫ (modelIso coeff primitive primitive_root.pow_eq_one).hom := by
  change (genericHodgeIso.inv ≫ _ ≫ genericHodgeIso.hom) ≫ genericHodgeIso.inv = _
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CycleQ2MarkedUpperInvariance
end
#print axioms CycleQ2MarkedUpperInvariance.marked_upper_numerator
#print axioms CycleQ2MarkedUpperInvariance.generator_intertwines

noncomputable section
namespace CycleQ2MarkedUpperInvariance

open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GenericOrbitAction
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2GenericDoublePoleResidue (ambient structureMap residueClass coordinates)
open CycleQ2GeometricHodgeThreefold (equation coordinateOpen equation_homogeneous)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2NativeDoublePoleVertex (generic)
open CycleQ2NativeUpperFrame (upperClass upperPolynomial upperPolynomial_homogeneous)
open CycleQ2NativeGenericDoublePoleResidue (hasCover)
open CycleQ2NativeWeightedCover (ambientToField ambient_separated)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_inv_over)
open CycleQ2DiagonalResidue (moved markedChartScale marked_chart_characters)

attribute [local instance] CycleQ2NativeGenericDoublePoleResidue.nativeSeparated

/-- The geometric pullback on a stable subopen is diagonal in the normalized
coordinates used for the original Cech cocycle. -/
theorem marked_coordinate_action (z : K) (hz : z^3 = 1)
    (a : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a)
    (hW : W ≤ (modelIso coeff z hz).hom ⁻¹ᵁ W) :
    secPullback (model_over coeff z hz) hW ∘ coordinates a W ha =
      moved (markedChartScale z a) (coordinates a W ha) := by
  funext j
  have hscale : markedChartScale z a j =
      coordinateScale z j * (coordinateScale z a.castSucc ^ 2) ^ geometricWeight j := by
    exact mul_comm _ _
  change (modelIso coeff z hz).hom.appLE W W hW (CycleQ2WeightedChartTransition.evaluateAlg coeff a W ha (X j)) =
    algebraMap K (Sec structureMap W) (markedChartScale z a j) *
      CycleQ2WeightedChartTransition.evaluateAlg coeff a W ha (X j)
  rw [hscale]
  exact normalized_coordinate_pullback coeff z hz a j W W ha ha hW

end CycleQ2MarkedUpperInvariance
end
#print axioms CycleQ2MarkedUpperInvariance.marked_coordinate_action

noncomputable section
namespace CycleQ2MarkedUpperInvariance
open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2GenericOrbitAction
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2GenericDoublePoleResidue (structureMap residueClass)
open CycleQ2GeometricHodgeThreefold (equation equation_homogeneous)
open CycleQ2GeometricIncidenceProj (geometricWeight homogeneous_of_character)
open CycleQ2NativeUpperFrame (upperClass upperPolynomial upperPolynomial_homogeneous)
open CycleQ2NativeDoublePoleVertex (generic)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2NativeGenericDoublePoleResidue (hasCover)
open CycleQ2NativeWeightedCover (ambientToField ambient_separated)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_inv_over)
open CycleQ2DiagonalResidue (physical physical_eq diagonal markedChartScale character_inFrame marked_chart_characters)
open CycleQ2IncidenceNormalForm (fullGrading)
open CycleQ2WeightedPoleJets (labelExponent)
open CycleQ2GeometricHiggsGradedIndices (upperIndex)
attribute [local instance] CycleQ2NativeGenericDoublePoleResidue.nativeSeparated

/-- Each of the degree-six matrix monomials has the cyclic character cancelling the determinant. -/
theorem upper_numerator_character (i : Fin 33) (z : K) (hz : z^3 = 1) :
    diagonal (physical z) (generic (upperPolynomial i)) = C z * generic (upperPolynomial i) := by
  let e := labelExponent (.inl i)
  have he : Finsupp.weight fullGrading e = (6, (1 : ZMod 3)) := (upperIndex i).val.property
  have hmono {R : Type} [CommRing R] : (monomial e (1 : R)).IsWeightedHomogeneous fullGrading (6, (1 : ZMod 3)) :=
    isWeightedHomogeneous_monomial _ _ _ he
  have hP : upperPolynomial i = monomial e 1 :=
    (homogeneous_of_character hmono).weightedHomogeneousComponent_same
  rw [physical_eq, hP]
  have heq : generic (monomial e 1) = monomial e (1 : K) := by simp only [generic, map_monomial, map_one]
  rw [heq]
  simpa only [show (1 : ZMod 3).val = 1 by decide, pow_one] using
    CycleQ2SeedCyclicAction.polynomialAction_homogeneous z hz (monomial e (1 : K)) 6 1 hmono

private theorem upperClass_eq_pullback (i : Fin 33) :
    upperClass i = H_dR_pullback genericHodgeIso_inv_over hasCover ⟨gradientCover⟩ 3
      (residueClass (generic (upperPolynomial i)) (upperPolynomial_homogeneous i)) := by
  change CycleQ2NativeGenericDoublePoleResidue.nativeResidue
      (generic (upperPolynomial i)) (upperPolynomial_homogeneous i) = _
  have h := CycleQ2NativeGenericDoublePoleResidue.model_pullback
    (generic (upperPolynomial i)) (upperPolynomial_homogeneous i)
  have h2 := congrArg (H_dR_pullback genericHodgeIso_inv_over hasCover ⟨gradientCover⟩ 3) h
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp] at h2
  simp only [Iso.inv_hom_id, H_dR_pullback_id, LinearMap.id_apply] at h2
  exact h2

private theorem generator_pullback_comp :
    (H_dR_pullback generator_over hasCover hasCover 3).comp
      (H_dR_pullback genericHodgeIso_inv_over hasCover ⟨gradientCover⟩ 3) =
    (H_dR_pullback genericHodgeIso_inv_over hasCover ⟨gradientCover⟩ 3).comp
      (H_dR_pullback (model_over coeff primitive primitive_root.pow_eq_one) ⟨gradientCover⟩ ⟨gradientCover⟩ 3) := by
  rw [← H_dR_pullback_comp generator_over genericHodgeIso_inv_over hasCover hasCover ⟨gradientCover⟩ 3,
      ← H_dR_pullback_comp genericHodgeIso_inv_over (model_over coeff primitive primitive_root.pow_eq_one) hasCover ⟨gradientCover⟩ ⟨gradientCover⟩ 3]
  simp only [generator_intertwines]

/-- The order-three action fixes all 33 upper residues in the original matrix ordering. -/
theorem upper_fixed (i : Fin 33) :
    H_dR_pullback generator_over hasCover hasCover 3 (upperClass i) = upperClass i := by
  have hχ := fun a => marked_chart_characters primitive primitive_root.pow_eq_one a (equation coeff)
    (equation_homogeneous coeff) (equation_fixed coeff primitive primitive_root.pow_eq_one)
  have hP (a : Fin 4) : diagonal (markedChartScale primitive a) (generic (upperPolynomial i)) =
      C primitive * generic (upperPolynomial i) := by
    apply character_inFrame geometricWeight (physical primitive) _ _ (upperPolynomial_homogeneous i) primitive
      (upper_numerator_character i primitive primitive_root.pow_eq_one)
    have h : physical primitive a.castSucc ^ 3 = 1 := coordinateScale_cube primitive primitive_root.pow_eq_one a.castSucc
    rw [← pow_mul, show 2 * 6 = 3 * 4 by decide, pow_mul, h, one_pow]
  have hof := original_rows_fixed (modelIso coeff primitive primitive_root.pow_eq_one).hom
    (model_over coeff primitive primitive_root.pow_eq_one)
    (fun n => (primitive_preimage_gradientPatch n).ge) (markedChartScale primitive) primitive
    (generic (upperPolynomial i)) (upperPolynomial_homogeneous i)
    (marked_coordinate_action primitive primitive_root.pow_eq_one)
    (fun a => (hχ a).1) hP (fun a => (hχ a).2.2)
  rw [upperClass_eq_pullback i]
  have h1 := LinearMap.congr_fun generator_pullback_comp
    (residueClass (generic (upperPolynomial i)) (upperPolynomial_homogeneous i))
  simp only [LinearMap.comp_apply] at h1
  exact h1.trans (congrArg (H_dR_pullback genericHodgeIso_inv_over hasCover ⟨gradientCover⟩ 3) hof)
/-- The first matrix column gives the fixed marked test on the generic threefold. -/
theorem marked_upper_fixed :
    H_dR_pullback generator_over hasCover hasCover 3 (upperClass 0) = upperClass 0 :=
  upper_fixed 0

end CycleQ2MarkedUpperInvariance
end
#print axioms CycleQ2MarkedUpperInvariance.upper_fixed
#print axioms CycleQ2MarkedUpperInvariance.marked_upper_fixed

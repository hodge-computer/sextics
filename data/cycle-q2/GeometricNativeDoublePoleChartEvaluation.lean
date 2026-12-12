import Proposal.GeometricDoublePoleChartEvaluation
import Proposal.GeometricNativeChartPolynomialValue
import Proposal.GeometricNativeDoublePoleVertex
import Proposal.GeometricNativeFieldRestriction
import Proposal.GeometricNativeGenericDoublePoleResidue
import Proposal.GeometricGenericPatchChartBinding

/-! # The global double-pole class on the native spatial chart -/

noncomputable section
namespace CycleQ2NativeDoublePoleChartEvaluation
open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2HodgeEuler (chart dehom chartMap)
open CycleQ2NormalWeightedCotangent (Cubic A cubicIso)
open CycleQ2NativeNormalResidue (Patch)
open CycleQ2NativeFrameResidue (spatialNormal patchPolynomial coefficient freeVolume)
open CycleQ2GenericWeightedSpatialDenominator (universalAffine)
open CycleQ2GenericDoublePoleAtlas (chartIndex normalIndex gradientCover)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GenericDoublePoleResidue (residueClass)
open CycleQ2NativeDoublePoleVertex (generic sextic coords poly)
open CycleQ2WeightedChartTransition (affinePoint_overBase)
open CycleQ2DoublePoleChartEvaluation (pointPoly pointVertex normal)
open CycleQ2AffineResidueEvaluation (affineClass)

variable (g : A)
local notation "S" => Patch (g * spatialNormal)

/-- The native chart map, through the cubic model and both normal localizations. -/
def spatialPoint : chart coeff 0 →ₐ[K] S :=
  (IsScalarTower.toAlgHom K A S).comp
    ((IsScalarTower.toAlgHom K Cubic A).comp cubicIso.toAlgHom)

theorem spatialPoint_normal : normal 0 (spatialPoint g) = algebraMap A S spatialNormal :=
  (CycleQ2DoublePoleChartEvaluation.normal_eq_affine 0 (spatialPoint g)).trans
    (CycleQ2NativeChartPolynomialValue.spatial_normal_eq g)

theorem spatialPoint_normal_unit : IsUnit (normal 0 (spatialPoint g)) := by
  rw [spatialPoint_normal]
  have h : IsUnit (algebraMap A S (g * spatialNormal)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem spatialPoint_coordinates :
    (fun j => pointPoly (chartIndex 0) (spatialPoint g) (X j)) = coords g := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change spatialPoint g (chartMap coeff (0 : Fin 4) (dehom 0 (X (0 : Fin 4).castSucc))) = 1
    rw [CycleQ2HodgeEuler.dehom_X_self, map_one, map_one]
  · change spatialPoint g (chartMap coeff 0 (dehom (0 : Fin 4) (X k.succ))) = patchPolynomial g (X k)
    have hk := CycleQ2HodgeEuler.dehom_X_succAbove (R := K) (0 : Fin 4) k
    change dehom (0 : Fin 4) (X ((0 : Fin 5).succAbove k)) = X k at hk
    rw [Fin.succAbove_zero] at hk
    rw [hk]
    exact (CycleQ2NativeChartPolynomialValue.spatial_evaluation g (X k)).trans (aeval_X _ _)

theorem vertex_eq_frame (p : poly) :
    pointVertex 0 (spatialPoint g) (generic p) =
      coefficient g 1 (CycleQ2MonicWeightedAffineEquation.chart p) • freeVolume g := by
  unfold pointVertex
  rw [spatialPoint_coordinates, CycleQ2NativeChartPolynomialValue.generic_equation]
  apply CycleQ2NativeDoublePoleVertex.canonical_vertex_eq_frame
  have h := Ring.inverse_mul_cancel (normal 0 (spatialPoint g)) (spatialPoint_normal_unit g)
  rw [spatialPoint_normal] at h
  rw [spatialPoint_normal]
  exact h

theorem frame_closed (p : poly) :
    deRhamDiff K S 3 (coefficient g 1 (CycleQ2MonicWeightedAffineEquation.chart p) • freeVolume g) = 0 :=
  (vertex_eq_frame g p) ▸ (CycleQ2DoublePoleChartEvaluation.pointVertex_closed 0 (spatialPoint g)
    (spatialPoint_normal_unit g) (generic p))

/-- On the native spatial open, the global double-pole class is represented
by the existing normalized first-column differential. -/
theorem affine_frame_residue (p : poly) (hp : (generic p).IsWeightedHomogeneous geometricWeight 6)
    (U : FinAffineCover (Spec (CommRingCat.of S))) :
    H_dR_pullback (affinePoint_overBase coeff 0 (spatialPoint g)) ⟨U⟩ ⟨gradientCover⟩ 3
        (residueClass (generic p) hp) =
      affineClass K S U ⟨U⟩ 3 ((deRhamComplex K S).mkH 3
        (coefficient g 1 (CycleQ2MonicWeightedAffineEquation.chart p) • freeVolume g)
        (frame_closed g p)) := by
  have h := CycleQ2DoublePoleChartEvaluation.affine_point_residue 0 (spatialPoint g)
    (spatialPoint_normal_unit g) (generic p) hp U
  refine h.trans (congrArg (affineClass K S U ⟨U⟩ 3) ?_)
  have eqClass {x y : deRhamModule K S 3}
      (hx : deRhamDiff _ _ 3 x = 0) (hy : deRhamDiff _ _ 3 y = 0) (hxy : x = y) :
      (deRhamComplex _ _).mkH 3 x hx = (deRhamComplex _ _).mkH 3 y hy := by
    subst y
    rfl
  exact eqClass _ _ (vertex_eq_frame g p)

open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over)
open CycleQ2NativeGenericDoublePoleResidue (hasCover nativeResidue model_pullback)
open CycleQ2NativeWeightedCover (ambientToField ambient_separated)
open CycleQ2NativeResidueOffGraph (patchInclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
local instance : genericAmbient.IsSeparated := ambient_separated

private theorem native_pullback {X : Scheme} [X.IsSeparated] {sx : X ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ CycleQ2GenericDoublePoleResidue.ambient} {j : X ⟶ genericAmbient}
    (hf : f ≫ CycleQ2GenericDoublePoleResidue.structureMap = sx) (hj : j ≫ ambientToField = sx)
    (hfj : f ≫ genericHodgeIso.hom = j) (hX : Nonempty (FinAffineCover X))
    (p : MvPolynomial (Fin 5) K) (hp : p.IsWeightedHomogeneous geometricWeight 6) :
    H_dR_pullback hj hX hasCover 3 (nativeResidue p hp) =
      H_dR_pullback hf hX ⟨gradientCover⟩ 3 (residueClass p hp) := by
  subst j
  rw [H_dR_pullback_comp hf genericHodgeIso_over hX ⟨gradientCover⟩ hasCover 3,
    LinearMap.comp_apply, model_pullback]

theorem patch_over : patchInclusion (g * spatialNormal) ≫ ambientToField =
    CycleQ2AffineResidueEvaluation.specBase K S := by
  rw [← CycleQ2GenericProjectiveChart.affinePoint_toLocalPatch, Category.assoc, genericHodgeIso_over]
  exact affinePoint_overBase coeff 0 (spatialPoint g)

/-- The normalization holds on the actual open immersion used by the incidence correspondence. -/
theorem pullback_native_spatial (p : poly) (hp : (generic p).IsWeightedHomogeneous geometricWeight 6)
    (U : FinAffineCover (Spec (CommRingCat.of S))) :
    H_dR_pullback (patch_over g) ⟨U⟩ hasCover 3 (nativeResidue (generic p) hp) =
      affineClass K S U ⟨U⟩ 3 ((deRhamComplex K S).mkH 3
        (coefficient g 1 (CycleQ2MonicWeightedAffineEquation.chart p) • freeVolume g)
        (frame_closed g p)) :=
  (native_pullback (affinePoint_overBase coeff 0 (spatialPoint g)) (patch_over g)
    (CycleQ2GenericProjectiveChart.affinePoint_toLocalPatch _) ⟨U⟩ (generic p) hp).trans
    (affine_frame_residue g p hp U)
open CycleQ2NativeNormalResidue (evaluatePatch)
open CycleQ2UniversalWeightedDeRham (W coordinateBasis)
open CycleQ2WeightedCoordinateExterior (volume)
open CycleQ2WeightedPoleJets (normalizedFiberResidue)

theorem pointVertex_map {B C : Type} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (q : B →ₐ[K] C) (i : Fin 16) (ρ : chart coeff (chartIndex i) →ₐ[K] B)
    (hu : IsUnit (normal i ρ)) (p : MvPolynomial (Fin 5) K) :
    deRhamMap q 3 (pointVertex i ρ p) = pointVertex i (q.comp ρ) p := by
  rw [pointVertex, CycleQ2WeightedVertexOrientation.vertexForm_map, pointVertex]
  have hinv : q (Ring.inverse (normal i ρ)) = Ring.inverse (normal i (q.comp ρ)) := by
    apply left_inv_eq_right_inv (a := q (normal i ρ))
    · rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
    · exact Ring.mul_inverse_cancel _ (hu.map q)
  rw [hinv]
  rfl

/-- The actual function-field point obtained from the two normal localizations. -/
def fieldPoint (hs : g * spatialNormal ≠ 0) : chart coeff 0 →ₐ[K] W :=
  (evaluatePatch _ hs).comp (spatialPoint g)

theorem field_normal_unit (hs : g * spatialNormal ≠ 0) : IsUnit (normal 0 (fieldPoint g hs)) := by
  change IsUnit (evaluatePatch (g * spatialNormal) hs (normal 0 (spatialPoint g)))
  exact (spatialPoint_normal_unit g).map (evaluatePatch _ hs)

theorem field_vertex (p : poly) (hs : g * spatialNormal ≠ 0) :
    pointVertex 0 (fieldPoint g hs) (generic p) =
      normalizedFiberResidue 1 (CycleQ2MonicWeightedAffineEquation.chart p) • volume coordinateBasis := by
  let q := evaluatePatch (g * spatialNormal) hs
  refine (pointVertex_map q 0 (spatialPoint g) (spatialPoint_normal_unit g) (generic p)).symm.trans ?_
  refine (congrArg (deRhamMap q 3) (vertex_eq_frame g p)).trans ?_
  refine (CycleQ2NativeFieldRestriction.deRhamMap_eq_evaluate q 3 _).trans ?_
  exact ((CycleQ2WeightedRationalRestriction.evaluate q 3).map_smulₛₗ _ _).trans
    (congrArg₂ (fun (u : W) (v : deRhamModule K W 3) => u • v)
      (CycleQ2NativeFrameResidue.coefficient_field g hs 1 _)
      (CycleQ2NativeFrameResidue.freeVolume_field g hs))

/-- Vanishing after pullback to the native function-field point is exactly
existence of a rational primitive for this double-pole residue. -/
theorem field_zero_iff_exact (p : poly) (hp : (generic p).IsWeightedHomogeneous geometricWeight 6)
    (hs : g * spatialNormal ≠ 0) (U : FinAffineCover (Spec (CommRingCat.of W))) :
    H_dR_pullback (affinePoint_overBase coeff 0 (fieldPoint g hs)) ⟨U⟩ ⟨gradientCover⟩ 3
        (residueClass (generic p) hp) = 0 ↔
      ∃ η : deRhamModule K W 2, deRhamDiff K W 2 η =
        normalizedFiberResidue 1 (CycleQ2MonicWeightedAffineEquation.chart p) • volume coordinateBasis := by
  have h := CycleQ2DoublePoleChartEvaluation.affine_point_residue 0 (fieldPoint g hs)
    (field_normal_unit g hs) (generic p) hp U
  refine (Iff.of_eq (congrArg (· = 0) h)).trans ?_
  refine (CycleQ2AffineResidueEvaluation.affineClass_zero_iff_exact K W U ⟨U⟩ _ _).trans ?_
  exact Iff.of_eq (congrArg (fun v : deRhamModule K W 3 =>
    ∃ η : deRhamModule K W 2, deRhamDiff K W 2 η = v) (field_vertex g p hs))
private abbrev fieldInclusion (hs : g * spatialNormal ≠ 0) :=
  Spec.map (CommRingCat.ofHom (evaluatePatch (g * spatialNormal) hs).toRingHom) ≫
    patchInclusion (g * spatialNormal)

private theorem affinePoint_comp {B C : Type} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (a : Fin 4) (t : chart coeff a →ₐ[K] B) (q : B →ₐ[K] C) :
    CycleQ2WeightedChartTransition.affinePoint coeff a (q.comp t).toRingHom =
      Spec.map (CommRingCat.ofHom q.toRingHom) ≫
        CycleQ2WeightedChartTransition.affinePoint coeff a t.toRingHom := by
  unfold CycleQ2WeightedChartTransition.affinePoint
  change (Spec.map (CommRingCat.ofHom t.toRingHom ≫ CommRingCat.ofHom q.toRingHom) ≫ _) ≫ _ = _
  simp only [Spec.map_comp, Category.assoc]

theorem field_to_native (hs : g * spatialNormal ≠ 0) :
    CycleQ2WeightedChartTransition.affinePoint coeff 0 (fieldPoint g hs).toRingHom ≫
      genericHodgeIso.hom = fieldInclusion g hs := by
  rw [fieldInclusion, ← CycleQ2GenericProjectiveChart.affinePoint_toLocalPatch, fieldPoint,
    affinePoint_comp, Category.assoc]
  rfl

theorem field_over (hs : g * spatialNormal ≠ 0) : fieldInclusion g hs ≫ ambientToField =
    CycleQ2AffineResidueEvaluation.specBase K W := by
  rw [← field_to_native, Category.assoc, genericHodgeIso_over]
  exact affinePoint_overBase coeff 0 (fieldPoint g hs)

/-- Vanishing of the native residue at the actual function-field point is equivalent to
exactness of the normalized coordinate three-form for this double-pole numerator. -/
theorem native_field_zero_iff_exact (p : poly) (hp : (generic p).IsWeightedHomogeneous geometricWeight 6)
    (hs : g * spatialNormal ≠ 0) (U : FinAffineCover (Spec (CommRingCat.of W))) :
    H_dR_pullback (field_over g hs) ⟨U⟩ hasCover 3 (nativeResidue (generic p) hp) = 0 ↔
      ∃ η : deRhamModule K W 2, deRhamDiff K W 2 η =
        normalizedFiberResidue 1 (CycleQ2MonicWeightedAffineEquation.chart p) • volume coordinateBasis := by
  rw [native_pullback (affinePoint_overBase coeff 0 (fieldPoint g hs)) (field_over g hs)
    (field_to_native g hs) ⟨U⟩ (generic p) hp]
  exact field_zero_iff_exact g p hp hs U

open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2GenericProperGraphOpen (surfaceStructure graphStructure)
open CycleQ2GenericProperGraphSupport (complement)

local instance (O : genericAmbient.Opens) : O.toScheme.IsSeparated where
  isSeparated_terminal_from := by
    have h : CategoryTheory.Limits.terminal.from O.toScheme =
        O.ι ≫ CategoryTheory.Limits.terminal.from genericAmbient := Subsingleton.elim _ _
    rw [h]
    infer_instance

/-- Evaluating any nonempty normal localization gives the same native function-field point. -/
private theorem patch_field_point (s : A) (hs : s ≠ 0) :
    Spec.map (CommRingCat.ofHom (evaluatePatch s hs).toRingHom) ≫ patchInclusion s =
      Spec.map (CommRingCat.ofHom CycleQ2NativeNormalFunctionField.toField.toRingHom) ≫
        CycleQ2NormalWeightedCotangent.inclusion := by
  rw [patchInclusion, ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  exact CommRingCat.hom_ext <| RingHom.ext (CycleQ2NativeNormalResidue.evaluatePatch_algebraMap s hs)

/-- The generic graph's properness and dimension supply a nonempty spatial patch whose
points avoid the graph. Vanishing of the actual residue on that complement supplies a
primitive at the native function field. -/
theorem exact_of_supported_residue (p : poly) (hp : (generic p).IsWeightedHomogeneous geometricWeight 6)
    {V : parameterScheme.Opens} {t : Fin 3 → ℂ}
    (hsurf : SmoothOfRelativeDimension 2 (surfaceStructure V t)) (hproper : IsProper (graphStructure V t))
    (hU : Nonempty (FinAffineCover (complement V t).toScheme))
    (hz : H_dR_pullback (f := (complement V t).ι) (sY := ambientToField) rfl hU hasCover 3
      (nativeResidue (generic p) hp) = 0) :
    ∃ η : deRhamModule K W 2, deRhamDiff K W 2 η =
      normalizedFiberResidue 1 (CycleQ2MonicWeightedAffineEquation.chart p) • volume coordinateBasis := by
  obtain ⟨g,hg,havoid,_⟩ := CycleQ2NativeResidueOffGraph.exists_off_graph hsurf hproper
  have hs : g * spatialNormal ≠ 0 := mul_ne_zero hg CycleQ2NativeFrameResidue.spatialNormal_ne_zero
  let U := FinAffineCover.ofAffine (Spec (CommRingCat.of W))
  let f := fieldInclusion g hs
  let O := complement V t
  have hmem : Set.range f ⊆ Set.range O.ι := by
    rintro _ ⟨x,rfl⟩
    have he : f = Spec.map (CommRingCat.ofHom (evaluatePatch g hg).toRingHom) ≫ patchInclusion g :=
      (patch_field_point _ hs).trans (patch_field_point g hg).symm
    rw [he]
    exact ⟨⟨_, havoid ((Spec.map (CommRingCat.ofHom (evaluatePatch g hg).toRingHom)) x)⟩,rfl⟩
  let j := IsOpenImmersion.lift O.ι f hmem
  have hj : j ≫ O.ι = f := IsOpenImmersion.lift_fac _ _ _
  have hb : j ≫ (O.ι ≫ ambientToField) = CycleQ2AffineResidueEvaluation.specBase K W := by
    rw [← Category.assoc, hj]
    exact field_over g hs
  apply (native_field_zero_iff_exact g p hp hs U).mp
  have pull_eq {f' : Spec (CommRingCat.of W) ⟶ genericAmbient} (he : j ≫ O.ι = f')
      (hbase : f' ≫ ambientToField = CycleQ2AffineResidueEvaluation.specBase K W) :
      H_dR_pullback hbase ⟨U⟩ hasCover 3 (nativeResidue (generic p) hp) = 0 := by
    subst f'
    rw [H_dR_pullback_comp hb (show O.ι ≫ ambientToField = O.ι ≫ ambientToField from rfl)
      ⟨U⟩ hU hasCover 3, LinearMap.comp_apply, hz, map_zero]
  exact pull_eq hj (field_over g hs)

end CycleQ2NativeDoublePoleChartEvaluation
#print axioms CycleQ2NativeDoublePoleChartEvaluation.pullback_native_spatial
#print axioms CycleQ2NativeDoublePoleChartEvaluation.native_field_zero_iff_exact

#print axioms CycleQ2NativeDoublePoleChartEvaluation.exact_of_supported_residue

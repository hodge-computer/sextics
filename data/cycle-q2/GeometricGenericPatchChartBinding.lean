import Proposal.GeometricMonicGenericSupport
import Proposal.GeometricWeightedChartPullback

/-! # The projective model and the native residue patch

The comparison of generic schemes carries the dehomogenized chart to the tensor chart
in the original pullback. Localizing this chart gives the patch used for the residue
calculation on the open complement of the swept graph.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2RawAffineSpecialization
open CategoryTheory AlgebraicGeometry
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold CycleQ2HodgeEulerChartBinding
open CycleQ2GradedAwaySpecialization

variable {R S : Type} [CommRing R] [CommRing S]
  (φ : CoeffRing →+* R) (ρ : R →+* S) (i : Fin 4)

theorem affineIn :
    (affineChart φ i).inv ≫ (coordinateOpen φ i).ι =
      Spec.map (CommRingCat.ofHom (chartEquiv φ i).toRingHom) ≫
        Proj.awayι (grade φ) (coord φ i.castSucc) (weightOne_mem_grade φ i) (by decide) := by
  change (Spec.map (CommRingCat.ofHom (chartEquiv φ i).toRingHom) ≫
    (coordinateChart φ i).inv) ≫ _ = _
  rw [Category.assoc]
  exact congrArg (fun x => Spec.map (CommRingCat.ofHom (chartEquiv φ i).toRingHom) ≫ x)
    (Proj.basicOpenIsoSpec_inv_ι _ _ _ _)

theorem affineIn_change
    (f : grade φ →+*ᵍ grade (ρ.comp φ))
    (hf : HomogeneousIdeal.irrelevant (grade (ρ.comp φ)) ≤ (HomogeneousIdeal.irrelevant (grade φ)).map f)
    (hx : f (coord φ i.castSucc) = coord (ρ.comp φ) i.castSucc)
    (g : CycleQ2HodgeEuler.chart φ i →+* CycleQ2HodgeEuler.chart (ρ.comp φ) i)
    (hg : ∀ z, g (chartEquiv φ i z) = chartEquiv (ρ.comp φ) i
      (awayMapOfEq f (coord φ i.castSucc) (coord (ρ.comp φ) i.castSucc) hx z)) :
    ((affineChart (ρ.comp φ) i).inv ≫ (coordinateOpen (ρ.comp φ) i).ι) ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom g) ≫ (affineChart φ i).inv ≫ (coordinateOpen φ i).ι := by
  erw [affineIn (ρ.comp φ) i, affineIn φ i, Category.assoc,
    awayι_comp_map_of_eq f hf (coord φ i.castSucc) (coord (ρ.comp φ) i.castSucc)
      hx (by decide : 0 < 1) (weightOne_mem_grade φ i) (weightOne_mem_grade (ρ.comp φ) i)]
  let away := CommRingCat.ofHom (awayMapOfEq f (coord φ i.castSucc) (coord (ρ.comp φ) i.castSucc) hx)
  let e₁ := CommRingCat.ofHom (chartEquiv φ i).toRingHom
  let e₂ := CommRingCat.ofHom (chartEquiv (ρ.comp φ) i).toRingHom
  let t := Proj.awayι (grade φ) (coord φ i.castSucc) (weightOne_mem_grade φ i) (by decide)
  let g' := CommRingCat.ofHom g
  have hc : away ≫ e₂ = e₁ ≫ g' :=
    CommRingCat.hom_ext (RingHom.ext (fun z => (hg z).symm))
  have foldMap {A B C : CommRingCat} (p : A ⟶ B) (q : B ⟶ C) {X : Scheme} (j : Spec A ⟶ X) :
      Spec.map q ≫ Spec.map p ≫ j = Spec.map (p ≫ q) ≫ j := by
    rw [Spec.map_comp, Category.assoc]
  exact (foldMap away e₂ t).trans <| (congrArg (fun p => Spec.map p ≫ t) hc).trans
    (foldMap e₁ g' t).symm

end CycleQ2RawAffineSpecialization

namespace CycleQ2GenericHodgeModel

open AlgebraicGeometry CategoryTheory
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold CycleQ2HodgeEulerChartBinding
open CycleQ2HodgeTwistCoefficientChange

theorem dehomChart_morphism {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (φ : CoeffRing →+* R) (i : Fin 4) :
    ((affineChart ((algebraMap R S).comp φ) i).inv ≫ (coordinateOpen ((algebraMap R S).comp φ) i).ι) ≫
      morphism φ (algebraMap R S) =
      Spec.map (CommRingCat.ofHom (dehomMap (S := S) φ i)) ≫ (affineChart φ i).inv ≫
        (coordinateOpen φ i).ι :=
  CycleQ2RawAffineSpecialization.affineIn_change φ _ i (gradedMap φ _) (gradedMap_irrelevant φ _)
    (gradedMap_coord φ _ i.castSucc) _ (chartEquiv_change φ i)

end CycleQ2GenericHodgeModel

namespace CycleQ2MonicGenericAmbientChartBaseChange
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

theorem congr_snd {X Y Z : Scheme} {f f' : X ⟶ Z} {g g' : Y ⟶ Z}
    (ef : f = f') (eg : g = g') :
    (pullback.congrHom ef eg).hom ≫ pullback.snd f' g' = pullback.snd f g := by
  rw [pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {A : Type} [CommRing A] [Algebra R A]
  {X : Scheme} (p : X ⟶ Spec (CommRingCat.of R)) (j : Spec (CommRingCat.of A) ⟶ X)
  (h : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)))

/-- The tensor chart projects to its original affine chart via the right tensor-factor map. -/
theorem tensorInclusion_overAmbient :
    tensorInclusion (S := S) p j h ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
        (R := R) (A := S) (B := A)).toRingHom) ≫ j := by
  rw [tensorInclusion]
  simp only [Category.assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
    reassoc_of% congr_snd, pullbackSpecIso_inv_snd_assoc]
  rfl

end CycleQ2MonicGenericAmbientChartBaseChange

namespace CycleQ2GenericProjectiveChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2NativeGenericSmooth
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2MonicGenericAmbientChart (Raw K rawPoint genericCoeff)
open CycleQ2MonicGenericAmbientChartBaseChange
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeEulerChartBinding (affineChart affineChart_overBase)
open CycleQ2HodgeEuler (chart)
open scoped TensorProduct

local instance : Algebra Raw K := genericCoeff.toAlgebra

abbrev chartMorphism {R : Type} [CommRing R]
    (φ : CycleQ2GenericSexticGradient.CoeffRing →+* R) (i : Fin 4) :
    Spec (CommRingCat.of (chart φ i)) ⟶ threefold φ :=
  (affineChart φ i).inv ≫ (coordinateOpen φ i).ι

abbrev tensorDehom (i : Fin 4) : chart rawPoint i →+* chart coeff i :=
  (tensorChartEquiv (S := K) rawPoint i).toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := Raw) (A := K) (B := chart rawPoint i)).toRingHom

theorem chartIn_toRaw (i : Fin 4) :
    chartIn i ≫ pullback.snd (Spec.map (CommRingCat.ofHom genericCoeff)) (toBase rawPoint) =
      Spec.map (CommRingCat.ofHom (tensorDehom i)) ≫ chartMorphism rawPoint i := by
  have hp : chartMorphism rawPoint i ≫ toBase rawPoint =
      Spec.map (CommRingCat.ofHom (algebraMap Raw (chart rawPoint i))) :=
    (Category.assoc _ _ _).trans (affineChart_overBase rawPoint i)
  rw [chartIn_eq_tensor i hp, Category.assoc,
    tensorInclusion_overAmbient (S := K) (toBase rawPoint) (chartMorphism rawPoint i) hp,
    ← Category.assoc, Functor.mapIso_hom]
  apply congrArg (· ≫ chartMorphism rawPoint i)
  rw [Scheme.Spec_map, ← Spec.map_comp]
  apply congrArg Spec.map
  rw [Iso.op_hom, Quiver.Hom.unop_op]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    RingEquiv.toCommRingCatIso_hom, tensorDehom, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]
  rfl

/-- Identify a chart in the Cartesian fibre by its two genuine projection maps. -/
theorem chartIn_of_projections (i : Fin 4)
    (j : Spec (CommRingCat.of (chart coeff i)) ⟶ CycleQ2NativeGenericSmooth.Fibre)
    (hbase : j ≫ CycleQ2NativeGenericSmooth.toField =
      Spec.map (CommRingCat.ofHom (algebraMap K (chart coeff i))))
    (hraw : j ≫ pullback.snd (Spec.map (CommRingCat.ofHom genericCoeff)) (toBase rawPoint) =
      Spec.map (CommRingCat.ofHom (tensorDehom i)) ≫ chartMorphism rawPoint i) :
    j = chartIn i :=
  pullback.hom_ext (hbase.trans (chartIn_over i).symm) (hraw.trans (chartIn_toRaw i).symm)

end CycleQ2GenericProjectiveChart

namespace CycleQ2GenericProjectiveChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeEulerChartBinding (affineChart affineChart_overBase)
open CycleQ2NativeGenericSmooth (chartIn toField)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2MonicGenericAmbientChart (Raw K rawPoint genericCoeff)
open CycleQ2GenericHodgeModel

local instance : Algebra Raw K := genericCoeff.toAlgebra

/-- Identify the chart maps to the genuine base-changed fibre via both projections. -/
theorem chartMorphism_toFibre (i : Fin 4) :
    chartMorphism coeff i ≫ genericHodgeFibreIso.hom = chartIn i := by
  apply chartIn_of_projections
  · rw [Category.assoc, genericHodgeFibreIso_over]
    exact (Category.assoc _ _ _).trans (affineChart_overBase coeff i)
  · rw [Category.assoc, genericHodgeFibreIso_toRaw]
    exact dehomChart_morphism (S := K) rawPoint i

end CycleQ2GenericProjectiveChart

namespace CycleQ2NativeGenericSmooth

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2MonicGenericAmbientChart CycleQ2MonicGenericAmbientChartBaseChange
open CycleQ2LiteralIncidenceNormalizedSlice CycleQ2LiteralIncidenceRelativeCylinder
open CycleQ2LiteralIncidenceGenericCorrespondence CycleQ2LiteralIncidenceRelativeCorrespondence
open CycleQ2GeometricHodgeThreefold CycleQ2HodgeEulerChartBinding
open CycleQ2LiteralIncidenceCylinderMap (universalPoint universalAmbientToBase)
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso nativeIso_overBase)
open CycleQ2GenericProjectiveChart (tensorDehom chartIn_toRaw chartMorphism)
open scoped TensorProduct

local instance : Algebra Raw K := genericCoeff.toAlgebra

private abbrev bc := Spec.map (CommRingCat.ofHom genericCoeff)
private abbrev raw := toBase rawPoint
private abbrev firstChart : Spec (CommRingCat.of (CycleQ2HodgeEuler.chart rawPoint 0)) ⟶
    threefold rawPoint := (affineChart rawPoint 0).inv ≫ (coordinateOpen rawPoint 0).ι
private abbrev firstNative := (affineChart rawPoint 0).inv ≫
  (coordinateOpen rawPoint 0).ι ≫ (nativeIso universalPoint).hom

private theorem bc_eq : bc = basePoint ≫ toRaw := by
  change _ = Spec.map (CommRingCat.ofHom (algebraMap MonicRing K)) ≫ Spec.map (CommRingCat.ofHom rawToMonic)
  rw [← Spec.map_comp]
  rfl

private theorem chartInclusion_over_raw :
    chartInclusion ≫ pullback.snd (basePoint ≫ toRaw) universalAmbientToBase =
      Spec.map (CommRingCat.ofHom (tensorDehom 0)) ≫ firstNative := by
  have hj : firstNative ≫ universalAmbientToBase =
      Spec.map (CommRingCat.ofHom (algebraMap Raw (CycleQ2HodgeEuler.chart rawPoint 0))) := by
    change ((affineChart rawPoint 0).inv ≫ (coordinateOpen rawPoint 0).ι ≫
      (nativeIso universalPoint).hom) ≫ CycleQ2IncidenceFamilyContainment.weightedThreefoldToBase universalPoint = _
    rw [Category.assoc, Category.assoc, nativeIso_overBase, affineChart_overBase]
  have h₁ : chartInclusion ≫ pullback.snd (basePoint ≫ toRaw) universalAmbientToBase =
      (Scheme.Spec.mapIso (tensorChartEquiv (S := K) rawPoint 0).toRingEquiv.toCommRingCatIso.op).hom ≫
        (tensorInclusion (S := K) universalAmbientToBase firstNative hj ≫
          ((pullback.congrHom bc_eq (rfl : universalAmbientToBase = _)).hom ≫
            pullback.snd (basePoint ≫ toRaw) universalAmbientToBase)) := by
    change ((Scheme.Spec.mapIso (tensorChartEquiv (S := K) rawPoint 0).toRingEquiv.toCommRingCatIso.op).hom ≫
      tensorInclusion (S := K) universalAmbientToBase firstNative hj ≫
      (pullback.congrHom bc_eq (rfl : universalAmbientToBase = _)).hom) ≫ _ = _
    exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
  have h₂ : (pullback.congrHom bc_eq (rfl : universalAmbientToBase = _)).hom ≫
      pullback.snd (basePoint ≫ toRaw) universalAmbientToBase =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap Raw K))) universalAmbientToBase :=
    congr_snd bc_eq (rfl : universalAmbientToBase = _)
  rw [h₁, h₂, tensorInclusion_overAmbient (S := K) universalAmbientToBase firstNative hj,
    ← Category.assoc, Functor.mapIso_hom]
  apply congrArg (· ≫ firstNative)
  rw [Scheme.Spec_map, ← Spec.map_comp]
  apply congrArg Spec.map
  rw [Iso.op_hom, Quiver.Hom.unop_op]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    RingEquiv.toCommRingCatIso_hom, tensorDehom, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]
  rfl

private theorem chartIn_to_chartInclusion
    (P : IsPullback toField (pullback.snd bc raw ≫ (nativeIso universalPoint).hom)
      (basePoint ≫ toRaw) universalAmbientToBase) :
    chartIn 0 ≫ P.isoPullback.hom = chartInclusion := by
  apply pullback.hom_ext
  · rw [Category.assoc, P.isoPullback_hom_fst, chartIn_over, chartInclusion_overBase]
  · rw [Category.assoc, P.isoPullback_hom_snd, ← Category.assoc, chartIn_toRaw, chartInclusion_over_raw]
    simp only [Category.assoc, chartMorphism, firstNative]

theorem chartIn_zero_nativeComparison :
    chartIn 0 ≫ nativeComparison.hom = CycleQ2GenericProperGraphSupport.chart := by
  rw [nativeComparison, Iso.trans_hom, ← Category.assoc, chartIn_to_chartInclusion]
  rfl

end CycleQ2NativeGenericSmooth

namespace CycleQ2GenericProjectiveChart

open CategoryTheory AlgebraicGeometry
open CycleQ2NativeGenericSmooth (chartIn nativeComparison)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeFibreIso)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2NormalWeightedCotangent (A Cubic cubicIso)
open CycleQ2NativeNormalResidue (Patch)
open CycleQ2NativeResidueOffGraph (patchInclusion)
open CycleQ2WeightedChartTransition (affinePoint)

abbrev toLocalPatch (s : A) :
    CycleQ2MonicGenericAmbientChart.genericChartRing →+* Patch s :=
  (algebraMap A (Patch s)).comp ((algebraMap Cubic A).comp cubicIso.toRingHom)

theorem chartMorphism_zero_toAmbient :
    chartMorphism coeff 0 ≫ genericHodgeIso.hom = CycleQ2GenericProperGraphSupport.chart := by
  change chartMorphism coeff 0 ≫ genericHodgeFibreIso.hom ≫ nativeComparison.hom = _
  rw [← Category.assoc, chartMorphism_toFibre, CycleQ2NativeGenericSmooth.chartIn_zero_nativeComparison]

theorem affinePoint_toLocalPatch (s : A) :
    affinePoint coeff 0 (toLocalPatch s) ≫ genericHodgeIso.hom = patchInclusion s := by
  let t := Spec.map (CommRingCat.ofHom (toLocalPatch s))
  calc
    _ = t ≫ chartMorphism coeff 0 ≫ genericHodgeIso.hom := by
      simp only [affinePoint, chartMorphism, t, Category.assoc]
    _ = t ≫ CycleQ2GenericProperGraphSupport.chart := by rw [chartMorphism_zero_toAmbient]
    _ = _ := by
      change Spec.map ((CommRingCat.ofHom ((algebraMap Cubic A).comp cubicIso.toRingHom)) ≫
          (CommRingCat.ofHom (algebraMap A (Patch s)))) ≫ _ =
        Spec.map (CommRingCat.ofHom (algebraMap A (Patch s))) ≫
          Spec.map (CommRingCat.ofHom ((algebraMap Cubic A).comp cubicIso.toRingHom)) ≫ _
      rw [Spec.map_comp, Category.assoc]

end CycleQ2GenericProjectiveChart

end

#print axioms CycleQ2GenericProjectiveChart.affinePoint_toLocalPatch

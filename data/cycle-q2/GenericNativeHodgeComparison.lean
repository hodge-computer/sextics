import Proposal.GenericNativeAmbientDefinitions
import Proposal.GenericHypersurfaceBaseChange
import Proposal.GenericWeightOneCoverAtPoint
import Proposal.GenericHodgeCoefficientChange
import Proposal.GeometricLiteralAmbientProjFiberGluing
import Proposal.GeometricHodgeEulerChartBinding

/-! Original declarations extracted for the actual generic fixed-space
comparison. Public names and mathematical definitions are retained.
Prepared with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeGenericSmooth
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2MonicGenericAmbientChart CycleQ2LiteralIncidenceNormalizedSlice
open CycleQ2GeometricHodgeThreefold
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso nativeIso_overBase)
open CycleQ2LiteralIncidenceCylinderMap (universalPoint universalAmbientToBase)
open CycleQ2LiteralIncidenceRelativeCorrespondence CycleQ2LiteralIncidenceGenericCorrespondence
abbrev base := Spec.map (CommRingCat.ofHom genericCoeff)
abbrev rawP := toBase rawPoint

abbrev Fibre := pullback base rawP

abbrev toField : Fibre ⟶ Spec (CommRingCat.of K) := pullback.fst _ _
private theorem spec_eq : base = basePoint ≫ toRaw := by
  change _ = Spec.map (CommRingCat.ofHom (algebraMap MonicRing K)) ≫
    Spec.map (CommRingCat.ofHom rawToMonic)
  rw [← Spec.map_comp]
  rfl

private theorem native_square :
    IsPullback toField (pullback.snd base rawP ≫ (nativeIso universalPoint).hom)
      (basePoint ≫ toRaw) universalAmbientToBase := by
  have h : IsPullback rawP (nativeIso universalPoint).hom (𝟙 _) universalAmbientToBase := by
    apply IsPullback.of_vert_isIso
    exact ⟨(Category.comp_id _).trans (nativeIso_overBase universalPoint).symm⟩
  have e : base ≫ 𝟙 _ = basePoint ≫ toRaw := (Category.comp_id _).trans spec_eq
  exact e ▸ (IsPullback.of_hasPullback base rawP).paste_vert h

/-- Identify the checked smooth pullback with the generic ambient scheme of the closed graph. -/
def nativeComparison : Fibre ≅ genericAmbient :=
  native_square.isoPullback ≪≫
    (pullbackRightPullbackFstIso toRaw universalAmbientToBase basePoint).symm ≪≫
    pullbackSymmetry genericPoint ambientStructure

theorem nativeComparison_over :
    nativeComparison.hom ≫ pullback.snd ambientStructure genericPoint = toField := by
  have h : ((pullbackRightPullbackFstIso toRaw universalAmbientToBase basePoint).inv ≫
      (pullbackSymmetry genericPoint ambientStructure).hom) ≫
      pullback.snd ambientStructure genericPoint =
        pullback.fst (basePoint ≫ toRaw) universalAmbientToBase := by
    erw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullbackRightPullbackFstIso_inv_fst]
  exact (Category.assoc native_square.isoPullback.hom _ _).trans
    ((congrArg (fun a => native_square.isoPullback.hom ≫ a) h).trans
      native_square.isoPullback_hom_fst)
end CycleQ2NativeGenericSmooth
namespace CycleQ2GenericHodgeModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HomogeneousLocalization MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeEuler (chart)
open CycleQ2HodgeEulerChartBinding (chartEquiv fraction)
open CycleQ2MonicGenericAmbientChartBaseChange (tensorChartEquiv tensorChartEquiv_tmul)
open scoped TensorProduct

section Coefficients

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  (φ : CoeffRing →+* R)

private abbrev changed : CoeffRing →+* S := (algebraMap R S).comp φ

/-- The map of the original dehomogenized hypersurface rings. -/
def dehomMap (i : Fin 4) : chart φ i →+* chart (changed (S := S) φ) i :=
  (tensorChartEquiv (S := S) φ i).toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := chart φ i)).toRingHom

theorem dehomMap_polynomial (i : Fin 4) (p : MvPolynomial (Fin 4) R) :
    dehomMap (S := S) φ i (CycleQ2HodgeEuler.chartMap φ i p) =
      CycleQ2HodgeEuler.chartMap (changed φ) i (MvPolynomial.map (algebraMap R S) p) :=
  tensorChartEquiv_tmul φ i p

/-- The affine tensor comparison and the genuine homogeneous-fraction
map agree, before passing to schemes or cohomology. -/
theorem chartEquiv_change (i : Fin 4) (z : ChartRing φ i) :
    dehomMap (S := S) φ i (chartEquiv φ i z) =
      chartEquiv (changed φ) i
        (CycleQ2HodgeTwistCoefficientChange.chartMap φ (algebraMap R S) i z) := by
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective (grade φ) (weightOne_mem_grade φ i) z
  obtain ⟨p,hp,rfl⟩ := ha
  have hp' : p.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight n := by
    simpa using hp
  have hps : (MvPolynomial.map (algebraMap R S) p).IsWeightedHomogeneous
      CycleQ2GeometricIncidenceProj.geometricWeight n := by
    intro d hd
    apply hp'
    intro hz
    apply hd
    rw [MvPolynomial.coeff_map,hz,map_zero]
  have hfrac : CycleQ2HodgeTwistCoefficientChange.chartMap φ (algebraMap R S) i
      (fraction φ i n p hp') =
        fraction (changed φ) i n (MvPolynomial.map (algebraMap R S) p) hps := by
    exact CycleQ2GradedAwaySpecialization.awayMapOfEq_mk
      (CycleQ2HodgeTwistCoefficientChange.gradedMap φ (algebraMap R S))
      (coord φ i.castSucc) (coord (changed φ) i.castSucc)
      (CycleQ2HodgeTwistCoefficientChange.gradedMap_coord φ (algebraMap R S) i.castSucc)
      (weightOne_mem_grade φ i) (weightOne_mem_grade (changed φ) i)
      n (quotient φ p) (by simpa using quotient_mem_grade φ p hp')
  change dehomMap (S := S) φ i (chartEquiv φ i (fraction φ i n p hp')) =
    chartEquiv (changed φ) i
      (CycleQ2HodgeTwistCoefficientChange.chartMap φ (algebraMap R S) i
        (fraction φ i n p hp'))
  rw [hfrac,CycleQ2HodgeEulerChartBinding.chartEquiv_fraction,
    CycleQ2HodgeEulerChartBinding.chartEquiv_fraction,dehomMap_polynomial]
  exact congrArg (CycleQ2HodgeEuler.chartMap (changed φ) i)
    (CycleQ2MonicGenericAmbientChartBaseChange.map_dehom i (algebraMap R S) p)

theorem morphism_overBase :
    CycleQ2HodgeTwistCoefficientChange.morphism φ (algebraMap R S) ≫ toBase φ =
      toBase (changed φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  change (Proj.map (CycleQ2HodgeTwistCoefficientChange.gradedMap φ (algebraMap R S))
      (CycleQ2HodgeTwistCoefficientChange.gradedMap_irrelevant φ (algebraMap R S)) ≫
      (Proj.toSpecZero (grade φ) ≫ Spec.map (CommRingCat.ofHom (coefficient φ)))) =
    (Proj.toSpecZero (grade (changed φ)) ≫
      Spec.map (CommRingCat.ofHom (coefficient (changed φ)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R S))
  rw [← Category.assoc,CycleQ2IncidenceFamilyContainment.projectiveMap_toSpecZero]
  simp only [Category.assoc]
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg (fun a => Proj.toSpecZero (grade (changed φ)) ≫ a)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply Subtype.ext
  change CycleQ2HodgeTwistCoefficientChange.gradedMap φ (algebraMap R S)
      (quotient φ (C a)) = quotient (changed φ) (C (algebraMap R S a))
  rw [CycleQ2HodgeTwistCoefficientChange.gradedMap_quotient,MvPolynomial.map_C]

private theorem affine_tensor_square
    {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra S B]
    (g : A →+* B) (e : S ⊗[R] A ≃ₐ[S] B)
    (he : ∀ a, e (1 ⊗ₜ[R] a) = g a) :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap S B)))
      (Spec.map (CommRingCat.ofHom g))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  let E := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso R S A).symm
  have h₁ : E.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap S B)) := by
    change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      (pullbackSpecIso R S A).inv) ≫ _ = _
    rw [Category.assoc,pullbackSpecIso_inv_fst',← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.commutes))
  have h₂ : E.hom ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom g) := by
    change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      (pullbackSpecIso R S A).inv) ≫ _ = _
    rw [Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext he))
  apply IsPullback.of_iso_pullback _ E h₁ h₂
  constructor
  rw [← h₁,← h₂,Category.assoc,Category.assoc,pullback.condition]

theorem coordinate_square (i : Fin 4) :
    IsPullback
      (Proj.awayι (grade (changed φ)) (coord (changed φ) i.castSucc)
        (weightOne_mem_grade (changed φ) i) (by decide) ≫ toBase (changed φ))
      (Spec.map (CommRingCat.ofHom
        (CycleQ2HodgeTwistCoefficientChange.chartMap φ (algebraMap R S) i)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Proj.awayι (grade φ) (coord φ i.castSucc)
        (weightOne_mem_grade φ i) (by decide) ≫ toBase φ) := by
  have H := affine_tensor_square (dehomMap (S := S) φ i)
    (tensorChartEquiv (S := S) φ i) (fun _ => rfl)
  have H' : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap S (ChartRing (changed φ) i))))
      (Spec.map (CommRingCat.ofHom
        (CycleQ2HodgeTwistCoefficientChange.chartMap φ (algebraMap R S) i)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing φ i)))) := by
    refine H.of_iso
      (Scheme.Spec.mapIso (chartEquiv (changed φ) i).toRingEquiv.toCommRingCatIso.op)
      (Iso.refl _) (Scheme.Spec.mapIso (chartEquiv φ i).toRingEquiv.toCommRingCatIso.op)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom,Category.comp_id]
      change Spec.map (CommRingCat.ofHom (algebraMap S (chart (changed φ) i))) =
        Spec.map (CommRingCat.ofHom (chartEquiv (changed φ) i).toRingHom) ≫ _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext
        (RingHom.ext (fun a => ((chartEquiv (changed φ) i).commutes a).symm)))
    · change Spec.map (CommRingCat.ofHom (dehomMap (S := S) φ i)) ≫
          Spec.map (CommRingCat.ofHom (chartEquiv φ i).toRingHom) =
        Spec.map (CommRingCat.ofHom (chartEquiv (changed φ) i).toRingHom) ≫ _
      rw [← Spec.map_comp,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (chartEquiv_change φ i)))
    · simp
    · simp only [Iso.refl_hom,Category.comp_id]
      change Spec.map (CommRingCat.ofHom (algebraMap R (chart φ i))) =
        Spec.map (CommRingCat.ofHom (chartEquiv φ i).toRingHom) ≫ _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext
        (RingHom.ext (fun a => ((chartEquiv φ i).commutes a).symm)))
  have hleft : Proj.awayι (grade (changed φ)) (coord (changed φ) i.castSucc)
      (weightOne_mem_grade (changed φ) i) (by decide) ≫ toBase (changed φ) =
        Spec.map (CommRingCat.ofHom (algebraMap S (ChartRing (changed φ) i))) :=
    (Category.assoc (coordinateChart (changed φ) i).inv
      (coordinateOpen (changed φ) i).ι (toBase (changed φ))).trans
        (coordinateChart_overBase (changed φ) i)
  have hright : Proj.awayι (grade φ) (coord φ i.castSucc)
      (weightOne_mem_grade φ i) (by decide) ≫ toBase φ =
        Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing φ i))) :=
    (Category.assoc (coordinateChart φ i).inv (coordinateOpen φ i).ι (toBase φ)).trans
      (coordinateChart_overBase φ i)
  exact hleft.symm ▸ hright.symm ▸ H'

theorem coordinate_awaySquare (i : Fin 4) :
    CycleQ2LiteralAmbientProjFiberGluing.AwaySquare
      (CycleQ2HodgeTwistCoefficientChange.gradedMap φ (algebraMap R S))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) (toBase φ) (toBase (changed φ))
      (coord φ i.castSucc) (weightOne_mem_grade φ i) (by decide) := by
  have H := coordinate_square (S := S) φ i
  have aux (b : cone (changed φ))
      (hb : CycleQ2HodgeTwistCoefficientChange.gradedMap φ (algebraMap R S)
        (coord φ i.castSucc) = b)
      (hb' : b ∈ grade (changed φ) 1)
      (h : IsPullback
        (Proj.awayι (grade (changed φ)) b hb' (by decide) ≫ toBase (changed φ))
        (Spec.map (CommRingCat.ofHom
          (CycleQ2GradedAwaySpecialization.awayMapOfEq
            (CycleQ2HodgeTwistCoefficientChange.gradedMap φ (algebraMap R S))
            (coord φ i.castSucc) b hb)))
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Proj.awayι (grade φ) (coord φ i.castSucc)
          (weightOne_mem_grade φ i) (by decide) ≫ toBase φ)) :
      CycleQ2LiteralAmbientProjFiberGluing.AwaySquare
        (CycleQ2HodgeTwistCoefficientChange.gradedMap φ (algebraMap R S))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) (toBase φ) (toBase (changed φ))
        (coord φ i.castSucc) (weightOne_mem_grade φ i) (by decide) := by
    subst b
    exact h
  exact aux _ (CycleQ2HodgeTwistCoefficientChange.gradedMap_coord φ (algebraMap R S) i.castSucc)
    (weightOne_mem_grade (changed φ) i) H

end Coefficients

open CycleQ2MonicGenericAmbientChart (Raw K rawPoint genericCoeff genericCoeff_vertex)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2NativeGenericSmooth (Fibre toField nativeComparison nativeComparison_over)
open CycleQ2LiteralIncidenceGenericCorrespondence
open CycleQ2LiteralIncidenceRelativeCorrespondence

local instance : Algebra Raw K := genericCoeff.toAlgebra

private theorem fibre_coordinate_cover :
    (⨆ i : Fin 4,
      pullback.snd (Spec.map (CommRingCat.ofHom genericCoeff)) (toBase rawPoint) ⁻¹ᵁ
        coordinateOpen rawPoint i) = ⊤ := by
  apply top_unique
  intro z _
  let q := pullback.snd (Spec.map (CommRingCat.ofHom genericCoeff)) (toBase rawPoint) z
  have hq : toBase rawPoint q = Spec.map (CommRingCat.ofHom genericCoeff) (toField z) :=
    congrArg (fun f : Fibre ⟶ Spec (CommRingCat.of Raw) => f z) pullback.condition.symm
  have hne : rawPoint vertexCoefficient ∉ (toBase rawPoint q).asIdeal := by
    rw [hq]
    change genericCoeff (rawPoint vertexCoefficient) ∉ (toField z).asIdeal
    have he : genericCoeff (rawPoint vertexCoefficient) = 1 := genericCoeff_vertex
    exact fun h => Ideal.IsPrime.ne_top (toField z).isPrime
      ((Ideal.eq_top_iff_one _).mpr (he ▸ h))
  obtain ⟨i,hi⟩ := CycleQ2NativeGenericSmooth.weightOne_at_point rawPoint q hne
  exact Opens.mem_iSup.mpr ⟨i,hi⟩

/-- The explicit generic homogeneous hypersurface is Cartesian over the
same raw coefficient scheme as the original incidence ambient. -/
theorem generic_cartesian :
    IsPullback (toBase coeff)
      (CycleQ2HodgeTwistCoefficientChange.morphism rawPoint genericCoeff)
      (Spec.map (CommRingCat.ofHom genericCoeff)) (toBase rawPoint) := by
  apply CycleQ2LiteralAmbientProjFiberGluing.isPullback_of_away
    (CycleQ2HodgeTwistCoefficientChange.gradedMap rawPoint genericCoeff)
    (CycleQ2HodgeTwistCoefficientChange.gradedMap_irrelevant rawPoint genericCoeff)
    (Spec.map (CommRingCat.ofHom genericCoeff)) (toBase rawPoint) (toBase coeff)
    (morphism_overBase (S := K) rawPoint).symm
    (fun i : Fin 4 => coord rawPoint i.castSucc) (fun _ => 1)
    (weightOne_mem_grade rawPoint) (fun _ => by decide)
  · exact fibre_coordinate_cover
  · exact coordinate_awaySquare (S := K) rawPoint

def genericHodgeFibreIso : threefold coeff ≅ Fibre := generic_cartesian.isoPullback

@[reassoc] theorem genericHodgeFibreIso_over :
    genericHodgeFibreIso.hom ≫ toField = toBase coeff :=
  generic_cartesian.isoPullback_hom_fst

@[reassoc] theorem genericHodgeFibreIso_toRaw :
    genericHodgeFibreIso.hom ≫
      pullback.snd (Spec.map (CommRingCat.ofHom genericCoeff)) (toBase rawPoint) =
        CycleQ2HodgeTwistCoefficientChange.morphism rawPoint genericCoeff :=
  generic_cartesian.isoPullback_hom_snd

/-- This isomorphism identifies the explicit Hodge model with the actual
generic ambient scheme appearing in the marked closed graph. -/
def genericHodgeIso : threefold coeff ≅ genericAmbient :=
  genericHodgeFibreIso ≪≫ nativeComparison

@[reassoc] theorem genericHodgeIso_over :
    genericHodgeIso.hom ≫ pullback.snd ambientStructure genericPoint = toBase coeff := by
  rw [genericHodgeIso,Iso.trans_hom,Category.assoc,nativeComparison_over,
    genericHodgeFibreIso_over]

@[reassoc] theorem genericHodgeIso_inv_over :
    genericHodgeIso.inv ≫ toBase coeff = pullback.snd ambientStructure genericPoint := by
  rw [← genericHodgeIso_over,Iso.inv_hom_id_assoc]

/-- The original four coefficient-chart opens, viewed on the original
generic ambient through its already fixed native comparison. -/
def nativeCoordinateOpen (i : Fin 4) : genericAmbient.Opens :=
  nativeComparison.inv ⁻¹ᵁ
    (pullback.snd (Spec.map (CommRingCat.ofHom genericCoeff)) (toBase rawPoint) ⁻¹ᵁ
      coordinateOpen rawPoint i)

theorem genericHodgeIso_preimage_coordinate (i : Fin 4) :
    genericHodgeIso.hom ⁻¹ᵁ nativeCoordinateOpen i = coordinateOpen coeff i := by
  unfold nativeCoordinateOpen
  rw [← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage]
  have h : genericHodgeIso.hom ≫ nativeComparison.inv ≫
      pullback.snd (Spec.map (CommRingCat.ofHom genericCoeff)) (toBase rawPoint) =
        CycleQ2HodgeTwistCoefficientChange.morphism rawPoint genericCoeff := by
    rw [genericHodgeIso,Iso.trans_hom,Category.assoc,Iso.hom_inv_id_assoc,
      genericHodgeFibreIso_toRaw]
  rw [Category.assoc,h,CycleQ2HodgeTwistCoefficientChange.morphism_preimage_coordinate]

theorem genericHodgeIso_preimage_face (B : Finset (Fin 4)) :
    genericHodgeIso.hom ⁻¹ᵁ B.inf nativeCoordinateOpen = B.inf (coordinateOpen coeff) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert i B hi ih =>
    simp only [Finset.inf_insert,Scheme.Hom.preimage_inf,genericHodgeIso_preimage_coordinate,ih]
end CycleQ2GenericHodgeModel

end

#print axioms CycleQ2NativeGenericSmooth.nativeComparison_over
#print axioms CycleQ2GenericHodgeModel.generic_cartesian
#print axioms CycleQ2GenericHodgeModel.genericHodgeIso_over
#print axioms CycleQ2GenericHodgeModel.genericHodgeIso_preimage_face

import Proposal.QcrGysinBTMonicProjectiveTraceSeal

/-!
# Product base change and mixed affine bridge covers

The actual fiber product is identified with projective five-space over the
Pfaffian field by proving the fiber-product universal property on six affine
charts. The monic stage covers are transported through that isomorphism,
including their exact ordered standard-cover endpoint. The seven-open bridge
families have affine faces, covering old and new subfamilies, and closed
seven-forms on every six-fold face intersection.

The homogeneous fraction chart-agreement identity, the concrete four-face
cancellation, the stage fraction classes, and their evaluation are not proved
in this module.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdData QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap

open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrPfaffianFamily (PfaffianField)
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] QcrGysinBTFourNormal.curveClass QcrGysinBTFourNormal.finiteCurveTrace

namespace QcrGysinBTMonicProjectiveTraceFinal

open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMonicProjectiveTrace
open QcrGysinBTGenFracTransform
open QcrHypersurfaceResidue QcrPfaffianFamily CategoryTheory.Limits

/-- Extension of coefficients, preserving the homogeneous grading. -/
abbrev coefficientGraded : ProjGrad GenericField 5 →+*ᵍ ProjGrad PfaffianField 5 where
  toRingHom := MvPolynomial.map genericToPfaffian
  map_mem hp := hp.map genericToPfaffian

private theorem coefficientGraded_irrelevant :
    HomogeneousIdeal.irrelevant (ProjGrad PfaffianField 5) ≤
      (HomogeneousIdeal.irrelevant (ProjGrad GenericField 5)).map coefficientGraded := by
  refine (HomogeneousIdeal.irrelevant_le _).mpr ?_
  intro n hn p hp
  have hspan : p ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin 6))) := by
    apply MvPolynomial.mem_ideal_span_X_image.mpr
    intro m hm
    by_contra hi
    have hm0 : m = 0 := Finsupp.ext fun i ↦ by simpa using not_exists.mp hi i
    have hd := (show p.IsHomogeneous n from hp).degree_eq_sum_deg_support hm
    simp only [hm0, Finsupp.support_zero, Finset.sum_empty] at hd
    exact (Nat.ne_of_gt hn) hd
  refine (Ideal.span_le.mpr ?_) hspan
  rintro _ ⟨j, _, rfl⟩
  exact (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from
    MvPolynomial.map_X _ _ ) ▸
      Ideal.mem_map_of_mem coefficientGraded.toRingHom
        (HomogeneousIdeal.mem_irrelevant_of_mem (ProjGrad GenericField 5)
          Nat.zero_lt_one (mem_ProjGrad_X GenericField 5 j))

/-- The map of projective spaces induced by extension of the coefficient field. -/
def fieldToGeneric : ProjSpace PfaffianField 5 ⟶ ProjSpace GenericField 5 :=
  Proj.map coefficientGraded coefficientGraded_irrelevant

/-- Coefficient extension preserves each ordered standard coordinate open. -/
theorem fieldToGeneric_preimage_projOpen (j : Fin 6) :
    fieldToGeneric ⁻¹ᵁ projOpen GenericField 5 j = projOpen PfaffianField 5 j := by
  exact congrArg (Proj.basicOpen (ProjGrad PfaffianField 5)) (MvPolynomial.map_X _ j)

/-- The six homogeneous-localization charts, in coordinate order. -/
abbrev coordinateChartCover (K : Type) [Field K] : (ProjSpace K 5).OpenCover where
  I₀ := Fin 6
  X j := Spec (CommRingCat.of (HomogeneousLocalization.Away (ProjGrad K 5) (MvPolynomial.X j)))
  f j := Proj.awayι (ProjGrad K 5) (MvPolynomial.X j) (mem_ProjGrad_X K 5 j)
    Nat.zero_lt_one
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun j ↦ Proj.instIsOpenImmersionAwayι (ProjGrad K 5) _ _ _⟩
    intro x
    have hx : x ∈ ⨆ j, projOpen K 5 j := by rw [iSup_projOpen_eq_top]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    refine ⟨j, ?_⟩
    change x ∈ (Proj.awayι (ProjGrad K 5) (MvPolynomial.X j)
      (mem_ProjGrad_X K 5 j) Nat.zero_lt_one).opensRange
    rw [Proj.opensRange_awayι]
    exact hj

private def awayEquivOfEq {A : Type} [CommRing A]
    {σ : Type} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {x y : A} (h : x = y) :
    HomogeneousLocalization.Away 𝒜 x ≃+* HomogeneousLocalization.Away 𝒜 y := by
  subst h
  exact RingEquiv.refl _

private theorem awayι_comp_map_of_eq {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {m : ℕ} (hm : 0 < m) {x : A} {y : B}
    (hx : x ∈ 𝒜 m) (hy : y ∈ ℬ m) (hxy : φ x = y) :
    Proj.awayι ℬ y hy hm ≫ Proj.map φ hφ =
      Spec.map (CommRingCat.ofHom ((awayEquivOfEq (𝒜 := ℬ) hxy).toRingHom.comp
        (HomogeneousLocalization.Away.map φ x))) ≫ Proj.awayι 𝒜 x hx hm := by
  subst y
  simpa [awayEquivOfEq] using Proj.awayι_comp_map φ hφ hm x hx

private theorem away_cast_map_mk {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) {d : ℕ} {f : A} {y : B}
    (hf : f ∈ 𝒜 d) (hy : y ∈ ℬ d) (hfy : φ f = y)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    awayEquivOfEq (𝒜 := ℬ) hfy
      (HomogeneousLocalization.Away.map φ f (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)) =
    HomogeneousLocalization.Away.mk ℬ hy n (φ a) (φ.map_mem ha) := by
  subst y
  exact HomogeneousLocalization.Away.map_mk φ f hf n a ha

/-- Coefficient extension on the degree-zero localization of a coordinate chart. -/
def coefficientAwayMap (j : Fin 6) :
    HomogeneousLocalization.Away (ProjGrad GenericField 5) (MvPolynomial.X j) →+*
      HomogeneousLocalization.Away (ProjGrad PfaffianField 5) (MvPolynomial.X j) :=
  (awayEquivOfEq (𝒜 := ProjGrad PfaffianField 5)
    (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from
      MvPolynomial.map_X _ _)).toRingHom.comp
        (HomogeneousLocalization.Away.map coefficientGraded (MvPolynomial.X j))

private theorem fieldToGeneric_comp_structure :
    fieldToGeneric ≫ sProjSpace GenericField 5 = sProjSpace PfaffianField 5 ≫ sP := by
  apply (coordinateChartCover PfaffianField).hom_ext
  dsimp only [coordinateChartCover]
  intro j
  have hm := awayι_comp_map_of_eq coefficientGraded coefficientGraded_irrelevant
    Nat.zero_lt_one (mem_ProjGrad_X GenericField 5 j) (mem_ProjGrad_X PfaffianField 5 j)
    (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from MvPolynomial.map_X _ _)
  change Proj.awayι (ProjGrad PfaffianField 5) (MvPolynomial.X j)
      (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one ≫
      (Proj.map coefficientGraded coefficientGraded_irrelevant ≫ sProjSpace GenericField 5) = _
  rw [← Category.assoc, hm, Category.assoc]
  unfold sProjSpace sProj sP
  simp only [Category.assoc, Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  convert away_cast_map_mk coefficientGraded (mem_ProjGrad_X GenericField 5 j)
    (mem_ProjGrad_X PfaffianField 5 j)
    (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from MvPolynomial.map_X _ _)
    0 (MvPolynomial.C c) (MvPolynomial.isHomogeneous_C (Fin 6) c) using 1
  · rfl
  · apply HomogeneousLocalization.val_injective
    change Localization.mk (MvPolynomial.C (genericToPfaffian c)) 1 =
      Localization.mk ((MvPolynomial.map genericToPfaffian) (MvPolynomial.C c)) 1
    rw [MvPolynomial.map_C]

/-- The comparison morphism from projective space over the coefficient field
into the actual fiber product. -/
def fieldToAmbient : ProjSpace PfaffianField 5 ⟶ ambientP5L :=
  pullback.lift (sProjSpace PfaffianField 5) fieldToGeneric
    fieldToGeneric_comp_structure.symm

/-- The comparison respects the projective projection. -/
theorem fieldToAmbient_projectivePr5 : fieldToAmbient ≫ projectivePr5 = fieldToGeneric :=
  pullback.lift_snd _ _ _

/-- The comparison respects the coefficient projection. -/
theorem fieldToAmbient_projectivePrP :
    fieldToAmbient ≫ projectivePrP = sProjSpace PfaffianField 5 :=
  pullback.lift_fst _ _ _

/-- The six chart inverse images have the exact original coordinate order. -/
theorem fieldToAmbient_preimage_productChart (j : Fin 6) :
    fieldToAmbient ⁻¹ᵁ projectiveProductCover.open_ j = projOpen PfaffianField 5 j := by
  change fieldToAmbient ⁻¹ᵁ (projectivePr5 ⁻¹ᵁ projOpen GenericField 5 j) = _
  rw [← Scheme.Hom.comp_preimage, fieldToAmbient_projectivePr5]
  exact fieldToGeneric_preimage_projOpen j

private theorem dehomog_map (j : Fin 6) (p : S₆ GenericField) :
    dehomogPoly PfaffianField 5 j (MvPolynomial.map genericToPfaffian p) =
      MvPolynomial.map genericToPfaffian (dehomogPoly GenericField 5 j p) := by
  suffices (dehomogPoly PfaffianField 5 j).toRingHom.comp (MvPolynomial.map genericToPfaffian) =
      (MvPolynomial.map genericToPfaffian).comp (dehomogPoly GenericField 5 j).toRingHom from
    RingHom.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [dehomogPoly]
  · intro i
    simp [dehomogPoly, chartVar]
    split_ifs <;> simp

/-- Under dehomogenized polynomial coordinates the chart map is ordinary
extension of coefficients. -/
theorem coefficientAwayMap_polynomial (j : Fin 6) :
    (projAwayEquivPoly PfaffianField 5 j).toRingHom.comp (coefficientAwayMap j) =
      (MvPolynomial.map genericToPfaffian).comp (projAwayEquivPoly GenericField 5 j).toRingHom := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (ProjGrad GenericField 5) (mem_ProjGrad_X GenericField 5 j) z
  have he := away_cast_map_mk coefficientGraded (mem_ProjGrad_X GenericField 5 j)
    (mem_ProjGrad_X PfaffianField 5 j)
    (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from MvPolynomial.map_X _ _)
    n p hp
  exact (congrArg (projAwayEquivPoly PfaffianField 5 j) he).trans
    ((projAwayEquivPoly_mk PfaffianField 5 j n (coefficientGraded p) (coefficientGraded.map_mem hp)).trans
      ((dehomog_map j p).trans
        (congrArg (MvPolynomial.map genericToPfaffian)
          (projAwayEquivPoly_mk GenericField 5 j n p hp).symm)))

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private theorem coefficientAwayMap_isPushout (j : Fin 6) :
    IsPushout (CommRingCat.ofHom genericToPfaffian)
      (CommRingCat.ofHom (algebraMap GenericField
        (ProjSecAway (projZeroEquiv GenericField 5) (MvPolynomial.X j))))
      (CommRingCat.ofHom (algebraMap PfaffianField
        (ProjSecAway (projZeroEquiv PfaffianField 5) (MvPolynomial.X j))))
      (CommRingCat.ofHom (coefficientAwayMap j)) := by
  have hp := CommRingCat.isPushout_of_isPushout GenericField PfaffianField
    (MvPolynomial (Fin 5) GenericField) (MvPolynomial (Fin 5) PfaffianField)
  refine hp.of_iso (Iso.refl _) (Iso.refl _)
    (projAwayEquivPoly GenericField 5 j).symm.toRingEquiv.toCommRingCatIso
    (projAwayEquivPoly PfaffianField 5 j).symm.toRingEquiv.toCommRingCatIso ?_ ?_ ?_ ?_
  · rfl
  · apply CommRingCat.hom_ext
    exact RingHom.ext (projAwayEquivPoly GenericField 5 j).symm.commutes
  · apply CommRingCat.hom_ext
    exact RingHom.ext (projAwayEquivPoly PfaffianField 5 j).symm.commutes
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    apply (projAwayEquivPoly PfaffianField 5 j).injective
    have he := RingHom.congr_fun (coefficientAwayMap_polynomial j)
      ((projAwayEquivPoly GenericField 5 j).symm p)
    change (projAwayEquivPoly PfaffianField 5 j)
      (coefficientAwayMap j ((projAwayEquivPoly GenericField 5 j).symm p)) =
        MvPolynomial.map genericToPfaffian
          ((projAwayEquivPoly GenericField 5 j) ((projAwayEquivPoly GenericField 5 j).symm p)) at he
    change (projAwayEquivPoly PfaffianField 5 j)
        ((projAwayEquivPoly PfaffianField 5 j).symm (MvPolynomial.map genericToPfaffian p)) =
      (projAwayEquivPoly PfaffianField 5 j)
        (coefficientAwayMap j ((projAwayEquivPoly GenericField 5 j).symm p))
    simpa only [AlgEquiv.apply_symm_apply] using he.symm

instance coordinateChart_isOpenImmersion (K : Type) [Field K] (j : Fin 6) :
    IsOpenImmersion ((coordinateChartCover K).f j) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι (ProjGrad K 5) (MvPolynomial.X j)
    (mem_ProjGrad_X K 5 j) Nat.zero_lt_one))

private theorem coordinateChart_structure (K : Type) [Field K] (j : Fin 6) :
    (coordinateChartCover K).f j ≫ sProjSpace K 5 =
      Spec.map (CommRingCat.ofHom (algebraMap K
        (ProjSecAway (projZeroEquiv K 5) (MvPolynomial.X j)))) := by
  change Proj.awayι (ProjGrad K 5) (MvPolynomial.X j) (mem_ProjGrad_X K 5 j)
    Nat.zero_lt_one ≫ (Proj.toSpecZero (ProjGrad K 5) ≫
      Spec.map (CommRingCat.ofHom (projZeroEquiv K 5).toRingHom)) = _
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private theorem coefficientChart_isPullback (j : Fin 6) :
    IsPullback (Spec.map (CommRingCat.ofHom (coefficientAwayMap j)))
      ((coordinateChartCover PfaffianField).f j)
      ((coordinateChartCover GenericField).f j) fieldToGeneric := by
  refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
  · exact awayι_comp_map_of_eq coefficientGraded coefficientGraded_irrelevant
      Nat.zero_lt_one (mem_ProjGrad_X GenericField 5 j) (mem_ProjGrad_X PfaffianField 5 j)
      (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from MvPolynomial.map_X _ _)
  · simpa only [coordinateChartCover, Proj.opensRange_awayι, projOpen] using
      fieldToGeneric_preimage_projOpen j

/-- Projective space over the coefficient field satisfies the actual
fiber-product universal property over the generic field. -/
theorem fieldToGeneric_isPullback :
    IsPullback fieldToGeneric (sProjSpace PfaffianField 5) (sProjSpace GenericField 5) sP := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (coordinateChartCover GenericField)
  dsimp only [coordinateChartCover]
  intro j
  have hlocal := (isPullback_SpecMap_of_isPushout _ _ _ _
    (coefficientAwayMap_isPushout j)).flip
  let hc := (coefficientChart_isPullback j).flip
  refine hlocal.of_iso hc.isoPullback
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans hc.isoPullback_hom_snd.symm
  · exact (Category.comp_id _).trans ((coordinateChart_structure PfaffianField j).symm.trans
      ((congrArg (fun f ↦ f ≫ sProjSpace PfaffianField 5) hc.isoPullback_hom_fst.symm).trans
        (Category.assoc _ _ _)))
  · exact (Category.comp_id _).trans ((coordinateChart_structure GenericField j).symm.trans
      (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The actual ambient fiber product is projective space over the Pfaffian
coefficient field. Both sides retain their structure over the generic field. -/
def ambientP5LIsoProj : ambientP5L ≅ ProjSpace PfaffianField 5 :=
  fieldToGeneric_isPullback.flip.isoPullback.symm

/-- The inverse comparison preserves the coefficient projection. -/
theorem ambientP5LIsoProj_inv_projectivePrP :
    ambientP5LIsoProj.inv ≫ projectivePrP = sProjSpace PfaffianField 5 :=
  fieldToGeneric_isPullback.flip.isoPullback_hom_fst

/-- The inverse comparison preserves the projective projection. -/
theorem ambientP5LIsoProj_inv_projectivePr5 :
    ambientP5LIsoProj.inv ≫ projectivePr5 = fieldToGeneric :=
  fieldToGeneric_isPullback.flip.isoPullback_hom_snd

private theorem ambientP5LIsoProj_inv_eq : ambientP5LIsoProj.inv = fieldToAmbient := by
  apply pullback.hom_ext
  · exact ambientP5LIsoProj_inv_projectivePrP.trans fieldToAmbient_projectivePrP.symm
  · exact ambientP5LIsoProj_inv_projectivePr5.trans fieldToAmbient_projectivePr5.symm

/-- The comparison is an isomorphism over `Spec GenericField`. -/
theorem ambientP5LIsoProj_comp_structure :
    ambientP5LIsoProj.hom ≫ (sProjSpace PfaffianField 5 ≫ sP) = sAmbientP5L := by
  have hi : ambientP5LIsoProj.inv ≫ sAmbientP5L = sProjSpace PfaffianField 5 ≫ sP := by
    unfold sAmbientP5L
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun f ↦ f ≫ sP) ambientP5LIsoProj_inv_projectivePrP)
  rw [← hi, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The standard-coordinate opens are transported in exactly the same order. -/
theorem ambientP5LIsoProj_preimage_projOpen (j : Fin 6) :
    ambientP5LIsoProj.hom ⁻¹ᵁ projOpen PfaffianField 5 j = projectiveProductCover.open_ j := by
  have h := fieldToAmbient_preimage_productChart j
  rw [← ambientP5LIsoProj_inv_eq] at h
  have he := congrArg (fun U ↦ ambientP5LIsoProj.hom ⁻¹ᵁ U) h
  simpa only [← Scheme.Hom.comp_preimage, Iso.hom_inv_id, Scheme.Hom.id_preimage] using he.symm

/-- The mixed six-open cover on the actual product, transported along the
base-change isomorphism. -/
def productStageCover (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (r : Fin 5) :
    FinAffineCover ambientP5L where
  m := 6
  open_ i := ambientP5LIsoProj.hom ⁻¹ᵁ (fieldStageCover G hG r).open_ i
  isAffine i := ((fieldStageCover G hG r).isAffine i).preimage ambientP5LIsoProj.hom
  covers := ambientP5LIsoProj.hom.iSup_preimage_eq_top (fieldStageCover G hG r).covers

/-- Explicit formula for all six transported stage opens. -/
theorem productStageCover_open (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) (i : Fin 6) :
    (productStageCover G hG r).open_ i =
      ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen (stageGenerators G r i) := rfl

/-- Every transported stage open is affine. -/
theorem productStageCover_isAffine (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) (i : Fin 6) : IsAffineOpen ((productStageCover G hG r).open_ i) :=
  (productStageCover G hG r).isAffine i

/-- All five stages keep `D(x)` as their first open. -/
theorem productStageCover_open_zero (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) : (productStageCover G hG r).open_ (0 : Fin 6) = projectiveProductCover.open_ (0 : Fin 6) :=
  ambientP5LIsoProj_preimage_projOpen 0

/-- All five stages keep `D(z)` as their second open. -/
theorem productStageCover_open_one (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) : (productStageCover G hG r).open_ (1 : Fin 6) = projectiveProductCover.open_ (1 : Fin 6) :=
  ambientP5LIsoProj_preimage_projOpen 1

/-- Stage four is the frozen ordered standard product cover, including its
exact six opens. -/
theorem productStageCover_four (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) :
    productStageCover G hG 4 = projectiveProductCover := by
  unfold productStageCover projectiveProductCover
  congr 1
  funext i
  exact (congrArg (fun F ↦ ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen F)
    (congrFun (stageGenerators_four G) i)).trans (ambientP5LIsoProj_preimage_projOpen i)

/-- The endpoint equality holds individually at every original coordinate index. -/
theorem productStageCover_four_open (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (i : Fin 6) : (productStageCover G hG 4).open_ i = projectiveProductCover.open_ i :=
  (congrArg (fun F ↦ ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen F)
    (congrFun (stageGenerators_four G) i)).trans (ambientP5LIsoProj_preimage_projOpen i)

/-- Every six-fold intersection using all stage indices retains `D(x)`,
regardless of the order of those indices. -/
theorem productStageIntersection_le_zero_of_surjective (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) (α : Fin 6 → Fin 6) (hα : Function.Surjective α) :
    (productStageCover G hG r).inter α ≤ projectiveProductCover.open_ (0 : Fin 6) := by
  obtain ⟨i, hi⟩ := hα 0
  exact (opensInter_le (productStageCover G hG r).open_ α i).trans
    ((congrArg (productStageCover G hG r).open_ hi).trans
      (productStageCover_open_zero G hG r)).le

/-- In particular, every nondegenerate ordered six-fold stage intersection
is contained in the fixed first coordinate chart. -/
theorem productStageIntersection_le_zero_of_injective (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) (α : Fin 6 → Fin 6) (hα : Function.Injective α) :
    (productStageCover G hG r).inter α ≤ projectiveProductCover.open_ (0 : Fin 6) :=
  productStageIntersection_le_zero_of_surjective G hG r α
    (Finite.surjective_of_injective hα)

/-- The ordered full stage intersection lies in `D(x)`. -/
theorem productStageIntersection_le_zero (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) :
    (productStageCover G hG r).inter (id : Fin 6 → Fin 6) ≤
      projectiveProductCover.open_ (0 : Fin 6) :=
  (opensInter_le (productStageCover G hG r).open_ id (0 : Fin 6)).trans
    (productStageCover_open_zero G hG r).le

/-- The same intersection also lies in `D(z)`. -/
theorem productStageIntersection_le_one (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) :
    (productStageCover G hG r).inter (id : Fin 6 → Fin 6) ≤
      projectiveProductCover.open_ (1 : Fin 6) :=
  (opensInter_le (productStageCover G hG r).open_ id (1 : Fin 6)).trans
    (productStageCover_open_one G hG r).le

/-- Seven-forms on every ordered full stage intersection are closed. -/
theorem productStageIntersection_seven_closed (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5)
    (η : deRhamSec sAmbientP5L ((productStageCover G hG r).inter (id : Fin 6 → Fin 6)) 7) :
    deRhamDiff GenericField _ 7 η = 0 :=
  productChart_seven_closed ((productStageCover G hG r).inter_isAffine id)
    0 (productStageIntersection_le_zero G hG r) η

open QcrGysinBTMonicProjectiveTraceClose

/-- At the `k`th swap append the coordinate chart replacing the old monic chart. -/
def productSevenOpens (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    Fin 7 → ambientP5L.Opens :=
  Fin.lastCases (ambientP5LIsoProj.hom ⁻¹ᵁ projOpen PfaffianField 5 (Fin.natAdd 2 k))
    (productStageCover G hG k.castSucc).open_

/-- The old six ordered opens are precisely the face omitting the appended chart. -/
theorem productSevenOpens_old (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    productSevenOpens G hG k ∘ bridgeFace (6 : Fin 7) =
      (productStageCover G hG k.castSucc).open_ := by
  funext i
  fin_cases i <;> rfl

/-- Replacing the selected old chart by the appended one gives the next stage
in its exact original order. -/
theorem productSevenOpens_new (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    productSevenOpens G hG k ∘ bridgeReplacementIndex k =
      (productStageCover G hG k.succ).open_ := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

/-- Each of the seven bridge opens is affine. -/
theorem productSevenOpens_isAffine (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (j : Fin 7) : IsAffineOpen (productSevenOpens G hG k j) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · exact (isAffineOpen_projOpen PfaffianField 5 (Fin.natAdd 2 k)).preimage ambientP5LIsoProj.hom
  · fin_cases i <;> exact (productStageCover G hG k.castSucc).isAffine _

/-- The old stage subfamily already covers the actual product. -/
theorem productSevenOpens_covers (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    ⨆ j, productSevenOpens G hG k j = ⊤ := by
  apply top_le_iff.mp
  rw [← (productStageCover G hG k.castSucc).covers]
  exact iSup_le fun i ↦ le_iSup_of_le (bridgeFace (6 : Fin 7) i)
    (congrFun (productSevenOpens_old G hG k) i).symm.le

/-- The actual seven-open affine bridge cover. -/
def productSevenCover (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    FinAffineCover ambientP5L :=
  sevenCover (productSevenOpens G hG k) (productSevenOpens_isAffine G hG k)
    (productSevenOpens_covers G hG k)

theorem productSevenOpens_zero (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    productSevenOpens G hG k (0 : Fin 7) = projectiveProductCover.open_ (0 : Fin 6) :=
  productStageCover_open_zero G hG k.castSucc

theorem productSevenOpens_one (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    productSevenOpens G hG k (1 : Fin 7) = projectiveProductCover.open_ (1 : Fin 6) :=
  productStageCover_open_one G hG k.castSucc

/-- The old face is itself a cover, as required by `sixFaceClasses_eq_of_bridge`. -/
theorem productSevenOpens_old_covers (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    ⨆ i, productSevenOpens G hG k (bridgeFace (6 : Fin 7) i) = ⊤ := by
  change iSup (productSevenOpens G hG k ∘ bridgeFace (6 : Fin 7)) = ⊤
  rw [productSevenOpens_old]
  exact (productStageCover G hG k.castSucc).covers

/-- The new order-preserving face is a cover; the frozen bridge permutation
restores its original six-generator order. -/
theorem productSevenOpens_new_covers (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    ⨆ i, productSevenOpens G hG k (bridgeFace (bridgeSwapFace k) i) = ⊤ := by
  have he : (productSevenOpens G hG k ∘ bridgeFace (bridgeSwapFace k)) ∘
      bridgeReplacementPermutation k = (productStageCover G hG k.succ).open_ :=
    (congrArg (fun f ↦ productSevenOpens G hG k ∘ f)
      (bridgeReplacementPermutation_index k)).trans (productSevenOpens_new G hG k)
  calc
    _ = iSup ((productSevenOpens G hG k ∘ bridgeFace (bridgeSwapFace k)) ∘
        bridgeReplacementPermutation k) :=
      (Equiv.iSup_comp (g := productSevenOpens G hG k ∘ bridgeFace (bridgeSwapFace k))
        (bridgeReplacementPermutation k)).symm
    _ = ⊤ := (congrArg iSup he).trans (productStageCover G hG k.succ).covers

/-- Every six-open bridge face retains one of the two fixed coordinate charts. -/
theorem productSevenFace_le_chart (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (j : Fin 7) :
    opensInter (productSevenOpens G hG k) (bridgeFace j) ≤ projectiveProductCover.open_ (0 : Fin 6) ∨
    opensInter (productSevenOpens G hG k) (bridgeFace j) ≤ projectiveProductCover.open_ (1 : Fin 6) := by
  by_cases hj : j = 0
  · subst j
    exact Or.inr ((opensInter_le (productSevenOpens G hG k) (bridgeFace 0) (0 : Fin 6)).trans
      (productSevenOpens_one G hG k).le)
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
    exact Or.inl ((opensInter_le (productSevenOpens G hG k) (bridgeFace j) i).trans
      ((congrArg (productSevenOpens G hG k) hi).trans (productSevenOpens_zero G hG k)).le)

/-- All bridge face forms of degree seven are closed for dimensional reasons. -/
theorem productSevenFace_seven_closed (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (j : Fin 7)
    (η : deRhamSec sAmbientP5L (opensInter (productSevenOpens G hG k) (bridgeFace j)) 7) :
    deRhamDiff GenericField _ 7 η = 0 := by
  obtain h | h := productSevenFace_le_chart G hG k j
  · exact productChart_seven_closed ((productSevenCover G hG k).inter_isAffine (bridgeFace j)) 0 h η
  · exact productChart_seven_closed ((productSevenCover G hG k).inter_isAffine (bridgeFace j)) 1 h η

end QcrGysinBTMonicProjectiveTraceFinal

import Proposal.QcrGysinBTGlobalBridgeClose
import Proposal.QcrGysinBTMonicProjectiveTraceFinal

/-!
# The exact four-open monic complement

The normalized product-chart opens agree with the homogeneous distinguished
opens transported along the coefficient-field projective isomorphism. Thus the
monic complement has the exact four-open affine cover, and forgetting support
in degree twelve is a linear equivalence.

The curve-support inclusion, the canonical arbitrary-matrix Cech transformation,
and the global supported-Gysin representative comparison are not proved here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose
open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMonicProjectiveTraceFinal
open QcrHypersurfaceResidue
open QcrCurveSmooth

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

namespace QcrGysinBTGlobalBridgeSeal

private def awayCast {A : Type} [CommRing A]
    {σ : Type} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {x y : A} (h : x = y) :
    HomogeneousLocalization.Away 𝒜 x ≃+* HomogeneousLocalization.Away 𝒜 y := by
  subst y
  exact RingEquiv.refl _

private theorem away_section_map_of_eq {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {d : ℕ} {x : A} {y : B} (hx : x ∈ 𝒜 d) (hxy : φ x = y)
    (hle : Proj.basicOpen ℬ y ≤ Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen 𝒜 x)
    (z : HomogeneousLocalization.Away 𝒜 x) :
    ((Proj.map φ hφ).appLE (Proj.basicOpen 𝒜 x) (Proj.basicOpen ℬ y) hle).hom
      ((Proj.awayToSection 𝒜 x).hom z) =
    (Proj.awayToSection ℬ y).hom
      (awayCast (𝒜 := ℬ) hxy (HomogeneousLocalization.Away.map φ x z)) := by
  subst y
  exact congrArg (fun ψ ↦ ψ.hom z) (Proj.awayToSection_comp_appLE φ hφ hx)

private theorem coefficient_chart_sections (j : Fin 6)
    (z : ProjSecAway (projZeroEquiv GenericField 5) (MvPolynomial.X j)) :
    (fieldToGeneric.appLE (projOpen GenericField 5 j) (projOpen PfaffianField 5 j)
      (fieldToGeneric_preimage_projOpen j).symm.le).hom
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one z) =
      projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one (coefficientAwayMap j z) := by
  exact away_section_map_of_eq coefficientGraded _
    (mem_ProjGrad_X GenericField 5 j)
    (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from
      MvPolynomial.map_X _ _) _ z

private theorem inverse_preimage_chart (j : Fin 6) :
    ambientP5LIsoProj.inv ⁻¹ᵁ projectiveProductCover.open_ j =
      projOpen PfaffianField 5 j := by
  rw [← ambientP5LIsoProj_preimage_projOpen, ← Scheme.Hom.comp_preimage,
    Iso.inv_hom_id, Scheme.Hom.id_preimage]

private theorem productChartPolynomialEquiv_C (j : Fin 6) (c : PfaffianField) :
    productChartPolynomialEquiv j (MvPolynomial.C c) =
      secPullback projectiveProductData.h₁ (le_preimage_top projectivePrP _)
        (QcrGysinBinding.coefficientSectionsEquiv.symm c) := by
  change productChartPolynomialEquiv j (MvPolynomial.monomial 0 c) = _
  simp only [productChartPolynomialEquiv, AlgEquiv.trans_apply,
    AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply,
    MvPolynomial.algebraTensorAlgEquiv_symm_monomial,
    Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change affineProductSectionsEquiv projectiveProductData
    ((QcrGysinBTStdResidue.stdCover).isAffine j)
    (QcrGysinBinding.coefficientSectionsEquiv.symm c ⊗ₜ[GenericField]
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly GenericField 5 j).symm 1))) = _
  erw [map_one, map_one, affineProductSectionsEquiv_tmul, map_one, mul_one]
  rfl

private theorem affineChart_sections_apply {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    (g : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion g]
    (hg : g ≫ sX = affineStructure K A) (U : X.Opens) (hU : g.opensRange = U)
    (x : Sec sX U) :
    QcrCurveSmooth.secEquivOfAffineChart sX g hg U hU x =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
        ((g.appLE U ⊤ (fun y _ ↦ hU ▸ show g y ∈ g.opensRange from ⟨y, rfl⟩)).hom x) := by
  subst U
  rfl

private theorem coefficientSectionsEquiv_apply (c : Sec QcrGysinClass.sP ⊤) :
    QcrGysinBinding.coefficientSectionsEquiv c =
      (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).hom.hom c := by
  erw [QcrGysinBinding.coefficientSectionsEquiv, affineChart_sections_apply]
  simp [Scheme.Hom.appLE]
  change (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).hom.hom
    (((Spec (CommRingCat.of PfaffianField)).presheaf.map (𝟙 (Opposite.op ⊤))).hom c) = _
  erw [(Spec (CommRingCat.of PfaffianField)).presheaf.map_id]
  rfl

private theorem productChartPolynomialEquiv_X (j : Fin 6) (i : Fin 5) :
    productChartPolynomialEquiv j (MvPolynomial.X i) =
      secPullback projectiveProductData.h₂ le_rfl
        (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
          (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
          ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) := by
  simp only [productChartPolynomialEquiv, AlgEquiv.trans_apply,
    AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply,
    MvPolynomial.algebraTensorAlgEquiv_symm_X, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change affineProductSectionsEquiv projectiveProductData
    (QcrGysinBTStdResidue.stdCover.isAffine j)
    (QcrGysinBinding.coefficientSectionsEquiv.symm 1 ⊗ₜ[GenericField]
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i)))) = _
  erw [affineProductSectionsEquiv_tmul, map_one, map_one, one_mul]
  rfl

private theorem inverse_polynomial_C (j : Fin 6) (c : PfaffianField) :
    (ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
      (projOpen PfaffianField 5 j) (inverse_preimage_chart j).symm.le).hom
      (productChartPolynomialEquiv j (MvPolynomial.C c)) =
      projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly PfaffianField 5 j).symm (MvPolynomial.C c)) := by
  rw [productChartPolynomialEquiv_C]
  change (projectivePrP.appLE ⊤ (projectiveProductCover.open_ j) _ ≫
    ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
      (projOpen PfaffianField 5 j) _).hom
        (QcrGysinBinding.coefficientSectionsEquiv.symm c) = _
  rw [Scheme.Hom.appLE_comp_appLE, ambientP5LIsoProj_inv_projectivePrP]
  have hc : QcrGysinBinding.coefficientSectionsEquiv.symm c =
      (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).inv.hom c := by
    apply (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).hom.hom
      (QcrGysinBinding.coefficientSectionsEquiv.symm c) =
        (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).commRingCatIsoToRingEquiv
          ((Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).commRingCatIsoToRingEquiv.symm c)
    rw [← coefficientSectionsEquiv_apply, AlgEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]
  rw [hc]
  change algebraMap PfaffianField (Sec (sProjSpace PfaffianField 5)
    (projOpen PfaffianField 5 j)) c = _
  exact ((projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
    (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one).commutes c).symm.trans
      (congrArg (projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one)
        ((projAwayEquivPoly PfaffianField 5 j).symm.commutes c).symm)

private theorem inverse_polynomial_X (j : Fin 6) (i : Fin 5) :
    (ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
      (projOpen PfaffianField 5 j) (inverse_preimage_chart j).symm.le).hom
      (productChartPolynomialEquiv j (MvPolynomial.X i)) =
      projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly PfaffianField 5 j).symm (MvPolynomial.X i)) := by
  rw [productChartPolynomialEquiv_X]
  change (projectivePr5.appLE (projOpen GenericField 5 j)
      (projectiveProductCover.open_ j) _ ≫
    ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
      (projOpen PfaffianField 5 j) _).hom
        (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
          (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
          ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) = _
  erw [Scheme.Hom.appLE_comp_appLE]
  simp only [ambientP5LIsoProj_inv_projectivePr5]
  rw [coefficient_chart_sections]
  congr 1
  apply (projAwayEquivPoly PfaffianField 5 j).injective
  have he := RingHom.congr_fun (coefficientAwayMap_polynomial j)
    ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))
  change (projAwayEquivPoly PfaffianField 5 j)
    (coefficientAwayMap j ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) =
      MvPolynomial.map genericToPfaffian ((projAwayEquivPoly GenericField 5 j)
        ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) at he
  simpa only [AlgEquiv.apply_symm_apply, MvPolynomial.map_X] using he

/-- The concrete product-chart polynomial coordinates agree with the
coefficient-field projective coordinates under the ambient isomorphism. -/
theorem productChartPolynomialEquiv_pullback (j : Fin 6)
    (p : MvPolynomial (Fin 5) PfaffianField) :
    (ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
      (projOpen PfaffianField 5 j) (inverse_preimage_chart j).symm.le).hom
      (productChartPolynomialEquiv j p) =
      projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly PfaffianField 5 j).symm p) := by
  have he :
      (ambientP5LIsoProj.inv.appLE (projectiveProductCover.open_ j)
        (projOpen PfaffianField 5 j) (inverse_preimage_chart j).symm.le).hom.comp
          (productChartPolynomialEquiv j).toRingHom =
      (projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one).toRingHom.comp
          (projAwayEquivPoly PfaffianField 5 j).symm.toRingHom :=
    MvPolynomial.ringHom_ext (inverse_polynomial_C j) (inverse_polynomial_X j)
  exact RingHom.congr_fun he p

private theorem homogeneousSection_isUnit {A σ : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (f : A) (z : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f))
    (x : Proj 𝒜) (hx : x ∈ Proj.basicOpen 𝒜 f) :
    IsUnit ((Proj 𝒜).presheaf.germ (Proj.basicOpen 𝒜 f) x hx
      ((Proj.awayToSection 𝒜 f).hom (HomogeneousLocalization.mk z))) ↔
      (z.num : A) ∉ x.asHomogeneousIdeal := by
  have he := congrArg (fun ψ ↦ ψ.hom (HomogeneousLocalization.mk z))
    (ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 f x hx)
  change (Proj 𝒜).presheaf.germ (Proj.basicOpen 𝒜 f) x hx
      ((Proj.awayToSection 𝒜 f).hom (HomogeneousLocalization.mk z)) =
    (Proj.stalkIso' 𝒜 x).toCommRingCatIso.inv.hom
      (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hx)
        (HomogeneousLocalization.mk z)) at he
  rw [he]
  change IsUnit ((Proj.stalkIso' 𝒜 x).symm
    (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hx)
      (HomogeneousLocalization.mk z))) ↔ _
  erw [MulEquiv.isUnit_map (f := (Proj.stalkIso' 𝒜 x).symm),
    ← HomogeneousLocalization.isUnit_iff_isUnit_val,
    HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

private theorem homogeneousSection_basicOpen {A σ : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (f : A) (z : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f)) :
    (Proj 𝒜).basicOpen ((Proj.awayToSection 𝒜 f).hom (HomogeneousLocalization.mk z)) =
      Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 (z.num : A) := by
  ext x
  by_cases hx : x ∈ Proj.basicOpen 𝒜 f
  · erw [Scheme.mem_basicOpen _ _ x hx, homogeneousSection_isUnit]
    exact (and_iff_right hx).symm
  · exact iff_of_false
      (fun h ↦ hx ((Proj 𝒜).basicOpen_le _ h)) (fun h ↦ hx h.1)

private theorem fieldChartPolynomial_basicOpen (j : Fin 6)
    {F : MvPolynomial (Fin 6) PfaffianField} {d : ℕ} (hF : F.IsHomogeneous d) :
    (ProjSpace PfaffianField 5).basicOpen
      (projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly PfaffianField 5 j).symm
          (dehomogPoly PfaffianField 5 j F))) =
      projOpen PfaffianField 5 j ⊓ fieldMonicBasicOpen F := by
  have hF' : F ∈ ProjGrad PfaffianField 5 (d • 1) := by
    change F.IsHomogeneous (d • 1)
    simpa only [smul_eq_mul, mul_one] using hF
  have he : (projAwayEquivPoly PfaffianField 5 j).symm
      (dehomogPoly PfaffianField 5 j F) =
      ProjSecAway.mk (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) d F hF' := by
    apply (projAwayEquivPoly PfaffianField 5 j).injective
    rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk]
  rw [he]
  exact homogeneousSection_basicOpen (ProjGrad PfaffianField 5) (MvPolynomial.X j)
    ⟨d • 1, ⟨F, hF'⟩,
      ⟨MvPolynomial.X j ^ d, SetLike.pow_mem_graded d (mem_ProjGrad_X PfaffianField 5 j)⟩,
      ⟨d, rfl⟩⟩

private theorem inverse_preimage_chartBasicOpen (j : Fin 6)
    {F : MvPolynomial (Fin 6) PfaffianField} {d : ℕ} (hF : F.IsHomogeneous d) :
    ambientP5LIsoProj.inv ⁻¹ᵁ productChartBasicOpen j F =
      projOpen PfaffianField 5 j ⊓ fieldMonicBasicOpen F := by
  have he := congrArg (fun a : Γ(ProjSpace PfaffianField 5, projOpen PfaffianField 5 j) ↦
      (ProjSpace PfaffianField 5).basicOpen a)
    (productChartPolynomialEquiv_pullback j (dehomogPoly PfaffianField 5 j F))
  erw [Scheme.basicOpen_appLE, fieldChartPolynomial_basicOpen j hF] at he
  have hle := ambientP5LIsoProj.inv.preimage_mono (productChartBasicOpen_le j F)
  rw [inverse_preimage_chart] at hle
  exact (inf_eq_right.mpr hle).symm.trans he

/-- The existing normalized-chart monic open is the exact transported
homogeneous distinguished open. -/
theorem monicComplementOpen_eq_preimage (k : Fin 4) :
    monicComplementOpen k =
      ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen (originalMonicHomogPoly k) := by
  have hi : ambientP5LIsoProj.inv ⁻¹ᵁ monicComplementOpen k =
      fieldMonicBasicOpen (originalMonicHomogPoly k) := by
    change ambientP5LIsoProj.inv ⁻¹ᵁ
      (⨆ j : Fin 6, productChartBasicOpen j (originalMonicHomogPoly k)) = _
    rw [Scheme.Hom.preimage_iSup]
    simp_rw [inverse_preimage_chartBasicOpen _ (originalMonicHomogPoly_isHomogeneous k)]
    rw [← iSup_inf_eq]
    have hcov : (⨆ j : Fin 6, projOpen PfaffianField 5 j) = ⊤ :=
      (projStdCover PfaffianField 5).covers
    rw [hcov, top_inf_eq]
  have he := congrArg (fun U ↦ ambientP5LIsoProj.hom ⁻¹ᵁ U) hi
  simpa only [← Scheme.Hom.comp_preimage, Iso.hom_inv_id,
    Scheme.Hom.id_preimage] using he

/-- Each of the four actual monic complement opens is affine. -/
theorem monicComplementOpen_isAffine (k : Fin 4) :
    IsAffineOpen (monicComplementOpen k) := by
  rw [monicComplementOpen_eq_preimage]
  exact (fieldMonicBasicOpen_isAffine (QcrGysinBTMonicCover.fiberMonicDegree_pos k)
    (originalMonicHomogPoly_isHomogeneous k)).preimage ambientP5LIsoProj.hom

/-- The exact four monic opens, without the twenty-four-chart refinement. -/
def monicComplementFourCover : FinAffineCover monicComplementUnion.toScheme :=
  FinAffineCover.ofOpensFamily monicComplementOpen
    (fun k ↦ le_iSup monicComplementOpen k)
    monicComplementOpen_isAffine rfl

theorem monicComplementFourCover_card : monicComplementFourCover.m = 4 := rfl

/-- Forgetting the common-zero-locus support is bijective in degree twelve. -/
theorem forgetSupport_monicComplement_bijective :
    Function.Bijective (H_dR_support_to_H_dR
      (j := monicComplementUnion.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12) :=
  forgetSupport_bijective_of_fourCover monicComplementUnion monicComplementFourCover
    (by decide)

/-- The supported and ambient groups with their actual generic-field scalars. -/
def forgetSupport_monicComplementEquiv :
    H_dR_support (j := monicComplementUnion.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12 ≃ₗ[GenericField]
      H_dR sAmbientP5L hAmbientP5L 12 :=
  LinearEquiv.ofBijective _ forgetSupport_monicComplement_bijective

end QcrGysinBTGlobalBridgeSeal

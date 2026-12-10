import Proposal.QcrGysinBTOverlapDivisorBridge
import Proposal.QcrGysinBTMatrixUnionDet

/-!
# Concrete principal overlap charts and smooth-chart divisor comparison

This module consolidates the concrete principal overlap chart instantiation
and smooth-chart divisor comparison:

1. **Concrete principal overlap charts** (`QcrGysinBTOverlapChartInst`):
   principal opens `chartPrincipalOpen a`, localized coordinate equivalences
   `overlapCoordinates` and `coordinatesEquiv a`, smoothness on the normalized
   polynomial model (`normalizedEquation_smooth`), and the four-equation
   enlargement comparison (`concreteFourEquation_comparison`).
2. **Smooth-chart divisor comparison** (`QcrGysinBTOverlapChartClose`):
   smoothness of the concrete hypersurface section (`hf`), identification of
   the closed-immersion kernel ideal (`hideal`), and the ordered divisor-Gysin
   to first-power monic support comparison
   (`concreteSmoothChart_divisorGysinNine_comparison`).
-/

set_option autoImplicit false

noncomputable section

/-! ## Part 1: Concrete principal opens of the original projection overlap -/

namespace QcrGysinBTOverlapChartInst

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham QcrHypersurfaceResidue
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass QcrGysinBT QcrGysinBTFinal
open QcrGysinClassClosing QcrGysinBTFourNormal
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalEnlargeDet
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTMonicFractions
open QcrGysinBTCoherentGysin QcrGysinBTCoherentGysinClose
open QcrGysinBTRegularNumerator QcrGysinBTRegularNumeratorSeal
open QcrGysinBTMVImage QcrGysinBTMVSourceGlue QcrGysinBTOverlapDivisorBridge
open QcrGysinBTMVSource
open QcrGysinBTDivisorNormClose
open QcrGysinBTDivisorNormClose.PrincipalGeometry
open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMVImageClose

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] chartMatrix chartNormals chartMonics chartDenominator
attribute [local implicit_reducible] projectiveProductCover projStdCover

abbrev overlapStructure := monicOverlapOpen.ι ≫ sAmbientP5L

/-- The denominator is evaluated on the actual overlap. -/
def denominatorSection (a : SmoothIncidenceChart) : Sec overlapStructure ⊤ :=
  QcrGysinBTMVImageClose.overlapRingHom (chartDenominator a)

/-- The principal open inside the actual overlap, before imposing `F`. -/
def chartPrincipalOpen (a : SmoothIncidenceChart) : monicOverlapOpen.toScheme.Opens :=
  monicOverlapOpen.toScheme.basicOpen (secToΓ overlapStructure ⊤ (denominatorSection a))

abbrev M (a : SmoothIncidenceChart) := (chartPrincipalOpen a).toScheme
abbrev sM (a : SmoothIncidenceChart) := (chartPrincipalOpen a).ι ≫ overlapStructure

theorem chartPrincipalOpen_isAffine (a : SmoothIncidenceChart) :
    IsAffineOpen (chartPrincipalOpen a) :=
  QcrGysinBTMVImageClose.monicOverlap_top_isAffine.basicOpen _

theorem hTop (a : SmoothIncidenceChart) : IsAffineOpen (⊤ : (M a).Opens) := by
  let : IsAffine (M a) := chartPrincipalOpen_isAffine a
  exact isAffineOpen_top _

/-- Restriction from overlap sections to the top of the principal open. -/
def overlapRestriction (a : SmoothIncidenceChart) :
    Sec overlapStructure ⊤ →ₐ[GenericField] Sec (sM a) ⊤ :=
  secPullback (f := (chartPrincipalOpen a).ι) rfl
    (le_preimage_top (chartPrincipalOpen a).ι ⊤)

theorem overlapRestriction_isLocalization (a : SmoothIncidenceChart) :
    IsAlgLocAway (overlapRestriction a) (denominatorSection a) :=
  secPullback_isLocalization_of_image_over (chartPrincipalOpen a).ι overlapStructure rfl
    QcrGysinBTMVImageClose.monicOverlap_top_isAffine (denominatorSection a) ⊤
    (le_preimage_top (chartPrincipalOpen a).ι ⊤) (Scheme.Opens.ι_image_top _)

/-- The canonical localized coordinate map, retaining the original overlap map. -/
def coordinates (a : SmoothIncidenceChart) :
    SmoothIncidenceRing a →ₐ[GenericField] Sec (sM a) ⊤ :=
  IsLocalization.Away.liftAlgHom (chartDenominator a)
    (f := (overlapRestriction a).comp QcrGysinBTMVImageClose.overlapRingHom)
    (overlapRestriction_isLocalization a).map_unit

theorem coordinates_algebraMap (a : SmoothIncidenceChart) (p : S) :
    coordinates a (algebraMap S (SmoothIncidenceRing a) p) =
      overlapRestriction a (QcrGysinBTMVImageClose.overlapRingHom p) :=
  IsLocalization.Away.lift_eq (chartDenominator a)
    (g := ((overlapRestriction a).comp QcrGysinBTMVImageClose.overlapRingHom).toRingHom)
    (overlapRestriction_isLocalization a).map_unit p

/-- Degree eight vanishes on every affine subopen of the concrete chart. -/
theorem hTopZeroM (a : SmoothIncidenceChart) (T : (M a).Opens) (hT : IsAffineOpen T) :
    Subsingleton (deRhamSec (sM a) T 8) := by
  have := ambientChart_topZero monicOverlapOpen
    ((chartPrincipalOpen a).ι ''ᵁ T) (hT.image_of_isOpenImmersion _)
  exact (deRhamFormEquiv (R := GenericField)
    (A := Sec overlapStructure ((chartPrincipalOpen a).ι ''ᵁ T))
    (KunnethPullbackAux.secOpenEquiv (chartPrincipalOpen a).ι overlapStructure T) 8
    ).symm.injective.subsingleton

/-- The inclusion of the principal open into the original ambient product. -/
abbrev chartToAmbient (a : SmoothIncidenceChart) : M a ⟶ ambientP5L :=
  (chartPrincipalOpen a).ι ≫ monicOverlapOpen.ι

/-- The actual hypersurface intersection, formed by base change. -/
abbrev Z (a : SmoothIncidenceChart) :=
  Limits.pullback (chartToAmbient a) ambientToProjective

abbrev i (a : SmoothIncidenceChart) : Z a ⟶ M a :=
  Limits.pullback.fst (chartToAmbient a) ambientToProjective

instance i_isClosedImmersion (a : SmoothIncidenceChart) : IsClosedImmersion (i a) := by
  dsimp only [i]
  infer_instance

abbrev sZ (a : SmoothIncidenceChart) := i a ≫ sM a

theorem hTopZ (a : SmoothIncidenceChart) : IsAffineOpen (⊤ : (Z a).Opens) := by
  simpa only [Scheme.Hom.preimage_top] using (hTop a).preimage (i a)

/-- The principal complement of the displayed hypersurface equation. -/
def equationComplement (a : SmoothIncidenceChart) : (M a).Opens :=
  (M a).basicOpen (secToΓ (sM a) ⊤ (smoothChartEquation (sM a) a (coordinates a)))

abbrev U (a : SmoothIncidenceChart) := (equationComplement a).toScheme
abbrev j (a : SmoothIncidenceChart) : U a ⟶ M a := (equationComplement a).ι
abbrev sU (a : SmoothIncidenceChart) := j a ≫ sM a

theorem hopen (a : SmoothIncidenceChart) :
    (M a).basicOpen (secToΓ (sM a) ⊤ (smoothChartEquation (sM a) a (coordinates a))) =
      (j a).opensRange :=
  (Scheme.Opens.opensRange_ι _).symm

/-- The ordered four equations as sections on the actual principal chart. -/
abbrev normals (a : SmoothIncidenceChart) : Fin 4 → Sec (sM a) ⊤ :=
  coordinates a ∘ chartNormals a

abbrev monics (a : SmoothIncidenceChart) : Fin 4 → Sec (sM a) ⊤ :=
  coordinates a ∘ chartMonics a

def transitionMatrix (a : SmoothIncidenceChart) :
    Matrix (Fin 4) (Fin 4) (Sec (sM a) ⊤) :=
  (chartMatrix a).map (coordinates a)

theorem transitionMatrix_mulVec (a : SmoothIncidenceChart) :
    (transitionMatrix a).mulVec (normals a) = monics a := by
  funext k
  exact ((coordinates a).toRingHom.map_mulVec (chartMatrix a) (chartNormals a) k).symm.trans
    (congrArg (coordinates a) (congrFun (chartMatrix_mulVec a) k))

abbrev hM (a : SmoothIncidenceChart) : Nonempty (FinAffineCover (M a)) :=
  ⟨singleOpenCover (hTop a)⟩

abbrev hMfour (a : SmoothIncidenceChart) :
    Nonempty (FinAffineCover (basicOpenSup (sM a) (normals a)).toScheme) :=
  ⟨basicOpenCover (sM a) (hTop a) (normals a)⟩

abbrev hMmonics (a : SmoothIncidenceChart) :
    Nonempty (FinAffineCover (basicOpenSup (sM a) (monics a)).toScheme) :=
  ⟨basicOpenCover (sM a) (hTop a) (monics a)⟩

theorem monicComplement_le_normalComplement (a : SmoothIncidenceChart) :
    basicOpenSup (sM a) (monics a) ≤ basicOpenSup (sM a) (normals a) :=
  basicOpenSup_le_of_span_le _ _ _
    (transitionMatrix_mulVec a ▸ span_range_mulVec_le (transitionMatrix a) (normals a))

/-- Concrete support enlargement from the four normals to the four monics. -/
abbrev fourEquationEnlarge (a : SmoothIncidenceChart) :=
  principalSupportEnlarge (sM a) (normals a) (monics a)
    (monicComplement_le_normalComplement a) (hM a) (hMfour a) (hMmonics a) 11

local instance overlapChartMorphism_isOpenImmersion : IsOpenImmersion overlapChartMorphism := by
  change IsOpenImmersion (monicOverlapOpen.ι ≫ productInverseChangeIso.inv)
  infer_instance

private theorem overlapChartMorphism_image :
    overlapChartMorphism ''ᵁ ⊤ =
      projectiveProductCover.open_ (0 : Fin 6) ⊓ projectiveProductCover.open_ (1 : Fin 6) := by
  change (monicOverlapOpen.ι ≫ productInverseChangeIso.inv) ''ᵁ ⊤ = _
  rw [Scheme.Hom.comp_image, Scheme.Opens.ι_image_top]
  exact (Scheme.Hom.inv_image productInverseChangeIso monicOverlapOpen).trans
    productInverseChange_preimage_monicOverlapOpen

private theorem overlapChartMorphism_le_zero :
    (⊤ : monicOverlapOpen.toScheme.Opens) ≤
      overlapChartMorphism ⁻¹ᵁ projectiveProductCover.open_ (0 : Fin 6) := by
  change (⊤ : monicOverlapOpen.toScheme.Opens) ≤
    overlapChartMorphism ⁻¹ᵁ projectiveProductCover.open_ (Fin.castAdd 4 (0 : Fin 2))
  rw [overlapChartMorphism, Scheme.Hom.comp_preimage,
    productForwardChange_preimage_first (0 : Fin 2)]
  exact fun x _ ↦ x.property.1

private theorem overlapChartPolynomial_isLocalization :
    IsAlgLocAway overlapChartPolynomial (MvPolynomial.X (0 : Fin 5)) := by
  have hp : productChartBasicOpen 0 (MvPolynomial.X (1 : Fin 6)) =
      projectiveProductCover.open_ (0 : Fin 6) ⊓ projectiveProductCover.open_ (1 : Fin 6) := by
    rw [productChartBasicOpen_eq (0 : Fin 6) (MvPolynomial.isHomogeneous_X _ _)]
    exact congrArg₂ (· ⊓ ·) rfl
      (QcrGysinBTMonicProjectiveTraceFinal.ambientP5LIsoProj_preimage_projOpen 1)
  have hx : productChartPolynomial 0 (MvPolynomial.X (1 : Fin 6)) =
      productChartPolynomialEquiv 0 (MvPolynomial.X (0 : Fin 5)) := by
    simp [productChartPolynomial, dehomogPoly, chartVar]
  have hloc := secPullback_isLocalization_of_image_over overlapChartMorphism sAmbientP5L
    overlapChartMorphism_comp_structure (projectiveProductCover.isAffine (0 : Fin 6))
    (productChartPolynomialEquiv 0 (MvPolynomial.X (0 : Fin 5))) ⊤
    overlapChartMorphism_le_zero
    (overlapChartMorphism_image.trans (hp.symm.trans
      (congrArg (fun t ↦ ambientP5L.basicOpen (secToΓ sAmbientP5L _ t)) hx)))
  simpa only [AlgEquiv.symm_apply_apply] using
    (isAlgLocAway_of_equiv (f₂ := overlapChartPolynomial) (productChartPolynomialEquiv 0).symm
    (AlgEquiv.refl (R := GenericField) (A₁ := Sec overlapStructure ⊤))
    (fun p ↦ by
      change _ = secPullback overlapChartMorphism_comp_structure _
        (productChartPolynomialEquiv 0 ((productChartPolynomialEquiv 0).symm p))
      rw [AlgEquiv.apply_symm_apply]
      rfl) hloc)

private def fivePolynomialEquiv :
    MvPolynomial (Fin 5) PfaffianField ≃ₐ[GenericField]
      MvPolynomial (Fin 4) (Polynomial PfaffianField) :=
  (((MvPolynomial.renameEquiv PfaffianField (finSuccEquiv 4)).trans
    (MvPolynomial.optionEquivRight PfaffianField (Fin 4))).restrictScalars GenericField)

private theorem fivePolynomialEquiv_zero :
    fivePolynomialEquiv (MvPolynomial.X (0 : Fin 5)) = MvPolynomial.C Polynomial.X := by
  simp [fivePolynomialEquiv]

private theorem fivePolynomialEquiv_succ (k : Fin 4) :
    fivePolynomialEquiv (MvPolynomial.X k.succ) = MvPolynomial.X k := by
  simp [fivePolynomialEquiv]

private def coefficientLocalization :
    MvPolynomial (Fin 4) (Polynomial PfaffianField) →ₐ[GenericField] S :=
  MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField) R)

private theorem coefficientLocalization_isLocalization :
    IsAlgLocAway (K := GenericField) coefficientLocalization
      (MvPolynomial.C (σ := Fin 4) (Polynomial.X : Polynomial PfaffianField)) := by
  let : Algebra (MvPolynomial (Fin 4) (Polynomial PfaffianField)) S :=
    MvPolynomial.algebraMvPolynomial
  have : IsLocalization (Submonoid.powers
      (MvPolynomial.C (σ := Fin 4) (Polynomial.X : Polynomial PfaffianField))) S := by
    rw [← Submonoid.map_powers]
    exact MvPolynomial.isLocalization (Submonoid.powers Polynomial.X) R
  exact isAlgLocAway_of_isLocalization (K := GenericField)
    (A := MvPolynomial (Fin 4) (Polynomial PfaffianField)) (B := S)
    coefficientLocalization (MvPolynomial.C Polynomial.X) rfl

private theorem localization_comparison_bijective
    {K A B C : Type} [Field K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (f : A →ₐ[K] B) (g : A →ₐ[K] C) (h : B →ₐ[K] C) (t : A)
    (hf : IsAlgLocAway f t) (hg : IsAlgLocAway g t)
    (hcomm : ∀ a, h (f a) = g a) : Function.Bijective h := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Algebra A C := g.toRingHom.toAlgebra
  have : IsLocalization (Submonoid.powers t) B := hf.toIsLocalization
  have : IsLocalization (Submonoid.powers t) C := hg.toIsLocalization
  let e := IsLocalization.algEquiv (Submonoid.powers t) B C
  have he : h.toRingHom = e.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    apply RingHom.ext
    intro a
    exact (hcomm a).trans (e.commutes a).symm
  change Function.Bijective h.toRingHom
  rw [he]
  exact e.bijective

private def overlapPolynomialLocalization :
    MvPolynomial (Fin 4) (Polynomial PfaffianField) →ₐ[GenericField]
      Sec overlapStructure ⊤ :=
  overlapChartPolynomial.comp fivePolynomialEquiv.symm.toAlgHom

private theorem overlapPolynomialLocalization_isLocalization :
    IsAlgLocAway overlapPolynomialLocalization
      (MvPolynomial.C (σ := Fin 4) (Polynomial.X : Polynomial PfaffianField)) := by
  rw [← fivePolynomialEquiv_zero]
  exact isAlgLocAway_of_equiv (K := GenericField)
    (A₂ := MvPolynomial (Fin 4) (Polynomial PfaffianField))
    (f₂ := overlapPolynomialLocalization) fivePolynomialEquiv
    (AlgEquiv.refl (R := GenericField) (A₁ := Sec overlapStructure ⊤))
    (fun p ↦ by
      change overlapChartPolynomial p =
        overlapChartPolynomial (fivePolynomialEquiv.symm (fivePolynomialEquiv p))
      rw [AlgEquiv.symm_apply_apply]) overlapChartPolynomial_isLocalization

private theorem coefficientLocalization_commutes :
    QcrGysinBTMVImageClose.overlapRingHom.comp coefficientLocalization =
      overlapPolynomialLocalization := by
  have h : (QcrGysinBTMVImageClose.overlapRingHom.comp coefficientLocalization).comp
      fivePolynomialEquiv.toAlgHom = overlapChartPolynomial := by
    apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [coefficientLocalization, fivePolynomialEquiv, overlapPolynomialParameterHom,
        overlapFieldHom]
    · intro k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · change QcrGysinBTMVImageClose.overlapRingHom
          (coefficientLocalization (fivePolynomialEquiv (MvPolynomial.X (0 : Fin 5)))) = _
        rw [fivePolynomialEquiv_zero]
        simp [coefficientLocalization, overlapPolynomialParameterHom]
      · change QcrGysinBTMVImageClose.overlapRingHom
          (coefficientLocalization (fivePolynomialEquiv (MvPolynomial.X j.succ))) = _
        rw [fivePolynomialEquiv_succ]
        simp [coefficientLocalization]
  apply AlgHom.ext
  intro p
  change QcrGysinBTMVImageClose.overlapRingHom (coefficientLocalization p) =
    overlapChartPolynomial (fivePolynomialEquiv.symm p)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using
    AlgHom.congr_fun h (fivePolynomialEquiv.symm p)

attribute [local irreducible] QcrGysinBTMVImageClose.overlapRingHom
attribute [local irreducible] coefficientLocalization overlapPolynomialLocalization fivePolynomialEquiv

/-- The frozen Laurent presentation is an equivalence on the actual overlap. -/
def overlapCoordinates : S ≃ₐ[GenericField] Sec overlapStructure ⊤ :=
  AlgEquiv.ofBijective QcrGysinBTMVImageClose.overlapRingHom
    (localization_comparison_bijective coefficientLocalization overlapPolynomialLocalization
      QcrGysinBTMVImageClose.overlapRingHom
      (MvPolynomial.C (σ := Fin 4) (Polynomial.X : Polynomial PfaffianField))
      coefficientLocalization_isLocalization overlapPolynomialLocalization_isLocalization
      (fun p ↦ by
        exact DFunLike.congr_fun coefficientLocalization_commutes p))

private theorem coordinates_source_isLocalization (a : SmoothIncidenceChart) :
    IsAlgLocAway ((overlapRestriction a).comp QcrGysinBTMVImageClose.overlapRingHom)
      (chartDenominator a) := by
  have h := isAlgLocAway_of_equiv
    (f₂ := (overlapRestriction a).comp QcrGysinBTMVImageClose.overlapRingHom)
    overlapCoordinates.symm
    (AlgEquiv.refl (R := GenericField) (A₁ := Sec (sM a) ⊤))
    (fun p ↦ by
      change overlapRestriction a p =
        overlapRestriction a (overlapCoordinates (overlapCoordinates.symm p))
      rw [AlgEquiv.apply_symm_apply]) (overlapRestriction_isLocalization a)
  change IsAlgLocAway _
    (overlapCoordinates.symm (overlapCoordinates (chartDenominator a))) at h
  simpa only [AlgEquiv.symm_apply_apply] using h

theorem coordinates_bijective (a : SmoothIncidenceChart) : Function.Bijective (coordinates a) :=
  localization_comparison_bijective
    (IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a))
    ((overlapRestriction a).comp QcrGysinBTMVImageClose.overlapRingHom) (coordinates a)
    (chartDenominator a)
    (isAlgLocAway_of_isLocalization
      (IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)) (chartDenominator a) rfl)
    (coordinates_source_isLocalization a) (coordinates_algebraMap a)

/-- Every concrete principal chart has exactly the specified smooth-chart algebra. -/
def coordinatesEquiv (a : SmoothIncidenceChart) :
    SmoothIncidenceRing a ≃ₐ[GenericField] Sec (sM a) ⊤ :=
  AlgEquiv.ofBijective (coordinates a) (coordinates_bijective a)

/-- Smoothness on the normalized polynomial model, before inverting the overlap parameter. -/
theorem normalizedEquation_smooth (a : SmoothIncidenceChart) :
    IsSmoothPrincipal GenericField (fourNormalGenerators 0 a.i a.j a.hij a.r a.hr a.v 0) := by
  classical
  let N := NormalizedPolynomialLocalization 0 a.i a.j a.hij a.r a.hr a.v
  by_cases hN : Nontrivial N
  · let : Nontrivial N := hN
    obtain ⟨b, hb⟩ := fourNormalGenerators_coordinates 0 a.i a.j a.hij a.r a.hr a.v
    obtain ⟨δ, hδ⟩ := exists_normalized_derivation_sextic_eq_one 0 a.i a.j a.hij a.r a.hr a.v
    have ht : fourNormalGenerators 0 a.i a.j a.hij a.r a.hr a.v 0 ≠ 0 := by
      intro h
      have hz : δ (fourNormalGenerators 0 a.i a.j a.hij a.r a.hr a.v 0) = 0 := by
        rw [h, map_zero]
      exact one_ne_zero (hδ.symm.trans hz)
    exact ⟨Or.inr ⟨fun _ _ h ↦ mul_left_cancel₀ ht h, 6, b, hb 0⟩⟩
  · let : Subsingleton N := not_nontrivial_iff_subsingleton.mp hN
    exact ⟨Or.inl (isUnit_of_subsingleton _)⟩

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] firstPowerSupportClass localFourNormalCupSupportClass
attribute [local irreducible] coordinates chartTopCoord chartKaehlerBasis
attribute [local irreducible] deRhamMap deRhamWedge normalWedge
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj

private theorem map_orderedNumerator {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (P : Matrix (Fin 4) (Fin 4) A)
    (f : Fin 4 → A) (η : deRhamModule K A 3) :
    deRhamMap φ 7 (P.det • deRhamWedge K A 3 4 η (normalWedge f)) =
      (P.map φ).det • deRhamWedge K B 3 4 (deRhamMap φ 3 η) (normalWedge (φ ∘ f)) := by
  rw [deRhamMap_smul, deRhamMap_wedge φ 3 4, normalWedge_map φ f]
  exact congrArg (fun c : B ↦ c •
    deRhamWedge K B 3 4 (deRhamMap φ 3 η) (normalWedge (φ ∘ f)))
    (φ.toRingHom.map_det P)

/-- Ordered numerator transport, including the determinant of the four-equation matrix. -/
theorem determinantNumerator_map (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :
    deRhamMap (coordinates a) 7
      ((chartMatrix a).det • deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η
        (normalWedge (chartNormals a))) =
      (transitionMatrix a).det •
        deRhamWedge GenericField (Sec (sM a) ⊤) 3 4 (deRhamMap (coordinates a) 3 η)
          (normalWedge (normals a)) := by
  exact map_orderedNumerator (coordinates a) (chartMatrix a) (chartNormals a) η

private theorem localCup_enlarge {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of GenericField)) (hTop : IsAffineOpen (⊤ : X.Opens))
    (f m : Fin 4 → Sec s ⊤) (P : Matrix (Fin 4) (Fin 4) (Sec s ⊤)) (hrel : P.mulVec f = m)
    (hzero : ∀ T : X.Opens, IsAffineOpen T → Subsingleton (deRhamSec s T 8))
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme))
    (hM : Nonempty (FinAffineCover (basicOpenSup s m).toScheme))
    (η : deRhamSec s ⊤ 3) :
    principalSupportEnlarge s f m
      (basicOpenSup_le_of_span_le _ m f (hrel ▸ span_range_mulVec_le P f)) hX hF hM 11
      (localFourNormalCupSupportClass s hTop f hzero hX hF η) =
      (localCupUnit : GenericField) • firstPowerSupportClass s hzero hTop m hX hM
        (P.det • deRhamWedge GenericField (Sec s ⊤) 3 4 η (normalWedge f)) := by
  rw [localFourNormalCupSupportClass_eq, map_neg, localCupUnit_val, neg_one_smul]
  exact congrArg Neg.neg
    (firstPowerSupportClass_of_mulVec (p := 7) (q := 3) s hzero hTop
      f m P hrel hX hF hM _)

/-- The concrete enlargement has the prescribed cup unit `-1` on every chart. -/
theorem concreteFourEquation_enlargement (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :
    fourEquationEnlarge a
      (localFourNormalCupSupportClass (sM a) (hTop a) (normals a) (hTopZeroM a)
        (hM a) (hMfour a) (deRhamMap (coordinates a) 3 η)) =
      (localCupUnit : GenericField) •
        firstPowerSupportClass (sM a) (hTopZeroM a) (hTop a) (monics a)
          (hM a) (hMmonics a)
          (deRhamMap (coordinates a) 7
            ((chartMatrix a).det • deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η
              (normalWedge (chartNormals a)))) := by
  rw [determinantNumerator_map]
  exact localCup_enlarge (sM a) (hTop a) (normals a) (monics a) (transitionMatrix a)
    (transitionMatrix_mulVec a) (hTopZeroM a) (hM a) (hMfour a) (hMmonics a) _

/-- The same ordered representative computes enlargement and the localized overlap fraction. -/
theorem concreteFourEquation_comparison (a : SmoothIncidenceChart) (θ : OverlapSource)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3)
    (hη : deRhamMap (Ideal.Quotient.mkₐ GenericField
        (Ideal.span (Set.range (chartNormals a)))) 3 η =
      deRhamMap (chartCurveRestriction a) 3 θ) :
    fourEquationEnlarge a
      (localFourNormalCupSupportClass (sM a) (hTop a) (normals a) (hTopZeroM a)
        (hM a) (hMfour a) (deRhamMap (coordinates a) 3 η)) =
      (localCupUnit : GenericField) •
        firstPowerSupportClass (sM a) (hTopZeroM a) (hTop a) (monics a)
          (hM a) (hMmonics a)
          (deRhamMap (coordinates a) 7
            ((chartMatrix a).det • deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η
              (normalWedge (chartNormals a)))) ∧
    overlapFractionLocalization (chartDenominator a) (overlapTopFraction θ) =
      chartFirstTopFraction a
        (chartMonicLocalizationMap a ((chartMatrix a).det * chartTopCoord a
          (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η
            (normalWedge (chartNormals a))))) :=
  ⟨concreteFourEquation_enlargement a η, (chart_coherent_transition a θ η hη).2⟩

end QcrGysinBTOverlapChartInst

/-! ## Part 2: Closing the concrete smooth-chart divisor comparison -/

namespace QcrGysinBTOverlapChartClose

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open HodgeComputer.CechDeRham QcrHypersurfaceResidue
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass QcrGysinBT QcrGysinBTFinal QcrGysinClassClosing QcrGysinClassFinal QcrGysinBTFourNormal
open QcrGysinBTFourNormalClose QcrGysinBTRegularNumerator QcrGysinBTRegularNumeratorSeal
open QcrGysinBTGlobalBridge QcrGysinBTGlobalEnlargeDet QcrGysinBTGlobalSupportEnlarge
open QcrGysinBTCoherentGysin QcrGysinBTCoherentGysinClose QcrGysinBTMonicFractions
open QcrGysinBTNumeratorBridge
open QcrGysinBTMVImage QcrGysinBTMVSource QcrGysinBTMVSourceGlue QcrGysinBTOverlapDivisorBridge
open QcrGysinBTOverlapChartInst QcrGysinBTDivisorNorm QcrGysinBTDivisorNormClose
open QcrGysinBTDivisorNormClose.PrincipalGeometry
open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMVImageClose

attribute [local implicit_reducible] projectiveProductCover projStdCover QcrHypersurfaceResidue.sP5
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] sAmbientP5L ambientToProjective genericF pfaffianGenericF
attribute [local irreducible] chartNormals chartMatrix chartDenominator

private def parameterShift : AffineFivePolynomial ≃ₐ[PfaffianField] AffineFivePolynomial :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.X 2 - MvPolynomial.X 4,
      MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4])
    (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.X 2 + MvPolynomial.X 4,
      MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4])
    (by ext k; fin_cases k <;> simp; ring)
    (by ext k; fin_cases k <;> simp; ring)

private def polynomialSplitEquiv :
    NormalizationQuotient 0 ≃ₐ[GenericField] MvPolynomial (Fin 4) (Polynomial PfaffianField) :=
  (((normalizationQuotientEquiv 0).trans parameterShift).trans
    ((MvPolynomial.renameEquiv PfaffianField (finSuccEquiv 4)).trans
      (MvPolynomial.optionEquivRight PfaffianField (Fin 4)))).restrictScalars GenericField

private theorem polynomialSplitEquiv_mk (p : SpatialPolynomial) :
    polynomialSplitEquiv (normalizationMk 0 p) =
      (MvPolynomial.optionEquivRight PfaffianField (Fin 4))
        ((MvPolynomial.renameEquiv PfaffianField (finSuccEquiv 4))
          (parameterShift (normalizationEval 0 p))) := rfl

private def normalizedOverlap : NormalizationQuotient 0 →ₐ[GenericField] S :=
  (MvPolynomial.mapAlgHom
    (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField) R)).comp
      polynomialSplitEquiv.toAlgHom

private theorem normalizedOverlap_polynomial (p : SpatialPolynomial) :
    normalizedOverlap (normalizationMk 0 p) = overlapPolynomialMap p := by
  suffices (normalizedOverlap.toRingHom.comp (normalizationMk 0).toRingHom) =
      overlapPolynomialMap from RingHom.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro c
    change normalizedOverlap (normalizationMk 0 (MvPolynomial.C c)) = _
    simp only [normalizedOverlap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      polynomialSplitEquiv_mk, normalizationEval, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, parameterShift, AlgEquiv.ofAlgHom_apply,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
      MvPolynomial.optionEquivRight_C, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C,
      overlapPolynomialMap, splitProjectionPolynomialMap,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    exact congrArg MvPolynomial.C
      (IsScalarTower.algebraMap_apply PfaffianField (Polynomial PfaffianField) R c).symm
  · intro k
    change normalizedOverlap (normalizationMk 0 (MvPolynomial.X k)) = _
    simp only [normalizedOverlap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      polynomialSplitEquiv_mk, normalizationEval, MvPolynomial.aeval_X]
    fin_cases k <;>
      simp [normalizationCoordinates, parameterShift, overlapPolynomialMap,
        splitProjectionPolynomialMap, splitProjectionCoordinates, overlapParameter,
        show (finSuccEquiv 4) (1 : Fin 5) = some (0 : Fin 4) from rfl,
        show (finSuccEquiv 4) (2 : Fin 5) = some (1 : Fin 4) from rfl,
        show (finSuccEquiv 4) (3 : Fin 5) = some (2 : Fin 4) from rfl,
        show (finSuccEquiv 4) (4 : Fin 5) = some (3 : Fin 4) from rfl]

private theorem normalizedOverlap_isLocalization :
    IsAlgLocAway normalizedOverlap (normalizationMk 0 (projectionForms 1)) := by
  let f := QcrGysinBTOverlapChartInst.coefficientLocalization
  have hf := QcrGysinBTOverlapChartInst.coefficientLocalization_isLocalization
  have he : polynomialSplitEquiv (normalizationMk 0 (projectionForms 1)) =
      MvPolynomial.C Polynomial.X := by
    simp only [polynomialSplitEquiv_mk, projectionForms]
    simp [normalizationEval, normalizationCoordinates, parameterShift,
      show (finSuccEquiv 4) (2 : Fin 5) = some (1 : Fin 4) from rfl,
      show (finSuccEquiv 4) (4 : Fin 5) = some (3 : Fin 4) from rfl]
    ring
  rw [← he] at hf
  have h := isAlgLocAway_of_equiv (f₂ := normalizedOverlap) polynomialSplitEquiv.symm
    (AlgEquiv.refl (R := GenericField) (A₁ := S))
    (fun p ↦ by
      change f p = f (polynomialSplitEquiv (polynomialSplitEquiv.symm p))
      rw [AlgEquiv.apply_symm_apply]) hf
  simpa only [AlgEquiv.symm_apply_apply] using h

private abbrev normalizedDenominator (a : SmoothIncidenceChart) : NormalizationQuotient 0 :=
  normalizationMk 0 (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)

private instance normalized_isLocalization (a : SmoothIncidenceChart) :
    IsLocalization.Away (normalizedDenominator a)
      (NormalizedPolynomialLocalization 0 a.i a.j a.hij a.r a.hr a.v) := by
  change IsLocalization (Submonoid.powers
    (algebraMap SpatialPolynomial (NormalizationQuotient 0)
      (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v))) _
  rw [← Submonoid.map_powers]
  exact inferInstanceAs (IsLocalization
    (Algebra.algebraMapSubmonoid (NormalizationQuotient 0)
      (Submonoid.powers (formalRefinementDenominator 0 a.i a.j a.hij a.r a.hr a.v)))
    (NormalizedPolynomialLocalization 0 a.i a.j a.hij a.r a.hr a.v))

private instance normalized_scalarTower (a : SmoothIncidenceChart) :
    IsScalarTower GenericField (NormalizationQuotient 0)
      (NormalizedPolynomialLocalization 0 a.i a.j a.hij a.r a.hr a.v) :=
  IsScalarTower.of_algebraMap_eq (R := GenericField) (S := NormalizationQuotient 0)
    (A := NormalizedPolynomialLocalization 0 a.i a.j a.hij a.r a.hr a.v) fun _ ↦ rfl

private theorem normalizedDenominator_unit (a : SmoothIncidenceChart) :
    IsUnit (((IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)).comp
      normalizedOverlap) (normalizedDenominator a)) := by
  change IsUnit (algebraMap S (SmoothIncidenceRing a)
    (normalizedOverlap (normalizationMk 0 _)))
  rw [normalizedOverlap_polynomial]
  simpa only [chartDenominator] using
    IsLocalization.Away.algebraMap_isUnit (chartDenominator a) (S := SmoothIncidenceRing a)

private def normalizedToChart (a : SmoothIncidenceChart) :
    NormalizedPolynomialLocalization 0 a.i a.j a.hij a.r a.hr a.v →ₐ[GenericField]
      SmoothIncidenceRing a :=
  IsLocalization.Away.liftAlgHom (normalizedDenominator a)
    (f := (IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)).comp normalizedOverlap)
    (normalizedDenominator_unit a)

private theorem normalizedToChart_isLocalization (a : SmoothIncidenceChart) :
    IsAlgLocAway (normalizedToChart a)
      (algebraMap (NormalizationQuotient 0)
        (NormalizedPolynomialLocalization 0 a.i a.j a.hij a.r a.hr a.v)
        (normalizationMk 0 (projectionForms 1))) := by
  let Q := NormalizationQuotient 0
  let N := NormalizedPolynomialLocalization 0 a.i a.j a.hij a.r a.hr a.v
  let : Algebra Q S := normalizedOverlap.toRingHom.toAlgebra
  let : Algebra Q (SmoothIncidenceRing a) :=
    (((IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)).comp
      normalizedOverlap).toRingHom).toAlgebra
  let : Algebra N (SmoothIncidenceRing a) := (normalizedToChart a).toRingHom.toAlgebra
  let : SMul Q N := (inferInstance : Algebra Q N).toSMul
  let : SMul N (SmoothIncidenceRing a) := (inferInstance : Algebra N (SmoothIncidenceRing a)).toSMul
  let : SMul Q S := (inferInstance : Algebra Q S).toSMul
  let : SMul Q (SmoothIncidenceRing a) := (inferInstance : Algebra Q (SmoothIncidenceRing a)).toSMul
  let : SMul S (SmoothIncidenceRing a) := (inferInstance : Algebra S (SmoothIncidenceRing a)).toSMul
  have : IsScalarTower Q S (SmoothIncidenceRing a) :=
    IsScalarTower.of_algebraMap_eq (R := Q) (S := S) (A := SmoothIncidenceRing a) fun _ ↦ rfl
  have : IsScalarTower Q N (SmoothIncidenceRing a) :=
    IsScalarTower.of_algebraMap_eq (R := Q) (S := N) (A := SmoothIncidenceRing a) fun q ↦
      (IsLocalization.Away.lift_eq (normalizedDenominator a)
        (normalizedDenominator_unit a) q).symm
  have : IsLocalization.Away (normalizationMk 0 (projectionForms 1)) S :=
    normalizedOverlap_isLocalization.toIsLocalization
  have : IsLocalization.Away (algebraMap Q S (normalizedDenominator a))
      (SmoothIncidenceRing a) := by
    change IsLocalization.Away (normalizedOverlap (normalizationMk 0 _)) _
    rw [normalizedOverlap_polynomial]
    exact inferInstanceAs (IsLocalization.Away (chartDenominator a) (SmoothIncidenceRing a))
  have := IsLocalization.Away.commutes N S (SmoothIncidenceRing a)
    (normalizedDenominator a) (normalizationMk 0 (projectionForms 1))
  exact isAlgLocAway_of_isLocalization (normalizedToChart a) _ rfl

private theorem normalizedToChart_generators (a : SmoothIncidenceChart) (k : Fin 4) :
    normalizedToChart a (fourNormalGenerators 0 a.i a.j a.hij a.r a.hr a.v k) =
      chartNormals a k := by
  change normalizedToChart a
    (algebraMap (NormalizationQuotient 0)
      (NormalizedPolynomialLocalization 0 a.i a.j a.hij a.r a.hr a.v)
      (normalizationMk 0 (ambientJacobianEquations 0 a.i a.j a.hij a.r a.hr (fourNormalIndex k)))) = _
  rw [normalizedToChart, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  change algebraMap S (SmoothIncidenceRing a)
    (normalizedOverlap (normalizationMk 0 _)) = _
  rw [normalizedOverlap_polynomial, chartNormals]
  rfl

/-- Smoothness is transported from the normalized model to the concrete sections. -/
theorem hf (a : SmoothIncidenceChart) :
    IsSmoothPrincipal GenericField (smoothChartEquation (sM a) a (coordinates a)) := by
  have h := isSmoothPrincipal_of_isAlgLocAway (normalizedToChart_isLocalization a)
    (normalizedEquation_smooth a)
  rw [normalizedToChart_generators] at h
  exact isSmoothPrincipal_of_algEquiv (coordinatesEquiv a) h

attribute [local irreducible] chartPrincipalOpen equationComplement coordinates coordinatesEquiv

private def genericChartPolynomial (p : GenericSpatialPoly) :
    Sec QcrHypersurfaceResidue.sP5 ((projStdCover GenericField 5).open_ (0 : Fin 6)) :=
  (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
    (mem_ProjGrad_X GenericField 5 0) Nat.zero_lt_one)
      ((projAwayEquivPoly GenericField 5 0).symm (dehomogPoly GenericField 5 0 p))

private theorem productChartPolynomial_map (p : GenericSpatialPoly) :
    productChartPolynomial 0 (MvPolynomial.map genericToPfaffian p) =
      secPullback projectivePr5_comp_structure le_rfl (genericChartPolynomial p) := by
  have hm : dehomogPoly PfaffianField 5 0 (MvPolynomial.map genericToPfaffian p) =
      MvPolynomial.map genericToPfaffian (dehomogPoly GenericField 5 0 p) :=
    by
      suffices ((dehomogPoly PfaffianField 5 0).toRingHom.comp
          (MvPolynomial.map genericToPfaffian)) =
          (MvPolynomial.map genericToPfaffian).comp
            (dehomogPoly GenericField 5 0).toRingHom from RingHom.congr_fun this p
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [dehomogPoly]
      · intro k
        fin_cases k <;> simp [dehomogPoly, chartVar]
  change productChartPolynomialEquiv 0
    (dehomogPoly PfaffianField 5 0 (MvPolynomial.map genericToPfaffian p)) = _
  rw [hm]
  have ht : MvPolynomial.map genericToPfaffian (dehomogPoly GenericField 5 0 p) =
      MvPolynomial.algebraTensorAlgEquiv GenericField PfaffianField
        (1 ⊗ₜ[GenericField] dehomogPoly GenericField 5 0 p) := by
    simp only [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    rfl
  rw [ht]
  simp only [productChartPolynomialEquiv, AlgEquiv.trans_apply,
    AlgEquiv.symm_restrictScalars, AlgEquiv.coe_restrictScalars,
    AlgEquiv.symm_apply_apply]
  simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    map_one]
  change affineProductSectionsEquiv QcrGysinBTTheorem.projectiveProductData
    ((projStdCover GenericField 5).isAffine (0 : Fin 6))
    ((Algebra.TensorProduct.congr QcrGysinBinding.coefficientSectionsEquiv.symm AlgEquiv.refl)
      (1 ⊗ₜ[GenericField] genericChartPolynomial p)) = _
  simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
  rw [affineProductSectionsEquiv_tmul, map_one, one_mul]
  rfl

private theorem inverseProjection_map (p : GenericSpatialPoly) :
    (projectionPolynomialEquiv PfaffianField).symm (MvPolynomial.map genericToPfaffian p) =
      MvPolynomial.map genericToPfaffian ((projectionPolynomialEquiv GenericField).symm p) := by
  suffices ((projectionPolynomialEquiv PfaffianField).symm.toRingHom.comp
      (MvPolynomial.map genericToPfaffian)) =
      (MvPolynomial.map genericToPfaffian).comp
        (projectionPolynomialEquiv GenericField).symm.toRingHom from RingHom.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [projectionPolynomialEquiv]
  · intro k
    fin_cases k <;> simp [projectionPolynomialEquiv, inverseProjectionCoordinates]

private theorem overlapPolynomial_inverseProjection (p : SpatialPolynomial) :
    overlapPolynomialMap p =
      QcrGysinBTNumeratorBridge.numeratorDehomog0 ((projectionPolynomialEquiv PfaffianField).symm p) := by
  suffices overlapPolynomialMap = QcrGysinBTNumeratorBridge.numeratorDehomog0.comp
      (projectionPolynomialEquiv PfaffianField).symm.toRingHom from RingHom.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [overlapPolynomialMap, splitProjectionPolynomialMap, projectionPolynomialEquiv]
  · intro k
    fin_cases k <;>
      simp [overlapPolynomialMap, splitProjectionPolynomialMap, splitProjectionCoordinates,
        projectionPolynomialEquiv, inverseProjectionCoordinates,
        QcrGysinBTNumeratorBridge.numeratorDehomog0, regularParameterUnit_val, overlapParameter,
        Fin.append, Fin.addCases]

private theorem genericChartPolynomial_basicOpen {p : GenericSpatialPoly} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    (ProjSpace GenericField 5).basicOpen
      (secToΓ QcrHypersurfaceResidue.sP5 _ (genericChartPolynomial p)) =
        projOpen GenericField 5 0 ⊓ projOpenH GenericField 5 p := by
  have hp' : p ∈ ProjGrad GenericField 5 (d • 1) := by
    change p.IsHomogeneous (d • 1)
    simpa only [smul_eq_mul, mul_one] using hp
  have he : (projAwayEquivPoly GenericField 5 0).symm
      (dehomogPoly GenericField 5 0 p) =
      ProjSecAway.mk (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 0) d p hp' := by
    apply (projAwayEquivPoly GenericField 5 0).injective
    rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk]
  change (ProjSpace GenericField 5).basicOpen
    (secToΓ _ _ (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
      (mem_ProjGrad_X GenericField 5 0) Nat.zero_lt_one
        ((projAwayEquivPoly GenericField 5 0).symm (dehomogPoly GenericField 5 0 p)))) = _
  rw [he]
  exact homogeneousSection_basicOpen (ProjGrad GenericField 5) (MvPolynomial.X 0)
    ⟨d • 1, ⟨p, hp'⟩,
      ⟨MvPolynomial.X 0 ^ d, SetLike.pow_mem_graded d (mem_ProjGrad_X GenericField 5 0)⟩,
      ⟨d, rfl⟩⟩

private theorem projectionOpen_le_chart :
    projectionOpen 0 ≤ projChange.hom ⁻¹ᵁ (projStdCover GenericField 5).open_ (0 : Fin 6) :=
  (projChange_preimage_first (0 : Fin 2)).ge

private def genericEquation : Sec QcrHypersurfaceResidue.sP5 (projectionOpen 0) :=
  secPullback projChange_comp_sP5 projectionOpen_le_chart
    (genericChartPolynomial ((projectionPolynomialEquiv GenericField).symm genericF))

private theorem genericEquation_basicOpen :
    (ProjSpace GenericField 5).basicOpen (secToΓ _ _ genericEquation) =
      projectionOpen 0 ⊓ QcrHypersurfaceBridge.complementOpen := by
  have hp : ((projectionPolynomialEquiv GenericField).symm genericF).IsHomogeneous 6 :=
    inverseProjectionGraded.map_mem QcrGriffithsBridge.Euler.genericF_homogeneous
  have hpre : projChange.hom ⁻¹ᵁ
      projOpenH GenericField 5 ((projectionPolynomialEquiv GenericField).symm genericF) =
      QcrHypersurfaceBridge.complementOpen := by
    change Proj.map projectionGraded _ ⁻¹ᵁ Proj.basicOpen (ProjGrad GenericField 5)
      ((projectionPolynomialEquiv GenericField).symm genericF) = _
    rw [Proj.map_preimage_basicOpen]
    change Proj.basicOpen (ProjGrad GenericField 5)
      (projectionPolynomialEquiv GenericField ((projectionPolynomialEquiv GenericField).symm genericF)) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  change (ProjSpace GenericField 5).basicOpen
    ((projChange.hom.appLE _ _ projectionOpen_le_chart).hom
      (secToΓ _ _ (genericChartPolynomial ((projectionPolynomialEquiv GenericField).symm genericF)))) = _
  rw [Scheme.basicOpen_appLE, genericChartPolynomial_basicOpen hp,
    Scheme.Hom.preimage_inf,
    show projChange.hom ⁻¹ᵁ projOpen GenericField 5 (0 : Fin 6) = projectionOpen 0 from
      projChange_preimage_first (0 : Fin 2), hpre, inf_left_idem]

private theorem genericEquation_zero :
    secPullback QcrHypersurfaceBridge.iX_comp_sP5 le_rfl genericEquation = 0 := by
  apply (secToΓ QcrHypersurfaceBridge.sX _).injective
  rw [map_zero]
  change (QcrHypersurfaceBridge.iX.appLE (projectionOpen 0)
    (QcrHypersurfaceBridge.iX ⁻¹ᵁ projectionOpen 0) le_rfl).hom
      (secToΓ _ _ genericEquation) = 0
  apply eq_zero_of_basicOpen_eq_bot
  rw [Scheme.basicOpen_appLE, genericEquation_basicOpen, Scheme.Hom.preimage_inf,
    iX_preimage_complementOpen, inf_bot_eq, inf_bot_eq]

private theorem overlap_le_projection :
    (⊤ : monicOverlapOpen.toScheme.Opens) ≤
      (monicOverlapOpen.ι ≫ projectivePr5) ⁻¹ᵁ projectionOpen 0 :=
  fun x _ ↦ x.property.1

private theorem overlapToProj_structure :
    (monicOverlapOpen.ι ≫ projectivePr5) ≫ QcrHypersurfaceResidue.sP5 = overlapStructure :=
  (Category.assoc _ _ _).trans
    (congrArg (fun f : ambientP5L ⟶ Spec (CommRingCat.of GenericField) ↦
      monicOverlapOpen.ι ≫ f) projectivePr5_comp_structure)

private theorem overlapEquation_pullback :
    overlapRingHom (overlapPolynomialMap pfaffianGenericF) =
      secPullback overlapToProj_structure overlap_le_projection genericEquation := by
  rw [overlapPolynomial_inverseProjection,
    show pfaffianGenericF = MvPolynomial.map genericToPfaffian genericF by rw [pfaffianGenericF],
    inverseProjection_map, overlapRingHom_numeratorDehomog0]
  change secPullback overlapChartMorphism_comp_structure _
    (productChartPolynomial 0
      (MvPolynomial.map genericToPfaffian ((projectionPolynomialEquiv GenericField).symm genericF))) = _
  rw [productChartPolynomial_map]
  have hcomp : overlapChartMorphism ≫ projectivePr5 =
      (monicOverlapOpen.ι ≫ projectivePr5) ≫ projChange.hom := by
    simp only [overlapChartMorphism, productForwardChange, Category.assoc,
      Limits.pullback.lift_snd]
  apply (secToΓ overlapStructure ⊤).injective
  change ((projectivePr5.appLE _ _ le_rfl) ≫
      overlapChartMorphism.appLE _ _ _).hom
        (secToΓ _ _ (genericChartPolynomial ((projectionPolynomialEquiv GenericField).symm genericF))) =
    ((projChange.hom.appLE _ _ projectionOpen_le_chart) ≫
      (monicOverlapOpen.ι ≫ projectivePr5).appLE _ _ overlap_le_projection).hom
        (secToΓ _ _ (genericChartPolynomial ((projectionPolynomialEquiv GenericField).symm genericF)))
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun f : Γ(P5_K, (projStdCover GenericField 5).open_ (0 : Fin 6)) ⟶
      Γ(monicOverlapOpen.toScheme, ⊤) ↦ f.hom
    (secToΓ _ _ (genericChartPolynomial ((projectionPolynomialEquiv GenericField).symm genericF))))
      (KunnethPullbackAux.appLE_eq_of_eq hcomp _ ⊤ _)

private theorem chart_le_projection (a : SmoothIncidenceChart) :
    (⊤ : (M a).Opens) ≤ (chartToAmbient a ≫ projectivePr5) ⁻¹ᵁ projectionOpen 0 :=
  fun x _ ↦ x.val.property.1

private theorem chartEquation_pullback (a : SmoothIncidenceChart) :
    secToΓ (sM a) ⊤ (smoothChartEquation (sM a) a (coordinates a)) =
      ((chartToAmbient a ≫ projectivePr5).appLE (projectionOpen 0) ⊤
        (chart_le_projection a)).hom (secToΓ _ _ genericEquation) := by
  dsimp only [smoothChartEquation]
  rw [chartNormals]
  change secToΓ (sM a) ⊤
    (coordinates a (algebraMap S (SmoothIncidenceRing a) (overlapPolynomialMap pfaffianGenericF))) = _
  rw [coordinates_algebraMap, overlapEquation_pullback]
  change (((monicOverlapOpen.ι ≫ projectivePr5).appLE _ _ overlap_le_projection) ≫
      (chartPrincipalOpen a).ι.appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom
        (secToΓ _ _ genericEquation) = _
  rw [Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun f : Γ(P5_K, projectionOpen 0) ⟶ Γ(M a, ⊤) ↦
    f.hom (secToΓ _ _ genericEquation))
      (KunnethPullbackAux.appLE_eq_of_eq (Category.assoc _ _ _).symm _ ⊤ _)

private theorem chartEquation_basicOpen (a : SmoothIncidenceChart) :
    (M a).basicOpen (secToΓ (sM a) ⊤ (smoothChartEquation (sM a) a (coordinates a))) =
      (chartToAmbient a ≫ projectivePr5) ⁻¹ᵁ QcrHypersurfaceBridge.complementOpen := by
  rw [chartEquation_pullback, Scheme.basicOpen_appLE, genericEquation_basicOpen,
    Scheme.Hom.preimage_inf, top_inf_eq]
  exact inf_eq_right.mpr (le_top.trans (chart_le_projection a))

private abbrev chartToX (a : SmoothIncidenceChart) :=
  Limits.pullback.snd (chartToAmbient a) ambientToProjective ≫ prX

private theorem chartToX_comm (a : SmoothIncidenceChart) :
    i a ≫ (chartToAmbient a ≫ projectivePr5) = chartToX a ≫ QcrHypersurfaceBridge.iX := by
  change Limits.pullback.fst (chartToAmbient a) ambientToProjective ≫
    (chartToAmbient a ≫ projectivePr5) = _
  rw [← Category.assoc, Limits.pullback.condition, Category.assoc,
    ambientToProjective_comp_pr5, ← Category.assoc]

private theorem chartToX_le_projection (a : SmoothIncidenceChart) :
    (⊤ : (Z a).Opens) ≤ chartToX a ⁻¹ᵁ (QcrHypersurfaceBridge.iX ⁻¹ᵁ projectionOpen 0) := by
  intro z _
  have h := chart_le_projection a (show i a z ∈ ⊤ from trivial)
  change (i a ≫ (chartToAmbient a ≫ projectivePr5)) z ∈ projectionOpen 0 at h
  rw [chartToX_comm] at h
  exact h

private theorem chartEquation_mem_kernel (a : SmoothIncidenceChart) :
    secToΓ (sM a) ⊤ (smoothChartEquation (sM a) a (coordinates a)) ∈
      (i a).ker.ideal ⟨⊤, hTop a⟩ := by
  rw [Scheme.Hom.ker_apply]
  change ((i a).app ⊤).hom (secToΓ (sM a) ⊤
    (smoothChartEquation (sM a) a (coordinates a))) = 0
  rw [← Scheme.Hom.appLE_eq_app]
  change ((i a).appLE ⊤ ⊤ (le_preimage_top (i a) ⊤)).hom
    (secToΓ (sM a) ⊤ (smoothChartEquation (sM a) a (coordinates a))) = 0
  rw [chartEquation_pullback]
  change (((chartToAmbient a ≫ projectivePr5).appLE _ _ (chart_le_projection a)) ≫
    (i a).appLE ⊤ ⊤ (le_preimage_top (i a) ⊤)).hom (secToΓ _ _ genericEquation) = 0
  rw [Scheme.Hom.appLE_comp_appLE]
  have hproj : (⊤ : (Z a).Opens) ≤
      (i a ≫ (chartToAmbient a ≫ projectivePr5)) ⁻¹ᵁ projectionOpen 0 :=
    fun z _ ↦ chart_le_projection a (show i a z ∈ ⊤ from trivial)
  rw [KunnethPullbackAux.appLE_eq_of_eq (chartToX_comm a) _ ⊤ hproj,
    ← Scheme.Hom.appLE_comp_appLE (chartToX a) QcrHypersurfaceBridge.iX
      (projectionOpen 0) (QcrHypersurfaceBridge.iX ⁻¹ᵁ projectionOpen 0) ⊤
      le_rfl (chartToX_le_projection a)]
  have hz := congrArg (secToΓ QcrHypersurfaceBridge.sX _) genericEquation_zero
  rw [map_zero] at hz
  change (QcrHypersurfaceBridge.iX.appLE _ _ le_rfl).hom
    (secToΓ _ _ genericEquation) = 0 at hz
  change ((chartToX a).appLE _ _ (chartToX_le_projection a)).hom
    ((QcrHypersurfaceBridge.iX.appLE _ _ le_rfl).hom (secToΓ _ _ genericEquation)) = 0
  rw [hz, map_zero]

private theorem ambient_hypersurface_range :
    Set.range ambientToProjective = projectivePr5 ⁻¹' Set.range QcrHypersurfaceBridge.iX := by
  rw [← ambientToProjective_isPullback.isoPullback_hom_fst]
  change Set.range ((Limits.pullback.fst projectivePr5 QcrHypersurfaceBridge.iX) ∘
    ambientToProjective_isPullback.isoPullback.hom) = _
  have hsurj : Function.Surjective ambientToProjective_isPullback.isoPullback.hom := by
    intro z
    obtain ⟨x, hx⟩ := ambientToProjective_isPullback.isoPullback.hom.homeomorph.surjective z
    exact ⟨x, by simpa only [Scheme.Hom.homeomorph_apply] using hx⟩
  rw [Set.range_comp, Set.range_eq_univ.mpr hsurj, Set.image_univ,
    Scheme.Pullback.range_fst]

private theorem chart_hypersurface_range (a : SmoothIncidenceChart) :
    Set.range (i a) = ((chartToAmbient a ≫ projectivePr5) ⁻¹'
      (QcrHypersurfaceBridge.complementOpen : Set P5_K))ᶜ := by
  rw [i, Scheme.Pullback.range_fst, ambient_hypersurface_range,
    QcrHypersurfaceBridge.range_iX]
  rfl

private theorem ideal_le_of_zeroLocus {X : Scheme} (hTop : IsAffineOpen (⊤ : X.Opens))
    (I J : Ideal Γ(X, ⊤)) (hJ : J.IsRadical)
    (he : X.zeroLocus (U := ⊤) I = X.zeroLocus (U := ⊤) J) : I ≤ J := by
  have hs := congrArg (fun T : Set X ↦ hTop.fromSpec ⁻¹' T) he
  rw [hTop.fromSpec_preimage_zeroLocus, hTop.fromSpec_preimage_zeroLocus] at hs
  have hr := congrArg PrimeSpectrum.vanishingIdeal hs
  rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical] at hr
  exact I.le_radical.trans (hr.trans hJ.radical).le

/-- The actual closed-immersion kernel is the principal smooth hypersurface ideal. -/
theorem hideal (a : SmoothIncidenceChart) :
    (i a).ker.ideal ⟨⊤, hTop a⟩ =
      Ideal.span {secToΓ (sM a) ⊤ (smoothChartEquation (sM a) a (coordinates a))} := by
  let : UniqueFactorizationMonoid (Sec (sM a) ⊤) :=
    (coordinatesEquiv a).toRingEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hr : (Ideal.span {smoothChartEquation (sM a) a (coordinates a)}).IsRadical :=
    isRadical_iff_span_singleton.mp
      (QcrHypersurfaceBridge.isSmoothPrincipal_squarefree (hf a)).isRadical
  have hΓ : (Ideal.span {(secToΓ (sM a) ⊤
      (smoothChartEquation (sM a) a (coordinates a)))}).IsRadical := by
    have hm : (Ideal.span {smoothChartEquation (sM a) a (coordinates a)}).map
        (secToΓ (sM a) ⊤).toRingHom =
        Ideal.span {secToΓ (sM a) ⊤ (smoothChartEquation (sM a) a (coordinates a))} := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [← hm]
    exact (congrArg Ideal.IsRadical (Ideal.comap_symm (secToΓ (sM a) ⊤))).mp
      (hr.comap (f := (secToΓ (sM a) ⊤).symm.toRingHom))
  apply le_antisymm
  · apply ideal_le_of_zeroLocus (hTop a) _ _ hΓ
    have hs := (i a).ker.coe_support_inter ⟨⊤, hTop a⟩
    have hz : (M a).zeroLocus (U := ⊤) (↑((i a).ker.ideal ⟨⊤, hTop a⟩)) = Set.range (i a) := by
      simpa only [Scheme.Hom.support_ker, TopologicalSpace.Closeds.coe_closure,
        TopologicalSpace.Opens.coe_top, Set.inter_univ,
        (i a).isClosedEmbedding.isClosed_range.closure_eq] using hs.symm
    rw [hz, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton,
      chartEquation_basicOpen, chart_hypersurface_range]
    rfl
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (chartEquation_mem_kernel a))

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] supportedDivisorGysinNine localThreeNormalCupSupportClass
attribute [local irreducible] localFourNormalCupSupportClass firstPowerSupportClass
attribute [local irreducible] deRhamMap deRhamWedge normalWedge

private instance chartM_isAffine (a : SmoothIncidenceChart) : IsAffine (M a) :=
  chartPrincipalOpen_isAffine a

private instance chartU_isSeparated (a : SmoothIncidenceChart) : (U a).IsSeparated := by
  infer_instance

private instance chartJ_isOpenImmersion (a : SmoothIncidenceChart) : IsOpenImmersion (j a) := by
  infer_instance

private instance chartZ_isAffine (a : SmoothIncidenceChart) : IsAffine (Z a) := by
  let : IsAffine (M a) := chartPrincipalOpen_isAffine a
  exact isAffine_of_isAffineHom (i a)

private theorem normals_cons (a : SmoothIncidenceChart) :
    normals a = Fin.cons (smoothChartEquation (sM a) a (coordinates a))
      (smoothChartThree (sM a) a (coordinates a)) := by
  funext k
  exact Fin.cases rfl (fun _ ↦ rfl) k

private abbrev hMfourChart (a : SmoothIncidenceChart) :=
  Nonempty.intro (basicOpenCover (sM a) (hTop a)
    (Fin.cons (smoothChartEquation (sM a) a (coordinates a))
      (smoothChartThree (sM a) a (coordinates a))))

private abbrev hZ (a : SmoothIncidenceChart) : Nonempty (FinAffineCover (Z a)) :=
  ⟨singleOpenCover (hTopZ a)⟩

private abbrev hZthree (a : SmoothIncidenceChart) :=
  Nonempty.intro (basicOpenCover (sZ a) (hTopZ a)
    (regularImmersionPulledGenerators (show i a ≫ sM a = sZ a from rfl)
      (smoothChartThree (sM a) a (coordinates a))))

private def supportTransport {X : Scheme} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of GenericField)) (hX : Nonempty (FinAffineCover X))
    (f g : Fin 4 → Sec sX ⊤) (he : f = g)
    (hF : Nonempty (FinAffineCover (basicOpenSup sX f).toScheme))
    (hG : Nonempty (FinAffineCover (basicOpenSup sX g).toScheme)) :
    H_dR_support (j := (basicOpenSup sX f).ι) (sX := sX) rfl hX hF 11 →
      H_dR_support (j := (basicOpenSup sX g).ι) (sX := sX) rfl hX hG 11 := by
  subst g
  exact id

private theorem supportTransport_cup {X : Scheme} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of GenericField)) (hTop : IsAffineOpen (⊤ : X.Opens))
    (hzero : ∀ T : X.Opens, IsAffineOpen T → Subsingleton (deRhamSec sX T 8))
    (hX : Nonempty (FinAffineCover X)) (f g : Fin 4 → Sec sX ⊤) (he : f = g)
    (hF : Nonempty (FinAffineCover (basicOpenSup sX f).toScheme))
    (hG : Nonempty (FinAffineCover (basicOpenSup sX g).toScheme))
    (η : deRhamSec sX ⊤ 3) :
    supportTransport sX hX f g he hF hG
      (localFourNormalCupSupportClass sX hTop f hzero hX hF η) =
      localFourNormalCupSupportClass sX hTop g hzero hX hG η := by
  subst g
  cases Subsingleton.elim hF hG
  rfl

attribute [local irreducible] supportTransport

private abbrev divisorComparisonProof (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :=
  smoothChartDivisorGysinNine_eq_fourNormalCup
    (sM a) (j a) (i a) rfl rfl (hTop a) (hTopZ a) a (coordinates a)
    (hf a) (hideal a) (hopen a) (hTopZeroM a) (hM a) (hMfourChart a)
    (hZ a) (hZthree a) η

/-- Ordered divisor transitivity has exact multiplier `+1` on every concrete chart. -/
theorem concreteSmoothChart_divisorGysinNine_eq_fourNormalCup (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :
    type_of% (divisorComparisonProof a η) :=
  divisorComparisonProof a η

private abbrev transportedDivisorComparisonProof (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :=
  let h := concreteSmoothChart_divisorGysinNine_eq_fourNormalCup a η
  let ht := congrArg (supportTransport (sM a) (hM a) _ (normals a)
    (normals_cons a).symm (hMfourChart a) (hMfour a)) h
  let hc := supportTransport_cup (sM a) (hTop a) (hTopZeroM a) (hM a)
    _ (normals a) (normals_cons a).symm (hMfourChart a) (hMfour a)
    (deRhamMap (coordinates a) 3 η)
  ht.trans hc

private abbrev divisorMonicProof (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :=
  (congrArg (fourEquationEnlarge a) (transportedDivisorComparisonProof a η)).trans
    (concreteFourEquation_enlargement a η)

/-- The direct divisor-Gysin to first-power monic support comparison on every chart. -/
theorem concreteSmoothChart_divisorGysinNine_eq_firstPowerSupportClass
    (a : SmoothIncidenceChart) (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :
    type_of% (divisorMonicProof a η) :=
  divisorMonicProof a η

private abbrev divisorMonicComparisonProof (a : SmoothIncidenceChart) (θ : OverlapSource)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3)
    (hη : deRhamMap (Ideal.Quotient.mkₐ GenericField
        (Ideal.span (Set.range (chartNormals a)))) 3 η =
      deRhamMap (chartCurveRestriction a) 3 θ) :=
  let hn := transportedDivisorComparisonProof a η
  let hm := concreteFourEquation_comparison a θ η hη
  And.intro ((congrArg (fourEquationEnlarge a) hn).trans hm.1) hm.2

/-- Divisor Gysin followed by monic enlargement has multiplier `localCupUnit = -1`,
with the same ordered numerator computing the localized overlap fraction. -/
theorem concreteSmoothChart_divisorGysinNine_comparison (a : SmoothIncidenceChart)
    (θ : OverlapSource) (η : deRhamModule GenericField (SmoothIncidenceRing a) 3)
    (hη : deRhamMap (Ideal.Quotient.mkₐ GenericField
        (Ideal.span (Set.range (chartNormals a)))) 3 η =
      deRhamMap (chartCurveRestriction a) 3 θ) :
    type_of% (divisorMonicComparisonProof a θ η hη) :=
  divisorMonicComparisonProof a θ η hη

end QcrGysinBTOverlapChartClose

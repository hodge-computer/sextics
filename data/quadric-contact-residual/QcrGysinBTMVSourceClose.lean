import Proposal.QcrGysinBTMVSource
import Proposal.QcrGysinBTMVImage

/-!
# Concrete principal presentation on the projection overlap

The inverse coordinate transport gives an algebra map from the regular Laurent
polynomial ring to sections of the actual affine projection overlap. Transporting
`overlapVolume` along this map gives a positive first-power supported fraction,
independent of its polynomial representative.

The coordinate construction follows the parallel `QcrGysinBTMVImageClose`
development. This module imports only the two frozen source and image modules.

The identification of the principal complement with the coherent
`MonicOverlapSupport` presentation, the comparison with the actual restricted
divisor Gysin, and the transport of the two-open primitives through that
comparison remain unproved. In particular, this module does not export
`ambientIncidenceClass_eq_δ_MV`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrTraceForm QcrTraceFormInstance
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTMonicCover QcrGysinBTRegularNumerator QcrGysinBTNumeratorBridge
open QcrGysinBTMonicProjectiveTrace QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBTMonicProjectiveTraceFinal QcrGysinBTMonicProjectiveTraceComplete
open QcrGysinBTMonicTraceEval QcrGysinBTProductEval
open QcrHypersurfaceResidue

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

open QcrGysinBTRegularNumeratorEnd QcrGysinBTRegularNumeratorSeal
open QcrGysinBTMVImage QcrGysinBTMVSource

attribute [local irreducible] m_R regularNumerator
attribute [local irreducible] QcrGysinBTMVSource.regularNormalForm

namespace QcrGysinBTMVSourceClose

/-- The forward product coordinate change, inverse to `productInverseChange`. -/
def productForwardChange : ambientP5L ⟶ ambientP5L :=
  CategoryTheory.Limits.pullback.lift projectivePrP (projectivePr5 ≫ projChange.hom)
    (by rw [Category.assoc, projChange_comp_sP5]
        exact CategoryTheory.Limits.pullback.condition)

theorem productForwardChange_comp_structure :
    productForwardChange ≫ sAmbientP5L = sAmbientP5L := by
  unfold sAmbientP5L
  exact CategoryTheory.Limits.pullback.lift_fst_assoc _ _ _ QcrGysinClass.sP

theorem productForwardChange_preimage_first (a : Fin 2) :
    productForwardChange ⁻¹ᵁ projectiveProductCover.open_ (Fin.castAdd 4 a) =
      projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a := by
  change productForwardChange ⁻¹ᵁ
    (projectivePr5 ⁻¹ᵁ projOpen GenericField 5 (Fin.castAdd 4 a)) = _
  rw [← Scheme.Hom.comp_preimage,
    show productForwardChange ≫ projectivePr5 = projectivePr5 ≫ projChange.hom from
      CategoryTheory.Limits.pullback.lift_snd _ _ _, Scheme.Hom.comp_preimage,
    projChange_preimage_first]
  rfl

section HomogeneousOpens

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

/-- The distinguished open of a homogeneous quotient section is the intersection
of the denominator chart and numerator distinguished open. -/
theorem homogeneousSection_basicOpen {A σ : Type} [CommRing A]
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

/-- Normalized homogeneous polynomials have the exact expected distinguished
open on a product chart. -/
theorem productChartBasicOpen_eq (j : Fin 6)
    {F : MvPolynomial (Fin 6) PfaffianField} {d : ℕ} (hF : F.IsHomogeneous d) :
    productChartBasicOpen j F = projectiveProductCover.open_ j ⊓
      ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen F := by
  have hchart : ambientP5LIsoProj.inv ⁻¹ᵁ projectiveProductCover.open_ j =
      projOpen PfaffianField 5 j := by
    rw [← ambientP5LIsoProj_preimage_projOpen, ← Scheme.Hom.comp_preimage,
      Iso.inv_hom_id, Scheme.Hom.id_preimage]
  have he := congrArg (fun a : Γ(ProjSpace PfaffianField 5, projOpen PfaffianField 5 j) ↦
      (ProjSpace PfaffianField 5).basicOpen a)
    (productChartPolynomialEquiv_pullback j (dehomogPoly PfaffianField 5 j F))
  erw [Scheme.basicOpen_appLE, fieldChartPolynomial_basicOpen j hF] at he
  have hle := ambientP5LIsoProj.inv.preimage_mono (productChartBasicOpen_le j F)
  rw [hchart] at hle
  have hi := (inf_eq_right.mpr hle).symm.trans he
  have hh := congrArg (fun O ↦ ambientP5LIsoProj.hom ⁻¹ᵁ O) hi
  simpa only [← Scheme.Hom.comp_preimage, Iso.hom_inv_id, Scheme.Hom.id_preimage,
    Scheme.Hom.preimage_inf, ambientP5LIsoProj_preimage_projOpen] using hh

end HomogeneousOpens

section OverlapRing

/-- Coordinate change from the original overlap to the standard product charts. -/
def overlapChartMorphism : monicOverlapOpen.toScheme ⟶ ambientP5L :=
  monicOverlapOpen.ι ≫ productForwardChange

theorem overlapChartMorphism_comp_structure :
    overlapChartMorphism ≫ sAmbientP5L = monicOverlapOpen.ι ≫ sAmbientP5L := by
  rw [overlapChartMorphism, Category.assoc, productForwardChange_comp_structure]

private theorem overlapChartMorphism_le (a : Fin 2) :
    (⊤ : monicOverlapOpen.toScheme.Opens) ≤
      overlapChartMorphism ⁻¹ᵁ projectiveProductCover.open_ (Fin.castAdd 4 a) := by
  rw [overlapChartMorphism, Scheme.Hom.comp_preimage, productForwardChange_preimage_first]
  intro x _
  fin_cases a
  · exact x.property.1
  · exact x.property.2

/-- Chart-zero polynomials on the original projection overlap. -/
def overlapChartPolynomial : MvPolynomial (Fin 5) PfaffianField →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ :=
  (secPullback overlapChartMorphism_comp_structure (overlapChartMorphism_le 0)).comp
    (productChartPolynomialEquiv 0).toAlgHom

/-- The chart-zero parameter is invertible on the actual projection overlap. -/
theorem overlapChartPolynomial_parameter_isUnit :
    IsUnit (overlapChartPolynomial (MvPolynomial.X 0)) := by
  have hopen : productChartBasicOpen 0 (MvPolynomial.X (1 : Fin 6)) =
      projectiveProductCover.open_ (0 : Fin 6) ⊓ projectiveProductCover.open_ (1 : Fin 6) := by
    rw [productChartBasicOpen_eq (0 : Fin 6) (MvPolynomial.isHomogeneous_X _ _)]
    exact congrArg₂ (· ⊓ ·) rfl (ambientP5LIsoProj_preimage_projOpen 1)
  have hpoly : productChartPolynomial 0 (MvPolynomial.X (1 : Fin 6)) =
      productChartPolynomialEquiv 0 (MvPolynomial.X 0) := by
    simp [productChartPolynomial, dehomogPoly, chartVar]
  have hle : (⊤ : monicOverlapOpen.toScheme.Opens) ≤
      overlapChartMorphism ⁻¹ᵁ productChartBasicOpen 0 (MvPolynomial.X (1 : Fin 6)) := by
    rw [hopen, Scheme.Hom.preimage_inf]
    exact le_inf (overlapChartMorphism_le 0) (overlapChartMorphism_le 1)
  have hu := (productChartDenominator_isUnit 0 (MvPolynomial.X (1 : Fin 6))).map
    (secPullback overlapChartMorphism_comp_structure hle).toRingHom
  change IsUnit (secPullback overlapChartMorphism_comp_structure hle
    (secRes sAmbientP5L (productChartBasicOpen_le 0 (MvPolynomial.X (1 : Fin 6)))
      (productChartPolynomial 0 (MvPolynomial.X (1 : Fin 6))))) at hu
  rw [hpoly] at hu
  have hcomp : (secPullback overlapChartMorphism_comp_structure hle).comp
      (secRes sAmbientP5L (productChartBasicOpen_le 0 (MvPolynomial.X (1 : Fin 6)))) =
        secPullback overlapChartMorphism_comp_structure (overlapChartMorphism_le 0) := by
    ext a
    exact congrArg (fun f ↦ f.hom a)
      (Scheme.Hom.map_appLE overlapChartMorphism hle
        (homOfLE (productChartBasicOpen_le 0 (MvPolynomial.X (1 : Fin 6)))).op)
  exact (congrArg (fun f ↦ IsUnit (f (productChartPolynomialEquiv 0 (MvPolynomial.X 0))))
    hcomp) ▸ hu

attribute [local irreducible] overlapChartPolynomial

/-- Coefficient-field sections on the original overlap. -/
def overlapFieldHom : PfaffianField →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ :=
  overlapChartPolynomial.comp
    (IsScalarTower.toAlgHom GenericField PfaffianField (MvPolynomial (Fin 5) PfaffianField))

attribute [local irreducible] overlapFieldHom

/-- Polynomial evaluation at the invertible projection parameter. -/
def overlapPolynomialParameterHom : Polynomial PfaffianField →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ :=
  Polynomial.eval₂AlgHom overlapFieldHom (overlapChartPolynomial (MvPolynomial.X 0))
    (fun _ ↦ Commute.all _ _)

attribute [local irreducible] overlapPolynomialParameterHom

/-- The Laurent coefficient ring acts on the actual overlap. -/
def overlapParameterHom : R →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ :=
  IsLocalization.Away.liftAlgHom (Polynomial.X : Polynomial PfaffianField)
    (f := overlapPolynomialParameterHom)
    (by simpa only [overlapPolynomialParameterHom, Polynomial.eval₂AlgHom_apply,
      Polynomial.eval₂_X] using overlapChartPolynomial_parameter_isUnit)

attribute [local irreducible] overlapParameterHom

attribute [local irreducible] Sec.commRing Sec.algebra

/-- The exact affine presentation map on the projection overlap: the Laurent
parameter is `ℓ₁/ℓ₀` and the four variables are the remaining chart-zero ratios. -/
def overlapRingHom : S →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ where
  toRingHom := MvPolynomial.eval₂Hom overlapParameterHom.toRingHom
    (fun k ↦ overlapChartPolynomial (MvPolynomial.X k.succ))
  commutes' a :=
    (MvPolynomial.eval₂_C _ _ _).trans (overlapParameterHom.commutes a)

@[simp] theorem overlapRingHom_C (r : R) :
    overlapRingHom (MvPolynomial.C r) = overlapParameterHom r :=
  MvPolynomial.eval₂_C _ _ _

@[simp] theorem overlapRingHom_X (k : Fin 4) :
    overlapRingHom (MvPolynomial.X k) = overlapChartPolynomial (MvPolynomial.X k.succ) :=
  MvPolynomial.eval₂_X _ _ _

@[simp] theorem overlapParameterHom_algebraMap (p : Polynomial PfaffianField) :
    overlapParameterHom (algebraMap (Polynomial PfaffianField) R p) =
      overlapPolynomialParameterHom p := by
  rw [overlapParameterHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

@[simp] theorem overlapRingHom_parameter :
    overlapRingHom (MvPolynomial.C (regularParameterUnit : R)) =
      overlapChartPolynomial (MvPolynomial.X 0) := by
  rw [overlapRingHom_C, regularParameterUnit_val, overlapParameterHom_algebraMap]
  simp only [overlapPolynomialParameterHom, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X]

end OverlapRing

section PrincipalOverlap

/-- Structure map on the actual projection overlap. -/
abbrev overlapStructure := monicOverlapOpen.ι ≫ sAmbientP5L

/-- Affineness of the top open of the overlap scheme. -/
theorem overlapTop_isAffine : IsAffineOpen (⊤ : monicOverlapOpen.toScheme.Opens) := by
  let : IsAffine monicOverlapOpen.toScheme := monicOverlapOpen_isAffine
  exact isAffineOpen_top _

/-- The ordered seven-form transported from the regular polynomial presentation. -/
def overlapVolumeSection : deRhamSec overlapStructure ⊤ 7 :=
  deRhamMap overlapRingHom 7 QcrGysinBTMVSource.overlapVolume

/-- The principal complement defined by the four mapped regular monic equations. -/
abbrev overlapPrincipalComplement : monicOverlapOpen.toScheme.Opens :=
  basicOpenSup overlapStructure (mappedOverlapMonics overlapStructure overlapRingHom)

/-- The supported group of the concrete principal presentation. -/
abbrev OverlapPrincipalSupport :=
  H_dR_support (j := overlapPrincipalComplement.ι) (sX := overlapStructure) rfl
    ⟨singleOpenCover overlapTop_isAffine⟩
    ⟨basicOpenCover overlapStructure overlapTop_isAffine
      (mappedOverlapMonics overlapStructure overlapRingHom)⟩ 11

/-- The first-power supported fraction on the actual affine overlap.
Transport to the coherent `MonicOverlapSupport` presentation is separate. -/
def overlapPrincipalClass (u : B) : OverlapPrincipalSupport :=
  mappedMonicFractionClass overlapStructure overlapRingHom overlapTop_isAffine
    (ambientChart_topZero monicOverlapOpen) _ _ overlapVolumeSection u

/-- Every polynomial representative gives the same principal supported fraction. -/
theorem overlapPrincipalClass_eq_of_mk (u : B) (p : S)
    (hp : monicQuotient m_R p = u) :
    firstPowerSupportClass overlapStructure (ambientChart_topZero monicOverlapOpen)
      overlapTop_isAffine (mappedOverlapMonics overlapStructure overlapRingHom) _ _
      (overlapRingHom p • overlapVolumeSection) = overlapPrincipalClass u := by
  exact mappedMonicFractionClass_eq_of_mk overlapStructure overlapRingHom
    overlapTop_isAffine (ambientChart_topZero monicOverlapOpen) _ _ overlapVolumeSection u p hp

/-- The source module's normal form gives the identical supported fraction. -/
theorem overlapPrincipalClass_eq_regularNormalForm (u : B) :
    firstPowerSupportClass overlapStructure (ambientChart_topZero monicOverlapOpen)
      overlapTop_isAffine (mappedOverlapMonics overlapStructure overlapRingHom) _ _
      (overlapRingHom (QcrGysinBTMVSource.regularNormalForm u) • overlapVolumeSection) =
        overlapPrincipalClass u :=
  overlapPrincipalClass_eq_of_mk u (QcrGysinBTMVSource.regularNormalForm u)
    (QcrGysinBTMVSource.monicQuotient_regularNormalForm u)

end PrincipalOverlap

section CurveComplement

attribute [local irreducible] Sec.commRing Sec.algebra overlapCurveIdeal

/-- An annihilating scalar times the bounded lift lies in the monic ideal. -/
theorem regularNormalForm_mul_mem_span (g : S) (u : B)
    (hu : monicQuotient m_R g * u = 0) :
    g * QcrGysinBTMVSource.regularNormalForm u ∈
      Ideal.span (Set.range (mPoly m_R)) := by
  apply (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span (Set.range (mPoly m_R)))).mp
  change monicQuotient m_R (g * QcrGysinBTMVSource.regularNormalForm u) = 0
  rw [map_mul, QcrGysinBTMVSource.monicQuotient_regularNormalForm, hu]

/-- Where an annihilator becomes a unit, the mapped numerator lies in the monic ideal. -/
theorem regularNormalForm_map_mem_span_of_isUnit {A : Type} [CommRing A]
    (φ : S →+* A) (g : S) (u : B) (hu : monicQuotient m_R g * u = 0)
    (hg : IsUnit (φ g)) :
    φ (QcrGysinBTMVSource.regularNormalForm u) ∈
      Ideal.span (Set.range (fun k : Fin 4 ↦ φ (mPoly m_R k))) := by
  have h := Ideal.mem_map_of_mem φ (regularNormalForm_mul_mem_span g u hu)
  rw [Ideal.map_span, ← Set.range_comp, map_mul] at h
  exact (Ideal.unit_mul_mem_iff_mem _ hg).mp h

/-- A principal presentation has zero fraction class wherever an annihilator is a unit. -/
theorem mappedMonicFractionClass_zero_of_isUnit {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of GenericField)) (φ : S →ₐ[GenericField] Sec s ⊤)
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U 8))
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s (mappedOverlapMonics s φ)).toScheme))
    (ω : deRhamSec s ⊤ 7) (g : S) (u : B)
    (hu : monicQuotient m_R g * u = 0) (hg : IsUnit (φ g)) :
    mappedMonicFractionClass s φ hTop hTopZero hX hF ω u = 0 := by
  exact (mappedMonicFractionClass_eq_of_mk s φ hTop hTopZero hX hF ω u
    (QcrGysinBTMVSource.regularNormalForm u)
    (QcrGysinBTMVSource.monicQuotient_regularNormalForm u)).symm.trans
      (firstPowerSupportClass_smul_mem_span s hTop hTopZero (mappedOverlapMonics s φ)
        hX hF _ (regularNormalForm_map_mem_span_of_isUnit φ.toRingHom g u hu hg) ω)

/-- The regular numerator's fraction vanishes on every affine presentation of a curve-complement open. -/
theorem mappedRegularNumeratorClass_zero_of_isUnit {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of GenericField)) (φ : S →ₐ[GenericField] Sec s ⊤)
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U 8))
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s (mappedOverlapMonics s φ)).toScheme))
    (ω : deRhamSec s ⊤ 7) (g : S) (hg : g ∈ overlapCurveIdeal) (hunit : IsUnit (φ g))
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    mappedMonicFractionClass s φ hTop hTopZero hX hF ω (regularNumerator θ) = 0 :=
  mappedMonicFractionClass_zero_of_isUnit s φ hTop hTopZero hX hF ω g (regularNumerator θ)
    (regularNumerator_annihilated g hg θ) hunit

end CurveComplement

end QcrGysinBTMVSourceClose

#print axioms QcrGysinBTMVSourceClose.overlapRingHom

#print axioms QcrGysinBTMVSourceClose.overlapPrincipalClass_eq_of_mk

#print axioms QcrGysinBTMVSourceClose.mappedRegularNumeratorClass_zero_of_isUnit

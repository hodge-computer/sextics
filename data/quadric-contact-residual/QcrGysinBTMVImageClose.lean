import Proposal.QcrGysinBTMVImage

/-!
# Concrete monic overlap fractions

The regular Laurent polynomial presentation maps to the actual projection
overlap. Its four denominator opens agree exactly with the frozen monic
complement. Canonical geometric support transport constructs
`monicOverlapFractionClass` in `MonicOverlapSupport`, and polynomial lifts give
the same class.

`mayerVietorisConnecting_of_lift` records the positive connecting convention at
the cocycle level. The comparison of the concrete fraction with the six-open
projective class is not established here. In particular, this module does not
select `mvImageUnit` or export `δ_MV_monicOverlapFractionClass` or
`δ_MV_regularNumerator`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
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

open QcrGysinBTMonicFractions
open QcrGysinBTMVImage

namespace QcrGysinBTMVImageClose

section ConnectingFormula

attribute [local semireducible] KComplex.fib

variable {K : Type} [CommRing K]

/-- A cocycle lift through the horizontal-fiber comparison computes the positive
Mayer–Vietoris boundary, including its sign. -/
theorem mayerVietorisConnecting_of_lift (T : KChainSquare K)
    (hT : T.comparison.IsQuasiIso) (n : ℤ)
    (b : T.D.obj n) (hb : T.D.d n b = 0)
    (z : (KComplex.fib T.f).obj (n + 1))
    (hz : (KComplex.fib T.f).d (n + 1) z = 0)
    (hlift : T.comparison.f (n + 1) z =
      (0, T.D.objEq (add_sub_cancel_right n 1).symm b)) :
    mayerVietorisConnecting T hT n (T.D.mkH n b hb) =
      (KComplex.fibProj T.f).mapH (n + 1)
        ((KComplex.fib T.f).mkH (n + 1) z hz) := by
  unfold mayerVietorisConnecting
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  apply congrArg ((KComplex.fibProj T.f).mapH (n + 1))
  apply (hT.equiv (n + 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  change KComplex.fibBoundary T.k n (T.D.mkH n b hb) =
    T.comparison.mapH (n + 1) ((KComplex.fib T.f).mkH (n + 1) z hz)
  rw [KChainMap.mapH_mkH]
  unfold KComplex.fibBoundary
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, KComplex.H_equiv_mkH,
    KComplex.fibConnecting_mkH]
  congr 1
  exact hlift.symm

end ConnectingFormula

/-- The forward product coordinate change, inverse to `productInverseChange`. -/
def productForwardChange : ambientP5L ⟶ ambientP5L :=
  CategoryTheory.Limits.pullback.lift projectivePrP (projectivePr5 ≫ projChange.hom)
    (by rw [Category.assoc, projChange_comp_sP5]
        exact CategoryTheory.Limits.pullback.condition)

theorem productForwardChange_comp_structure :
    productForwardChange ≫ sAmbientP5L = sAmbientP5L := by
  unfold sAmbientP5L
  exact CategoryTheory.Limits.pullback.lift_fst_assoc _ _ _ QcrGysinClass.sP

/-- The forward and frozen inverse product changes are mutually inverse. -/
theorem productForwardChange_comp_inverse :
    productForwardChange ≫ productInverseChange = 𝟙 ambientP5L := by
  apply CategoryTheory.Limits.pullback.hom_ext
  · simp only [productForwardChange, productInverseChange, Category.assoc,
      CategoryTheory.Limits.pullback.lift_fst, Category.id_comp]
  · simp only [productForwardChange, productInverseChange, Category.assoc,
      projectivePr5, CategoryTheory.Limits.pullback.lift_snd, Category.id_comp]
    rw [← Category.assoc]
    erw [CategoryTheory.Limits.pullback.lift_snd]
    rw [Category.assoc, projChange.hom_inv_id, Category.comp_id]

theorem productInverseChange_comp_forward :
    productInverseChange ≫ productForwardChange = 𝟙 ambientP5L := by
  apply CategoryTheory.Limits.pullback.hom_ext
  · simp only [productForwardChange, productInverseChange, Category.assoc,
      CategoryTheory.Limits.pullback.lift_fst, Category.id_comp]
  · simp only [productForwardChange, productInverseChange, Category.assoc,
      projectivePr5, CategoryTheory.Limits.pullback.lift_snd, Category.id_comp]
    rw [← Category.assoc]
    erw [CategoryTheory.Limits.pullback.lift_snd]
    rw [Category.assoc, projChange.inv_hom_id, Category.comp_id]

/-- The isomorphism whose hom is exactly the frozen inverse coordinate change. -/
def productInverseChangeIso : ambientP5L ≅ ambientP5L where
  hom := productInverseChange
  inv := productForwardChange
  hom_inv_id := productInverseChange_comp_forward
  inv_hom_id := productForwardChange_comp_inverse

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

private def overlapRingMap : S →+*
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ :=
  MvPolynomial.eval₂Hom overlapParameterHom.toRingHom
    (fun k ↦ overlapChartPolynomial (MvPolynomial.X k.succ))

private theorem overlapRingMap_commutes (a : GenericField) :
    overlapRingMap (algebraMap GenericField S a) =
      algebraMap GenericField (Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤) a := by
  rw [MvPolynomial.algebraMap_apply, overlapRingMap, MvPolynomial.eval₂Hom_C]
  exact overlapParameterHom.commutes a

/-- The exact affine presentation map on the projection overlap. -/
def overlapRingHom : S →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ where
  toRingHom := overlapRingMap
  commutes' := overlapRingMap_commutes

@[simp] theorem overlapRingHom_C (r : R) :
    overlapRingHom (MvPolynomial.C r) = overlapParameterHom r :=
  MvPolynomial.eval₂_C _ _ _

@[simp] theorem overlapRingHom_X (k : Fin 4) :
    overlapRingHom (MvPolynomial.X k) = overlapChartPolynomial (MvPolynomial.X k.succ) :=
  MvPolynomial.eval₂_X _ _ _

@[simp] theorem overlapParameterHom_algebraMap (p : Polynomial PfaffianField) :
    overlapParameterHom (algebraMap (Polynomial PfaffianField) R p) =
      overlapPolynomialParameterHom p := by
  simp only [overlapParameterHom, IsLocalization.Away.coe_liftAlgHom,
    IsLocalization.Away.lift_eq]
  rfl

@[simp] theorem overlapRingHom_parameter :
    overlapRingHom (MvPolynomial.C (regularParameterUnit : R)) =
      overlapChartPolynomial (MvPolynomial.X 0) := by
  rw [overlapRingHom_C, regularParameterUnit_val, overlapParameterHom_algebraMap]
  simp only [overlapPolynomialParameterHom, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X]

/-- The canonical seven-form, ordered with the two Pfaffian differentials first,
then the projection parameter and the four affine normal coordinates. -/
def overlapBaseVolume : deRhamSec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ 7 :=
  deRhamWedge GenericField _ 2 5
    (deRhamMap overlapFieldHom 2 canonicalPfaffianTwoForm)
    (exteriorPower.ιMulti _ 5 (fun i ↦ KaehlerDifferential.D GenericField _
      (overlapChartPolynomial (MvPolynomial.X i))))

@[simp] theorem overlapRingHom_field (c : PfaffianField) :
    overlapRingHom (MvPolynomial.C (algebraMap PfaffianField R c)) =
      overlapChartPolynomial (MvPolynomial.C c) := by
  rw [IsScalarTower.algebraMap_apply PfaffianField (Polynomial PfaffianField) R,
    overlapRingHom_C, overlapParameterHom_algebraMap]
  simp only [overlapPolynomialParameterHom, Polynomial.eval₂AlgHom_apply,
    Polynomial.algebraMap_eq, Polynomial.eval₂_C, overlapFieldHom]
  rfl

/-- The regular-ring dehomogenization and the geometric chart-zero map agree
on every homogeneous polynomial, before taking any quotient. -/
theorem overlapRingHom_numeratorDehomog0 (P : MvPolynomial (Fin 6) PfaffianField) :
    overlapRingHom (numeratorDehomog0 P) =
      overlapChartPolynomial (dehomogPoly PfaffianField 5 0 P) := by
  apply RingHom.congr_fun (f := overlapRingHom.toRingHom.comp numeratorDehomog0)
    (g := overlapChartPolynomial.toRingHom.comp (dehomogPoly PfaffianField 5 0).toRingHom) _ P
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      numeratorDehomog0_C, overlapRingHom_field]
    simp [dehomogPoly]
  · intro i
    fin_cases i <;>
      simp [numeratorDehomog0, dehomogPoly, chartVar, Fin.append, Fin.addCases,
        overlapRingHom_C, overlapParameterHom_algebraMap, overlapPolynomialParameterHom,
        Polynomial.eval₂AlgHom_apply]

/-- The serialized homogeneous numerator has the exact regular normal-form
image in the geometric chart-zero presentation. -/
theorem overlapRingHom_homogeneousNumerator (u : B) :
    let b := coordinatePole (boundedNumeratorOfB u)
    overlapChartPolynomial (dehomogPoly PfaffianField 5 0
      (homogeneousNumerator (boundedNumeratorOfB u) b b)) =
      overlapChartPolynomial (MvPolynomial.X 0) ^ b * overlapRingHom (regularNormalForm u) := by
  dsimp only
  rw [← overlapRingHom_numeratorDehomog0,
    homogeneousNumerator_boundedNumeratorOfB_dehomog0, map_mul,
    map_pow (MvPolynomial.C : R →+* S), map_pow, overlapRingHom_parameter]

end OverlapRing

section MonicEquations

private def monicParameterEval (k : Fin 4) : Polynomial (Polynomial PfaffianField) →+* S :=
  Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap (Polynomial PfaffianField) R))
    (MvPolynomial.X k)

private theorem monicParameterEval_model (k : Fin 4) :
    monicParameterEval k (fiberMonicModel k) = mPoly m_R k := by
  simp only [monicParameterEval, mPoly, m_R, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

/-- The monic homogeneous equations dehomogenize to the regular monic equations
in the Laurent polynomial presentation. -/
theorem numeratorDehomog0_monicHomogPoly (k : Fin 4) :
    numeratorDehomog0 (monicHomogPoly k) = mPoly m_R k := by
  suffices he : numeratorDehomog0 (monicHomogPoly k) =
      monicParameterEval k (monicDehomog0 k (monicHomogPoly k)) by
    rw [he, monicHomogPoly_dehomog0, monicParameterEval_model]
  refine MvPolynomial.hom_congr_vars
    (f₁ := numeratorDehomog0)
    (f₂ := (monicParameterEval k).comp (monicDehomog0 k).toRingHom) ?_ ?_ rfl
  · ext c
    simp only [RingHom.comp_apply, numeratorDehomog0_C]
    simp [monicParameterEval, monicDehomog0, Polynomial.algebraMap_apply,
      IsScalarTower.algebraMap_apply PfaffianField (Polynomial PfaffianField) R]
  · intro i hi _
    have hi' := monicHomogPoly_vars k hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
    rcases hi' with rfl | rfl | rfl
    · simp [monicParameterEval, monicDehomog0]
    · simp [monicParameterEval, monicDehomog0]
    · simp [monicParameterEval, monicDehomog0, numeratorDehomog0,
        QcrGysinBTGenFracTransform.normalIndex_ne_zero,
        QcrGysinBTGenFracTransform.normalIndex_ne_one]

end MonicEquations

section CoordinateTransport

private theorem fieldProjectionCoordinates_homogeneous (i : Fin 6) :
    (projectionCoordinates PfaffianField i).IsHomogeneous 1 := by
  fin_cases i <;> dsimp [projectionCoordinates]
  · exact ((MvPolynomial.isHomogeneous_X _ _).add
      (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
  · exact ((MvPolynomial.isHomogeneous_X _ _).add
      (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
  all_goals exact MvPolynomial.isHomogeneous_X _ _

private def fieldForwardGraded : ProjGrad PfaffianField 5 →+*ᵍ ProjGrad PfaffianField 5 where
  toRingHom := (projectionPolynomialEquiv PfaffianField).toRingHom
  map_mem {i} {x} hx := by
    change (MvPolynomial.aeval (projectionCoordinates PfaffianField) x).IsHomogeneous i
    simpa only [one_mul] using hx.aeval _ fieldProjectionCoordinates_homogeneous

private def fieldForwardChange : ProjSpace PfaffianField 5 ⟶ ProjSpace PfaffianField 5 :=
  Proj.map fieldForwardGraded
    (irrelevant_le_map_of_graded_surj _ (projectionPolynomialEquiv PfaffianField).surjective)

private theorem fieldForwardGraded_coefficient :
    fieldForwardGraded.comp coefficientGraded = coefficientGraded.comp projectionGraded := by
  apply GradedRingHom.ext
  apply RingHom.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro c
    change (projectionPolynomialEquiv PfaffianField)
      (MvPolynomial.map genericToPfaffian (MvPolynomial.C c)) =
      MvPolynomial.map genericToPfaffian ((projectionPolynomialEquiv GenericField) (MvPolynomial.C c))
    rw [MvPolynomial.map_C,
      show projectionPolynomialEquiv PfaffianField (MvPolynomial.C (genericToPfaffian c)) =
        MvPolynomial.C (genericToPfaffian c) from (projectionPolynomialEquiv PfaffianField).commutes _,
      show projectionPolynomialEquiv GenericField (MvPolynomial.C c) = MvPolynomial.C c from
        (projectionPolynomialEquiv GenericField).commutes _, MvPolynomial.map_C]
  · intro i
    change (projectionPolynomialEquiv PfaffianField)
      (MvPolynomial.map genericToPfaffian (MvPolynomial.X i)) =
      MvPolynomial.map genericToPfaffian ((projectionPolynomialEquiv GenericField) (MvPolynomial.X i))
    rw [MvPolynomial.map_X]
    change MvPolynomial.aeval (projectionCoordinates PfaffianField) (MvPolynomial.X i) =
      MvPolynomial.map genericToPfaffian
        (MvPolynomial.aeval (projectionCoordinates GenericField) (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    fin_cases i <;> simp [projectionCoordinates]

private theorem fieldForwardChange_comp_structure :
    fieldForwardChange ≫ sProjSpace PfaffianField 5 = sProjSpace PfaffianField 5 := by
  refine projMap_comp_sProj (projZeroEquiv PfaffianField 5) (projZeroEquiv PfaffianField 5)
    fieldForwardGraded _ (fun c ↦ (projectionPolynomialEquiv PfaffianField).commutes c)
    (fun i : Fin 6 ↦ MvPolynomial.X i) (mem_ProjGrad_X PfaffianField 5) ?_
  have h := fieldForwardChange.iSup_preimage_eq_top (iSup_projOpen_eq_top PfaffianField 5)
  simpa only [fieldForwardChange, projOpen, Proj.map_preimage_basicOpen] using h

private theorem fieldForwardChange_comp_fieldToGeneric :
    fieldForwardChange ≫ fieldToGeneric = fieldToGeneric ≫ projChange.hom := by
  change Proj.map fieldForwardGraded _ ≫ Proj.map coefficientGraded _ =
    Proj.map coefficientGraded _ ≫ Proj.map projectionGraded _
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1
  exact fieldForwardGraded_coefficient

private theorem ambientForwardChange_comm :
    ambientP5LIsoProj.inv ≫ productForwardChange =
      fieldForwardChange ≫ ambientP5LIsoProj.inv := by
  apply CategoryTheory.Limits.pullback.hom_ext
  · simp only [productForwardChange, Category.assoc,
      CategoryTheory.Limits.pullback.lift_fst, ambientP5LIsoProj_inv_projectivePrP]
    exact fieldForwardChange_comp_structure.symm
  · simp only [productForwardChange, Category.assoc,
      CategoryTheory.Limits.pullback.lift_snd, ambientP5LIsoProj_inv_projectivePr5]
    rw [← Category.assoc, ambientP5LIsoProj_inv_projectivePr5]
    exact fieldForwardChange_comp_fieldToGeneric.symm

/-- Coordinate change transports each monic homogeneous distinguished open to
its original-coordinate equation. -/
theorem productForwardChange_preimage_monic (k : Fin 4) :
    productForwardChange ⁻¹ᵁ
      (ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen (monicHomogPoly k)) =
        monicComplementOpen k := by
  rw [monicComplementOpen_eq_preimage]
  have hcomp : productForwardChange ≫ ambientP5LIsoProj.hom =
      ambientP5LIsoProj.hom ≫ fieldForwardChange := by
    apply (cancel_epi ambientP5LIsoProj.inv).mp
    rw [← Category.assoc, ambientForwardChange_comm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Scheme.Hom.comp_preimage, hcomp, Scheme.Hom.comp_preimage]
  congr 1

/-- The frozen inverse coordinate change transports the original monic opens
back to the ordered monic homogeneous opens. -/
theorem productInverseChange_preimage_monic (k : Fin 4) :
    productInverseChange ⁻¹ᵁ monicComplementOpen k =
      ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen (monicHomogPoly k) := by
  have h := congrArg (fun U ↦ productInverseChange ⁻¹ᵁ U)
    (productForwardChange_preimage_monic k)
  rw [← Scheme.Hom.comp_preimage productInverseChange productForwardChange,
    productInverseChange_comp_forward, Scheme.Hom.id_preimage] at h
  exact h.symm

/-- The inverse image equality for the frozen overlap also identifies its
forward image, using the verified inverse morphism. -/
theorem productForwardChange_preimage_overlap :
    productForwardChange ⁻¹ᵁ
      (projectiveProductCover.open_ (0 : Fin 6) ⊓ projectiveProductCover.open_ (1 : Fin 6)) =
        monicOverlapOpen := by
  have h := congrArg (fun U ↦ productForwardChange ⁻¹ᵁ U)
    productInverseChange_preimage_monicOverlapOpen
  rw [← Scheme.Hom.comp_preimage productForwardChange productInverseChange,
    productForwardChange_comp_inverse, Scheme.Hom.id_preimage] at h
  exact h.symm

end CoordinateTransport

section ExactComplement

/-- The actual monic complement as an open of the original projection overlap. -/
def monicOverlapComplement : monicOverlapOpen.toScheme.Opens :=
  monicOverlapOpen.ι ⁻¹ᵁ monicComplementUnion

/-- Each mapped monic equation cuts out exactly its actual complement open. -/
theorem overlapRingHom_monic_basicOpen (k : Fin 4) :
    monicOverlapOpen.toScheme.basicOpen
      (secToΓ (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤
        (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom k)) =
      monicOverlapOpen.ι ⁻¹ᵁ monicComplementOpen k := by
  unfold mappedOverlapMonics
  rw [← numeratorDehomog0_monicHomogPoly, overlapRingHom_numeratorDehomog0]
  unfold overlapChartPolynomial
  change monicOverlapOpen.toScheme.basicOpen
    (overlapChartMorphism.appLE (projectiveProductCover.open_ (0 : Fin 6)) ⊤
      (overlapChartMorphism_le 0) (productChartPolynomial 0 (monicHomogPoly k))) = _
  erw [Scheme.basicOpen_appLE]
  rw [top_inf_eq]
  change overlapChartMorphism ⁻¹ᵁ productChartBasicOpen 0 (monicHomogPoly k) = _
  erw [productChartBasicOpen_eq 0 (monicHomogPoly_isHomogeneous k), Scheme.Hom.preimage_inf,
    top_unique (overlapChartMorphism_le 0), top_inf_eq,
    overlapChartMorphism, Scheme.Hom.comp_preimage, productForwardChange_preimage_monic]

/-- The denominator complement agrees with the complement in the frozen
supported overlap, before applying any cohomology functor. -/
theorem basicOpenSup_mappedOverlapMonics :
    basicOpenSup (monicOverlapOpen.ι ≫ sAmbientP5L)
      (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom) =
        monicOverlapComplement := by
  unfold basicOpenSup monicOverlapComplement monicComplementUnion
  rw [Scheme.Hom.preimage_iSup]
  exact iSup_congr overlapRingHom_monic_basicOpen

end ExactComplement

section OverlapSupport

/-- The actual overlap is an affine scheme. -/
theorem monicOverlap_top_isAffine : IsAffineOpen (⊤ : monicOverlapOpen.toScheme.Opens) := by
  let : IsAffine monicOverlapOpen.toScheme := monicOverlapOpen_isAffine
  exact isAffineOpen_top _

private theorem hMonicOverlap : Nonempty (FinAffineCover monicOverlapOpen.toScheme) :=
  ⟨singleOpenCover monicOverlap_top_isAffine⟩

private theorem hMonicOverlapComplement : Nonempty (FinAffineCover monicOverlapComplement.toScheme) := by
  rw [← basicOpenSup_mappedOverlapMonics]
  exact ⟨basicOpenCover _ monicOverlap_top_isAffine _⟩

private def coherentComplementCover : FinAffineCover projectionMonicComplement.toScheme :=
  regularImmersionCoverPullbackIso
    (projectiveProjectionNeighbourhood.ι.isoImage projectionMonicComplement)
    (Classical.choice (hProjectiveOpen
      (projectiveProjectionNeighbourhood.ι ''ᵁ projectionMonicComplement)))

private abbrev overlapLabel :=
  affineChartLabel projectiveProjectionCover (0 : Fin 2) ⊓
    affineChartLabel projectiveProjectionCover (1 : Fin 2)

private abbrev overlapCoherentOpen :=
  (affineIntersectionCoverSystem projectiveProjectionCover).open_ overlapLabel

private theorem overlapCoherentOpen_eq :
    overlapCoherentOpen = projectiveProjectionNeighbourhood.ι ⁻¹ᵁ monicOverlapOpen := by
  exact monicOverlap_open

private theorem monicOverlap_le_neighbourhood :
    monicOverlapOpen ≤ projectiveProjectionNeighbourhood :=
  inf_le_left.trans (le_iSup (fun a : Fin 2 ↦
    projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a) 0)

private theorem overlapCoherent_range :
    (overlapCoherentOpen.ι ≫ projectiveProjectionNeighbourhood.ι).opensRange = monicOverlapOpen := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, overlapCoherentOpen_eq,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr monicOverlap_le_neighbourhood]

private theorem overlapCoherentComplement_range :
    ((projectionMonicComplement ⊓ overlapCoherentOpen).ι ≫
      projectiveProjectionNeighbourhood.ι).opensRange =
        (monicOverlapComplement.ι ≫ monicOverlapOpen.ι).opensRange := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
  rw [overlapCoherentOpen_eq]
  change projectiveProjectionNeighbourhood.ι ''ᵁ
      (projectiveProjectionNeighbourhood.ι ⁻¹ᵁ (monicComplementUnion ⊓ monicOverlapOpen)) =
    monicOverlapOpen.ι ''ᵁ (monicOverlapOpen.ι ⁻¹ᵁ monicComplementUnion)
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact (inf_eq_right.mpr (inf_le_right.trans monicOverlap_le_neighbourhood)).trans (inf_comm _ _)

/-- Canonical geometric identification of the concrete supported overlap with
the frozen coherent overlap presentation. -/
def monicOverlapSupportEquiv :
    H_dR_support (j := monicOverlapComplement.ι)
      (sX := monicOverlapOpen.ι ≫ sAmbientP5L)
      rfl hMonicOverlap hMonicOverlapComplement 11 ≃ₗ[GenericField] MonicOverlapSupport := by
  let D := affineIntersectionCoverSystem projectiveProjectionCover
  let J := finiteAffineSupportInclusion projectiveProjectionCover projectionMonicComplement
    coherentComplementCover
  let O := overlapCoherentOpen
  let E := projectionMonicComplement ⊓ O
  let eX : O.toScheme ≅ monicOverlapOpen.toScheme :=
    IsOpenImmersion.isoOfRangeEq (O.ι ≫ projectiveProjectionNeighbourhood.ι) monicOverlapOpen.ι
      (by rw [← Scheme.Hom.coe_opensRange, overlapCoherent_range,
              ← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι])
  let eU : E.toScheme ≅ monicOverlapComplement.toScheme :=
    IsOpenImmersion.isoOfRangeEq (E.ι ≫ projectiveProjectionNeighbourhood.ι)
      (monicOverlapComplement.ι ≫ monicOverlapOpen.ι)
      (congrArg (fun U : ambientP5L.Opens ↦ (U : Set ambientP5L)) overlapCoherentComplement_range)
  have heX : eX.hom ≫ monicOverlapOpen.ι = O.ι ≫ projectiveProjectionNeighbourhood.ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have heU : eU.hom ≫ (monicOverlapComplement.ι ≫ monicOverlapOpen.ι) =
      E.ι ≫ projectiveProjectionNeighbourhood.ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hsq : eU.hom ≫ monicOverlapComplement.ι =
      projectiveProjectionNeighbourhood.toScheme.homOfLE (inf_le_right : E ≤ O) ≫ eX.hom := by
    apply (cancel_mono monicOverlapOpen.ι).mp
    simp only [Category.assoc]
    rw [heU, heX, ← Category.assoc, Scheme.homOfLE_ι]
  change _ ≃ₗ[GenericField] J.Support
    (projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L) overlapLabel 11
  exact H_dR_support_iso
    (j₁ := projectiveProjectionNeighbourhood.toScheme.homOfLE (inf_le_right : E ≤ O))
    (sX₁ := O.ι ≫ projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
    (sU₁ := E.ι ≫ projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
    (by simp only [← Category.assoc, Scheme.homOfLE_ι]) rfl eX eU
    (by simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sAmbientP5L) heX)
    (by simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sAmbientP5L) heU) hsq
    ⟨D.cover overlapLabel⟩ hMonicOverlap
    ⟨(D.complementSystem projectionMonicComplement coherentComplementCover).cover overlapLabel⟩
    hMonicOverlapComplement 11

private theorem hMappedOverlapMonics : Nonempty (FinAffineCover
    (basicOpenSup (monicOverlapOpen.ι ≫ sAmbientP5L)
      (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom)).toScheme) :=
  ⟨basicOpenCover _ monicOverlap_top_isAffine _⟩

/-- Equality of the complement followed by the geometric coherent-cover
identification; both transports are canonical linear equivalences. -/
def overlapSupportPresentationEquiv :
    H_dR_support
      (j := (basicOpenSup (monicOverlapOpen.ι ≫ sAmbientP5L)
        (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom)).ι)
      (sX := monicOverlapOpen.ι ≫ sAmbientP5L) rfl hMonicOverlap hMappedOverlapMonics 11
        ≃ₗ[GenericField] MonicOverlapSupport :=
  (H_dR_support_openEq (monicOverlapOpen.ι ≫ sAmbientP5L)
    basicOpenSup_mappedOverlapMonics hMonicOverlap hMappedOverlapMonics
    hMonicOverlapComplement 11).trans monicOverlapSupportEquiv

/-- The regular first-power monic fraction on the actual projection overlap,
transported to the frozen supported Mayer–Vietoris source. -/
def monicOverlapFractionClass (u : B) : MonicOverlapSupport :=
  overlapSupportPresentationEquiv
    (mappedMonicFractionClass (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom
      monicOverlap_top_isAffine (ambientChart_topZero monicOverlapOpen)
      hMonicOverlap hMappedOverlapMonics overlapBaseVolume u)

/-- Every polynomial lifting the quotient numerator gives the same concrete
supported overlap fraction, in the exact frozen Mayer–Vietoris source. -/
theorem monicOverlapFractionClass_eq_of_mk (u : B) (p : S)
    (hp : monicQuotient m_R p = u) :
    overlapSupportPresentationEquiv
      (firstPowerSupportClass (monicOverlapOpen.ι ≫ sAmbientP5L)
        (ambientChart_topZero monicOverlapOpen) monicOverlap_top_isAffine
        (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom)
        hMonicOverlap hMappedOverlapMonics (overlapRingHom p • overlapBaseVolume)) =
      monicOverlapFractionClass u :=
  congrArg overlapSupportPresentationEquiv
    (mappedMonicFractionClass_eq_of_mk (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom
      monicOverlap_top_isAffine (ambientChart_topZero monicOverlapOpen)
      hMonicOverlap hMappedOverlapMonics overlapBaseVolume u p hp)

end OverlapSupport

#print axioms monicOverlapFractionClass_eq_of_mk

end QcrGysinBTMVImageClose

import Proposal.QcrGysinBTGlobalBridge
import Proposal.QcrGysinBTMonicProjectiveTraceSeal

/-!
# Concrete prerequisites for closing the global support bridge

The transported monic equations are homogeneous and vanish on both actual
curve charts. Their normalized product-chart opens give a concrete twenty-four
open affine refinement of the monic complement. Absolute forms above degree
seven vanish on every affine ambient open and every affine open of an ambient
open subscheme. Consequently any four-open affine cover of such a subscheme
gives bijective forgetting of support in degree twelve.

The matrix relation gives the actual inclusion of principal complements, the
ordered adjugate identity, and compatibility of diagonal localization restriction
with the first-power Koszul determinant map.

The global affineness of each of the four monic opens, the support inclusion
for the curve immersion, the arbitrary-matrix canonical Cech transformation,
and the global supported-Gysin representative comparison remain unproved here.
In particular the twenty-four-open refinement does not establish the required
four-open bound, and the generic four-cover theorem is not its specialization.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTMonicProjectiveTraceSeal

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

namespace QcrGysinBTGlobalBridgeClose

theorem originalMonicHomogPoly_isHomogeneous (k : Fin 4) :
    (originalMonicHomogPoly k).IsHomogeneous
      (QcrGysinBTMonicFractions.fiberMonicDegree k) := by
  have hc (i : Fin 6) : (projectionCoordinates PfaffianField i).IsHomogeneous 1 := by
    fin_cases i <;> dsimp [projectionCoordinates]
    · exact ((MvPolynomial.isHomogeneous_X _ _).add
        (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
    · exact ((MvPolynomial.isHomogeneous_X _ _).add
        (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
    all_goals exact MvPolynomial.isHomogeneous_X _ _
  change (MvPolynomial.aeval (projectionCoordinates PfaffianField)
    (QcrGysinBTMonicCover.monicHomogPoly k)).IsHomogeneous _
  simpa only [one_mul] using
    (QcrGysinBTMonicCover.monicHomogPoly_isHomogeneous k).aeval _ hc

/-- The second curve chart embeds in its reciprocal overlap, by its free
module structure over the projection line. -/
theorem curveOverlapLocalizationMap_one_injective :
    Function.Injective (curveOverlapLocalizationMap 1) := by
  apply IsLocalization.injective (M := Submonoid.powers (curveAffineOtherCoordinate 1))
    (curveOverlapAt 1)
  rintro s ⟨n, rfl⟩
  have hx : curveAffineOtherCoordinate 1 =
      algebraMap (Polynomial PfaffianField) curveAffineRing1 Polynomial.X :=
    (Polynomial.aeval_X curveAffineCoordinate1).symm
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro a ha
    have hzero : (Polynomial.X ^ n : Polynomial PfaffianField) • a = 0 := by
      simpa only [Algebra.smul_def, map_pow, ← hx] using ha
    exact ((smul_eq_zero (R := Polynomial PfaffianField)).mp hzero).resolve_left
      (pow_ne_zero n Polynomial.X_ne_zero)
  · intro a ha
    have hzero : (Polynomial.X ^ n : Polynomial PfaffianField) • a = 0 := by
      simpa only [Algebra.smul_def, map_pow, ← hx] using
        (mul_comm (curveAffineOtherCoordinate 1 ^ n) a).trans ha
    exact ((smul_eq_zero (R := Polynomial PfaffianField)).mp hzero).resolve_left
      (pow_ne_zero n Polynomial.X_ne_zero)

/-- The rescaling map from chart one into the chart-zero overlap is injective. -/
theorem curveOverlapChartMap_zero_injective :
    Function.Injective (curveOverlapChartMap 0) := by
  intro x y hxy
  apply curveOverlapLocalizationMap_one_injective
  apply curveOverlapEquiv.symm.injective
  exact (curveOverlapTransition_base 0 x).trans
    (hxy.trans (curveOverlapTransition_base 0 y).symm)

/-- The transported monic equations vanish on the second actual curve chart too. -/
theorem originalMonicHomogPoly_affine1 (k : Fin 4) :
    curveAffineQuotient 1 (originalMonicHomogPoly k) = 0 := by
  apply curveOverlapChartMap_zero_injective
  rw [map_zero]
  refine (curveOverlapChartMap_quotient 0 (originalMonicHomogPoly k)).trans ?_
  rw [curveOverlapScale_homogeneous 0 _ _ (originalMonicHomogPoly_isHomogeneous k)]
  change curveOverlapInverse 0 ^ QcrGysinBTMonicFractions.fiberMonicDegree k *
    curveOverlapLocalizationMap 0 (curveAffineQuotient 0 (originalMonicHomogPoly k)) = 0
  rw [originalMonicHomogPoly_affine0, map_zero, mul_zero]

/-- The original-coordinate distinguished monic open. -/
def monicComplementOpen (k : Fin 4) : ambientP5L.Opens :=
  monicBasicOpen (originalMonicHomogPoly k)

/-- Complement of the common zero locus of the four transported monic equations. -/
def monicComplementUnion : ambientP5L.Opens :=
  ⨆ k : Fin 4, monicComplementOpen k

/-- The explicit affine chart pieces of the four distinguished opens. -/
def monicComplementChart (k : Fin 4) (j : Fin 6) : ambientP5L.Opens :=
  productChartBasicOpen j (originalMonicHomogPoly k)

theorem monicComplementChart_isAffine (k : Fin 4) (j : Fin 6) :
    IsAffineOpen (monicComplementChart k j) :=
  productChartBasicOpen_isAffine j (originalMonicHomogPoly k)

theorem monicComplementChart_le (k : Fin 4) (j : Fin 6) :
    monicComplementChart k j ≤ monicComplementUnion :=
  (productChartBasicOpen_le_monicBasicOpen j (originalMonicHomogPoly k)).trans
    (le_iSup monicComplementOpen k)

/-- Enumerate the twenty-four affine chart pieces in equation-first order. -/
def monicComplementChartFamily (i : Fin 24) : ambientP5L.Opens :=
  monicComplementChart ((finProdFinEquiv : Fin 4 × Fin 6 ≃ Fin 24).symm i).1
    ((finProdFinEquiv : Fin 4 × Fin 6 ≃ Fin 24).symm i).2

theorem monicComplementChartFamily_covers :
    ⨆ i, monicComplementChartFamily i = monicComplementUnion := by
  apply le_antisymm
  · exact iSup_le fun i ↦ monicComplementChart_le _ _
  · intro x hx
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hk
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨finProdFinEquiv (k, j), by
        simpa only [monicComplementChartFamily, Equiv.symm_apply_apply,
          monicComplementChart] using hj⟩

/-- A concrete affine cover of the support complement. Its twenty-four opens
are the standard-chart refinement of the four desired global opens. -/
def monicComplementChartCover : FinAffineCover monicComplementUnion.toScheme :=
  FinAffineCover.ofOpensFamily monicComplementChartFamily
    (fun _ ↦ monicComplementChart_le _ _)
    (fun _ ↦ monicComplementChart_isAffine _ _) monicComplementChartFamily_covers

/-- The dimension bound extends from standard charts to every affine ambient open. -/
theorem ambientAffine_forms_subsingleton {U : ambientP5L.Opens}
    (hU : IsAffineOpen U) (p : ℕ) (hp : 7 < p) :
    Subsingleton (deRhamSec sAmbientP5L U p) := by
  let V : Fin 6 → ambientP5L.Opens := fun j ↦ U ⊓ projectiveProductCover.open_ j
  have hV : ∀ j, IsAffineOpen (V j) := fun j ↦ hU.inf (projectiveProductCover.isAffine j)
  have hcov : ⨆ j, V j = U := by
    apply le_antisymm
    · exact iSup_le fun _ ↦ inf_le_left
    · intro x hx
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (show x ∈ ⨆ j, projectiveProductCover.open_ j from
          projectiveProductCover.covers.symm ▸ trivial)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hx, hj⟩
  have hinj := (cechAugExact_of_affine sAmbientP5L hU V hV hcov p).inj
  refine ⟨fun x y ↦ hinj ?_⟩
  funext α
  have hchart : projectiveProductCover.inter (fun _ : Fin 1 ↦ α 0) =
      projectiveProductCover.open_ (α 0) := by
    simp only [FinAffineCover.inter, opensInter, iInf_const]
  have hz : Subsingleton (deRhamSec sAmbientP5L
      (projectiveProductCover.inter (fun _ : Fin 1 ↦ α 0)) p) :=
    ⟨fun a b ↦ (productForms_eq_zero (fun _ : Fin 1 ↦ α 0) p hp a).trans
      (productForms_eq_zero (fun _ : Fin 1 ↦ α 0) p hp b).symm⟩
  rw [hchart] at hz
  let := hz
  have hz' := deRhamSec_subsingleton_of_le sAmbientP5L
    (IsAffineOpen.iInf fun i ↦ hV (α i)) (projectiveProductCover.isAffine (α 0))
    ((iInf_le (fun i ↦ V (α i)) 0).trans inf_le_right) p
  exact hz'.elim _ _

/-- The same bound on affine opens of any open subscheme of the ambient product. -/
theorem ambientOpenAffine_forms_subsingleton (U : ambientP5L.Opens)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (p : ℕ) (hp : 7 < p) :
    Subsingleton (deRhamSec (U.ι ≫ sAmbientP5L) V p) := by
  have := ambientAffine_forms_subsingleton (hV.image_of_isOpenImmersion U.ι) p hp
  exact (deRhamFormEquiv (R := GenericField) (A := Sec sAmbientP5L (U.ι ''ᵁ V))
    (KunnethPullbackAux.secOpenEquiv U.ι sAmbientP5L V)
    p).symm.injective.subsingleton

/-- A four-open affine cover of any ambient open suffices in degree twelve;
the differential-form hypothesis is discharged by the ambient dimension. -/
theorem forgetSupport_bijective_of_fourCover (U : ambientP5L.Opens)
    (V : FinAffineCover U.toScheme) (hm : V.m ≤ 4) :
    Function.Bijective (H_dR_support_to_H_dR (j := U.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨V⟩ 12) :=
  forgetSupport_bijective_twelve_of_fourCover rfl hAmbientP5L ⟨V⟩ V hm
    (fun p hp _ α ↦ ambientOpenAffine_forms_subsingleton U (V.inter_isAffine α) p hp)

/-- Form vanishing on every intersection of the concrete affine chart cover. -/
theorem monicComplementChartCover_forms_subsingleton (p : ℕ) (hp : 7 < p)
    (q : ℕ) (α : Fin (q + 1) → Fin monicComplementChartCover.m) :
    Subsingleton (deRhamSec (monicComplementUnion.ι ≫ sAmbientP5L)
      (monicComplementChartCover.inter α) p) :=
  ambientOpenAffine_forms_subsingleton monicComplementUnion
    (monicComplementChartCover.inter_isAffine α) p hp

section PrincipalComparison

open scoped BigOperators

/-- The actual principal-complement inclusion for a matrix relation. -/
theorem principalComplement_matrix_le {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (f m : Fin 4 → Sec s ⊤)
    (M : Matrix (Fin 4) (Fin 4) (Sec s ⊤)) (hM : M.mulVec f = m) :
    basicOpenSup s m ≤ basicOpenSup s f :=
  basicOpenSup_le_of_span_le s m f (hM ▸ span_range_mulVec_le M f)

/-- The adjugate identity in the required order of the four denominators. -/
theorem matrix_adjugate_relation {A : Type} [CommRing A]
    (f m : Fin 4 → A) (M : Matrix (Fin 4) (Fin 4) A) (hM : M.mulVec f = m)
    (i : Fin 4) : M.det * f i = ∑ j, M.adjugate i j * m j := by
  have h := congrArg (fun v ↦ M.adjugate.mulVec v) hM
  change M.adjugate.mulVec (M.mulVec f) = M.adjugate.mulVec m at h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact congrFun h i

open QcrGysinBTMonicFractions QcrGysinBTGenFracTransform

/-- For diagonal matrices, the actual localization restriction agrees with
the determinant map from the first-power Koszul quotient. The general
matrix comparison is a separate obligation. -/
theorem diagonalFraction_koszul_compat {A T : Type*} [CommRing A]
    [AddCommGroup T] [Module A T] (f a : Fin 4 → A) (ω : T) :
    diagonalMap f a (genFrac ω f) =
      matrixTopKoszulToFraction (f := f) (g := fun i ↦ a i * f i) (Matrix.diagonal a)
        (by ext i; simp [Matrix.mulVec, dotProduct, Matrix.diagonal])
        ((topKoszulBoundaries (T := T) f).mkQ ω) := by
  rw [diagonalMap_genFrac, matrixTopKoszulToFraction_mk, Matrix.det_diagonal]

end PrincipalComparison

end QcrGysinBTGlobalBridgeClose

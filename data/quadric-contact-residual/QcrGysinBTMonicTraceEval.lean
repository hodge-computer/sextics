import Proposal.QcrGysinBTMonicProjectiveTrace
import Proposal.QcrGysinBTNumeratorBridge

/-!
# QcrGysinBTMonicTraceEval

Consolidated module combining: `QcrGysinBTMonicProjectiveTraceComplete`, `QcrGysinBTMonicProjectiveTraceEnd`, `QcrGysinBTMonicTraceEval`.
-/

set_option autoImplicit false

section

/-!
# Monic projective trace: checked orientation and stage constructors

This module proves the reciprocal-coordinate Jacobian, the exact Euler
orientations, denominator homogeneity, the stage-four standard-cover
identification, and the old-face six-face identification. It constructs the
mixed stage classes, four bridge face formulas, and common-pole monic class.

The chart-fraction compatibility on the actual overlap, invertibility of the
mixed denominators on the transported intersections, Čech closedness of the
concrete bridges, the four-stage comparison, and the identification of the
endpoint expansion with the one-variable horizontal residue remain unproved.
In particular, this module does not export `monicFractionClass_evaluation`.
-/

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

namespace QcrGysinBTMonicProjectiveTraceComplete

attribute [local irreducible] Sec.commRing Sec.algebra

open QcrGysinBTMonicProjectiveTraceFinal QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBTMonicProjectiveTraceClose QcrGysinBTMonicProjectiveTrace
open QcrGysinBTGenFracTransform QcrHypersurfaceResidue

private theorem alternating_update_add_smul
    {R M T : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup T] [Module R T] {ι : Type*} [DecidableEq ι]
    (f : M [⋀^ι]→ₗ[R] T) (v : ι → M) (i j : ι) (hij : i ≠ j) (c : R) :
    f (Function.update v i (v i + c • v j)) = f v := by
  rw [f.map_update_add, f.map_update_smul, f.map_update_self v hij,
    smul_zero, add_zero, Function.update_eq_self]

private theorem alternating_five_shear
    {R M T : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup T] [Module R T]
    (f : M [⋀^Fin 5]→ₗ[R] T) (v : Fin 5 → M) (c : Fin 4 → R) :
    f ![v 0, v 1 + c 0 • v 0, v 2 + c 1 • v 0,
      v 3 + c 2 • v 0, v 4 + c 3 • v 0] = f v := by
  let v₁ := Function.update v 1 (v 1 + c 0 • v 0)
  let v₂ := Function.update v₁ 2 (v₁ 2 + c 1 • v₁ 0)
  let v₃ := Function.update v₂ 3 (v₂ 3 + c 2 • v₂ 0)
  let v₄ := Function.update v₃ 4 (v₃ 4 + c 3 • v₃ 0)
  have he : ![v 0, v 1 + c 0 • v 0, v 2 + c 1 • v 0,
      v 3 + c 2 • v 0, v 4 + c 3 • v 0] = v₄ := by
    funext i
    fin_cases i <;> rfl
  rw [he, alternating_update_add_smul f v₃ 4 0 (by decide),
    alternating_update_add_smul f v₂ 3 0 (by decide),
    alternating_update_add_smul f v₁ 2 0 (by decide),
    alternating_update_add_smul f v 1 0 (by decide)]

/-- The raw reciprocal-coordinate Jacobian has sign `-1` and weight `-6`.
This statement is valid over section rings, including the zero ring. -/
theorem reciprocal_volume
    {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (t ti : R) (hti : ti * t = 1) (y : Fin 4 → R) :
    exteriorPower.ιMulti R 5
      ![KaehlerDifferential.D K R ti,
        KaehlerDifferential.D K R (y 0 * ti),
        KaehlerDifferential.D K R (y 1 * ti),
        KaehlerDifferential.D K R (y 2 * ti),
        KaehlerDifferential.D K R (y 3 * ti)] =
      (-ti ^ 6) • exteriorPower.ιMulti R 5
        ![KaehlerDifferential.D K R t, KaehlerDifferential.D K R (y 0),
          KaehlerDifferential.D K R (y 1), KaehlerDifferential.D K R (y 2),
          KaehlerDifferential.D K R (y 3)] := by
  have hi := (KaehlerDifferential.D K R).leibniz_of_mul_eq_one hti
  let v := ![KaehlerDifferential.D K R t, KaehlerDifferential.D K R (y 0),
    KaehlerDifferential.D K R (y 1), KaehlerDifferential.D K R (y 2),
    KaehlerDifferential.D K R (y 3)]
  let c : Fin 4 → R := fun k ↦ -ti * y k
  let w := ![v 0, v 1 + c 0 • v 0, v 2 + c 1 • v 0,
    v 3 + c 2 • v 0, v 4 + c 3 • v 0]
  let a : Fin 5 → R := ![-ti ^ 2, ti, ti, ti, ti]
  have he : ![KaehlerDifferential.D K R ti,
      KaehlerDifferential.D K R (y 0 * ti),
      KaehlerDifferential.D K R (y 1 * ti),
      KaehlerDifferential.D K R (y 2 * ti),
      KaehlerDifferential.D K R (y 3 * ti)] = fun i ↦ a i • w i := by
    funext i
    fin_cases i <;> simp [a, w, c, v, hi, Derivation.leibniz] <;> module
  rw [he, AlternatingMap.map_smul_univ, alternating_five_shear]
  congr 1
  simp only [a, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one]
  ring

/-- The frozen Euler convention on chart zero has positive orientation. -/
theorem productChartVolume_zero (F : S₆ PfaffianField) :
    productChartVolume 0 F = exteriorPower.ιMulti _ 5 (fun i ↦
      KaehlerDifferential.D GenericField _ (productChartLocalPolynomial 0 F (MvPolynomial.X i))) := by
  simp only [productChartVolume, Fin.val_zero, pow_zero, one_zsmul]

/-- The frozen Euler convention on chart one includes the negative orientation. -/
theorem productChartVolume_one (F : S₆ PfaffianField) :
    productChartVolume 1 F = -exteriorPower.ιMulti _ 5 (fun i ↦
      KaehlerDifferential.D GenericField _ (productChartLocalPolynomial 1 F (MvPolynomial.X i))) := by
  simp only [productChartVolume, Fin.val_one, pow_one, neg_smul, one_zsmul]

/-- Denominator of the mixed stage, retaining its actual coordinate powers. -/
def stageDenominator (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) (a b : ℕ) : S₆ PfaffianField :=
  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
    ∏ k, if k.val < r.val then Y k ^ (hG.d k * (a + b - 1)) else G k

/-- Total homogeneous weight of the mixed denominator. -/
def stageDenominatorDegree (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) (a b : ℕ) : ℕ :=
  a + b + ∑ k, if k.val < r.val then hG.d k * (a + b - 1) else hG.d k

theorem stageDenominator_homogeneous (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) (a b : ℕ) :
    (stageDenominator G hG r a b).IsHomogeneous (stageDenominatorDegree G hG r a b) := by
  have hx : (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : S₆ PfaffianField).IsHomogeneous
      (a + b) := by
    simpa only [one_mul] using
      ((MvPolynomial.isHomogeneous_X PfaffianField (0 : Fin 6)).pow a).mul
        ((MvPolynomial.isHomogeneous_X PfaffianField (1 : Fin 6)).pow b)
  unfold stageDenominator stageDenominatorDegree
  apply hx.mul
  apply MvPolynomial.IsHomogeneous.prod
  intro k _
  split_ifs
  · simpa only [one_mul, Y] using
      (MvPolynomial.isHomogeneous_X PfaffianField (Fin.natAdd 2 k)).pow (hG.d k * (a + b - 1))
  · exact hG.homogeneous k

private theorem projChartCoordinate_mk (j : Fin 6) (i : Fin 5) :
    (projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i) =
      ProjSecAway.mk (projZeroEquiv GenericField 5) (mem_ProjGrad_X GenericField 5 j) 1
        (MvPolynomial.X (j.succAbove i))
        (by simpa only [one_smul] using mem_ProjGrad_X GenericField 5 (j.succAbove i)) := by
  apply (projAwayEquivPoly GenericField 5 j).injective
  rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk, dehomogPoly_X_succAbove]

/-- The actual transition of a projective chart coordinate to a two-chart
intersection, in homogeneous-localization coordinates. -/
theorem projChartCoordinate_res_pair (j l : Fin 6) (i : Fin 5)
    (f : S₆ GenericField) (hf : f = MvPolynomial.X j * MvPolynomial.X l)
    (hle : Proj.basicOpen (ProjGrad GenericField 5) f ≤ projOpen GenericField 5 j) :
    secRes sP5 hle
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) =
      projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
        (by
          rw [hf]
          exact SetLike.mul_mem_graded (mem_ProjGrad_X GenericField 5 j) (mem_ProjGrad_X GenericField 5 l)) (by decide : 0 < 2)
        (ProjSecAway.mk (projZeroEquiv GenericField 5)
          (by
            rw [hf]
            exact SetLike.mul_mem_graded (mem_ProjGrad_X GenericField 5 j) (mem_ProjGrad_X GenericField 5 l)) 1
          (MvPolynomial.X (j.succAbove i) * MvPolynomial.X l)
          (by
            exact SetLike.mul_mem_graded (mem_ProjGrad_X GenericField 5 (j.succAbove i))
              (mem_ProjGrad_X GenericField 5 l))) := by
  rw [projChartCoordinate_mk]
  erw [projBasicOpenSecEquiv_res (projZeroEquiv GenericField 5)
    (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
    (mem_ProjGrad_X GenericField 5 l) hf hle]
  congr 1
  change HomogeneousLocalization.awayMap (ProjGrad GenericField 5)
    (mem_ProjGrad_X GenericField 5 l) hf
    (HomogeneousLocalization.Away.mk (ProjGrad GenericField 5)
      (mem_ProjGrad_X GenericField 5 j) 1 (MvPolynomial.X (j.succAbove i)) _) = _
  rw [HomogeneousLocalization.awayMap_mk]
  apply HomogeneousLocalization.val_injective
  simp only [ProjSecAway.mk, HomogeneousLocalization.Away.val_mk, pow_one]

/-- The polynomial chart coordinates come from the projective projection. -/
theorem productChartPolynomialEquiv_X (j : Fin 6) (i : Fin 5) :
    productChartPolynomialEquiv j (MvPolynomial.X i) =
      secPullback projectiveProductData.h₂ le_rfl
        (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
          (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
          ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) := by
  simp only [productChartPolynomialEquiv, AlgEquiv.trans_apply,
    AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply,
    MvPolynomial.algebraTensorAlgEquiv_symm_X, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change affineProductSectionsEquiv projectiveProductData (stdCover.isAffine j)
    (coefficientSectionsEquiv.symm 1 ⊗ₜ[GenericField]
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i)))) = _
  erw [affineProductSectionsEquiv_tmul, map_one, map_one, one_mul]
  rfl

/-- Coefficients on each polynomial chart come from the coefficient projection. -/
theorem productChartPolynomialEquiv_C (j : Fin 6) (c : PfaffianField) :
    productChartPolynomialEquiv j (MvPolynomial.C c) =
      secPullback projectiveProductData.h₁ (le_preimage_top _ _)
        (coefficientSectionsEquiv.symm c) := by
  simp only [productChartPolynomialEquiv, AlgEquiv.trans_apply,
    AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply,
    show MvPolynomial.C c = MvPolynomial.monomial 0 c from rfl,
    MvPolynomial.algebraTensorAlgEquiv_symm_monomial,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change (Algebra.TensorProduct.congr coefficientSectionsEquiv.symm AlgEquiv.refl |>.trans
    (affineProductSectionsEquiv projectiveProductData (stdCover.isAffine j)))
      (c ⊗ₜ[GenericField] ((projAwayEquivPoly GenericField 5 j).symm.trans
        (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
          (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one)) 1) = _
  rw [map_one]
  change affineProductSectionsEquiv projectiveProductData (stdCover.isAffine j)
    (coefficientSectionsEquiv.symm c ⊗ₜ[GenericField] (1 : Sec sP5 (projOpen GenericField 5 j))) = _
  erw [affineProductSectionsEquiv_tmul, map_one, mul_one]
  rfl

/-- Once the Euler sign is included, reciprocal-chart volume has positive weight. -/
theorem reciprocal_oriented_volume
    {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (t ti : R) (hti : ti * t = 1) (y : Fin 4 → R) :
    -exteriorPower.ιMulti R 5
      ![KaehlerDifferential.D K R ti,
        KaehlerDifferential.D K R (y 0 * ti),
        KaehlerDifferential.D K R (y 1 * ti),
        KaehlerDifferential.D K R (y 2 * ti),
        KaehlerDifferential.D K R (y 3 * ti)] =
      ti ^ 6 • exteriorPower.ιMulti R 5
        ![KaehlerDifferential.D K R t, KaehlerDifferential.D K R (y 0),
          KaehlerDifferential.D K R (y 1), KaehlerDifferential.D K R (y 2),
          KaehlerDifferential.D K R (y 3)] := by
  rw [reciprocal_volume t ti hti y]
  module

/-- The degree difference six cancels precisely the oriented volume weight.
Only unit denominators are used, so this also applies on empty intersections. -/
theorem homogeneous_fraction_weight_cancellation
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p₀ p₁ f₀ f₁ ti : R) (n : ℕ) (hf₀ : IsUnit f₀) (hf₁ : IsUnit f₁)
    (hp : p₁ = ti ^ n * p₀) (hf : f₁ = ti ^ (n + 6) * f₀) (ω : M) :
    (p₁ * Ring.inverse f₁) • (ti ^ 6 • ω) = (p₀ * Ring.inverse f₀) • ω := by
  rw [smul_smul]
  apply congrArg (fun c : R ↦ c • ω)
  apply hf₁.mul_left_cancel
  calc
    f₁ * (p₁ * Ring.inverse f₁ * ti ^ 6) = p₁ * ti ^ 6 := by
      linear_combination (p₁ * ti ^ 6) * (Ring.mul_inverse_cancel f₁ hf₁)
    _ = ti ^ (n + 6) * p₀ := by rw [hp, pow_add]; ring
    _ = f₁ * (p₀ * Ring.inverse f₀) := by
      rw [hf]
      linear_combination -(ti ^ (n + 6) * p₀) * (Ring.mul_inverse_cancel f₀ hf₀)

/-- Chart polynomial coordinates on an arbitrary subopen of that chart. -/
def productChartPolynomialOn (j : Fin 6) (U : ambientP5L.Opens)
    (hU : U ≤ projectiveProductCover.open_ j) :
    MvPolynomial (Fin 5) PfaffianField →ₐ[GenericField] Sec sAmbientP5L U :=
  (secRes sAmbientP5L hU).comp (productChartPolynomialEquiv j).toAlgHom

/-- Euler-oriented fraction formula on a chart subopen. The denominator is
interpreted by `Ring.inverse`; its invertibility is a separate geometric fact. -/
def productChartFractionOn (j : Fin 6) (U : ambientP5L.Opens)
    (hU : U ≤ projectiveProductCover.open_ j) (F P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) : deRhamSec sAmbientP5L U 7 :=
  let φ := productChartPolynomialOn j U hU
  (φ (dehomogPoly PfaffianField 5 j P) *
      Ring.inverse (φ (dehomogPoly PfaffianField 5 j F))) •
    deRhamWedge GenericField _ 2 5
      (deRhamMap (φ.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
      ((-1 : ℤ) ^ j.val • exteriorPower.ιMulti _ 5 (fun i ↦
        KaehlerDifferential.D GenericField _ (φ (MvPolynomial.X i))))

/-- On the frozen distinguished open the chart-subopen formula is exactly the
frozen regular fraction, with no additional sign. -/
theorem productChartFractionOn_basicOpen (j : Fin 6) (F P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) :
    productChartFractionOn j (productChartBasicOpen j F) (productChartBasicOpen_le j F) F P β =
      productChartFraction j F P β := rfl

/-- The mixed stage's ordered full-overlap seven-form. -/
def stageTopForm (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) (a b : ℕ) (P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) :
    deRhamSec sAmbientP5L ((productStageCover G hG r).inter (id : Fin 6 → Fin 6)) 7 :=
  productChartFractionOn 0 _ (productStageIntersection_le_zero G hG r)
    (stageDenominator G hG r a b) P β

theorem stageTopForm_closed (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) (a b : ℕ) (P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) :
    deRhamDiff GenericField _ 7 (stageTopForm G hG r a b P β) = 0 :=
  productStageIntersection_seven_closed G hG r _

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap

/-- Canonical class of the chart-zero formula on an ordered six-open cover. -/
def sixOpenChartTopClass (V : Fin 6 → ambientP5L.Opens)
    (hAffine : ∀ i, IsAffineOpen (V i)) (hCover : ⨆ i, V i = ⊤)
    (h₀ : opensInter V id ≤ projectiveProductCover.open_ (0 : Fin 6))
    (F P : S₆ PfaffianField) (β : deRhamModule GenericField PfaffianField 2) :
    H_dR sAmbientP5L hAmbientP5L 12 :=
  let C : FinAffineCover ambientP5L := ⟨6, V, hAffine, hCover⟩
  let ω := productChartFractionOn 0 (opensInter V id) h₀ F P β
  H_dR_equiv sAmbientP5L hAmbientP5L C 12
    ((cechAltIncl sAmbientP5L C).mapH 12
      ((cechAltComplex sAmbientP5L C).mkH 12
        (topCochain sAmbientP5L 7 C id ω)
        (topCochain_closed sAmbientP5L 7 C id ω
          (productChart_seven_closed (C.inter_isAffine id) 0 h₀ ω) (Nat.le_refl 6))))

theorem sixOpenChartTopClass_congr (V W : Fin 6 → ambientP5L.Opens) (hVW : V = W)
    (hAV : ∀ i, IsAffineOpen (V i)) (hAW : ∀ i, IsAffineOpen (W i))
    (hCV : ⨆ i, V i = ⊤) (hCW : ⨆ i, W i = ⊤)
    (h₀V : opensInter V id ≤ projectiveProductCover.open_ (0 : Fin 6))
    (h₀W : opensInter W id ≤ projectiveProductCover.open_ (0 : Fin 6))
    (F P : S₆ PfaffianField) (β : deRhamModule GenericField PfaffianField 2) :
    sixOpenChartTopClass V hAV hCV h₀V F P β =
      sixOpenChartTopClass W hAW hCW h₀W F P β := by
  subst W
  rfl

/-- The six-open constructor is the frozen six-face constructor when the
ordered opens are presented as a bridge face. -/
theorem sixOpenChartTopClass_eq_sixFaceClass
    (V : Fin 7 → ambientP5L.Opens) (hAffine : ∀ i, IsAffineOpen (V i))
    (j : Fin 7) (hCover : ⨆ i, V (bridgeFace j i) = ⊤)
    (h₀ : opensInter V (bridgeFace j) ≤ projectiveProductCover.open_ (0 : Fin 6))
    (F P : S₆ PfaffianField) (β : deRhamModule GenericField PfaffianField 2) :
    sixOpenChartTopClass (V ∘ bridgeFace j) (fun i ↦ hAffine (bridgeFace j i)) hCover h₀ F P β =
      sixFaceClass sAmbientP5L V 7 hAmbientP5L hAffine j hCover
        (productChartFractionOn 0 (opensInter V (bridgeFace j)) h₀ F P β)
        (productChart_seven_closed
          ((sixFaceCover V hAffine j hCover).inter_isAffine id) 0 h₀ _) := rfl

/-- Canonical top class of the actual ordered mixed stage cover. -/
def stageTopClass (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) (a b : ℕ) (P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) : H_dR sAmbientP5L hAmbientP5L 12 :=
  sixOpenChartTopClass (productStageCover G hG r).open_
    (productStageCover G hG r).isAffine (productStageCover G hG r).covers
    (productStageIntersection_le_zero G hG r) (stageDenominator G hG r a b) P β

/-- The endpoint chart-zero fraction on the frozen standard product cover. -/
def standardStageTopForm (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (a b : ℕ) (P : S₆ PfaffianField) (β : deRhamModule GenericField PfaffianField 2) :
    deRhamSec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) 7 :=
  productChartFractionOn 0 _ (opensInter_le projectiveProductCover.open_ (id : Fin 6 → Fin 6) (0 : Fin 6))
    (stageDenominator G hG 4 a b) P β

theorem standardStageTopForm_closed (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (a b : ℕ) (P : S₆ PfaffianField) (β : deRhamModule GenericField PfaffianField 2) :
    deRhamDiff GenericField _ 7 (standardStageTopForm G hG a b P β) = 0 :=
  productChart_seven_closed (projectiveProductCover.inter_isAffine id) 0
    (opensInter_le projectiveProductCover.open_ (id : Fin 6 → Fin 6) (0 : Fin 6)) _

/-- Stage four has exactly the frozen ordered top-class normalization `+1`. -/
theorem stageTopClass_four (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (a b : ℕ) (P : S₆ PfaffianField) (β : deRhamModule GenericField PfaffianField 2) :
    stageTopClass G hG 4 a b P β =
      standardTopClass (standardStageTopForm G hG a b P β)
        (standardStageTopForm_closed G hG a b P β) := by
  exact sixOpenChartTopClass_congr (productStageCover G hG 4).open_
    projectiveProductCover.open_ (funext (productStageCover_four_open G hG))
    (productStageCover G hG 4).isAffine projectiveProductCover.isAffine
    (productStageCover G hG 4).covers projectiveProductCover.covers
    (productStageIntersection_le_zero G hG 4)
    (opensInter_le projectiveProductCover.open_ (id : Fin 6 → Fin 6) (0 : Fin 6)) (stageDenominator G hG 4 a b) P β

/-- The face omitting `x` uses chart one; all other bridge faces use chart zero. -/
def bridgeFaceChart (j : Fin 7) : Fin 6 := if j = 0 then 1 else 0

theorem productSevenFace_le_selected_chart
    (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) (j : Fin 7) :
    opensInter (productSevenOpens G hG k) (bridgeFace j) ≤
      projectiveProductCover.open_ (bridgeFaceChart j) := by
  by_cases hj : j = 0
  · subst j
    exact (opensInter_le (productSevenOpens G hG k) (bridgeFace 0) (0 : Fin 6)).trans
      (productSevenOpens_one G hG k).le
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
    have h := (opensInter_le (productSevenOpens G hG k) (bridgeFace j) i).trans
      ((congrArg (productSevenOpens G hG k) hi).trans (productSevenOpens_zero G hG k)).le
    simpa only [bridgeFaceChart, ite_eq_right hj] using h

/-- The oriented chart-fraction formula on a bridge face. -/
def productSevenFaceFraction (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (j : Fin 7) (F P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) :
    deRhamSec sAmbientP5L (opensInter (productSevenOpens G hG k) (bridgeFace j)) 7 :=
  productChartFractionOn (bridgeFaceChart j) _ (productSevenFace_le_selected_chart G hG k j) F P β

/-- The three unaffected normal denominators in an elementary replacement. -/
def replacementOtherDenominators (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) : S₆ PfaffianField :=
  ∏ j ∈ Finset.univ.erase k,
    if j.val < k.val then Y j ^ (hG.d j * (a + b - 1)) else G j

/-- The two error-face denominators omit the indicated coordinate pole. -/
def replacementErrorDenominator (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) (i : Fin 2) : S₆ PfaffianField :=
  (if i = 0 then MvPolynomial.X 1 ^ b else MvPolynomial.X 0 ^ a) *
    G k * Y k ^ (hG.d k * (a + b - 1)) * replacementOtherDenominators G hG k a b

/-- The four prescribed face formulas with the frozen Čech permutation signs.
The omitted-`x` face uses chart one's already oriented volume. -/
def monicBridgeForms (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) (P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) :
    ∀ j : Fin 7, deRhamSec sAmbientP5L (opensInter (productSevenOpens G hG k) (bridgeFace j)) 7 :=
  fourFaceForms sAmbientP5L (productSevenOpens G hG k) 7 k
    (productSevenFaceFraction G hG k 6 (stageDenominator G hG k.castSucc a b) P β)
    (productSevenFaceFraction G hG k (bridgeSwapFace k) (stageDenominator G hG k.succ a b)
      (P * coordinateQuotient hG.H hG.d a b k) β)
    (productSevenFaceFraction G hG k 0 (replacementErrorDenominator G hG k a b 0)
      (P * homogeneousPowerCoeffs hG a b k 0) β)
    (productSevenFaceFraction G hG k 1 (replacementErrorDenominator G hG k a b 1)
      (P * homogeneousPowerCoeffs hG a b k 1) β)

theorem monicBridgeForms_deRham_closed
    (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) (P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) (j : Fin 7) :
    deRhamDiff GenericField _ 7 (monicBridgeForms G hG k a b P β j) = 0 :=
  productSevenFace_seven_closed G hG k j _

/-- The old-stage class is precisely the frozen six-face class of its bridge. -/
theorem stageTopClass_castSucc_eq_sixFaceClass
    (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) (P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) :
    stageTopClass G hG k.castSucc a b P β =
      sixFaceClass sAmbientP5L (productSevenOpens G hG k) 7 hAmbientP5L
        (productSevenOpens_isAffine G hG k) 6 (productSevenOpens_old_covers G hG k)
        (productSevenFaceFraction G hG k 6 (stageDenominator G hG k.castSucc a b) P β)
        (productSevenFace_seven_closed G hG k 6 _) := by
  have hc := sixOpenChartTopClass_congr (productStageCover G hG k.castSucc).open_
    (productSevenOpens G hG k ∘ bridgeFace (6 : Fin 7)) (productSevenOpens_old G hG k).symm
    (productStageCover G hG k.castSucc).isAffine
    (fun i ↦ productSevenOpens_isAffine G hG k (bridgeFace 6 i))
    (productStageCover G hG k.castSucc).covers (productSevenOpens_old_covers G hG k)
    (productStageIntersection_le_zero G hG k.castSucc)
    (productSevenFace_le_selected_chart G hG k 6) (stageDenominator G hG k.castSucc a b) P β
  exact hc.trans (sixOpenChartTopClass_eq_sixFaceClass (productSevenOpens G hG k)
    (productSevenOpens_isAffine G hG k) 6 (productSevenOpens_old_covers G hG k)
    (productSevenFace_le_selected_chart G hG k 6) (stageDenominator G hG k.castSucc a b) P β)

/-- The four replacement permutation units have product `+1`. -/
theorem bridgeReplacementPermutation_sign_product :
    (∏ k : Fin 4, (Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ)) = 1 := by
  simp only [bridgeReplacementPermutation_sign, Fin.prod_univ_succ]
  norm_num

/-- The common-pole monic fraction class is represented on the actual stage-zero cover. -/
def monicFractionClass (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (β : deRhamModule GenericField PfaffianField 2) (h : BoundedNumerator PfaffianField hG.d) :
    H_dR sAmbientP5L hAmbientP5L 12 :=
  stageTopClass G hG 0 (coordinatePole h) (coordinatePole h)
    (homogeneousNumerator h (coordinatePole h) (coordinatePole h)) β

/-- Normalization unit selected by the Euler and ordered top-cochain conventions. -/
def monicFractionClass_unit : GenericFieldˣ := 1

theorem monicFractionClass_unit_value : (monicFractionClass_unit : GenericField) = 1 := rfl

/-- The endpoint is evaluated by the frozen standard-cover theorem. -/
theorem stageTopClass_four_evaluation (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (a b : ℕ) (P : S₆ PfaffianField) (β : deRhamModule GenericField PfaffianField 2) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
        (stageTopClass G hG 4 a b P β) =
      embedP (laurentResidue (K := GenericField)
        (QcrGysinBTProductEval.productExpansion (standardStageTopForm G hG a b P β))) := by
  rw [stageTopClass_four]
  exact standardTopClass_evaluation _ (standardStageTopForm_closed G hG a b P β)

/-- The transformed bounded numerator has the expected top residue coefficient. -/
theorem monic_transformed_numerator_coefficient
    (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (h : BoundedNumerator PfaffianField hG.d) :
    (homogeneousNumerator h (coordinatePole h) (coordinatePole h) *
        ∏ k, coordinateQuotient hG.H hG.d (coordinatePole h) (coordinatePole h) k).coeff
        (sixExponents (coordinatePole h - 1) (coordinatePole h - 1)
          (fun k ↦ hG.d k * (coordinatePole h + coordinatePole h - 1) - 1)) =
      topMonicCoeff h (-1) :=
  bounded_numerator_coefficient_unconditional hG.H hG.d h hG.remainder_degree hG.remainder_vars

end QcrGysinBTMonicProjectiveTraceComplete

end

end

section

/-!
# Monic projective trace

The Euler-oriented fractions use positive reciprocal-chart agreement. Closed
seven-open replacement bridges identify the four mixed stages, and the endpoint
Laurent coefficient evaluates the monic fraction with normalization unit `+1`.
-/

noncomputable section

open HodgeComputer.CechDeRham
open QcrGysinBTMonicProjectiveTraceComplete

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped BigOperators
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdData QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrPfaffianFamily
open QcrHypersurfaceResidue
open QcrGysinBTMonicProjectiveTraceFinal QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBTMonicProjectiveTraceClose QcrGysinBTMonicProjectiveTrace
open QcrGysinBTGenFracTransform

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] kunnethPushforward
attribute [local irreducible] H_dR_equiv

namespace QcrGysinBTMonicProjectiveTraceEnd

/-- Including the frozen chart-one Euler sign, reciprocal homogeneous
fractions have positive transition sign. This is the local calculation after
the chart coordinates and coefficient maps have been identified. -/
theorem reciprocal_oriented_fraction
    {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (t ti : R) (hti : ti * t = 1) (y : Fin 4 → R)
    (p₀ p₁ f₀ f₁ : R) (n : ℕ) (hf₀ : IsUnit f₀) (hf₁ : IsUnit f₁)
    (hp : p₁ = ti ^ n * p₀) (hf : f₁ = ti ^ (n + 6) * f₀)
    (β : deRhamModule K R 2) :
    (p₁ * Ring.inverse f₁) • deRhamWedge K R 2 5 β
      (-exteriorPower.ιMulti R 5
        ![KaehlerDifferential.D K R ti,
          KaehlerDifferential.D K R (y 0 * ti),
          KaehlerDifferential.D K R (y 1 * ti),
          KaehlerDifferential.D K R (y 2 * ti),
          KaehlerDifferential.D K R (y 3 * ti)]) =
    (p₀ * Ring.inverse f₀) • deRhamWedge K R 2 5 β
      (exteriorPower.ιMulti R 5
        ![KaehlerDifferential.D K R t,
          KaehlerDifferential.D K R (y 0),
          KaehlerDifferential.D K R (y 1),
          KaehlerDifferential.D K R (y 2),
          KaehlerDifferential.D K R (y 3)]) := by
  rw [reciprocal_oriented_volume t ti hti y, map_smul]
  exact homogeneous_fraction_weight_cancellation (M := deRhamModule K R (2 + 5))
    p₀ p₁ f₀ f₁ ti n hf₀ hf₁ hp hf _

/-! ### Compact polymorphic helpers -/

private theorem succAbove_one_succ (k : Fin 4) :
    (1 : Fin 6).succAbove k.succ = (0 : Fin 6).succAbove k.succ := by
  fin_cases k <;> rfl

private theorem succAbove_zero_succ (k : Fin 4) :
    Fin.natAdd 2 k = (0 : Fin 6).succAbove k.succ := by
  fin_cases k <;> rfl

private theorem vec5_eq {α : Type*} (f : Fin 5 → α) :
    f = ![f 0, f 1, f 2, f 3, f 4] := by
  funext i; fin_cases i <;> rfl

private theorem vec5_congr {α : Type*} {a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : α}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    ![a₀, a₁, a₂, a₃, a₄] = ![a₀, b₁, b₂, b₃, b₄] := by
  subst h₁ h₂ h₃ h₄; rfl

private theorem neg_one_pow_zero_zsmul {M : Type*} [AddCommGroup M] (x : M) :
    (-1 : ℤ) ^ 0 • x = x := one_zsmul x

private theorem neg_one_pow_one_zsmul {M : Type*} [AddCommGroup M] (x : M) :
    (-1 : ℤ) ^ 1 • x = -x := by
  rw [pow_one, neg_smul, one_zsmul]

private theorem homogeneous_ringHom_transition
    {L R : Type*} [CommRing L] [CommRing R]
    (f g : S₆ L →+* R) (t : R)
    (hC : ∀ c, f (MvPolynomial.C c) = g (MvPolynomial.C c))
    (hX : ∀ i, f (MvPolynomial.X i) = t * g (MvPolynomial.X i))
    (P : S₆ L) (n : ℕ) (hP : P.IsHomogeneous n) : f P = t ^ n * g P := by
  let c : L →+* R := g.comp MvPolynomial.C
  have hf : f = MvPolynomial.eval₂Hom c (fun i ↦ t * g (MvPolynomial.X i)) := by
    ext a
    · exact (hC a).trans (MvPolynomial.eval₂Hom_C c (fun i ↦ t * g (MvPolynomial.X i)) a).symm
    · exact (hX a).trans (MvPolynomial.eval₂Hom_X' c (fun i ↦ t * g (MvPolynomial.X i)) a).symm
  have hg : g = MvPolynomial.eval₂Hom c (fun i ↦ g (MvPolynomial.X i)) := by
    ext a
    · exact (MvPolynomial.eval₂Hom_C c (fun i ↦ g (MvPolynomial.X i)) a).symm
    · exact (MvPolynomial.eval₂Hom_X' c (fun i ↦ g (MvPolynomial.X i)) a).symm
  calc
    f P = MvPolynomial.eval₂ c (fun i ↦ t * g (MvPolynomial.X i)) P :=
      congrArg (fun f : S₆ L →+* R ↦ f P) hf
    _ = t ^ n * MvPolynomial.eval₂ c (fun i ↦ g (MvPolynomial.X i)) P := by
      rw [MvPolynomial.eval₂_eq_eval_map, MvPolynomial.eval₂_eq_eval_map]
      exact (hP.map c).eval_smul t (fun i ↦ g (MvPolynomial.X i))
    _ = t ^ n * g P := congrArg (t ^ n * ·)
      (congrArg (fun f : S₆ L →+* R ↦ f P) hg.symm)

private theorem dehomogPoly_one_X_zero {L : Type} [Field L] :
    dehomogPoly L 5 1 (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simpa using dehomogPoly_X_succAbove L 5 (1 : Fin 6) (0 : Fin 5)

private theorem dehomogPoly_zero_X_one {L : Type} [Field L] :
    dehomogPoly L 5 0 (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  simpa using dehomogPoly_X_succAbove L 5 (0 : Fin 6) (0 : Fin 5)

private theorem chartFraction_zero_eq_one_gen
    {K L R : Type} [CommRing K] [Field L] [CommRing R] [Algebra K L] [Algebra K R]
    (φ₀ φ₁ : MvPolynomial (Fin 5) L →ₐ[K] R)
    (hC_eq : ∀ c : L, φ₁ (MvPolynomial.C c) = φ₀ (MvPolynomial.C c))
    (hti : φ₁ (MvPolynomial.X 0) * φ₀ (MvPolynomial.X 0) = 1)
    (hy : ∀ k : Fin 4, φ₁ (MvPolynomial.X k.succ) = φ₀ (MvPolynomial.X k.succ) * φ₁ (MvPolynomial.X 0))
    (F P : S₆ L) (n : ℕ) (hP : P.IsHomogeneous n) (hF : F.IsHomogeneous (n + 6))
    (hf₁ : IsUnit (φ₁ (dehomogPoly L 5 1 F)))
    (β : deRhamModule K L 2) :
    (φ₀ (dehomogPoly L 5 0 P) * Ring.inverse (φ₀ (dehomogPoly L 5 0 F))) •
      deRhamWedge K R 2 5
        (deRhamMap (φ₀.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
        ((-1 : ℤ) ^ 0 • exteriorPower.ιMulti R 5
          (fun i ↦ KaehlerDifferential.D K R (φ₀ (MvPolynomial.X i)))) =
    (φ₁ (dehomogPoly L 5 1 P) * Ring.inverse (φ₁ (dehomogPoly L 5 1 F))) •
      deRhamWedge K R 2 5
        (deRhamMap (φ₁.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
        ((-1 : ℤ) ^ 1 • exteriorPower.ιMulti R 5
          (fun i ↦ KaehlerDifferential.D K R (φ₁ (MvPolynomial.X i)))) := by
  let t := φ₀ (MvPolynomial.X 0)
  let ti := φ₁ (MvPolynomial.X 0)
  let y : Fin 4 → R := fun k ↦ φ₀ (MvPolynomial.X k.succ)
  have hc : φ₁.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl } =
      φ₀.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl } :=
    AlgHom.ext hC_eq
  let f := φ₁.toRingHom.comp (dehomogPoly L 5 1).toRingHom
  let g := φ₀.toRingHom.comp (dehomogPoly L 5 0).toRingHom
  have hC (c : L) : f (MvPolynomial.C c) = g (MvPolynomial.C c) := by
    change φ₁ (MvPolynomial.aeval _ (MvPolynomial.C c)) = φ₀ (MvPolynomial.aeval _ (MvPolynomial.C c))
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact hC_eq c
  have hX (i : Fin 6) : f (MvPolynomial.X i) = ti * g (MvPolynomial.X i) := by
    refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun k ↦ ?_) i') i
    · change φ₁ (dehomogPoly L 5 1 (MvPolynomial.X 0)) =
        ti * φ₀ (dehomogPoly L 5 0 (MvPolynomial.X 0))
      rw [dehomogPoly_one_X_zero, dehomogPoly_X_self, map_one, mul_one]
    · change φ₁ (dehomogPoly L 5 1 (MvPolynomial.X 1)) =
        ti * φ₀ (dehomogPoly L 5 0 (MvPolynomial.X 1))
      rw [dehomogPoly_X_self, map_one, dehomogPoly_zero_X_one]
      exact hti.symm
    · have h0 : (0 : Fin 6).succAbove k.succ = k.succ.succ := rfl
      have h1 : (1 : Fin 6).succAbove k.succ = k.succ.succ := (succAbove_one_succ k).trans h0
      have hX1 : dehomogPoly L 5 1 (MvPolynomial.X k.succ.succ) = MvPolynomial.X k.succ :=
        h1 ▸ dehomogPoly_X_succAbove L 5 1 k.succ
      have hX0 : dehomogPoly L 5 0 (MvPolynomial.X k.succ.succ) = MvPolynomial.X k.succ :=
        h0 ▸ dehomogPoly_X_succAbove L 5 0 k.succ
      change φ₁ (dehomogPoly L 5 1 (MvPolynomial.X k.succ.succ)) =
        ti * φ₀ (dehomogPoly L 5 0 (MvPolynomial.X k.succ.succ))
      rw [hX1, hX0]
      exact (hy k).trans (mul_comm _ _)
  have hp := homogeneous_ringHom_transition f g ti hC hX P n hP
  have hf := homogeneous_ringHom_transition f g ti hC hX F (n + 6) hF
  have hf₀ : IsUnit (g F) := isUnit_of_mul_isUnit_right (hf ▸ hf₁)
  have hv₀ : (-1 : ℤ) ^ 0 • exteriorPower.ιMulti R 5
        (fun i ↦ KaehlerDifferential.D K R (φ₀ (MvPolynomial.X i))) =
      exteriorPower.ιMulti R 5
        ![KaehlerDifferential.D K R t,
          KaehlerDifferential.D K R (y 0), KaehlerDifferential.D K R (y 1),
          KaehlerDifferential.D K R (y 2), KaehlerDifferential.D K R (y 3)] :=
    (neg_one_pow_zero_zsmul _).trans (congrArg (exteriorPower.ιMulti R 5) (vec5_eq _))
  have hv₁ : (-1 : ℤ) ^ 1 • exteriorPower.ιMulti R 5
        (fun i ↦ KaehlerDifferential.D K R (φ₁ (MvPolynomial.X i))) =
      -exteriorPower.ιMulti R 5
        ![KaehlerDifferential.D K R ti,
          KaehlerDifferential.D K R (y 0 * ti), KaehlerDifferential.D K R (y 1 * ti),
          KaehlerDifferential.D K R (y 2 * ti), KaehlerDifferential.D K R (y 3 * ti)] :=
    (neg_one_pow_one_zsmul _).trans
      (congrArg (fun v ↦ -exteriorPower.ιMulti R 5 v)
        ((vec5_eq _).trans (vec5_congr
          (congrArg (KaehlerDifferential.D K R) (hy 0))
          (congrArg (KaehlerDifferential.D K R) (hy 1))
          (congrArg (KaehlerDifferential.D K R) (hy 2))
          (congrArg (KaehlerDifferential.D K R) (hy 3)))))
  have hL : (g P * Ring.inverse (g F)) • deRhamWedge K R 2 5
        (deRhamMap (φ₀.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
        ((-1 : ℤ) ^ 0 • exteriorPower.ιMulti R 5
          (fun i ↦ KaehlerDifferential.D K R (φ₀ (MvPolynomial.X i)))) =
      (g P * Ring.inverse (g F)) • deRhamWedge K R 2 5
        (deRhamMap (φ₀.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
        (exteriorPower.ιMulti R 5
          ![KaehlerDifferential.D K R t,
            KaehlerDifferential.D K R (y 0), KaehlerDifferential.D K R (y 1),
            KaehlerDifferential.D K R (y 2), KaehlerDifferential.D K R (y 3)]) :=
    congrArg (fun v ↦ (g P * Ring.inverse (g F)) • deRhamWedge K R 2 5 _ v) hv₀
  have hR : (f P * Ring.inverse (f F)) • deRhamWedge K R 2 5
        (deRhamMap (φ₁.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
        ((-1 : ℤ) ^ 1 • exteriorPower.ιMulti R 5
          (fun i ↦ KaehlerDifferential.D K R (φ₁ (MvPolynomial.X i)))) =
      (f P * Ring.inverse (f F)) • deRhamWedge K R 2 5
        (deRhamMap (φ₀.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
        (-exteriorPower.ιMulti R 5
          ![KaehlerDifferential.D K R ti,
            KaehlerDifferential.D K R (y 0 * ti), KaehlerDifferential.D K R (y 1 * ti),
            KaehlerDifferential.D K R (y 2 * ti), KaehlerDifferential.D K R (y 3 * ti)]) :=
    congrArg₂ (fun a b ↦ (f P * Ring.inverse (f F)) • deRhamWedge K R 2 5 a b)
      (congrArg (fun ψ ↦ deRhamMap ψ 2 β) hc) hv₁
  exact hL.trans ((reciprocal_oriented_fraction t ti hti y (g P) (f P) (g F) (f F) n hf₀ hf₁ hp hf _).symm.trans hR.symm)

private theorem chartFraction_map_gen
    {K L R S : Type} [CommRing K] [Field L] [CommRing R] [CommRing S]
    [Algebra K L] [Algebra K R] [Algebra K S]
    (ρ : R →ₐ[K] S) (φ : MvPolynomial (Fin 5) L →ₐ[K] R) (ψ : MvPolynomial (Fin 5) L →ₐ[K] S)
    (he : ρ.comp φ = ψ) (j : Fin 6) (F P : S₆ L) (β : deRhamModule K L 2)
    (hF : IsUnit (φ (dehomogPoly L 5 j F))) :
    deRhamMap ρ 7
      ((φ (dehomogPoly L 5 j P) * Ring.inverse (φ (dehomogPoly L 5 j F))) •
        deRhamWedge K R 2 5
          (deRhamMap (φ.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
          ((-1 : ℤ) ^ j.val • exteriorPower.ιMulti R 5
            (fun i ↦ KaehlerDifferential.D K R (φ (MvPolynomial.X i))))) =
    (ψ (dehomogPoly L 5 j P) * Ring.inverse (ψ (dehomogPoly L 5 j F))) •
      deRhamWedge K S 2 5
        (deRhamMap (ψ.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
        ((-1 : ℤ) ^ j.val • exteriorPower.ιMulti S 5
          (fun i ↦ KaehlerDifferential.D K S (ψ (MvPolynomial.X i)))) := by
  let c : L →ₐ[K] MvPolynomial (Fin 5) L := { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }
  have hsc : ρ (φ (dehomogPoly L 5 j P) * Ring.inverse (φ (dehomogPoly L 5 j F))) =
      ψ (dehomogPoly L 5 j P) * Ring.inverse (ψ (dehomogPoly L 5 j F)) := by
    rw [map_mul, hF.map_ringInverse ρ, ← AlgHom.comp_apply, ← AlgHom.comp_apply, he]
  have hβ : deRhamMap ρ 2 (deRhamMap (φ.comp c) 2 β) = deRhamMap (ψ.comp c) 2 β :=
    (LinearMap.congr_fun (deRhamMap_comp ρ (φ.comp c) 2) β).symm.trans
      (congrArg (fun f ↦ deRhamMap f 2 β) ((AlgHom.comp_assoc ρ φ c).symm.trans (congrArg (·.comp c) he)))
  have hv : deRhamMap ρ 5 ((-1 : ℤ) ^ j.val • exteriorPower.ιMulti R 5
        (fun i ↦ KaehlerDifferential.D K R (φ (MvPolynomial.X i)))) =
      (-1 : ℤ) ^ j.val • exteriorPower.ιMulti S 5
        (fun i ↦ KaehlerDifferential.D K S (ψ (MvPolynomial.X i))) := by
    refine (map_zsmul (deRhamMap ρ 5) _ _).trans (congrArg ((-1 : ℤ) ^ j.val • ·) ?_)
    rw [deRhamMap_ιMulti]
    exact congrArg (exteriorPower.ιMulti S 5) (funext fun i ↦
      (kaehlerMap_D ρ _).trans (congrArg (KaehlerDifferential.D K S) (AlgHom.congr_fun he (MvPolynomial.X i))))
  exact (deRhamMap_smul ρ 7 _ _).trans
    (congrArg₂ (· • ·) hsc ((deRhamMap_wedge ρ 2 5 _ _).trans
      (congrArg₂ (fun a b ↦ deRhamWedge K S 2 5 a b) hβ hv)))

private theorem sub_four_eq_zero_of_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {x₁ x₂ x₃ x₄ : M} {a b c d : R} {ω : M}
    (h₁ : x₁ = a • ω) (h₂ : x₂ = b • ω) (h₃ : x₃ = c • ω) (h₄ : x₄ = d • ω)
    (hs : a = b + c + d) :
    x₁ - x₂ - x₃ - x₄ = 0 := by
  subst h₁ h₂ h₃ h₄
  rw [hs, add_smul, add_smul]
  abel

private theorem deRhamWedge_smul_pair
    {K A B R : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing R]
    [Algebra K A] [Algebra K B] [Algebra K R]
    (fL : A →ₐ[K] R) (fR : B →ₐ[K] R) (p q : ℕ)
    (a : A) (b : B) (x : deRhamModule K A p) (y : deRhamModule K B q) :
    (fL a * fR b) • deRhamWedge K R p q (deRhamMap fL p x) (deRhamMap fR q y) =
      deRhamWedge K R p q (deRhamMap fL p (a • x)) (deRhamMap fR q (b • y)) :=
  ((smul_smul (fL a) (fR b) _).symm.trans
    ((congrArg (fL a • ·) (map_smul (deRhamWedge K R p q (deRhamMap fL p x)) (fR b) _).symm).trans
      (LinearMap.map_smul₂ (deRhamWedge K R p q) (fL a) _ _).symm)).trans
    (congrArg₂ (fun u v ↦ deRhamWedge K R p q u v)
      (deRhamMap_smul fL p a x).symm (deRhamMap_smul fR q b y).symm)

private theorem scalar_cancel_ring {R : Type*} [CommRing R]
    (p o x z g y q c0 c1 : R)
    (h : x * z * g * (p * o) =
      q * x * z * y * (p * o) + c0 * z * g * y * (p * o) + c1 * x * g * y * (p * o)) :
    p * (o * (g * (z * x))) =
      p * q * (o * (y * (z * x))) + p * c0 * (o * (y * (g * z))) + p * c1 * (o * (y * (g * x))) := by
  have hl : p * (o * (g * (z * x))) = x * z * g * (p * o) := by ac_rfl
  have hr1 : p * q * (o * (y * (z * x))) = q * x * z * y * (p * o) := by ac_rfl
  have hr2 : p * c0 * (o * (y * (g * z))) = c0 * z * g * y * (p * o) := by ac_rfl
  have hr3 : p * c1 * (o * (y * (g * x))) = c1 * x * g * y * (p * o) := by ac_rfl
  rw [hl, hr1, hr2, hr3]
  exact h

private theorem appLE_comp_structure_hom
    {L : Type} [CommRing L] {X Y : Scheme.{0}}
    (f : X ⟶ Y) (sY : Y ⟶ Spec (CommRingCat.of L)) (sX : X ⟶ Spec (CommRingCat.of L))
    (hf : f ≫ sY = sX) {U : Y.Opens} {V : X.Opens} (hpre : V ≤ f ⁻¹ᵁ U) (c : L) :
    (f.appLE U V hpre).hom
      ((sY.appLE ⊤ U (le_preimage_top sY U)).hom ((Scheme.ΓSpecIso (CommRingCat.of L)).inv c)) =
      algebraMap L (Sec sX V) c := by
  change ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ sY.appLE ⊤ U (le_preimage_top sY U) ≫
    f.appLE U V hpre).hom c = _
  rw [Scheme.Hom.appLE_comp_appLE, hf]
  rfl

private theorem appLE_res_natural
    {K L : Type} [CommRing K] [CommRing L] {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (f : X ⟶ Y) {U U' : Y.Opens} {V : X.Opens}
    (hU : U' ≤ U) (hpre : V ≤ f ⁻¹ᵁ U)
    (hle : (TopologicalSpace.Opens.map f.base).obj U' ≤ V) (x : Sec sY U) :
    (f.app U').hom (secRes sY hU x) =
      secRes sX hle ((f.appLE U V hpre).hom x) := by
  have hn : Y.presheaf.map (homOfLE hU).op ≫ f.app U' =
      f.appLE U V hpre ≫ X.presheaf.map (homOfLE hle).op := by
    rw [← Scheme.Hom.appLE_eq_app, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  exact congrArg (fun ψ ↦ ψ.hom x) hn

private theorem trans_symm_congr_apply_left
    {K A B A' B' R R' : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [CommRing R] [CommRing R'] [Algebra K A] [Algebra K B] [Algebra K A'] [Algebra K B']
    [Algebra K R] [Algebra K R']
    (e₁ : R ≃ₐ[K] R') (e₂ : A ⊗[K] B ≃ₐ[K] R') (eA : A ≃ₐ[K] A') (eB : B ≃ₐ[K] B')
    (x : R) (a : A) (hx : e₁ x = e₂ (a ⊗ₜ[K] 1)) :
    (e₁.trans (e₂.symm.trans (Algebra.TensorProduct.congr eA eB))) x = eA a ⊗ₜ[K] 1 := by
  have h1 : e₂.symm (e₁ x) = a ⊗ₜ[K] 1 :=
    (congrArg e₂.symm hx).trans (e₂.symm_apply_apply _)
  exact (congrArg (Algebra.TensorProduct.congr eA eB) h1).trans
    ((Algebra.TensorProduct.map_tmul _ _ a 1).trans (congrArg (eA a ⊗ₜ[K] ·) (map_one eB)))

private theorem trans_symm_congr_apply_right
    {K A B A' B' R R' : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [CommRing R] [CommRing R'] [Algebra K A] [Algebra K B] [Algebra K A'] [Algebra K B']
    [Algebra K R] [Algebra K R']
    (e₁ : R ≃ₐ[K] R') (e₂ : A ⊗[K] B ≃ₐ[K] R') (eA : A ≃ₐ[K] A') (eB : B ≃ₐ[K] B')
    (x : R) (b : B) (hx : e₁ x = e₂ (1 ⊗ₜ[K] b)) :
    (e₁.trans (e₂.symm.trans (Algebra.TensorProduct.congr eA eB))) x = 1 ⊗ₜ[K] eB b := by
  have h1 : e₂.symm (e₁ x) = 1 ⊗ₜ[K] b :=
    (congrArg e₂.symm hx).trans (e₂.symm_apply_apply _)
  exact (congrArg (Algebra.TensorProduct.congr eA eB) h1).trans
    ((Algebra.TensorProduct.map_tmul _ _ 1 b).trans (congrArg (· ⊗ₜ[K] eB b) (map_one eA)))

private theorem linearMap_zsmul_cancel
    {K M N P : Type*} [Ring K] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module K M] [Module K N] [Module K P]
    (f : M →ₗ[K] N) (g : N →ₗ[K] P) (s : ℤ) (hs : s * s = 1) (x : M) :
    g (s • f (s • x)) = g (f x) := by
  rw [map_zsmul, map_zsmul, map_zsmul, smul_smul, hs, one_smul]

/-! ### Positive reciprocal-chart agreement -/

private def pairRatio (a b : Fin 6) :
    ProjSecAway (projZeroEquiv GenericField 5)
      (MvPolynomial.X 0 * MvPolynomial.X 1) :=
  ProjSecAway.mk (projZeroEquiv GenericField 5)
    (SetLike.mul_mem_graded (mem_ProjGrad_X GenericField 5 0)
      (mem_ProjGrad_X GenericField 5 1)) 1
    (MvPolynomial.X a * MvPolynomial.X b)
    (SetLike.mul_mem_graded (mem_ProjGrad_X GenericField 5 a)
      (mem_ProjGrad_X GenericField 5 b))

private theorem pairRatio_mul (a : Fin 6) :
    pairRatio a 1 * pairRatio 0 0 = pairRatio a 0 := by
  apply HomogeneousLocalization.val_injective
  change (pairRatio a 1).val * (pairRatio 0 0).val = (pairRatio a 0).val
  simp only [pairRatio, ProjSecAway.mk,
    HomogeneousLocalization.Away.val_mk, Localization.mk_mul, pow_one]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  ring

private theorem pairRatio_one : pairRatio 0 1 = 1 := by
  apply HomogeneousLocalization.val_injective
  change (pairRatio 0 1).val =
    (ProjSecAway.valHom (projZeroEquiv GenericField 5) _) 1
  rw [map_one]
  simp only [pairRatio, ProjSecAway.mk, HomogeneousLocalization.Away.val_mk, pow_one]
  exact Localization.mk_self (S := Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : S₆ GenericField))
    ⟨MvPolynomial.X 0 * MvPolynomial.X 1, ⟨1, pow_one _⟩⟩

private theorem pairRatio_comm (a b : Fin 6) : pairRatio a b = pairRatio b a := by
  apply HomogeneousLocalization.val_injective
  simp only [pairRatio, ProjSecAway.mk, HomogeneousLocalization.Away.val_mk]
  congr 1
  exact mul_comm _ _

private theorem pairRatio_inverse : pairRatio 0 0 * pairRatio 1 1 = 1 :=
  (mul_comm (pairRatio 0 0) (pairRatio 1 1)).trans
    ((pairRatio_mul 1).trans ((pairRatio_comm 1 0).trans pairRatio_one))

private def pairOpen : (ProjSpace GenericField 5).Opens :=
  Proj.basicOpen (ProjGrad GenericField 5) (MvPolynomial.X 0 * MvPolynomial.X 1)

private theorem pairOpen_eq :
    pairOpen = projOpen GenericField 5 0 ⊓ projOpen GenericField 5 1 :=
  Proj.basicOpen_mul _ _ _

private def pairSectionEquiv :
    ProjSecAway (projZeroEquiv GenericField 5) (MvPolynomial.X 0 * MvPolynomial.X 1)
      ≃ₐ[GenericField] Sec sP5 pairOpen :=
  projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
    (SetLike.mul_mem_graded (mem_ProjGrad_X GenericField 5 0)
      (mem_ProjGrad_X GenericField 5 1)) (by decide : 0 < 2)

private theorem product_le_pairOpen (U : ambientP5L.Opens)
    (hU : U ≤ projectiveProductCover.open_ (0 : Fin 6) ⊓ projectiveProductCover.open_ (1 : Fin 6)) :
    U ≤ projectivePr5 ⁻¹ᵁ pairOpen := by
  rw [pairOpen_eq, Scheme.Hom.preimage_inf]
  exact hU

private theorem productChartPolynomialOn_X_pair
    (U : ambientP5L.Opens)
    (hU : U ≤ projectiveProductCover.open_ (0 : Fin 6) ⊓ projectiveProductCover.open_ (1 : Fin 6))
    (j l : Fin 6) (hf : (MvPolynomial.X 0 * MvPolynomial.X 1 : S₆ GenericField) =
      MvPolynomial.X j * MvPolynomial.X l)
    (hV : pairOpen ≤ projOpen GenericField 5 j)
    (hUj : U ≤ projectiveProductCover.open_ j) (i : Fin 5) :
    productChartPolynomialOn j U hUj (MvPolynomial.X i) =
      secPullback projectiveProductData.h₂ (product_le_pairOpen U hU)
        (pairSectionEquiv (pairRatio (j.succAbove i) l)) := by
  change secRes sAmbientP5L hUj (productChartPolynomialEquiv j (MvPolynomial.X i)) = _
  rw [productChartPolynomialEquiv_X]
  have hn := AlgHom.congr_fun (secRes_comp_secPullback projectiveProductData.h₂
    hV hUj (product_le_pairOpen U hU) le_rfl)
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
        (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i)))
  change _ = secPullback projectiveProductData.h₂ (product_le_pairOpen U hU)
    (secRes sP5 hV _) at hn
  erw [projChartCoordinate_res_pair j l i _ hf hV] at hn
  exact hn

private theorem productChartPolynomialOn_C (j : Fin 6) (U : ambientP5L.Opens)
    (hU : U ≤ projectiveProductCover.open_ j) (c : PfaffianField) :
    productChartPolynomialOn j U hU (MvPolynomial.C c) =
      secPullback projectiveProductData.h₁ (le_preimage_top _ _)
        (coefficientSectionsEquiv.symm c) := by
  change secRes sAmbientP5L hU (productChartPolynomialEquiv j (MvPolynomial.C c)) = _
  rw [productChartPolynomialEquiv_C]
  exact AlgHom.congr_fun (secRes_comp_secPullback projectiveProductData.h₁
    le_rfl hU (le_preimage_top _ _) (le_preimage_top _ _)) _

private theorem productChart_coordinates (U : ambientP5L.Opens)
    (hU : U ≤ projectiveProductCover.open_ (0 : Fin 6) ⊓ projectiveProductCover.open_ (1 : Fin 6)) :
    let φ₀ := productChartPolynomialOn 0 U (hU.trans inf_le_left)
    let φ₁ := productChartPolynomialOn 1 U (hU.trans inf_le_right)
    φ₁ (MvPolynomial.X 0) * φ₀ (MvPolynomial.X 0) = 1 ∧
      ∀ k : Fin 4, φ₁ (MvPolynomial.X k.succ) =
        φ₀ (MvPolynomial.X k.succ) * φ₁ (MvPolynomial.X 0) := by
  let ψ := (secPullback projectiveProductData.h₂ (product_le_pairOpen U hU)).comp
    pairSectionEquiv.toAlgHom
  have h₀ (i : Fin 5) := productChartPolynomialOn_X_pair U hU 0 1 rfl
    (pairOpen_eq.le.trans inf_le_left) (hU.trans inf_le_left) i
  have h₁ (i : Fin 5) := productChartPolynomialOn_X_pair U hU 1 0 (mul_comm _ _)
    (pairOpen_eq.le.trans inf_le_right) (hU.trans inf_le_right) i
  constructor
  · rw [h₁, h₀]
    exact (map_mul ψ (pairRatio 0 0) (pairRatio 1 1)).symm.trans
      ((congrArg ψ pairRatio_inverse).trans (map_one ψ))
  · intro k
    rw [h₁, h₀, h₁]
    change ψ (pairRatio ((1 : Fin 6).succAbove k.succ) 0) =
      ψ (pairRatio ((0 : Fin 6).succAbove k.succ) 1) * ψ (pairRatio 0 0)
    rw [succAbove_one_succ k, ← map_mul, pairRatio_mul]

/-- Positive agreement, with the Euler orientation already included on chart one. -/
theorem productChartFractionOn_zero_eq_one
    (U : ambientP5L.Opens)
    (hU : U ≤ projectiveProductCover.open_ (0 : Fin 6) ⊓ projectiveProductCover.open_ (1 : Fin 6))
    (F P : S₆ PfaffianField) (n : ℕ)
    (hP : P.IsHomogeneous n) (hF : F.IsHomogeneous (n + 6))
    (hf₁ : IsUnit (productChartPolynomialOn 1 U (hU.trans inf_le_right)
      (dehomogPoly PfaffianField 5 1 F)))
    (β : deRhamModule GenericField PfaffianField 2) :
    productChartFractionOn 0 U (hU.trans inf_le_left) F P β =
      productChartFractionOn 1 U (hU.trans inf_le_right) F P β := by
  obtain ⟨hti, hy⟩ := productChart_coordinates U hU
  exact chartFraction_zero_eq_one_gen
    (productChartPolynomialOn 0 U (hU.trans inf_le_left))
    (productChartPolynomialOn 1 U (hU.trans inf_le_right))
    (fun c ↦ (productChartPolynomialOn_C 1 U _ c).trans (productChartPolynomialOn_C 0 U _ c).symm)
    hti hy F P n hP hF hf₁ β

/-! ### Invertibility of homogeneous denominators on chart subopens -/

private theorem affineChart_symm_pullback
    {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of K))
    (g : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion g]
    (hg : g ≫ s = QcrCurveSmooth.affineStructure K A) (U : X.Opens)
    (hU : g.opensRange = U) (hpre : ⊤ ≤ g ⁻¹ᵁ U) (c : A) :
    (g.appLE U ⊤ hpre).hom ((QcrCurveSmooth.secEquivOfAffineChart s g hg U hU).symm c) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv c := by
  subst U
  apply (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.injective
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom _ =
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv c)
  rw [CommRingCat.hom_inv_apply]
  exact (QcrCurveSmooth.secEquivOfAffineChart s g hg g.opensRange rfl).apply_symm_apply c

private theorem coefficientSectionsEquiv_symm (c : PfaffianField) :
    coefficientSectionsEquiv.symm c = (Scheme.ΓSpecIso (CommRingCat.of PfaffianField)).inv c := by
  have h := affineChart_symm_pullback sP (𝟙 QcrGysinClass.P) (Category.id_comp sP) ⊤
    (by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩) (le_preimage_top _ _) c
  change ((𝟙 QcrGysinClass.P : QcrGysinClass.P ⟶ QcrGysinClass.P).appLE ⊤ ⊤
    (le_preimage_top _ _)).hom (coefficientSectionsEquiv.symm c) = _ at h
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app] at h
  erw [QcrGysinClass.P.presheaf.map_id] at h
  exact h

private def fieldChartEquiv (j : Fin 6) :
    MvPolynomial (Fin 5) PfaffianField ≃ₐ[PfaffianField]
      Sec (sProjSpace PfaffianField 5) (projOpen PfaffianField 5 j) :=
  (projAwayEquivPoly PfaffianField 5 j).symm.trans
    (projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
      (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one)

private theorem fieldToAmbient_chart_C (j : Fin 6) (c : PfaffianField) :
    (fieldToAmbient.appLE (projectiveProductCover.open_ j) (projOpen PfaffianField 5 j)
      (fieldToAmbient_preimage_productChart j).ge).hom
        (productChartPolynomialEquiv j (MvPolynomial.C c)) =
      fieldChartEquiv j (MvPolynomial.C c) :=
  (congrArg _ ((productChartPolynomialEquiv_C j c).trans
      (congrArg (secPullback projectiveProductData.h₁ (le_preimage_top _ _))
        (coefficientSectionsEquiv_symm c)))).trans
    ((appLE_comp_structure_hom fieldToAmbient projectivePrP (sProjSpace PfaffianField 5)
      fieldToAmbient_projectivePrP (fieldToAmbient_preimage_productChart j).ge c).trans
      ((fieldChartEquiv j).commutes c).symm)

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

private def awayCast {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {f g : A} (h : f = g) :
    HomogeneousLocalization.Away 𝒜 f ≃+* HomogeneousLocalization.Away 𝒜 g := by
  subst g
  exact RingEquiv.refl _

private theorem awaySection_map_of_eq
    {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {d : ℕ} {f : A} {g : B} (hf : f ∈ 𝒜 d) (hfg : φ f = g)
    (hle : Proj.basicOpen ℬ g ≤ Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen 𝒜 f)
    (z : HomogeneousLocalization.Away 𝒜 f) :
    (Proj.map φ hφ).appLE (Proj.basicOpen 𝒜 f) (Proj.basicOpen ℬ g) hle
      (Proj.awayToSection 𝒜 f z) =
      Proj.awayToSection ℬ g (awayCast hfg (HomogeneousLocalization.Away.map φ f z)) := by
  subst g
  exact congrArg (fun ψ ↦ ψ.hom z) (Proj.awayToSection_comp_appLE φ hφ hf)

private theorem appLE_of_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (hfg : f = g)
    {U : Y.Opens} {V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) (a : Γ(Y, U)) :
    (f.appLE U V hf).hom a = (g.appLE U V hg).hom a := by
  subst g
  rfl

private theorem fieldToAmbient_chart_X (j : Fin 6) (i : Fin 5) :
    (fieldToAmbient.appLE (projectiveProductCover.open_ j) (projOpen PfaffianField 5 j)
      (fieldToAmbient_preimage_productChart j).ge).hom
        (productChartPolynomialEquiv j (MvPolynomial.X i)) =
      fieldChartEquiv j (MvPolynomial.X i) := by
  rw [productChartPolynomialEquiv_X]
  change (projectivePr5.appLE (projOpen GenericField 5 j) (projectiveProductCover.open_ j) le_rfl ≫
    fieldToAmbient.appLE (projectiveProductCover.open_ j) (projOpen PfaffianField 5 j)
      (fieldToAmbient_preimage_productChart j).ge).hom _ = _
  erw [Scheme.Hom.appLE_comp_appLE]
  refine (appLE_of_eq fieldToAmbient_projectivePr5 _
    (fieldToGeneric_preimage_projOpen j).ge _).trans ?_
  have hle : Proj.basicOpen (ProjGrad PfaffianField 5) (MvPolynomial.X j) ≤
      Proj.map coefficientGraded coefficientGraded_irrelevant ⁻¹ᵁ
        Proj.basicOpen (ProjGrad GenericField 5) (MvPolynomial.X j) := by
    change Proj.basicOpen (ProjGrad PfaffianField 5) (MvPolynomial.X j) ≤
      Proj.basicOpen (ProjGrad PfaffianField 5) (MvPolynomial.map genericToPfaffian (MvPolynomial.X j))
    rw [MvPolynomial.map_X]
  have hm := awaySection_map_of_eq (𝒜 := ProjGrad GenericField 5)
    (ℬ := ProjGrad PfaffianField 5) coefficientGraded coefficientGraded_irrelevant
    (d := 1) (f := MvPolynomial.X j) (g := MvPolynomial.X j)
    (mem_ProjGrad_X GenericField 5 j) (MvPolynomial.map_X genericToPfaffian j)
    hle ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))
  have hp := RingHom.congr_fun (coefficientAwayMap_polynomial j)
    ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))
  change (projAwayEquivPoly PfaffianField 5 j)
      (coefficientAwayMap j ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) =
    MvPolynomial.map genericToPfaffian
      ((projAwayEquivPoly GenericField 5 j) ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i))) at hp
  rw [AlgEquiv.apply_symm_apply, MvPolynomial.map_X] at hp
  have he : coefficientAwayMap j ((projAwayEquivPoly GenericField 5 j).symm (MvPolynomial.X i)) =
      (projAwayEquivPoly PfaffianField 5 j).symm (MvPolynomial.X i) :=
    (projAwayEquivPoly PfaffianField 5 j).injective
      (hp.trans (AlgEquiv.apply_symm_apply (projAwayEquivPoly PfaffianField 5 j) (MvPolynomial.X i)).symm)
  exact hm.trans (congrArg (projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
    (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one) he)

private theorem fieldToAmbient_chart (j : Fin 6) (P : MvPolynomial (Fin 5) PfaffianField) :
    (fieldToAmbient.appLE (projectiveProductCover.open_ j) (projOpen PfaffianField 5 j)
      (fieldToAmbient_preimage_productChart j).ge).hom (productChartPolynomialEquiv j P) =
      fieldChartEquiv j P := by
  have he :
      (fieldToAmbient.appLE (projectiveProductCover.open_ j) (projOpen PfaffianField 5 j)
        (fieldToAmbient_preimage_productChart j).ge).hom.comp (productChartPolynomialEquiv j).toRingHom =
      (fieldChartEquiv j).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · exact fieldToAmbient_chart_C j
    · exact fieldToAmbient_chart_X j
  exact RingHom.congr_fun he P

private theorem fieldToAmbient_eq_inv : fieldToAmbient = ambientP5LIsoProj.inv :=
  CategoryTheory.Limits.pullback.hom_ext
    (fieldToAmbient_projectivePrP.trans ambientP5LIsoProj_inv_projectivePrP.symm)
    (fieldToAmbient_projectivePr5.trans ambientP5LIsoProj_inv_projectivePr5.symm)

private theorem fieldToAmbient_isIso : IsIso fieldToAmbient := by
  rw [fieldToAmbient_eq_inv]
  infer_instance

attribute [local instance] fieldToAmbient_isIso

private theorem normalized_away_isUnit_gen {L : Type} [Field L]
    (j : Fin 6) (F : MvPolynomial (Fin 6) L) (d : ℕ) (hF : F.IsHomogeneous d) :
    IsUnit (HomogeneousLocalization.awayMap (ProjGrad L 5) hF rfl
      (HomogeneousLocalization.Away.mk (ProjGrad L 5) (mem_ProjGrad_X L 5 j)
        d F (by simpa only [smul_eq_mul, mul_one] using (show F ∈ ProjGrad L 5 d from hF)))) := by
  change F ∈ ProjGrad L 5 d at hF
  let hx := mem_ProjGrad_X L 5 j
  let hf := SetLike.mul_mem_graded hx hF
  let v := HomogeneousLocalization.Away.mk (ProjGrad L 5) hf 1
    (MvPolynomial.X j ^ (d + 1)) (by
      simpa only [smul_eq_mul, one_mul, mul_one, add_comm] using SetLike.pow_mem_graded (d + 1) hx)
  refine isUnit_iff_exists_inv.mpr ⟨v, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  simp only [HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.Away.val_mk, v, Localization.mk_mul, pow_one]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul]
  rw [mul_pow, pow_succ, mul_comm (MvPolynomial.X j ^ d) (F ^ d), mul_assoc, mul_assoc,
    mul_comm F, mul_assoc, mul_assoc]

private theorem field_normalized_isUnit_gen {L : Type} [Field L]
    (j : Fin 6) (F : MvPolynomial (Fin 6) L) (d : ℕ)
    (hF : F.IsHomogeneous d) (U : (ProjSpace L 5).Opens)
    (hUj : U ≤ projOpen L 5 j) (hUF : U ≤ Proj.basicOpen (ProjGrad L 5) F) :
    IsUnit (secRes (sProjSpace L 5) hUj
      ((projBasicOpenSecEquiv (projZeroEquiv L 5) (mem_ProjGrad_X L 5 j) Nat.zero_lt_one)
        ((projAwayEquivPoly L 5 j).symm (dehomogPoly L 5 j F)))) := by
  change F ∈ ProjGrad L 5 d at hF
  let W := Proj.basicOpen (ProjGrad L 5) (MvPolynomial.X j * F)
  have hWj : W ≤ projOpen L 5 j := (Proj.basicOpen_mul _ _ _).le.trans inf_le_left
  have hUW : U ≤ W := (le_inf hUj hUF).trans (Proj.basicOpen_mul _ _ _).ge
  have he : (projAwayEquivPoly L 5 j).symm (dehomogPoly L 5 j F) =
      ProjSecAway.mk (projZeroEquiv L 5) (mem_ProjGrad_X L 5 j)
        d F (by simpa only [smul_eq_mul, mul_one] using hF) := by
    apply (projAwayEquivPoly L 5 j).injective
    rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk]
  have hu : IsUnit (secRes (sProjSpace L 5) hWj
      ((projBasicOpenSecEquiv (projZeroEquiv L 5) (mem_ProjGrad_X L 5 j) Nat.zero_lt_one)
        ((projAwayEquivPoly L 5 j).symm (dehomogPoly L 5 j F)))) := by
    rw [he]
    erw [projBasicOpenSecEquiv_res (projZeroEquiv L 5)
      (mem_ProjGrad_X L 5 j) Nat.zero_lt_one hF rfl hWj]
    exact (normalized_away_isUnit_gen j F d hF).map
      (projBasicOpenSecEquiv (projZeroEquiv L 5)
        (SetLike.mul_mem_graded (mem_ProjGrad_X L 5 j) hF)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 d))).toRingHom
  have hv := hu.map (secRes (sProjSpace L 5) hUW).toRingHom
  change IsUnit ((secRes (sProjSpace L 5) hUW).comp (secRes (sProjSpace L 5) hWj) _) at hv
  rw [secRes_comp] at hv
  exact hv

private theorem fieldToAmbient_chart_res (j : Fin 6) (U : ambientP5L.Opens)
    (hUj : U ≤ projectiveProductCover.open_ j) (P : MvPolynomial (Fin 5) PfaffianField) :
    (fieldToAmbient.app U).hom (productChartPolynomialOn j U hUj P) =
      secRes (sProjSpace PfaffianField 5)
        (((TopologicalSpace.Opens.map fieldToAmbient.base).monotone hUj).trans
          (fieldToAmbient_preimage_productChart j).le) (fieldChartEquiv j P) :=
  (appLE_res_natural (sProjSpace PfaffianField 5) sAmbientP5L fieldToAmbient hUj
    (fieldToAmbient_preimage_productChart j).ge
    (((TopologicalSpace.Opens.map fieldToAmbient.base).monotone hUj).trans
      (fieldToAmbient_preimage_productChart j).le)
    (productChartPolynomialEquiv j P)).trans
      (congrArg (secRes (sProjSpace PfaffianField 5) _) (fieldToAmbient_chart j P))

/-- A homogeneous denominator is invertible on every chart subopen of its
transported projective distinguished open. -/
theorem productChartPolynomialOn_isUnit (j : Fin 6) (U : ambientP5L.Opens)
    (hUj : U ≤ projectiveProductCover.open_ j) (F : S₆ PfaffianField) (d : ℕ)
    (hF : F.IsHomogeneous d) (hUF : U ≤ ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen F) :
    IsUnit (productChartPolynomialOn j U hUj (dehomogPoly PfaffianField 5 j F)) := by
  let e := (asIso (fieldToAmbient.app U)).commRingCatIsoToRingEquiv
  apply (isUnit_map_iff e _).mp
  change IsUnit ((fieldToAmbient.app U).hom
    (productChartPolynomialOn j U hUj (dehomogPoly PfaffianField 5 j F)))
  rw [fieldToAmbient_chart_res]
  apply field_normalized_isUnit_gen j F d hF
  have ht := (TopologicalSpace.Opens.map fieldToAmbient.base).monotone hUF
  have ht' : (TopologicalSpace.Opens.map fieldToAmbient.base).obj U ≤ fieldMonicBasicOpen F := by
    simpa only [← Scheme.Hom.comp_preimage, fieldToAmbient_eq_inv,
      Iso.inv_hom_id, Scheme.Hom.id_preimage] using ht
  exact ht'

/-! ### Closed seven-open replacement bridge -/

attribute [local irreducible] Sec.commRing Sec.algebra

private def sevenGenerators (G : Fin 4 → S₆ PfaffianField) (k : Fin 4) : Fin 7 → S₆ PfaffianField :=
  Fin.lastCases (Y k) (stageGenerators G k.castSucc)

private def sevenDegrees (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) : Fin 7 → ℕ :=
  Fin.lastCases 1 (stageDegrees G hG k.castSucc)

private theorem sevenGenerators_homogeneous (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (k : Fin 4) (i : Fin 7) :
    (sevenGenerators G k i).IsHomogeneous (sevenDegrees G hG k i) := by
  refine Fin.lastCases (MvPolynomial.isHomogeneous_X _ _) (fun l ↦ ?_) i
  simpa only [sevenGenerators, sevenDegrees, Fin.lastCases_castSucc] using
    stageGenerators_homogeneous G hG k.castSucc l

private theorem sevenGenerators_open (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (k : Fin 4) (i : Fin 7) :
    productSevenOpens G hG k i = ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen (sevenGenerators G k i) := by
  refine Fin.lastCases rfl (fun l ↦ ?_) i
  fin_cases l <;> rfl

private theorem sevenGenerators_face_isUnit (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (k : Fin 4) (j : Fin 7) (i : Fin 7) (hi : i ≠ j) :
    IsUnit (productChartPolynomialOn (bridgeFaceChart j)
      (opensInter (productSevenOpens G hG k) (bridgeFace j))
      (productSevenFace_le_selected_chart G hG k j)
      (dehomogPoly PfaffianField 5 (bridgeFaceChart j) (sevenGenerators G k i))) := by
  apply productChartPolynomialOn_isUnit _ _ _ _ (sevenDegrees G hG k i)
    (sevenGenerators_homogeneous G hG k i)
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hi
  exact (opensInter_le (productSevenOpens G hG k) (bridgeFace j) l).trans
    ((congrArg (productSevenOpens G hG k) hl).trans (sevenGenerators_open G hG k i)).le

private def bridgePolynomial (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (j : Fin 7) : S₆ PfaffianField →+*
      Sec sAmbientP5L (opensInter (productSevenOpens G hG k) (bridgeFace j)) :=
  (productChartPolynomialOn (bridgeFaceChart j) _
    (productSevenFace_le_selected_chart G hG k j)).toRingHom.comp
      (dehomogPoly PfaffianField 5 (bridgeFaceChart j)).toRingHom

private theorem bridgePolynomial_generator_isUnit (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (k : Fin 4) (j i : Fin 7) (hi : i ≠ j) :
    IsUnit (bridgePolynomial G hG k j (sevenGenerators G k i)) :=
  sevenGenerators_face_isUnit G hG k j i hi

private theorem sevenGenerators_normal (G : Fin 4 → S₆ PfaffianField) (k l : Fin 4) :
    sevenGenerators G k (Fin.natAdd 2 l).castSucc =
      if l.val < k.val then Y l else G l := by
  fin_cases l <;> rfl

private theorem natAdd_two_castSucc_ne_last (l : Fin 4) :
    (Fin.natAdd 2 l).castSucc ≠ (6 : Fin 7) :=
  Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.add_lt_add_left l.isLt 2))

private theorem zero_ne_swapFace (k : Fin 4) : (0 : Fin 7) ≠ bridgeSwapFace k :=
  Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right 2 k.val)))

private theorem one_ne_swapFace (k : Fin 4) : (1 : Fin 7) ≠ bridgeSwapFace k :=
  Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 k.val)))

private theorem last_ne_swapFace (k : Fin 4) : (6 : Fin 7) ≠ bridgeSwapFace k :=
  (natAdd_two_castSucc_ne_last k).symm

private theorem last_ne_castLE2 (i : Fin 2) : (6 : Fin 7) ≠ i.castLE (by decide : 2 ≤ 7) :=
  Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_trans i.isLt (by decide : 2 < 6)))

private theorem natAdd_two_ne_castLE2 (l : Fin 4) (i : Fin 2) :
    (Fin.natAdd 2 l).castSucc ≠ i.castLE (by decide : 2 ≤ 7) :=
  Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 l.val)))

private theorem bridge_old_denominator_isUnit (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (k : Fin 4) (a b : ℕ) :
    IsUnit (bridgePolynomial G hG k 6 (stageDenominator G hG k.castSucc a b)) := by
  let φ := bridgePolynomial G hG k 6
  have hx : IsUnit (φ (MvPolynomial.X 0)) := bridgePolynomial_generator_isUnit G hG k 6 0 (by decide)
  have hz : IsUnit (φ (MvPolynomial.X 1)) := bridgePolynomial_generator_isUnit G hG k 6 1 (by decide)
  have hn (l : Fin 4) : IsUnit (φ (if l.val < k.val then Y l else G l)) := by
    rw [← sevenGenerators_normal G k l]
    exact bridgePolynomial_generator_isUnit G hG k 6 (Fin.natAdd 2 l).castSucc
      (natAdd_two_castSucc_ne_last l)
  change IsUnit (φ (stageDenominator G hG k.castSucc a b))
  simp only [stageDenominator, map_mul, map_pow, map_prod]
  apply ((hx.pow a).mul (hz.pow b)).mul
  apply Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
  intro l _
  by_cases hl : l.val < k.val
  · simp only [Fin.val_castSucc, hl, ite_true, map_pow]
    exact (show IsUnit (φ (Y l)) from by simpa only [hl, ite_true] using hn l).pow _
  · simpa only [Fin.val_castSucc, hl, ite_false] using hn l

private theorem bridge_new_denominator_isUnit (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (k : Fin 4) (a b : ℕ) :
    IsUnit (bridgePolynomial G hG k (bridgeSwapFace k) (stageDenominator G hG k.succ a b)) := by
  let φ := bridgePolynomial G hG k (bridgeSwapFace k)
  have hx : IsUnit (φ (MvPolynomial.X 0)) :=
    bridgePolynomial_generator_isUnit G hG k _ 0 (zero_ne_swapFace k)
  have hz : IsUnit (φ (MvPolynomial.X 1)) :=
    bridgePolynomial_generator_isUnit G hG k _ 1 (one_ne_swapFace k)
  have hy : IsUnit (φ (Y k)) :=
    bridgePolynomial_generator_isUnit G hG k _ 6 (last_ne_swapFace k)
  change IsUnit (φ (stageDenominator G hG k.succ a b))
  simp only [stageDenominator, map_mul, map_pow, map_prod]
  apply ((hx.pow a).mul (hz.pow b)).mul
  apply Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
  intro l _
  by_cases hl : l = k
  · subst l
    simp only [Fin.val_succ, Nat.lt_succ_self, ite_true, map_pow]
    exact hy.pow _
  · have hi : (Fin.natAdd 2 l).castSucc ≠ bridgeSwapFace k := fun he ↦
      hl (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
    have hu := bridgePolynomial_generator_isUnit G hG k (bridgeSwapFace k) (Fin.natAdd 2 l).castSucc hi
    rw [sevenGenerators_normal] at hu
    by_cases hlt : l.val < k.val
    · have hlt' : l.val < k.succ.val := Nat.lt_succ_of_lt hlt
      simp only [hlt, ite_true] at hu
      simpa only [hlt', ite_true, map_pow] using hu.pow (hG.d l * (a + b - 1))
    · have hlt' : ¬ l.val < k.succ.val := fun h ↦
        hlt (lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun he ↦ hl (Fin.ext he)))
      simpa only [hlt', hlt, ite_false] using hu

private theorem bridge_error_denominator_isUnit (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (k : Fin 4) (a b : ℕ) (i : Fin 2) :
    IsUnit (bridgePolynomial G hG k (i.castLE (by decide : 2 ≤ 7))
      (replacementErrorDenominator G hG k a b i)) := by
  let j := i.castLE (by decide : 2 ≤ 7)
  let φ := bridgePolynomial G hG k j
  have hc : IsUnit (φ (if i = 0 then MvPolynomial.X 1 ^ b else MvPolynomial.X 0 ^ a)) := by
    fin_cases i
    · change IsUnit (bridgePolynomial G hG k 0 (MvPolynomial.X 1 ^ b))
      rw [map_pow]
      exact (bridgePolynomial_generator_isUnit G hG k 0 1 (by decide)).pow b
    · change IsUnit (bridgePolynomial G hG k 1 (MvPolynomial.X 0 ^ a))
      rw [map_pow]
      exact (bridgePolynomial_generator_isUnit G hG k 1 0 (by decide)).pow a
  have hy : IsUnit (φ (Y k)) :=
    bridgePolynomial_generator_isUnit G hG k j 6 (last_ne_castLE2 i)
  have hn (l : Fin 4) : IsUnit (φ (if l.val < k.val then Y l else G l)) := by
    rw [← sevenGenerators_normal G k l]
    exact bridgePolynomial_generator_isUnit G hG k j (Fin.natAdd 2 l).castSucc
      (natAdd_two_ne_castLE2 l i)
  have hg : IsUnit (φ (G k)) := by simpa only [lt_self_iff_false, ite_false] using hn k
  change IsUnit (φ (replacementErrorDenominator G hG k a b i))
  simp only [replacementErrorDenominator, replacementOtherDenominators, map_mul, map_pow, map_prod]
  apply ((hc.mul hg).mul (hy.pow _)).mul
  apply Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
  intro l _
  by_cases hl : l.val < k.val
  · simp only [hl, ite_true, map_pow]
    exact (show IsUnit (φ (Y l)) from by simpa only [hl, ite_true] using hn l).pow _
  · simpa only [hl, ite_false] using hn l

private theorem productChartPolynomialOn_res (j : Fin 6) {U V : ambientP5L.Opens}
    (hUV : U ≤ V) (hVj : V ≤ projectiveProductCover.open_ j) :
    (secRes sAmbientP5L hUV).comp (productChartPolynomialOn j V hVj) =
      productChartPolynomialOn j U (hUV.trans hVj) :=
  DFunLike.ext _ _ fun P ↦
    AlgHom.congr_fun (secRes_comp sAmbientP5L hUV hVj) (productChartPolynomialEquiv j P)

private theorem productChartFractionOn_res (j : Fin 6) {U V : ambientP5L.Opens}
    (hUV : U ≤ V) (hVj : V ≤ projectiveProductCover.open_ j) (F P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2)
    (hF : IsUnit (productChartPolynomialOn j V hVj (dehomogPoly PfaffianField 5 j F))) :
    deRhamSecRes sAmbientP5L hUV 7 (productChartFractionOn j V hVj F P β) =
      productChartFractionOn j U (hUV.trans hVj) F P β :=
  chartFraction_map_gen (secRes sAmbientP5L hUV)
    (productChartPolynomialOn j V hVj) (productChartPolynomialOn j U (hUV.trans hVj))
    (productChartPolynomialOn_res j hUV hVj) j F P β hF

private theorem old_split (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) :
    stageDenominator G hG k.castSucc a b =
      MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * G k *
        replacementOtherDenominators G hG k a b := by
  have he := Finset.mul_prod_erase Finset.univ
    (fun l : Fin 4 ↦ if l.val < k.val then Y l ^ (hG.d l * (a + b - 1)) else G l)
    (Finset.mem_univ k)
  simp only [lt_self_iff_false, ite_false] at he
  unfold stageDenominator replacementOtherDenominators
  simp only [Fin.val_castSucc]
  rw [← he, ← mul_assoc]

private theorem new_split (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) :
    stageDenominator G hG k.succ a b =
      MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * Y k ^ (hG.d k * (a + b - 1)) *
        replacementOtherDenominators G hG k a b := by
  have he := Finset.mul_prod_erase Finset.univ
    (fun l : Fin 4 ↦ if l.val < k.succ.val then Y l ^ (hG.d l * (a + b - 1)) else G l)
    (Finset.mem_univ k)
  simp only [Fin.val_succ, Nat.lt_succ_self, ite_true] at he
  have ho : (∏ l ∈ Finset.univ.erase k,
      if l.val < k.val + 1 then Y l ^ (hG.d l * (a + b - 1)) else G l) =
      replacementOtherDenominators G hG k a b := by
    apply Finset.prod_congr rfl
    intro l hl
    have hne : l.val ≠ k.val := fun h ↦ (Finset.ne_of_mem_erase hl) (Fin.ext h)
    have hlt : (l.val < k.val + 1) = (l.val < k.val) :=
      propext ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne, Nat.lt_succ_of_lt⟩
    simp only [hlt]
  unfold stageDenominator
  simp only [Fin.val_succ]
  rw [← he, ho, ← mul_assoc]

private def otherDegree (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) (a b : ℕ) : ℕ :=
  ∑ l ∈ Finset.univ.erase k, if l.val < k.val then hG.d l * (a + b - 1) else hG.d l

private theorem other_homogeneous (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) :
    (replacementOtherDenominators G hG k a b).IsHomogeneous (otherDegree G hG k a b) := by
  unfold replacementOtherDenominators otherDegree
  apply MvPolynomial.IsHomogeneous.prod
  intro l _
  split_ifs
  · simpa only [one_mul, Y] using
      (MvPolynomial.isHomogeneous_X PfaffianField (Fin.natAdd 2 l)).pow (hG.d l * (a + b - 1))
  · exact hG.homogeneous l

private theorem old_degree (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) :
    stageDenominatorDegree G hG k.castSucc a b = a + b + hG.d k + otherDegree G hG k a b := by
  have he := Finset.add_sum_erase Finset.univ
    (fun l : Fin 4 ↦ if l.val < k.val then hG.d l * (a + b - 1) else hG.d l)
    (Finset.mem_univ k)
  simp only [lt_self_iff_false, ite_false] at he
  unfold stageDenominatorDegree otherDegree
  simp only [Fin.val_castSucc]
  rw [← he, ← add_assoc]

private theorem error_zero_deg_arith {a b n d o M : ℕ} (ha : a ≤ M)
    (hd : a + b + d + o = n + 6) :
    b + d + M + o = n + (M - a) + 6 := by
  apply Nat.add_left_cancel (n := a)
  calc
    a + (b + d + M + o) = a + b + d + o + M := by ac_rfl
    _ = n + 6 + M := congrArg (· + M) hd
    _ = n + 6 + (a + (M - a)) := congrArg (n + 6 + ·) (Nat.add_sub_of_le ha).symm
    _ = a + (n + (M - a) + 6) := by ac_rfl

private theorem error_zero_homogeneous (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b n : ℕ) (hb : 0 < b) (P : S₆ PfaffianField)
    (hP : P.IsHomogeneous n) (hdeg : stageDenominatorDegree G hG k.castSucc a b = n + 6) :
    ∃ m, (P * homogeneousPowerCoeffs hG a b k 0).IsHomogeneous m ∧
      (replacementErrorDenominator G hG k a b 0).IsHomogeneous (m + 6) := by
  refine ⟨n + (hG.d k * (a + b - 1) - a), ?_, ?_⟩
  · simpa only [Matrix.cons_val_zero] using hP.mul (homogeneousPowerCoeffs_homogeneous hG a b k 0)
  · have hx : (MvPolynomial.X 1 ^ b : S₆ PfaffianField).IsHomogeneous b := by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X PfaffianField (1 : Fin 6)).pow b
    have hy : (Y k ^ (hG.d k * (a + b - 1)) : S₆ PfaffianField).IsHomogeneous (hG.d k * (a + b - 1)) := by
      simpa only [one_mul, Y] using
        (MvPolynomial.isHomogeneous_X PfaffianField (Fin.natAdd 2 k)).pow (hG.d k * (a + b - 1))
    have he := ((hx.mul (hG.homogeneous k)).mul hy).mul (other_homogeneous G hG k a b)
    have hNa : a ≤ hG.d k * (a + b - 1) :=
      (Nat.le_sub_of_add_le (Nat.add_le_add_left hb a)).trans (Nat.le_mul_of_pos_left _ (hG.degree_pos k))
    have hd : a + b + hG.d k + otherDegree G hG k a b = n + 6 :=
      (old_degree G hG k a b).symm.trans hdeg
    exact error_zero_deg_arith hNa hd ▸ he

private theorem scalar_cancellation (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    {R : Type} [CommRing R] (φ : S₆ PfaffianField →+* R)
    (hx : IsUnit (φ (MvPolynomial.X 0 ^ a)))
    (hz : IsUnit (φ (MvPolynomial.X 1 ^ b))) (hg : IsUnit (φ (G k)))
    (hy : IsUnit (φ (Y k ^ (hG.d k * (a + b - 1))))) (P : S₆ PfaffianField) :
    φ P * Ring.inverse (φ (stageDenominator G hG k.castSucc a b)) =
      φ (P * coordinateQuotient hG.H hG.d a b k) * Ring.inverse (φ (stageDenominator G hG k.succ a b)) +
      φ (P * homogeneousPowerCoeffs hG a b k 0) * Ring.inverse (φ (replacementErrorDenominator G hG k a b 0)) +
      φ (P * homogeneousPowerCoeffs hG a b k 1) * Ring.inverse (φ (replacementErrorDenominator G hG k a b 1)) := by
  have hc := monic_fraction_cancellation_of_units hG a b ha hb k φ hx hz hg hy
    (φ P * Ring.inverse (φ (replacementOtherDenominators G hG k a b)))
  rw [old_split, new_split]
  simp only [replacementErrorDenominator, ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false,
    map_mul, Ring.mul_inverse_rev]
  simp only [smul_eq_mul] at hc
  exact scalar_cancel_ring _ _ _ _ _ _ _ _ _ hc

private def bridgeFullOpen (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    ambientP5L.Opens := opensInter (productSevenOpens G hG k) (id : Fin 7 → Fin 7)

private theorem bridgeFull_le_zero (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    bridgeFullOpen G hG k ≤ projectiveProductCover.open_ (0 : Fin 6) :=
  (opensInter_le (productSevenOpens G hG k) (id : Fin 7 → Fin 7) (0 : Fin 7)).trans
    (productSevenOpens_zero G hG k).le

private theorem bridgeFull_le_one (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    bridgeFullOpen G hG k ≤ projectiveProductCover.open_ (1 : Fin 6) :=
  (opensInter_le (productSevenOpens G hG k) (id : Fin 7 → Fin 7) (1 : Fin 7)).trans
    (productSevenOpens_one G hG k).le

private theorem bridgeFaceChart_swap (k : Fin 4) : bridgeFaceChart (bridgeSwapFace k) = 0 :=
  ite_eq_right (zero_ne_swapFace k).symm

private theorem bridgeFraction_res (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (j : Fin 7) (F P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) (hF : IsUnit (bridgePolynomial G hG k j F)) :
    bridgeFaceRes sAmbientP5L (productSevenOpens G hG k) 7 j
      (productSevenFaceFraction G hG k j F P β) =
    productChartFractionOn (bridgeFaceChart j) (bridgeFullOpen G hG k)
      ((opensInter_le_face (productSevenOpens G hG k) id j).trans
        (productSevenFace_le_selected_chart G hG k j)) F P β :=
  productChartFractionOn_res _ _ _ F P β hF

private theorem bridgePolynomial_res_isUnit (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (j : Fin 7) (F : S₆ PfaffianField) (hF : IsUnit (bridgePolynomial G hG k j F)) :
    IsUnit (productChartPolynomialOn (bridgeFaceChart j) (bridgeFullOpen G hG k)
      ((opensInter_le_face (productSevenOpens G hG k) id j).trans
        (productSevenFace_le_selected_chart G hG k j))
      (dehomogPoly PfaffianField 5 (bridgeFaceChart j) F)) := by
  have hu := hF.map (secRes sAmbientP5L (opensInter_le_face (productSevenOpens G hG k) id j)).toRingHom
  change IsUnit (secRes sAmbientP5L (opensInter_le_face (productSevenOpens G hG k) id j)
    (productChartPolynomialOn (bridgeFaceChart j) _ (productSevenFace_le_selected_chart G hG k j)
      (dehomogPoly PfaffianField 5 (bridgeFaceChart j) F))) at hu
  rw [← AlgHom.comp_apply] at hu
  erw [productChartPolynomialOn_res (bridgeFaceChart j)
    (opensInter_le_face (productSevenOpens G hG k) id j)
    (productSevenFace_le_selected_chart G hG k j)] at hu
  exact hu

private theorem productChartFractionOn_zero_smul (U : ambientP5L.Opens)
    (hU : U ≤ projectiveProductCover.open_ (0 : Fin 6)) (F P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) :
    productChartFractionOn 0 U hU F P β =
      (productChartPolynomialOn 0 U hU (dehomogPoly PfaffianField 5 0 P) *
        Ring.inverse (productChartPolynomialOn 0 U hU (dehomogPoly PfaffianField 5 0 F))) •
      deRhamWedge GenericField (Sec sAmbientP5L U) 2 5
        (deRhamMap ((productChartPolynomialOn 0 U hU).comp
          { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
        (exteriorPower.ιMulti (Sec sAmbientP5L U) 5
          (fun i ↦ KaehlerDifferential.D GenericField _ (productChartPolynomialOn 0 U hU (MvPolynomial.X i)))) :=
  congrArg (fun v ↦ (productChartPolynomialOn 0 U hU (dehomogPoly PfaffianField 5 0 P) *
      Ring.inverse (productChartPolynomialOn 0 U hU (dehomogPoly PfaffianField 5 0 F))) •
    deRhamWedge GenericField (Sec sAmbientP5L U) 2 5 _ v) (one_zsmul _)

/-- The four elementary replacement faces form a closed Čech bridge. -/
theorem monicBridgeForms_cech_closed (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) (P : S₆ PfaffianField)
    (hP : P.IsHomogeneous n) (hdeg : stageDenominatorDegree G hG k.castSucc a b = n + 6)
    (β : deRhamModule GenericField PfaffianField 2) :
    (∑ j : Fin 7, (-1 : ℤ) ^ j.val •
      bridgeFaceRes sAmbientP5L (productSevenOpens G hG k) 7 j (monicBridgeForms G hG k a b P β j)) = 0 := by
  let U := bridgeFullOpen G hG k
  let ψ := productChartPolynomialOn 0 U (bridgeFull_le_zero G hG k)
  let φ := ψ.toRingHom.comp (dehomogPoly PfaffianField 5 0).toRingHom
  let ω := deRhamWedge GenericField (Sec sAmbientP5L U) 2 5
    (deRhamMap (ψ.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
    (exteriorPower.ιMulti (Sec sAmbientP5L U) 5
      (fun i ↦ KaehlerDifferential.D GenericField _ (ψ (MvPolynomial.X i))))
  have hA : bridgeFaceRes sAmbientP5L (productSevenOpens G hG k) 7 6
      (productSevenFaceFraction G hG k 6 (stageDenominator G hG k.castSucc a b) P β) =
      (φ P * Ring.inverse (φ (stageDenominator G hG k.castSucc a b))) • ω :=
    (bridgeFraction_res G hG k 6 (stageDenominator G hG k.castSucc a b) P β
      (bridge_old_denominator_isUnit G hG k a b)).trans (productChartFractionOn_zero_smul U _ _ _ β)
  have hB : bridgeFaceRes sAmbientP5L (productSevenOpens G hG k) 7 (bridgeSwapFace k)
      (productSevenFaceFraction G hG k (bridgeSwapFace k) (stageDenominator G hG k.succ a b)
        (P * coordinateQuotient hG.H hG.d a b k) β) =
      (φ (P * coordinateQuotient hG.H hG.d a b k) * Ring.inverse (φ (stageDenominator G hG k.succ a b))) • ω := by
    have h1 := bridgeFraction_res G hG k (bridgeSwapFace k) (stageDenominator G hG k.succ a b)
      (P * coordinateQuotient hG.H hG.d a b k) β (bridge_new_denominator_isUnit G hG k a b)
    simp only [bridgeFaceChart_swap] at h1
    exact h1.trans (productChartFractionOn_zero_smul U _ _ _ β)
  have hX := bridgeFraction_res G hG k 0 (replacementErrorDenominator G hG k a b 0)
    (P * homogeneousPowerCoeffs hG a b k 0) β (bridge_error_denominator_isUnit G hG k a b 0)
  have hZ : bridgeFaceRes sAmbientP5L (productSevenOpens G hG k) 7 1
      (productSevenFaceFraction G hG k 1 (replacementErrorDenominator G hG k a b 1)
        (P * homogeneousPowerCoeffs hG a b k 1) β) =
      (φ (P * homogeneousPowerCoeffs hG a b k 1) *
        Ring.inverse (φ (replacementErrorDenominator G hG k a b 1))) • ω :=
    (bridgeFraction_res G hG k 1 (replacementErrorDenominator G hG k a b 1)
      (P * homogeneousPowerCoeffs hG a b k 1) β
      (bridge_error_denominator_isUnit G hG k a b 1)).trans (productChartFractionOn_zero_smul U _ _ _ β)
  have huX := bridgePolynomial_res_isUnit G hG k 0 (replacementErrorDenominator G hG k a b 0)
    (bridge_error_denominator_isUnit G hG k a b 0)
  obtain ⟨m, hPm, hFm⟩ := error_zero_homogeneous G hG k a b n hb P hP hdeg
  have h01 := productChartFractionOn_zero_eq_one U
    (le_inf (bridgeFull_le_zero G hG k) (bridgeFull_le_one G hG k))
    (replacementErrorDenominator G hG k a b 0) (P * homogeneousPowerCoeffs hG a b k 0)
    m hPm hFm huX β
  have hX0 : bridgeFaceRes sAmbientP5L (productSevenOpens G hG k) 7 0
      (productSevenFaceFraction G hG k 0 (replacementErrorDenominator G hG k a b 0)
        (P * homogeneousPowerCoeffs hG a b k 0) β) =
      (φ (P * homogeneousPowerCoeffs hG a b k 0) *
        Ring.inverse (φ (replacementErrorDenominator G hG k a b 0))) • ω :=
    (hX.trans h01.symm).trans (productChartFractionOn_zero_smul U _ _ _ β)
  have ho : IsUnit (φ (stageDenominator G hG k.castSucc a b)) :=
    bridgePolynomial_res_isUnit G hG k 6 (stageDenominator G hG k.castSucc a b)
      (bridge_old_denominator_isUnit G hG k a b)
  have hn := bridgePolynomial_res_isUnit G hG k (bridgeSwapFace k)
    (stageDenominator G hG k.succ a b) (bridge_new_denominator_isUnit G hG k a b)
  simp only [bridgeFaceChart_swap] at hn
  change IsUnit (φ (stageDenominator G hG k.succ a b)) at hn
  rw [old_split, map_mul, map_mul, map_mul] at ho
  rw [new_split, map_mul, map_mul] at hn
  have hog := isUnit_of_mul_isUnit_left ho
  have hoxz := isUnit_of_mul_isUnit_left hog
  have hs := scalar_cancellation G hG k a b ha hb φ
    (isUnit_of_mul_isUnit_left hoxz) (isUnit_of_mul_isUnit_right hoxz)
    (isUnit_of_mul_isUnit_right hog) (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hn)) P
  exact (fourFaceForms_cech_identity sAmbientP5L (productSevenOpens G hG k) 7 k _ _ _ _).trans
    (sub_four_eq_zero_of_eq (R := Sec sAmbientP5L U) (M := deRhamSec sAmbientP5L U 7) hA hB hX0 hZ hs)

/-! ### Top-class refinement and stage replacement -/

section TopClassRefinement
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
variable (s : X ⟶ Spec (CommRingCat.of K))

omit [CharZero K] in
private theorem refinement_isAlt {m l p q : ℕ} (V : Fin m → X.Opens) (W : Fin l → X.Opens)
    (ρ : Fin l → Fin m) (hρ : ∀ i, W i ≤ V (ρ i)) (c : cechAltSubmodule s V p q) :
    IsAltCech s W (fun α ↦ deRhamSecRes s
      (le_iInf fun k ↦ (opensInter_le W α k).trans (hρ (α k))) p (c.val (ρ ∘ α))) := by
  refine ⟨fun α hα ↦ ?_, fun α σ ↦ ?_⟩
  · exact (congrArg (deRhamSecRes s _ p)
      (c.property.1 (ρ ∘ α) (fun h ↦ hα (fun a b hab ↦ h (congrArg ρ hab))))).trans (map_zero _)
  · refine (congrArg (deRhamSecRes s _ p) (c.property.2 (ρ ∘ α) σ)).trans ?_
    exact (map_zsmul (deRhamSecRes s _ p) _ _).trans
      (congrArg ((Equiv.Perm.sign σ : ℤ) • ·)
        ((deRhamSecRes_comp_apply s _ _ p _).trans (deRhamSecRes_comp_apply s _ _ p _).symm))

private theorem topCochain_refinement (V W : Fin 6 → X.Opens)
    (hAV : ∀ i, IsAffineOpen (V i)) (hAW : ∀ i, IsAffineOpen (W i))
    (hCV : ⨆ i, V i = ⊤) (hCW : ⨆ i, W i = ⊤)
    (ρ : Fin 6 → Fin 6) (hρ : ∀ i, W i ≤ V (ρ i)) (p : ℕ)
    (η : deRhamSec s (opensInter V id) p) (η' : deRhamSec s (opensInter W id) p)
    (hη : deRhamSecRes s (le_iInf fun k ↦ (opensInter_le W id k).trans (hρ k)) p
      ((alternatingTop s p V id η).val ρ) = η') :
    let C : FinAffineCover X := ⟨6, V, hAV, hCV⟩
    let D : FinAffineCover X := ⟨6, W, hAW, hCW⟩
    (refinementMap s C D ρ hρ).f (Int.ofNat (p + 5))
      ((cechAltIncl s C).f (Int.ofNat (p + 5)) (topCochain s p C id η)) =
      (cechAltIncl s D).f (Int.ofNat (p + 5)) (topCochain s p D id η') := by
  let C : FinAffineCover X := ⟨6, V, hAV, hCV⟩
  let D : FinAffineCover X := ⟨6, W, hAW, hCW⟩
  have hl : (fun α : Fin 6 → Fin 6 ↦ deRhamSecRes s
      (le_iInf fun k ↦ (opensInter_le W α k).trans (hρ (α k))) p
      ((alternatingTop s p V id η).val (ρ ∘ α))) =
      (alternatingTop s p W id η').val :=
    IsAltCech.ext_top s W
      (refinement_isAlt s V W ρ hρ (alternatingTop s p V id η))
      (alternatingTop s p W id η').property
      (hη.trans (alternatingTop_eval s p W id η' Function.injective_id).symm)
  funext r q h α
  erw [refinementMap_apply]
  change deRhamSecRes s
      (le_iInf fun k ↦ (opensInter_le W α k).trans (hρ (α k))) r
      ((((cechAltBicomplex s C).totSingle rfl (alternatingTop s p V id η)) r q h).val (ρ ∘ α)) =
    (((cechAltBicomplex s D).totSingle rfl (alternatingTop s p W id η')) r q h).val α
  by_cases hr : r = p
  · subst r
    have hq : q = 5 := Nat.add_left_cancel h.down
    subst q
    erw [KBicomplex.totSingle_self, KBicomplex.totSingle_self]
    exact congrFun hl α
  · erw [KBicomplex.totSingle_ne_p _ _ _ _ hr, KBicomplex.totSingle_ne_p _ _ _ _ hr]
    exact map_zero _

omit [CharZero K] in
private theorem mkH_congr_map {A B C A' : KComplex K}
    (f : KChainMap A B) (g : KChainMap B C) (f' : KChainMap A' C)
    (n : ℤ) (x : A.obj n) (hx : A.d n x = 0) (y : A'.obj n) (hy : A'.d n y = 0)
    (h : g.f n (f.f n x) = f'.f n y) :
    g.mapH n (f.mapH n (A.mkH n x hx)) = f'.mapH n (A'.mkH n y hy) := by
  have heq : ∀ (u v : C.obj n) (hu : C.d n u = 0) (hv : C.d n v = 0), u = v →
      C.mkH n u hu = C.mkH n v hv := by
    rintro u _ hu hv rfl; rfl
  exact ((congrArg (g.mapH n) (f.mapH_mkH n x hx)).trans (g.mapH_mkH n _ _)).trans
    ((heq _ _ _ _ h).trans (f'.mapH_mkH n y hy).symm)

private theorem alternatingTop_perm_sign_cancel (V W : Fin 6 → X.Opens)
    (σ : Equiv.Perm (Fin 6)) (hρ : ∀ i, W i ≤ V (σ i)) (p : ℕ)
    (η B : deRhamSec s (opensInter V id) p) (η' : deRhamSec s (opensInter W id) p)
    (hη : η = (Equiv.Perm.sign σ : ℤ) • B)
    (hsign : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1)
    (hf : deRhamSecRes s
      ((le_iInf fun k ↦ (opensInter_le W id k).trans (hρ k)).trans
        (le_of_eq (opensInter_comp_perm V id σ))) p B = η') :
    deRhamSecRes s (le_iInf fun k ↦ (opensInter_le W id k).trans (hρ k)) p
      ((alternatingTop s p V id η).val σ) = η' := by
  let hfull : opensInter W id ≤ opensInter V σ :=
    le_iInf fun k ↦ (opensInter_le W id k).trans (hρ k)
  let hperm : opensInter V σ ≤ opensInter V id := le_of_eq (opensInter_comp_perm V id σ)
  let c := alternatingTop s p V id η
  have hv : c.val σ = (Equiv.Perm.sign σ : ℤ) • deRhamSecRes s hperm p ((Equiv.Perm.sign σ : ℤ) • B) :=
    (c.property.2 id σ).trans
      (congrArg (fun v ↦ (Equiv.Perm.sign σ : ℤ) • deRhamSecRes s hperm p v)
        ((alternatingTop_eval s p V id η Function.injective_id).trans hη))
  exact (congrArg (deRhamSecRes s hfull p) hv).trans
    ((linearMap_zsmul_cancel (deRhamSecRes s hperm p) (deRhamSecRes s hfull p) _ hsign B).trans
      ((deRhamSecRes_comp_apply s hfull hperm p B).trans hf))

end TopClassRefinement

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] cechAltComplex cechAltBicomplex cechAltIncl
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv pullbackChainMap

private theorem sign_sq_one_of_neg_one {τ s : ℤ} (hτ : τ * τ = 1) (h : τ * s = -1) :
    s * s = 1 := by
  have hs : s = -τ := by
    calc s = τ * τ * s := by rw [hτ, one_mul]
      _ = τ * (τ * s) := mul_assoc _ _ _
      _ = -τ := by rw [h, mul_neg_one]
  rw [hs, neg_mul_neg, hτ]

private theorem stageTopClass_succ_eq_sixFaceClass
    (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) (a b : ℕ)
    (P : S₆ PfaffianField) (β : deRhamModule GenericField PfaffianField 2) :
    sixFaceClass sAmbientP5L (productSevenOpens G hG k) 7 hAmbientP5L
      (productSevenOpens_isAffine G hG k) (bridgeSwapFace k) (productSevenOpens_new_covers G hG k)
      (monicBridgeForms G hG k a b P β (bridgeSwapFace k))
      (monicBridgeForms_deRham_closed G hG k a b P β (bridgeSwapFace k)) =
    stageTopClass G hG k.succ a b (P * coordinateQuotient hG.H hG.d a b k) β := by
  let V := productSevenOpens G hG k ∘ bridgeFace (bridgeSwapFace k)
  let W := (productStageCover G hG k.succ).open_
  let hAV : ∀ i, IsAffineOpen (V i) := fun i ↦ productSevenOpens_isAffine G hG k (bridgeFace (bridgeSwapFace k) i)
  let hCV : ⨆ i, V i = ⊤ := productSevenOpens_new_covers G hG k
  let C : FinAffineCover ambientP5L := ⟨6, V, hAV, hCV⟩
  let D : FinAffineCover ambientP5L := ⟨6, W, (productStageCover G hG k.succ).isAffine,
    (productStageCover G hG k.succ).covers⟩
  let σ := bridgeReplacementPermutation k
  let η := monicBridgeForms G hG k a b P β (bridgeSwapFace k)
  let B := productSevenFaceFraction G hG k (bridgeSwapFace k) (stageDenominator G hG k.succ a b)
    (P * coordinateQuotient hG.H hG.d a b k) β
  let η' := stageTopForm G hG k.succ a b (P * coordinateQuotient hG.H hG.d a b k) β
  have hVW : V ∘ σ = W :=
    (congrArg (fun ρ ↦ productSevenOpens G hG k ∘ ρ) (bridgeReplacementPermutation_index k)).trans
      (productSevenOpens_new G hG k)
  let hρ : ∀ i, W i ≤ V (σ i) := fun i ↦ (congrFun hVW i).ge
  have hη : η = (Equiv.Perm.sign σ : ℤ) • B :=
    fourFaceForms_new sAmbientP5L (productSevenOpens G hG k) 7 k _ _ _ _
  have hsign : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 :=
    sign_sq_one_of_neg_one (by rw [← mul_pow]; norm_num) (bridgeReplacement_cech_sign k)
  have hsel : opensInter V id ≤ projectiveProductCover.open_ (0 : Fin 6) := by
    change opensInter (productSevenOpens G hG k) (bridgeFace (bridgeSwapFace k)) ≤
      projectiveProductCover.open_ (0 : Fin 6)
    simpa only [bridgeFaceChart_swap] using productSevenFace_le_selected_chart G hG k (bridgeSwapFace k)
  have hu := bridge_new_denominator_isUnit G hG k a b
  change IsUnit (productChartPolynomialOn (bridgeFaceChart (bridgeSwapFace k)) _
    (productSevenFace_le_selected_chart G hG k (bridgeSwapFace k))
    (dehomogPoly PfaffianField 5 (bridgeFaceChart (bridgeSwapFace k))
      (stageDenominator G hG k.succ a b))) at hu
  simp only [bridgeFaceChart_swap] at hu
  have hB : B = productChartFractionOn 0 (opensInter V id) hsel (stageDenominator G hG k.succ a b)
      (P * coordinateQuotient hG.H hG.d a b k) β := by
    simp only [B, productSevenFaceFraction, bridgeFaceChart_swap]; rfl
  have hf : deRhamSecRes sAmbientP5L
      ((le_iInf fun i ↦ (opensInter_le W id i).trans (hρ i)).trans
        (le_of_eq (opensInter_comp_perm V id σ))) 7 B = η' := by
    rw [hB]
    exact productChartFractionOn_res 0 _ hsel _ _ β hu
  have htop := topCochain_refinement sAmbientP5L V W hAV (productStageCover G hG k.succ).isAffine
    hCV (productStageCover G hG k.succ).covers σ hρ 7 η η'
    (alternatingTop_perm_sign_cancel sAmbientP5L V W σ hρ 7 η B η' hη hsign hf)
  refine (canonicalClass_refinement sAmbientP5L hAmbientP5L C D σ hρ (Int.ofNat (7 + 5)) _).symm.trans ?_
  exact congrArg (H_dR_equiv sAmbientP5L hAmbientP5L D (Int.ofNat (7 + 5)))
    (mkH_congr_map (cechAltIncl sAmbientP5L C) (refinementMap sAmbientP5L C D σ hρ)
      (cechAltIncl sAmbientP5L D) (Int.ofNat (7 + 5)) _ _ _ _ htop)

private theorem sixFaceClass_congr_form
    (V : Fin 7 → ambientP5L.Opens) (hA : ∀ i, IsAffineOpen (V i)) (j : Fin 7)
    (hC : ⨆ i, V (bridgeFace j i) = ⊤)
    {η₁ η₂ : deRhamSec sAmbientP5L (opensInter V (bridgeFace j)) 7}
    (hη : η₁ = η₂) (h₁ : deRhamDiff GenericField _ 7 η₁ = 0)
    (h₂ : deRhamDiff GenericField _ 7 η₂ = 0) :
    sixFaceClass sAmbientP5L V 7 hAmbientP5L hA j hC η₁ h₁ =
      sixFaceClass sAmbientP5L V 7 hAmbientP5L hA j hC η₂ h₂ := by
  subst hη; rfl

/-- One monic replacement preserves the canonically ordered top class. The
new-face permutation sign is canceled by reindexing into the next stage. -/
theorem stageTopClass_step (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) (P : S₆ PfaffianField)
    (hP : P.IsHomogeneous n) (hdeg : stageDenominatorDegree G hG k.castSucc a b = n + 6)
    (β : deRhamModule GenericField PfaffianField 2) :
    stageTopClass G hG k.castSucc a b P β =
      stageTopClass G hG k.succ a b (P * coordinateQuotient hG.H hG.d a b k) β := by
  have hc := sixFaceClasses_eq_of_bridge sAmbientP5L (productSevenOpens G hG k) 7 hAmbientP5L
    (productSevenOpens_isAffine G hG k) (productSevenOpens_covers G hG k)
    (monicBridgeForms G hG k a b P β) (monicBridgeForms_deRham_closed G hG k a b P β)
    (monicBridgeForms_cech_closed G hG k a b n ha hb P hP hdeg β)
    6 (bridgeSwapFace k) (productSevenOpens_old_covers G hG k) (productSevenOpens_new_covers G hG k)
  exact (stageTopClass_castSucc_eq_sixFaceClass G hG k a b P β).trans
    ((sixFaceClass_congr_form (productSevenOpens G hG k) (productSevenOpens_isAffine G hG k) 6
      (productSevenOpens_old_covers G hG k)
      (fourFaceForms_old sAmbientP5L (productSevenOpens G hG k) 7 k _ _ _ _).symm _ _).trans
      (hc.trans (stageTopClass_succ_eq_sixFaceClass G hG k a b P β)))

private theorem new_degree (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) :
    stageDenominatorDegree G hG k.succ a b = a + b + hG.d k * (a + b - 1) + otherDegree G hG k a b := by
  have he := Finset.add_sum_erase Finset.univ
    (fun l : Fin 4 ↦ if l.val < k.succ.val then hG.d l * (a + b - 1) else hG.d l)
    (Finset.mem_univ k)
  simp only [Fin.val_succ, Nat.lt_succ_self, ite_true] at he
  have ho : (∑ l ∈ Finset.univ.erase k,
      if l.val < k.val + 1 then hG.d l * (a + b - 1) else hG.d l) =
      otherDegree G hG k a b := by
    apply Finset.sum_congr rfl
    intro l hl
    have hne : l.val ≠ k.val := fun h ↦ (Finset.ne_of_mem_erase hl) (Fin.ext h)
    have hlt : (l.val < k.val + 1) = (l.val < k.val) :=
      propext ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne, Nat.lt_succ_of_lt⟩
    simp only [hlt]
  unfold stageDenominatorDegree
  simp only [Fin.val_succ]
  rw [← he, ho, ← add_assoc]

private theorem mul_sub_one_split {d a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    d * (a + b - 1) = d + d * (a + b - 1 - 1) := by
  have h1 : 1 ≤ a + b - 1 := Nat.le_sub_of_add_le (Nat.add_le_add ha hb)
  calc d * (a + b - 1) = d * (1 + (a + b - 1 - 1)) := congrArg (d * ·) (Nat.add_sub_of_le h1).symm
    _ = d + d * (a + b - 1 - 1) := by rw [mul_add, mul_one]

private theorem degree_step (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    stageDenominatorDegree G hG k.succ a b =
      stageDenominatorDegree G hG k.castSucc a b + hG.d k * (a + b - 1 - 1) := by
  rw [old_degree, new_degree, mul_sub_one_split ha hb]
  ac_rfl

private theorem stageTopClass_zero_eq_four (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) (P : S₆ PfaffianField)
    (hP : P.IsHomogeneous n) (hdeg : stageDenominatorDegree G hG 0 a b = n + 6)
    (β : HodgeComputer.CechDeRham.deRhamModule GenericField PfaffianField 2) :
    stageTopClass G hG 0 a b P β =
      (∏ k : Fin 4, (Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ)) •
        stageTopClass G hG 4 a b (P * ∏ k, coordinateQuotient hG.H hG.d a b k) β := by
  let δ : Fin 4 → ℕ := fun k ↦ hG.d k * (a + b - 1 - 1)
  let Q : Fin 4 → S₆ PfaffianField := coordinateQuotient hG.H hG.d a b
  have hd (k : Fin 4) (m : ℕ) (hm : stageDenominatorDegree G hG k.castSucc a b = m + 6) :
      stageDenominatorDegree G hG k.succ a b = (m + δ k) + 6 := by
    rw [degree_step G hG k a b ha hb, hm]
    exact Nat.add_right_comm m 6 (δ k)
  have hp1 := hP.mul (coordinateQuotient_homogeneous hG a b 0)
  have hp2 := hp1.mul (coordinateQuotient_homogeneous hG a b 1)
  have hp3 := hp2.mul (coordinateQuotient_homogeneous hG a b 2)
  have hd1 := hd 0 n hdeg
  have hd2 := hd 1 (n + δ 0) hd1
  have hd3 := hd 2 (n + δ 0 + δ 1) hd2
  calc
    stageTopClass G hG 0 a b P β = stageTopClass G hG 1 a b (P * Q 0) β :=
      stageTopClass_step G hG 0 a b n ha hb P hP hdeg β
    _ = stageTopClass G hG 2 a b (P * Q 0 * Q 1) β :=
      stageTopClass_step G hG 1 a b (n + δ 0) ha hb _ hp1 hd1 β
    _ = stageTopClass G hG 3 a b (P * Q 0 * Q 1 * Q 2) β :=
      stageTopClass_step G hG 2 a b (n + δ 0 + δ 1) ha hb _ hp2 hd2 β
    _ = stageTopClass G hG 4 a b (P * Q 0 * Q 1 * Q 2 * Q 3) β :=
      stageTopClass_step G hG 3 a b (n + δ 0 + δ 1 + δ 2) ha hb _ hp3 hd3 β
    _ = stageTopClass G hG 4 a b (P * ∏ k, coordinateQuotient hG.H hG.d a b k) β := by
      apply congrArg (fun P : S₆ PfaffianField ↦ stageTopClass G hG 4 a b P β)
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      change P * Q 0 * Q 1 * Q 2 * Q 3 = P * (Q 0 * (Q 1 * (Q 2 * Q 3)))
      simp only [mul_assoc]
    _ = (∏ k : Fin 4, (Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ)) •
        stageTopClass G hG 4 a b (P * ∏ k, coordinateQuotient hG.H hG.d a b k) β := by
      rw [bridgeReplacementPermutation_sign_product, one_zsmul]

/-- Four ordered monic replacements give the standard-cover endpoint. -/
theorem monicFractionClass_eq_stageTopClass_four (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (β : HodgeComputer.CechDeRham.deRhamModule GenericField PfaffianField 2)
    (h : BoundedNumerator PfaffianField hG.d) :
    monicFractionClass G hG β h = stageTopClass G hG 4 (coordinatePole h) (coordinatePole h)
      (homogeneousNumerator h (coordinatePole h) (coordinatePole h) *
        ∏ k, coordinateQuotient hG.H hG.d (coordinatePole h) (coordinatePole h) k) β := by
  let a := coordinatePole h
  let n := a + a + ∑ k, hG.d k - 6
  have hP : (homogeneousNumerator h a a).IsHomogeneous n :=
    homogeneousNumerator_isHomogeneous hG.d h a a
      (fun m hm ↦ (coordinatePole_bounds h m hm).1) (fun m hm ↦ (coordinatePole_bounds h m hm).2)
  have hlarge : 6 ≤ a + a + ∑ k, hG.d k :=
    le_trans (show 6 ≤ 7 by decide) ((Nat.le_add_right 7 _).trans
      ((Nat.le_add_right a a).trans (Nat.le_add_right _ _)))
  have hdeg : stageDenominatorDegree G hG 0 a a = n + 6 := by
    simp only [stageDenominatorDegree, Fin.val_zero, Nat.not_lt_zero, ite_false]
    exact (Nat.sub_add_cancel hlarge).symm
  change stageTopClass G hG 0 a a (homogeneousNumerator h a a) β = _
  simpa only [bridgeReplacementPermutation_sign_product, one_zsmul] using
    stageTopClass_zero_eq_four G hG a a n (coordinatePole_pos h) (coordinatePole_pos h) _ hP hdeg β

/-! ### Endpoint Laurent evaluation -/

private theorem generic_productExpansion_wedge
    {K A B R I : Type} [DecidableEq I] [Field K] [CommRing A] [CommRing B] [CommRing R]
    [Algebra K A] [Algebra K B] [Algebra K R]
    (e : R ≃ₐ[K] A ⊗[K] B)
    (fL : A →ₐ[K] R) (fR : B →ₐ[K] R)
    (hL : e.toAlgHom.comp fL = Algebra.TensorProduct.includeLeft)
    (hR : e.toAlgHom.comp fR = Algebra.TensorProduct.includeRight)
    (p q : ℕ)
    (c : deRhamModule K B q →ₗ[K] (I →₀ K))
    (x : deRhamModule K A p) (y : deRhamModule K B q) (idx : I) :
    let := Algebra.TensorProduct.rightAlgebra (R := K) (A := A) (B := B)
    (TensorProduct.finsuppScalarRight K K (deRhamModule K A p) I)
      (TensorProduct.map LinearMap.id c
        (TensorProduct.map ((deRhamModuleProj K A p).restrictScalars K)
          ((deRhamModuleProj K B q).restrictScalars K)
          ((deRhamAlgPushoutEquiv K A B (A ⊗[K] B)).symm
            (deRhamAlgMap e.toAlgHom
              (deRhamWedge K R p q (deRhamMap fL p x) (deRhamMap fR q y)).val)))) idx =
      c y idx • x := by
  let := Algebra.TensorProduct.rightAlgebra (R := K) (A := A) (B := B)
  have hmapL : deRhamAlgMap e.toAlgHom (deRhamAlgMap fL x.val) =
      deRhamAlgMap Algebra.TensorProduct.includeLeft x.val :=
    (AlgHom.congr_fun (deRhamAlgMap_comp e.toAlgHom fL) x.val).symm.trans
      (congrArg (fun φ ↦ deRhamAlgMap φ x.val) hL)
  have hmapR : deRhamAlgMap e.toAlgHom (deRhamAlgMap fR y.val) =
      deRhamAlgMap Algebra.TensorProduct.includeRight y.val :=
    (AlgHom.congr_fun (deRhamAlgMap_comp e.toAlgHom fR) y.val).symm.trans
      (congrArg (fun φ ↦ deRhamAlgMap φ y.val) hR)
  have hmap : deRhamAlgMap e.toAlgHom
      (deRhamWedge K R p q (deRhamMap fL p x) (deRhamMap fR q y)).val =
      deRhamAlgMap Algebra.TensorProduct.includeLeft x.val *
      deRhamAlgMap Algebra.TensorProduct.includeRight y.val :=
    (map_mul (deRhamAlgMap e.toAlgHom) _ _).trans (congrArg₂ (· * ·) hmapL hmapR)
  have hsplit : (deRhamAlgPushoutEquiv K A B (A ⊗[K] B)).symm
      (deRhamAlgMap e.toAlgHom
        (deRhamWedge K R p q (deRhamMap fL p x) (deRhamMap fR q y)).val) =
      x.val ⊗ₜ[K] y.val :=
    (congrArg (deRhamAlgPushoutEquiv K A B (A ⊗[K] B)).symm
      (hmap.trans (deRhamAlgPushoutEquiv_tmul K A B (A ⊗[K] B) x.val y.val).symm)).trans
        ((deRhamAlgPushoutEquiv K A B (A ⊗[K] B)).symm_apply_apply _)
  have hproj : TensorProduct.map ((deRhamModuleProj K A p).restrictScalars K)
      ((deRhamModuleProj K B q).restrictScalars K) (x.val ⊗ₜ[K] y.val) = x ⊗ₜ[K] y :=
    (TensorProduct.map_tmul _ _ x.val y.val).trans
      (congrArg₂ (· ⊗ₜ[K] ·) (deRhamModuleProj_coe K A p x) (deRhamModuleProj_coe K B q y))
  have hstep : TensorProduct.map LinearMap.id c
      (TensorProduct.map ((deRhamModuleProj K A p).restrictScalars K)
        ((deRhamModuleProj K B q).restrictScalars K)
        ((deRhamAlgPushoutEquiv K A B (A ⊗[K] B)).symm
          (deRhamAlgMap e.toAlgHom
            (deRhamWedge K R p q (deRhamMap fL p x) (deRhamMap fR q y)).val))) =
      x ⊗ₜ[K] c y :=
    (congrArg (TensorProduct.map LinearMap.id c)
      ((congrArg _ hsplit).trans hproj)).trans (TensorProduct.map_tmul LinearMap.id c x y)
  exact (congrArg (fun t ↦ (TensorProduct.finsuppScalarRight K K (deRhamModule K A p) I) t idx) hstep).trans
    (TensorProduct.finsuppScalarRight_apply_tmul_apply x (c y) idx)

private theorem productIntersection_eq {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    projectiveProductCover.inter α = projectivePr5 ⁻¹ᵁ (stdCover.inter α) := by
  ext x
  simp [FinAffineCover.inter, opensInter, projectiveProductCover, stdCover, TopologicalSpace.Opens.coe_iInf]

private def productSectionEquiv :
    Sec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) ≃ₐ[GenericField]
      PfaffianField ⊗[GenericField] LaurentRing :=
  (secEquivOfEq sAmbientP5L (productIntersection_eq id)).trans
    ((affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine stdFullIndex)).symm.trans
      (Algebra.TensorProduct.congr coefficientSectionsEquiv stdFullSectionEquiv))

private def endpointLeft : PfaffianField →ₐ[GenericField]
    Sec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) :=
  productSectionEquiv.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft

private def endpointLaurent : LaurentRing →ₐ[GenericField]
    Sec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) :=
  productSectionEquiv.symm.toAlgHom.comp Algebra.TensorProduct.includeRight

private theorem endpointLeft_comp :
    productSectionEquiv.toAlgHom.comp endpointLeft = Algebra.TensorProduct.includeLeft := by
  unfold endpointLeft
  rw [← AlgHom.comp_assoc, AlgEquiv.comp_symm, AlgHom.id_comp]

private theorem endpointLaurent_comp :
    productSectionEquiv.toAlgHom.comp endpointLaurent = Algebra.TensorProduct.includeRight := by
  unfold endpointLaurent
  rw [← AlgHom.comp_assoc, AlgEquiv.comp_symm, AlgHom.id_comp]

private theorem productExpansion_direct
    (x : deRhamModule GenericField PfaffianField 2)
    (y : deRhamModule GenericField LaurentRing 5) :
    laurentResidue (K := GenericField)
      (QcrGysinBTProductEval.productExpansion
        (deRhamWedge GenericField _ 2 5
          (deRhamMap endpointLeft 2 x) (deRhamMap endpointLaurent 5 y))) =
      laurentFormResidue y • x := by
  classical
  unfold QcrGysinBTProductEval.productExpansion
  exact @generic_productExpansion_wedge GenericField PfaffianField LaurentRing
    (Sec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)))
    LaurentExponent inferInstance _ _ _
    (Sec.commRing sAmbientP5L _) _ _ (Sec.algebra sAmbientP5L _)
    productSectionEquiv endpointLeft endpointLaurent
    endpointLeft_comp endpointLaurent_comp
    2 5
    ((AddMonoidAlgebra.coeffLinearEquiv GenericField).toLinearMap.comp
      (volumeCoefficient.restrictScalars GenericField))
    x y residueExponent

private theorem secEq_secPullback
    {K : Type} [Field K] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) (U : Y.Opens) {V W : X.Opens}
    (hVW : V = W) (hV : V ≤ f ⁻¹ᵁ U) (hW : W ≤ f ⁻¹ᵁ U) (x : Sec sY U) :
    secEquivOfEq sX hVW (secPullback hf hV x) = secPullback hf hW x := by
  change (f.appLE U V hV ≫ X.presheaf.map (eqToIso hVW.symm).op.hom).hom x =
    (f.appLE U W hW).hom x
  rw [Scheme.Hom.appLE_map]

private def endpointChart : MvPolynomial (Fin 5) PfaffianField →ₐ[GenericField]
    Sec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) :=
  productChartPolynomialOn 0 _ (opensInter_le projectiveProductCover.open_ (id : Fin 6 → Fin 6) (0 : Fin 6))

private theorem productSectionEquiv_apply_secPullback_left (a : Sec sP ⊤) :
    productSectionEquiv (secPullback projectiveProductData.h₁
      (le_preimage_top projectiveProductData.π₁ (projectiveProductCover.inter id)) a) =
      coefficientSectionsEquiv a ⊗ₜ[GenericField] 1 := by
  have ht : affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine stdFullIndex)
      (a ⊗ₜ[GenericField] 1) = secPullback projectiveProductData.h₁ (le_preimage_top _ _) a := by
    rw [affineProductSectionsEquiv_tmul, map_one, mul_one]
  exact trans_symm_congr_apply_left (secEquivOfEq sAmbientP5L (productIntersection_eq id))
    (affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine stdFullIndex))
    coefficientSectionsEquiv stdFullSectionEquiv _ a
    ((secEq_secPullback projectiveProductData.h₁ ⊤ (productIntersection_eq id) _
      (le_preimage_top _ _) a).trans ht.symm)

private theorem productSectionEquiv_apply_secPullback_right
    (b : Sec sP5 (stdCover.inter stdFullIndex)) :
    productSectionEquiv (secPullback projectiveProductData.h₂ (productIntersection_eq id).le b) =
      1 ⊗ₜ[GenericField] stdFullSectionEquiv b := by
  have ht : affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine stdFullIndex)
      (1 ⊗ₜ[GenericField] b) = secPullback projectiveProductData.h₂ le_rfl b := by
    rw [affineProductSectionsEquiv_tmul, map_one, one_mul]
  exact trans_symm_congr_apply_right (secEquivOfEq sAmbientP5L (productIntersection_eq id))
    (affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine stdFullIndex))
    coefficientSectionsEquiv stdFullSectionEquiv _ b
    ((secEq_secPullback projectiveProductData.h₂ (stdCover.inter stdFullIndex)
      (productIntersection_eq id) _ le_rfl b).trans ht.symm)

private theorem endpointChart_C (c : PfaffianField) : endpointChart (MvPolynomial.C c) = endpointLeft c := by
  apply productSectionEquiv.injective
  rw [endpointChart, productChartPolynomialOn_C, productSectionEquiv_apply_secPullback_left,
    coefficientSectionsEquiv.apply_symm_apply]
  exact (productSectionEquiv.apply_symm_apply (c ⊗ₜ[GenericField] 1)).symm

private theorem chartToIntersection_res (P : MvPolynomial (Fin 5) GenericField) :
    secRes sP5 (opensInter_le stdCover.open_ stdFullIndex (0 : Fin 6))
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5) (mem_ProjGrad_X GenericField 5 0) Nat.zero_lt_one
        ((projAwayEquivPoly GenericField 5 0).symm P)) = chartToIntersection stdFullIndex P := by
  let e := projStdCover_inter_eq_basicOpen GenericField 5 stdFullIndex
  let hle := e.ge.trans (opensInter_le stdCover.open_ stdFullIndex (0 : Fin 6))
  let z := (projAwayEquivPoly GenericField 5 0).symm P
  have hr := projBasicOpenSecEquiv_res (projZeroEquiv GenericField 5)
    (mem_ProjGrad_X GenericField 5 0) Nat.zero_lt_one
    (show simplexTailProd GenericField 5 stdFullIndex ∈ ProjGrad GenericField 5 (5 • 1) from by
      simpa using simplexTailProd_mem GenericField 5 stdFullIndex)
    (simplexProd_eq_head_mul_tail GenericField 5 stdFullIndex) hle z
  have hn : secRes sP5 (opensInter_le stdCover.open_ stdFullIndex (0 : Fin 6))
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5) (mem_ProjGrad_X GenericField 5 0) Nat.zero_lt_one z) =
    secEquivOfEq sP5 e.symm (secRes sP5 hle
      (projBasicOpenSecEquiv (projZeroEquiv GenericField 5) (mem_ProjGrad_X GenericField 5 0) Nat.zero_lt_one z)) := by
    change (P5_K.presheaf.map (homOfLE _).op).hom _ =
      (P5_K.presheaf.map (homOfLE hle).op ≫ P5_K.presheaf.map (eqToIso e).op.hom).hom _
    rw [← Functor.map_comp]
    exact congrArg (fun f ↦ (P5_K.presheaf.map f).hom _) (Subsingleton.elim _ _)
  exact hn.trans (congrArg (secEquivOfEq sP5 e.symm) hr)

private theorem polynomialToLaurent_X (i : Fin 5) :
    polynomialToLaurent (MvPolynomial.X i) = AddMonoidAlgebra.single (Pi.single i 1) 1 := by
  rw [MvPolynomial.X, polynomialToLaurent_monomial]
  congr 1
  funext j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

private theorem endpointChart_X (i : Fin 5) :
    endpointChart (MvPolynomial.X i) = endpointLaurent (AddMonoidAlgebra.single (Pi.single i 1) 1) := by
  let hU := opensInter_le projectiveProductCover.open_ (id : Fin 6 → Fin 6) (0 : Fin 6)
  let hP := opensInter_le stdCover.open_ stdFullIndex (0 : Fin 6)
  let x := projBasicOpenSecEquiv (projZeroEquiv GenericField 5) (mem_ProjGrad_X GenericField 5 0) Nat.zero_lt_one
    ((projAwayEquivPoly GenericField 5 0).symm (MvPolynomial.X i))
  have hn := AlgHom.congr_fun (secRes_comp_secPullback projectiveProductData.h₂ hP hU
    (productIntersection_eq id).le le_rfl) x
  have h1 : endpointChart (MvPolynomial.X i) =
      secPullback projectiveProductData.h₂ (productIntersection_eq id).le
        (chartToIntersection stdFullIndex (MvPolynomial.X i)) := by
    change secRes sAmbientP5L hU (productChartPolynomialEquiv 0 (MvPolynomial.X i)) = _
    rw [productChartPolynomialEquiv_X]
    refine hn.trans ?_
    change secPullback projectiveProductData.h₂ (productIntersection_eq id).le (secRes sP5 hP x) = _
    rw [chartToIntersection_res]
  apply productSectionEquiv.injective
  rw [h1, productSectionEquiv_apply_secPullback_right]
  have he := AlgHom.congr_fun (intersectionToLaurent_chart_zero stdFullIndex rfl) (MvPolynomial.X i)
  simp only [AlgHom.comp_apply, polynomialToLaurent_X] at he
  change (1 : PfaffianField) ⊗ₜ[GenericField]
    intersectionToLaurent stdFullIndex (chartToIntersection stdFullIndex (MvPolynomial.X i)) = _
  rw [he]
  exact (productSectionEquiv.apply_symm_apply
    ((1 : PfaffianField) ⊗ₜ[GenericField] AddMonoidAlgebra.single (Pi.single i 1) 1)).symm

private def tailExponent (B : ℕ) (e : Fin 4 → ℕ) : LaurentExponent :=
  Fin.cases (B : ℤ) (fun l ↦ (e l : ℤ))
private def tailPowers (B : ℕ) (e : Fin 4 → ℕ) : MvPolynomial (Fin 5) GenericField :=
  MvPolynomial.X 0 ^ B * ∏ l, MvPolynomial.X l.succ ^ e l
private def fiveExponents (B : ℕ) (e : Fin 4 → ℕ) : Fin 5 →₀ ℕ :=
  Finsupp.single 0 B + ∑ l, Finsupp.single l.succ (e l)
private theorem fiveExponents_zero (B : ℕ) (e : Fin 4 → ℕ) : fiveExponents B e 0 = B := by
  simp [fiveExponents]
private theorem fiveExponents_succ (B : ℕ) (e : Fin 4 → ℕ) (l : Fin 4) : fiveExponents B e l.succ = e l := by
  simp [fiveExponents, Finsupp.single_apply]

private theorem tailPowers_laurent (B : ℕ) (e : Fin 4 → ℕ) :
    polynomialToLaurent (tailPowers B e) = AddMonoidAlgebra.single (tailExponent B e) 1 := by
  have hp : tailPowers B e = MvPolynomial.monomial (fiveExponents B e) 1 := by
    rw [tailPowers, prod_X_powers, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
    rfl
  rw [hp, polynomialToLaurent_monomial]
  congr 1
  funext i
  refine Fin.cases ?_ (fun l ↦ ?_) i
  · simp only [fiveExponents_zero, tailExponent, Fin.cases_zero]
  · simp only [fiveExponents_succ, tailExponent, Fin.cases_succ]

private theorem endpointLaurent_tail (B : ℕ) (e : Fin 4 → ℕ) :
    endpointLaurent (AddMonoidAlgebra.single (tailExponent B e) 1) =
      endpointLaurent (AddMonoidAlgebra.single (Pi.single 0 1) 1) ^ B *
        ∏ l, endpointLaurent (AddMonoidAlgebra.single (Pi.single l.succ 1) 1) ^ e l := by
  have hp := congrArg endpointLaurent (tailPowers_laurent B e).symm
  simp only [tailPowers, map_mul, map_pow, map_prod] at hp
  have h0 := congrArg (fun x : LaurentRing ↦ endpointLaurent x ^ B) (polynomialToLaurent_X 0)
  have hn := Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin 4))) rfl
    (fun l _ ↦ congrArg (fun x : LaurentRing ↦ endpointLaurent x ^ e l) (polynomialToLaurent_X l.succ))
  exact hp.trans (congrArg₂ (· * ·) h0 hn)

private def endpointHom : S₆ PfaffianField →+*
    Sec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) :=
  endpointChart.toRingHom.comp (dehomogPoly PfaffianField 5 0).toRingHom

private theorem endpointHom_C (c : PfaffianField) : endpointHom (MvPolynomial.C c) = endpointLeft c := by
  change endpointChart (dehomogPoly PfaffianField 5 0 (MvPolynomial.C c)) = _
  simp only [dehomogPoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  exact endpointChart_C c

private theorem endpointHom_X_zero : endpointHom (MvPolynomial.X 0) = 1 := by
  change endpointChart (dehomogPoly PfaffianField 5 0 (MvPolynomial.X 0)) = _
  rw [dehomogPoly_X_self, map_one]

private theorem endpointHom_X_one : endpointHom (MvPolynomial.X 1) =
    endpointLaurent (AddMonoidAlgebra.single (Pi.single 0 1) 1) := by
  change endpointChart (dehomogPoly PfaffianField 5 0 (MvPolynomial.X ((0 : Fin 6).succAbove 0))) = _
  rw [dehomogPoly_X_succAbove]
  exact endpointChart_X 0

private theorem endpointHom_Y (l : Fin 4) : endpointHom (Y l) =
    endpointLaurent (AddMonoidAlgebra.single (Pi.single l.succ 1) 1) := by
  change endpointChart (dehomogPoly PfaffianField 5 0 (Y l)) = _
  rw [Y, succAbove_zero_succ l, dehomogPoly_X_succAbove]
  exact endpointChart_X l.succ

private theorem endpointHom_monomial (A B : ℕ) (e : Fin 4 → ℕ) (c : PfaffianField) :
    endpointHom (MvPolynomial.monomial (sixExponents A B e) c) =
      endpointLeft c * endpointLaurent (AddMonoidAlgebra.single (tailExponent B e) 1) := by
  rw [← sixMonomial_eq]
  simp only [map_mul, map_pow, map_prod, endpointHom_C, endpointHom_X_zero, one_pow,
    mul_one, endpointHom_X_one, endpointHom_Y]
  rw [mul_assoc, endpointLaurent_tail]

private theorem endpointHom_denominator (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (a b : ℕ) :
    endpointHom (stageDenominator G hG 4 a b) =
      endpointLaurent (AddMonoidAlgebra.single (tailExponent b (fun l ↦ hG.d l * (a + b - 1))) 1) := by
  have he : stageDenominator G hG 4 a b = MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
      ∏ l, Y l ^ (hG.d l * (a + b - 1)) := by
    unfold stageDenominator; congr 1
  rw [he]
  simp only [map_mul, map_pow, map_prod, endpointHom_X_zero, one_pow, one_mul,
    endpointHom_X_one, endpointHom_Y]
  exact (endpointLaurent_tail b _).symm

private theorem endpointLaurent_inverse (m : LaurentExponent) :
    Ring.inverse (endpointLaurent (AddMonoidAlgebra.single m 1)) =
      endpointLaurent (AddMonoidAlgebra.single (-m) 1) := by
  change Ring.inverse (endpointLaurent ((monomialUnit m : LaurentRingˣ) : LaurentRing)) =
    endpointLaurent (((monomialUnit m)⁻¹ : LaurentRingˣ) : LaurentRing)
  rw [← (monomialUnit m).isUnit.map_ringInverse endpointLaurent, Ring.inverse_unit]

private theorem endpoint_monomial_scalar (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (a b A B : ℕ)
    (e : Fin 4 → ℕ) (c : PfaffianField) :
    endpointHom (MvPolynomial.monomial (sixExponents A B e) c) *
      Ring.inverse (endpointHom (stageDenominator G hG 4 a b)) =
      endpointLeft c * endpointLaurent
        (AddMonoidAlgebra.single (tailExponent B e - tailExponent b (fun l ↦ hG.d l * (a + b - 1))) 1) := by
  rw [endpointHom_monomial, endpointHom_denominator, endpointLaurent_inverse, mul_assoc,
    ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, ← sub_eq_add_neg]

private theorem endpoint_coefficients :
    endpointChart.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl } = endpointLeft :=
  AlgHom.ext endpointChart_C

private theorem endpoint_volume :
    exteriorPower.ιMulti _ 5 (fun i ↦ KaehlerDifferential.D GenericField _ (endpointChart (MvPolynomial.X i))) =
      deRhamMap endpointLaurent 5 laurentVolume := by
  rw [laurentVolume, deRhamMap_ιMulti]
  simp only [coordinateDifferential, kaehlerMap_D, ← endpointChart_X]

private theorem endpoint_monomial_form (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (a b A B : ℕ)
    (e : Fin 4 → ℕ) (c : PfaffianField) (β : deRhamModule GenericField PfaffianField 2) :
    standardStageTopForm G hG a b (MvPolynomial.monomial (sixExponents A B e) c) β =
    deRhamWedge GenericField _ 2 5
      (deRhamMap endpointLeft 2 (c • β))
      (deRhamMap endpointLaurent 5
        (AddMonoidAlgebra.single (tailExponent B e - tailExponent b (fun l ↦ hG.d l * (a + b - 1))) (1 : GenericField) • laurentVolume)) := by
  have h0 := productChartFractionOn_zero_smul
    (projectiveProductCover.inter (id : Fin 6 → Fin 6))
    (opensInter_le projectiveProductCover.open_ (id : Fin 6 → Fin 6) (0 : Fin 6))
    (stageDenominator G hG 4 a b) (MvPolynomial.monomial (sixExponents A B e) c) β
  have h1 : (endpointHom (MvPolynomial.monomial (sixExponents A B e) c) *
        Ring.inverse (endpointHom (stageDenominator G hG 4 a b))) •
      deRhamWedge GenericField _ 2 5
        (deRhamMap (endpointChart.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
        (exteriorPower.ιMulti _ 5 (fun i ↦ KaehlerDifferential.D GenericField _ (endpointChart (MvPolynomial.X i)))) =
      (endpointLeft c * endpointLaurent
        (AddMonoidAlgebra.single (tailExponent B e - tailExponent b (fun l ↦ hG.d l * (a + b - 1))) 1)) •
      deRhamWedge GenericField _ 2 5 (deRhamMap endpointLeft 2 β) (deRhamMap endpointLaurent 5 laurentVolume) :=
    congrArg₂ (· • ·) (endpoint_monomial_scalar G hG a b A B e c)
      (congrArg₂ (fun u v ↦ deRhamWedge GenericField _ 2 5 u v)
        (congrArg (fun f ↦ deRhamMap f 2 β) endpoint_coefficients) endpoint_volume)
  exact h0.trans (h1.trans (deRhamWedge_smul_pair endpointLeft endpointLaurent 2 5 c _ β laurentVolume))

private theorem laurentFormResidue_single_volume (m : LaurentExponent) :
    laurentFormResidue (AddMonoidAlgebra.single m (1 : GenericField) • laurentVolume) =
      if m = residueExponent then 1 else 0 := by
  have hvc : volumeCoefficient (AddMonoidAlgebra.single m (1 : GenericField) • laurentVolume) =
      AddMonoidAlgebra.single m (1 : GenericField) :=
    (map_smul volumeCoefficient _ _).trans
      ((congrArg (AddMonoidAlgebra.single m (1 : GenericField) • ·) volumeCoefficient_laurentVolume).trans
        (mul_one _))
  exact (congrArg (fun f : LaurentRing ↦ laurentResidue (K := GenericField) f.coeff) hvc).trans
    (laurentResidue_single m 1)

private theorem endpoint_monomial_residue (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (a b A B : ℕ)
    (e : Fin 4 → ℕ) (c : PfaffianField) (β : deRhamModule GenericField PfaffianField 2) :
    laurentResidue (K := GenericField) (QcrGysinBTProductEval.productExpansion
      (standardStageTopForm G hG a b (MvPolynomial.monomial (sixExponents A B e) c) β)) =
      if tailExponent B e - tailExponent b (fun l ↦ hG.d l * (a + b - 1)) = residueExponent then c • β else 0 := by
  refine (congrArg (fun ω ↦ laurentResidue (K := GenericField)
      (QcrGysinBTProductEval.productExpansion ω))
      (endpoint_monomial_form G hG a b A B e c β)).trans ?_
  refine (productExpansion_direct (c • β) _).trans ?_
  refine (congrArg (· • (c • β)) (laurentFormResidue_single_volume _)).trans ?_
  split_ifs
  · exact one_smul GenericField (c • β)
  · exact zero_smul GenericField (c • β)

private theorem sixExponents_eta (e : Fin 6 →₀ ℕ) :
    sixExponents (e 0) (e 1) (fun l ↦ e (Fin.natAdd 2 l)) = e := by
  ext i
  refine Fin.cases (sixExponents_zero _ _ _) (fun i' ↦ Fin.cases (sixExponents_one _ _ _)
    (fun k ↦ ?_) i') i
  have hk : k.succ.succ = Fin.natAdd 2 k := Fin.ext (Nat.add_comm k.val 2)
  rw [hk]
  exact sixExponents_normal _ _ _ k

private theorem int_sub_eq_neg_one {x y : ℕ} (h : (x : ℤ) - (y : ℤ) = -1) :
    x = y - 1 := by
  have h1 : ((x + 1 : ℕ) : ℤ) = (y : ℤ) := by
    rw [Nat.cast_add, Nat.cast_one, sub_eq_iff_eq_add.mp h, neg_add_cancel_comm]
  rw [← Int.ofNat.inj h1, Nat.add_sub_cancel]

private theorem nat_sub_one_cast_sub {y : ℕ} (hy : 0 < y) :
    ((y - 1 : ℕ) : ℤ) - (y : ℤ) = -1 := by
  have hy1 : (y - 1) + 1 = y := Nat.sub_add_cancel hy
  conv_lhs => rhs; rw [← hy1]
  rw [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub, sub_self, zero_sub]

private theorem residue_exponent_iff (a b A B n : ℕ) (N e : Fin 4 → ℕ)
    (ha : 0 < a) (hb : 0 < b) (hN : ∀ l, 0 < N l)
    (hdeg : a + b + ∑ l, N l = n + 6) (hmon : A + B + ∑ l, e l = n) :
    tailExponent B e - tailExponent b N = residueExponent ↔
      sixExponents A B e = sixExponents (a - 1) (b - 1) (fun l ↦ N l - 1) := by
  constructor
  · intro ht
    have hb' : B = b - 1 := int_sub_eq_neg_one (congrFun ht 0)
    have hn' : e = fun l ↦ N l - 1 := funext fun l ↦ int_sub_eq_neg_one (congrFun ht l.succ)
    have hsum : (∑ l, N l) = (∑ l, (N l - 1)) + 4 := by
      calc
        _ = ∑ l, ((N l - 1) + 1) := Finset.sum_congr rfl fun l _ ↦ (Nat.sub_add_cancel (hN l)).symm
        _ = _ := by rw [Finset.sum_add_distrib]; rfl
    have hdeg' : ((a - 1) + (b - 1) + ∑ l, (N l - 1)) + 6 = n + 6 := by
      calc
        ((a - 1) + (b - 1) + ∑ l, (N l - 1)) + 6
          = ((a - 1) + (b - 1) + ∑ l, (N l - 1)) + (1 + 1 + 4) := rfl
        _ = ((a - 1) + 1) + ((b - 1) + 1) + ((∑ l, (N l - 1)) + 4) := by ac_rfl
        _ = a + b + ∑ l, N l := by rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, ← hsum]
        _ = n + 6 := hdeg
    have ha' : A = a - 1 := by
      have h2 : (a - 1) + (b - 1) + ∑ l, (N l - 1) = n := Nat.add_right_cancel hdeg'
      have h1 : A + ((b - 1) + ∑ l, (N l - 1)) = (a - 1) + ((b - 1) + ∑ l, (N l - 1)) := by
        calc A + ((b - 1) + ∑ l, (N l - 1)) = A + B + ∑ l, e l := by rw [hb', hn', Nat.add_assoc]
          _ = n := hmon
          _ = (a - 1) + (b - 1) + ∑ l, (N l - 1) := h2.symm
          _ = (a - 1) + ((b - 1) + ∑ l, (N l - 1)) := Nat.add_assoc _ _ _
      exact Nat.add_right_cancel h1
    exact (sixExponents_eq_iff _ _ _ _ _ _).mpr ⟨ha', hb', hn'⟩
  · intro ht
    obtain ⟨_, hb', hn'⟩ := (sixExponents_eq_iff _ _ _ _ _ _).mp ht
    rw [hb', hn']
    funext i
    exact Fin.cases (nat_sub_one_cast_sub hb) (fun l ↦ nat_sub_one_cast_sub (hN l)) i

private theorem support_exponent_iff (a b n : ℕ) (N : Fin 4 → ℕ)
    (ha : 0 < a) (hb : 0 < b) (hN : ∀ l, 0 < N l)
    (hdeg : a + b + ∑ l, N l = n + 6) (P : S₆ PfaffianField) (hP : P.IsHomogeneous n)
    (u : Fin 6 →₀ ℕ) (hu : u ∈ P.support) :
    tailExponent (u 1) (fun l ↦ u (Fin.natAdd 2 l)) - tailExponent b N = residueExponent ↔
      u = sixExponents (a - 1) (b - 1) (fun l ↦ N l - 1) := by
  have heta := sixExponents_eta u
  have hd : u.degree = n := (hP.degree_eq_sum_deg_support hu).symm
  have hm : u 0 + u 1 + ∑ l : Fin 4, u (Fin.natAdd 2 l) = n :=
    (sixExponents_degree _ _ _).symm.trans ((congrArg (fun v : Fin 6 →₀ ℕ ↦ v.degree) heta).trans hd)
  have ht := residue_exponent_iff a b (u 0) (u 1) n N (fun l ↦ u (Fin.natAdd 2 l)) ha hb hN hdeg hm
  simpa only [heta] using ht

private theorem coeff_smul_sum (P : S₆ PfaffianField) (v : Fin 6 →₀ ℕ)
    (β : HodgeComputer.CechDeRham.deRhamModule GenericField PfaffianField 2) :
    (∑ u ∈ P.support, if u = v then P.coeff u • β else 0) = P.coeff v • β := by
  have hc := congrArg (fun Q : S₆ PfaffianField ↦ Q.coeff v • β) P.as_sum
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_smul, ite_smul, zero_smul] at hc
  exact hc.symm

private theorem standardStageTopForm_sum {ι : Type} (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (a b : ℕ) (S : Finset ι) (f : ι → S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) :
    standardStageTopForm G hG a b (∑ i ∈ S, f i) β = ∑ i ∈ S, standardStageTopForm G hG a b (f i) β := by
  simp only [standardStageTopForm, productChartFractionOn, map_sum, Finset.sum_mul, Finset.sum_smul]

private theorem endpoint_residue_coefficient (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) (P : S₆ PfaffianField) (hP : P.IsHomogeneous n)
    (hdeg : a + b + ∑ l, hG.d l * (a + b - 1) = n + 6)
    (β : deRhamModule GenericField PfaffianField 2) :
    laurentResidue (K := GenericField) (QcrGysinBTProductEval.productExpansion (standardStageTopForm G hG a b P β)) =
      P.coeff (sixExponents (a - 1) (b - 1) (fun l ↦ hG.d l * (a + b - 1) - 1)) • β := by
  have hN (l : Fin 4) : 0 < hG.d l * (a + b - 1) :=
    Nat.mul_pos (hG.degree_pos l)
      (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.add_le_add ha hb)))
  have hsum : standardStageTopForm G hG a b P β =
      ∑ u ∈ P.support, standardStageTopForm G hG a b (MvPolynomial.monomial u (P.coeff u)) β :=
    (congrArg (fun Q : S₆ PfaffianField ↦ standardStageTopForm G hG a b Q β) P.as_sum).trans
      (standardStageTopForm_sum G hG a b P.support (fun u ↦ MvPolynomial.monomial u (P.coeff u)) β)
  rw [hsum, map_sum, map_sum]
  trans ∑ u ∈ P.support,
    if u = sixExponents (a - 1) (b - 1) (fun l ↦ hG.d l * (a + b - 1) - 1) then P.coeff u • β else 0
  · apply Finset.sum_congr rfl
    intro u hu
    have hm := endpoint_monomial_residue G hG a b (u 0) (u 1) (fun l ↦ u (Fin.natAdd 2 l)) (P.coeff u) β
    rw [sixExponents_eta] at hm
    have hh := support_exponent_iff a b n (fun l ↦ hG.d l * (a + b - 1)) ha hb hN hdeg P hP u hu
    simpa only [hh] using hm
  · exact coeff_smul_sum P _ β

private theorem transformed_deg_arith {a s t : ℕ} (ha : 7 ≤ a) :
    a + a + (s + t) = (a + a + s - 6 + t) + 6 := by
  have h6 : 6 ≤ a + a + s :=
    le_trans (show 6 ≤ 7 by decide) (ha.trans ((Nat.le_add_right a a).trans (Nat.le_add_right _ s)))
  calc
    a + a + (s + t) = a + a + s + t := (Nat.add_assoc _ _ _).symm
    _ = a + a + s - 6 + 6 + t := congrArg (· + t) (Nat.sub_add_cancel h6).symm
    _ = (a + a + s - 6 + t) + 6 := Nat.add_right_comm _ 6 t

private theorem transformed_homogeneous (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (h : BoundedNumerator PfaffianField hG.d) :
    ∃ n, (homogeneousNumerator h (coordinatePole h) (coordinatePole h) *
        ∏ k, coordinateQuotient hG.H hG.d (coordinatePole h) (coordinatePole h) k).IsHomogeneous n ∧
      coordinatePole h + coordinatePole h + (∑ k, hG.d k * (coordinatePole h + coordinatePole h - 1)) = n + 6 := by
  let a := coordinatePole h
  let n₀ := a + a + ∑ k, hG.d k - 6
  let δ : Fin 4 → ℕ := fun k ↦ hG.d k * (a + a - 1 - 1)
  have hp : (homogeneousNumerator h a a).IsHomogeneous n₀ :=
    homogeneousNumerator_isHomogeneous hG.d h a a
      (fun m hm ↦ (coordinatePole_bounds h m hm).1) (fun m hm ↦ (coordinatePole_bounds h m hm).2)
  have hq : (∏ k, coordinateQuotient hG.H hG.d a a k).IsHomogeneous (∑ k, δ k) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun k _ ↦ coordinateQuotient_homogeneous hG a a k
  refine ⟨n₀ + ∑ k, δ k, hp.mul hq, ?_⟩
  have hs : (∑ k, hG.d k * (a + a - 1)) = (∑ k, hG.d k) + ∑ k, δ k :=
    (Finset.sum_congr rfl fun k _ ↦ mul_sub_one_split (coordinatePole_pos h) (coordinatePole_pos h)).trans
      Finset.sum_add_distrib
  change a + a + (∑ k, hG.d k * (a + a - 1)) = (n₀ + ∑ k, δ k) + 6
  rw [hs]
  exact transformed_deg_arith (Nat.le_add_right 7 _)

/-- The monic fraction trace is the horizontal top coefficient, with unit `+1`
for the frozen Euler orientations and ordered standard cover. -/
theorem monicFractionClass_evaluation (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (β : deRhamModule GenericField PfaffianField 2) (h : BoundedNumerator PfaffianField hG.d) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
      (monicFractionClass G hG β h) = embedP (topMonicCoeff h (-1) • β) := by
  rw [monicFractionClass_eq_stageTopClass_four, stageTopClass_four_evaluation]
  obtain ⟨n, hnum, hdeg⟩ := transformed_homogeneous G hG h
  exact (congrArg embedP (endpoint_residue_coefficient G hG (coordinatePole h) (coordinatePole h) n
    (coordinatePole_pos h) (coordinatePole_pos h) _ hnum hdeg β)).trans
      (congrArg (fun c : PfaffianField ↦ embedP (c • β)) (monic_transformed_numerator_coefficient G hG h))

end QcrGysinBTMonicProjectiveTraceEnd

end

end

section

/-!
# Evaluation of the concrete monic fraction class

The frozen projective trace evaluates the monic fraction with unit `+1`.
The numerator bridge identifies its Laurent coefficient with the residue
of the finite curve trace, giving the unconditional evaluation interface.
-/

noncomputable section

open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrTraceForm
open QcrGysinBTTheorem QcrGysinClass QcrHypersurfaceResidue QcrGysinBTStdSeal
open QcrGysinBTMonicCover QcrGysinBTNumeratorBridge
open QcrGysinBTMonicProjectiveTraceComplete QcrGysinBTMonicProjectiveTraceEnd

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] kunnethPushforward

namespace QcrGysinBTMonicTraceEval

/-- The monic projective fraction associated to an overlap three-form. -/
def concreteMonicFractionClass
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    H_dR sAmbientP5L hAmbientP5L 12 :=
  monicFractionClass monicHomogPoly concreteMonicData canonicalPfaffianTwoForm
    (boundedRegularNumerator θ)

/-- Product residue evaluates the fraction as the residue of the finite curve trace. -/
theorem concreteMonicFractionClass_eval
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    QcrGysinBTProductEvalClose.prodResidueH (concreteMonicFractionClass θ) =
      QcrGysinBinding.ratFuncResidueClass (QcrGysinBTFourNormal.finiteCurveTrace θ) :=
  calc
    _ = kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
        (concreteMonicFractionClass θ) :=
      LinearMap.congr_fun (show QcrGysinBTProductEvalClose.prodResidueH =
        kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
          from rfl) _
    _ = _ := (monicFractionClass_evaluation monicHomogPoly concreteMonicData
      canonicalPfaffianTwoForm (boundedRegularNumerator θ)).trans
        (coeff_neg_one_boundedRegularNumerator_eq_ratFuncResidueClass θ)

end QcrGysinBTMonicTraceEval

end

end

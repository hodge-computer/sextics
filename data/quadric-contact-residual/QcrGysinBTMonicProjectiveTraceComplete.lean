import Proposal.QcrGysinBTMonicProjectiveTraceFinal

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

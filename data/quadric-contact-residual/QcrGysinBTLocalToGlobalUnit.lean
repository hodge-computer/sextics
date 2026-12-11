import Proposal.QcrGysinBTGlobalCurveGysinQuasiIso
import Proposal.QcrGysinBTGlobalOuterPrism
import Proposal.QcrGysinBTMatrixUnionDet
import Proposal.QcrGysinClassClosing

/-!
# Degree-zero normal coefficients and fundamental-class uniqueness

The coefficient normalization is positive. The finite-cover uniqueness argument
uses supported degree six, before applying the right-cup projection formula.

This file supplies the affine calculation and the downstream reductions. The
comparison of `augmentationFiberToSupportEquiv` with
`finiteAffineSupportRestrict` on regular charts remains to be proved; the
unconditional global unit theorem is not established here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClassClosing QcrTraceFormInstance
open QcrGysinClass hiding sX hX
open QcrHypersurfaceBridge (sX hX)
open QcrGysinBTCoherentRow QcrGysinBTCoherentRowCompat
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinQuasiIso
open QcrGysinBTGlobalOuterRoof QcrGysinBTGlobalOuterFiber
open QcrGysinBTGlobalOuterSupport QcrGysinBTGlobalOuterPrism
open QcrGysinBTGlobalOuterConcentrated
open QcrGysinBT QcrTraceForm QcrGysinBTNormalCup QcrGysinBinding

namespace QcrGysinBTLocalToGlobalUnit

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] positiveNormalRowMap genFracToCoherentTwo
attribute [local irreducible] positiveCoherentUnitCochain

section UnitCochain

variable {K : Type} [Field K] {X Z : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K))

/-- The constant unit, in total degree zero on an indexed family. -/
def familyUnit {k : ℕ} (W : Fin k → X.Opens) :
    (familyBicomplex s W).totObj 0 := fun p q h ↦ by
  have hp : p = 0 := by have := h.down; omega
  have hq : q = 0 := by have := h.down; omega
  subst p q
  exact fun _ ↦ deRhamOne (K := K)

/-- The family unit is closed, including its alternating Čech component. -/
theorem familyUnit_closed {k : ℕ} (W : Fin k → X.Opens) :
    (familyBicomplex s W).totD 0 (familyUnit s W) = 0 := by
  funext p q h α
  cases p with
  | zero =>
    have hq : q = 1 := by have := h.down; omega
    subst q
    rw [KBicomplex.totD_zero_succ]
    change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
      deRhamSecRes s (opensInter_le_face W α i) 0 (deRhamOne (K := K))) = 0
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one,
      pow_one, neg_smul, deRhamMap_one, add_neg_cancel]
  | succ p =>
    have hp : p = 0 := by have := h.down; omega
    have hq : q = 0 := by have := h.down; omega
    subst p q
    rw [KBicomplex.totD_succ_zero]
    exact deRhamOne_closed

end UnitCochain

section NormalCoefficient

variable {K : Type} [Field K] {X Z : Scheme}
variable {s : X ⟶ Spec (CommRingCat.of K)} {m k : ℕ}
variable {V : Fin m → X.Opens} {W : Fin k → X.Opens}
variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable (D : CoherentNormalData s V iZ hZ W)

/-- Restricting the normal unit uses exactly the frozen coefficient restriction. -/
theorem normalUnit_restrict {U T : X.Opens} (h : T ≤ U) :
    D.map 0 T (deRhamOne (K := K)) =
      coherentRes s V 3 h (D.map 0 U (deRhamOne (K := K))) := by
  simpa only [deRhamMap_one] using D.res 0 h (deRhamOne (K := K))

/-- The normal unit is closed in the retained row. -/
theorem normalUnitRow_closed (U : X.Opens) :
    (cohomologyRow (augFixedBicomplex s V U) 3).totD 6
      (D.rowSlot 0 U (deRhamOne (K := K))) = 0 := by
  rw [D.rowSlot_diff 0 U (deRhamOne (K := K))]
  rw [deRhamOne_closed, map_zero]

/-- The degree-six class of the normal unit on an ambient open. -/
def normalUnitRowClass (U : X.Opens) :
    (cohomologyRow (augFixedBicomplex s V U) 3).tot.H 6 :=
  (cohomologyRow (augFixedBicomplex s V U) 3).tot.mkH 6
    (D.rowSlot 0 U (deRhamOne (K := K))) (normalUnitRow_closed D U)

/-- The outer degree-zero component is the normal map on the unit form. -/
theorem outerNormalChainMap_one (α : Fin 1 → Fin k) :
    ((outerNormalChainMap D).f 0
      (familyUnit (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))) 6 0 ⟨rfl⟩ α =
        D.rowSlot 0 (opensInter W α) (deRhamOne (K := K)) := by
  let B := (((augSections s V).row 3).total.outer W)
  let u := familyUnit (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)
  let y : (QcrGysinBTHodge.shiftRow B 6).totObj 0 :=
    (normalTargetOuter s V W).totMap.f 0
      (D.outerBicomplexMap.totMap.f 0 ((sourceFamilyComparison s iZ W).totMap.f 0 u))
  have he : (outerNormalChainMap D).f 0 u =
      QcrGysinBTHodge.shiftRowInclFun B 6 0 y := rfl
  have hv := congrArg (fun z : B.totObj 6 ↦ z 6 0 ⟨rfl⟩ α) he
  have hs := congrFun (QcrGysinBTHodge.shiftRowInclFun_add B 6 0 y 0 0 ⟨rfl⟩) α
  have hy : y 0 0 ⟨rfl⟩ α = D.rowSlot 0 (opensInter W α)
      (deRhamSecRes (iZ ≫ s) (preimageInter iZ W α).ge 0 (deRhamOne (K := K))) := rfl
  exact hv.trans (hs.trans (hy.trans (congrArg (D.rowSlot 0 (opensInter W α))
    (deRhamMap_one (secRes (iZ ≫ s) (preimageInter iZ W α).ge)))))

end NormalCoefficient

section AffineUnit

variable {K : Type} [Field K] [CharZero K] {X Z : Scheme}
variable [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ}
variable (V : Fin m → X.Opens) (hV : ∀ i, IsAffineOpen (V i))
variable {U : X.Opens} (hTop : IsAffineOpen (⊤ : X.Opens))
variable (hcov : ⨆ i, V i = U) (t : Fin 3 → Sec s ⊤)
variable (ht : ⊤ ⊓ U = ⨆ i, basicOpenFam s t i)
variable {W : Fin k → X.Opens} {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable (D : CoherentNormalData s V iZ hZ W)

/-- The stated degree-zero coefficient hypothesis gives the full positive unit cochain. -/
theorem rowSlot_one_eq_positiveCoherentUnitCochain
    (hunit : D.rowSlot 0 ⊤ (deRhamOne (K := K)) 3 3 ⟨rfl⟩ ⟨rfl⟩ =
      positiveCoherentUnitCochain s V hV hTop hcov t ht 3 3 ⟨rfl⟩ ⟨rfl⟩) :
    D.rowSlot 0 ⊤ (deRhamOne (K := K)) =
      positiveCoherentUnitCochain s V hV hTop hcov t ht := by
  funext p c h e
  obtain ⟨rfl⟩ := e
  have hp : p = 3 := by have := h.down; omega
  subst p
  exact hunit

/-- Passing to cohomology preserves the positive unit normalization. -/
theorem normalUnitRowClass_eq_positiveCoherentUnitClass
    (hunit : D.rowSlot 0 ⊤ (deRhamOne (K := K)) 3 3 ⟨rfl⟩ ⟨rfl⟩ =
      positiveCoherentUnitCochain s V hV hTop hcov t ht 3 3 ⟨rfl⟩ ⟨rfl⟩) :
    normalUnitRowClass D ⊤ = positiveCoherentUnitClass s V hV hTop hcov t ht := by
  rw [positiveCoherentUnitClass_representative]
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (rowSlot_one_eq_positiveCoherentUnitCochain s V hV hTop hcov t ht D hunit))

/-- The affine geometric comparison sends the normal unit to the fundamental
class with sign `+1`. -/
theorem normalUnitRowClass_geometric [Z.IsSeparated] [IsAffine Z]
    (sZ : Z ⟶ Spec (CommRingCat.of K)) {d : ℕ}
    (b : Module.Basis (Fin d) (Sec s ⊤) (KaehlerDifferential K (Sec s ⊤)))
    (hreg : IsPermRegular (Sec s ⊤) t)
    (eZ : Sec sZ ⊤ ≃ₐ[K] (Sec s ⊤ ⧸ Ideal.span (Set.range t)))
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup s t).toScheme))
    (hunit : D.rowSlot 0 ⊤ (deRhamOne (K := K)) 3 3 ⟨rfl⟩ ⟨rfl⟩ =
      positiveCoherentUnitCochain s V hV hTop hcov t ht 3 3 ⟨rfl⟩ ⟨rfl⟩) :
    (affineSupportCoherentEquiv s V hV hTop hcov t ht b hreg hX hOff 6).symm
      (normalUnitRowClass D ⊤) = localRegularImmersionClass s hTop t hX hOff :=
  (congrArg (affineSupportCoherentEquiv s V hV hTop hcov t ht b hreg hX hOff 6).symm
    (normalUnitRowClass_eq_positiveCoherentUnitClass s V hV hTop hcov t ht D hunit)).trans
      (positiveCoherentUnitClass_geometric s sZ V hV hTop hcov t ht b hreg eZ hX hOff hZ)

end AffineUnit

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR_pullback H_dR_support_cup_right
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

/-- A chart contained in the complement has zero supported restriction in every degree. -/
theorem chart_restrict_eq_zero_of_le (k : Fin curveCover.m)
    (hk : curveCover.open_ k ≤ U_C) (n : ℤ)
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC n) :
    finiteAffineSupportRestrict curveCover U_C CW sAmbientXL hAmbient hUC n k z = 0 := by
  have he : ((affineIntersectionCoverSystem curveCover).complementSystem U_C CW).open_
      (affineChartLabel curveCover k) =
        (affineIntersectionCoverSystem curveCover).open_ (affineChartLabel curveCover k) := by
    change U_C ⊓ (affineIntersectionCoverSystem curveCover).open_
      (affineChartLabel curveCover k) = _
    have hO : (affineIntersectionCoverSystem curveCover).open_
        (affineChartLabel curveCover k) = curveCover.open_ k :=
      affineIntersection_open_chart curveCover k
    exact inf_eq_right.mpr (hO.le.trans hk)
  exact ((finiteAffineSupportInclusion curveCover U_C CW).support_subsingleton_of_open_eq
    sAmbientXL (affineChartLabel curveCover k) he n).elim _ _

/-- Purity in degree six makes the frozen chart restrictions determine the class. -/
theorem eq_gammaSupported_of_chart_restrictions
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (hz : ∀ k : Fin curveCover.m,
      finiteAffineSupportRestrict curveCover U_C CW sAmbientXL hAmbient hUC 6 k z =
        curveLocalClass k) :
    z = gammaSupported := by
  have h := existsUnique_gluedSupportClass sAmbientXL curveCover U_C CW
    hAmbient hUC 6 curveCover_purity curveLocalClass curveLocalClass_compatible
  exact h.unique hz gammaSupported_restrict

/-- The full global map has the required unit as soon as its geometric chart
restrictions have been identified. This retains that comparison as an explicit
hypothesis. -/
theorem globalGysinFromData_one_eq_gammaSupported_of_chart_restrictions
    (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i))
    (D : CoherentNormalData sAmbientXL CW.toAmbient iC hCurve curveCover.open_)
    (haff : ∀ i, IsAffineOpen (iC ⁻¹ᵁ curveCover.open_ i))
    (hcov : ⨆ i, iC ⁻¹ᵁ curveCover.open_ i = ⊤)
    (unit : H_dR (iC ≫ sAmbientXL) hCurve 0)
    (hchart : ∀ k : Fin curveCover.m,
      finiteAffineSupportRestrict curveCover U_C CW sAmbientXL hAmbient hUC 6 k
        (globalGysinFromData sAmbientXL U_C CW.toAmbient CW.toAmbient_le
          CW.toAmbient_isAffine CW.toAmbient_iSup curveCover ρ hρ D
          curveCover_outerConcentrated haff hcov hAmbient hUC 0 unit) = curveLocalClass k) :
    globalGysinFromData sAmbientXL U_C CW.toAmbient CW.toAmbient_le
      CW.toAmbient_isAffine CW.toAmbient_iSup curveCover ρ hρ D
      curveCover_outerConcentrated haff hcov hAmbient hUC 0 unit = gammaSupported :=
  eq_gammaSupported_of_chart_restrictions _ hchart

/-- Pullback depends only on the underlying morphism. -/
private theorem pullback_hom_congr {K : Type} [CommRing K] {X Y : Scheme}
    [X.IsSeparated] [Y.IsSeparated] {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f g : X ⟶ Y} (h : f = g)
    (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR_pullback hf hX hY n = H_dR_pullback hg hX hY n := by
  cases h
  rfl

/-- The incidence pullback of a class from the hypersurface is the actual
curve-to-hypersurface pullback. -/
theorem curvePullback_ambientPullback (alpha : H_dR sX hX 4) :
    H_dR_pullback iC_comp_sAmbientXL hCurve hAmbient 4
      (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha) =
        H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha := by
  have hc := H_dR_pullback_comp iC_comp_sAmbientXL ambientProductData.h₂
    hCurve hAmbient hX 4
  rw [← LinearMap.comp_apply, ← hc]
  exact LinearMap.congr_fun
    (pullback_hom_congr iC_comp_prX
      ((Category.assoc iC prX sX).trans
        ((congrArg (iC ≫ ·) prX_comp_sX).trans iC_comp_sAmbientXL))
      curveToX_comp_sX hCurve hX 4) alpha

/-- Once the unit and a right-cup projection formula are known, the source
identity follows without applying degree-six uniqueness in degree ten. -/
theorem hsource_X_of_unit_and_cup_right
    (G : ∀ n : ℕ, H_dR curveToK hCurve n →ₗ[GenericField]
      H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC (Int.ofNat (n + 6)))
    (unit : H_dR curveToK hCurve 0)
    (hunit : G 0 unit = gammaSupported)
    (hproj : ∀ a : H_dR sAmbientXL hAmbient 4,
      G 4 (H_dR_pullback iC_comp_sAmbientXL hCurve hAmbient 4 a) =
        H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
          (G 0 unit) a) :
    ∀ alpha : H_dR sX hX 4, incidenceSupportedCup alpha =
      G 4 (H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha) := by
  intro alpha
  have hp := hproj (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)
  rw [curvePullback_ambientPullback, hunit] at hp
  exact hp.symm

end QcrGysinBTLocalToGlobalUnit

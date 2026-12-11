import Proposal.QcrGysinBTSealed

/-!
# QcrGysinBTHodge

Consolidated module combining: `QcrGysinBTTheorem`, `QcrGysinBTHodge`.
-/

set_option autoImplicit false

section

/-!
# Gysin projection formulas and Künneth trace compatibility

The logarithmic residue–cup identity is transported through the mapping-fiber
and cohomology equivalences defining smooth-divisor Gysin. Graded commutation
with affine coefficient classes gives the left projection formula and the
concrete hypersurface Gysin–Künneth trace identity, including classes with
support on the incidence curve.

The identification of the projective trace with finite differential trace
followed by Laurent residue remains to be proved.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham QcrHypersurfaceResidue QcrGysinBTSealed

namespace QcrGysinBTTheorem

universe u

private theorem ofNat_add_one_sub_one (n : ℕ) : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
  change ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ)
  omega

private theorem ofNat_add_shift (m n : ℕ) :
    Int.ofNat (m + 2) + Int.ofNat n = Int.ofNat (m + n + 2) := by
  change ((m + 2 : ℕ) : ℤ) + (n : ℤ) = ((m + n + 2 : ℕ) : ℤ)
  omega

private theorem objEq_trans_apply {K : Type u} [CommRing K] (A : KComplex.{u, u} K)
    {a b c : ℤ} (hab : a = b) (hbc : b = c) (x : A.obj a) :
    A.objEq hbc (A.objEq hab x) = A.objEq (hab.trans hbc) x := by
  subst b
  subst c
  rfl

private theorem H_dR_equiv_cast {K : Type u} [Field K]
    {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (V : FinAffineCover X)
    {a b : ℤ} (h : a = b) (x : (cechDeRhamComplex sX V).H a) :
    H_dR_equiv sX hX V b ((cechDeRhamComplex sX V).H_equiv h x) =
      H_dR_cast sX hX h (H_dR_equiv sX hX V a x) := by
  subst b
  rfl

section DivisorProjection

variable {K : Type u} [Field K] [CharZero K]
variable {M U Z : Scheme.{u}} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable {sM : M ⟶ Spec (CommRingCat.of K)}
variable {sU : U ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)}
variable {j : U ⟶ M} {i : Z ⟶ M}
variable {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
variable (D : SmoothDivisorData (K := K) hj hi)

omit [CharZero K] in
private theorem logObjEq_ofNat {a b : ℕ} (h : a = b) (x : D.logBicomplex.totObj a) :
    D.logComplex.objEq (congrArg Int.ofNat h) x = cechTotCast D.logBicomplex h x := by
  subst b
  rfl

/-- Residue is compatible with the right action on the logarithmic mapping fiber,
with the codimension-one degree shift included. -/
theorem fibResMap_cup (m n : ℕ) (x : (KComplex.fib D.incl1).obj (Int.ofNat (m + 2)))
    (y : (cechDeRhamComplex sM D.covM).obj (Int.ofNat n)) :
    D.fibResMap.f (Int.ofNat (m + n + 2))
      ((KComplex.fib D.incl1).objEq (ofNat_add_shift m n)
        ((logFiberPairing D).cup (Int.ofNat (m + 2)) (Int.ofNat n) x y)) =
      cechCup sZ D.covZ m n (D.fibResMap.f (Int.ofNat (m + 2)) x)
        ((pullbackChainMap hi D.covZ D.covM id D.hZle).f (Int.ofNat n) y) := by
  let x₀ : D.logBicomplex.totObj (m + 1) :=
    D.logComplex.objEq (ofNat_add_one_sub_one (m + 1)) x.2
  have hcup : D.logComplex.objEq
      (by
        change ((m + 2 : ℕ) : ℤ) - 1 + (n : ℤ) = ((m + n + 1 : ℕ) : ℤ)
        omega :
        (Int.ofNat (m + 2) - 1) + Int.ofNat n = Int.ofNat (m + n + 1))
      (logCupInt D (Int.ofNat (m + 2) - 1) (Int.ofNat n) x.2 y) =
      cechTotCast D.logBicomplex (by omega) (logTotCup D (m + 1) n x₀ y) := by
    rw [← logObjEq_ofNat]
    change D.logComplex.objEq _ ((logGradedPairing D).cup _ _ x.2 y) =
      D.logComplex.objEq _ ((logGradedPairing D).cup (Int.ofNat (m + 1)) (Int.ofNat n)
        (D.logComplex.objEq (ofNat_add_one_sub_one (m + 1)) x.2) y)
    rw [(logGradedPairing D).cup_objEq_left, objEq_trans_apply]
  change D.resObj (m + n) (D.logComplex.objEq (ofNat_add_one_sub_one (m + n + 1))
    (((KComplex.fib D.incl1).objEq _
      ((logFiberPairing D).cup (Int.ofNat (m + 2)) (Int.ofNat n) x y)).2)) = _
  rw [KComplex.fib_objEq]
  change D.resObj (m + n)
    (D.logComplex.objEq (ofNat_add_one_sub_one (m + n + 1))
      (D.logComplex.objEq (congrArg (· - 1) (ofNat_add_shift m n))
        (D.logComplex.objEq (by omega :
          (Int.ofNat (m + 2) - 1) + Int.ofNat n =
            (Int.ofNat (m + 2) + Int.ofNat n) - 1)
          (logCupInt D (Int.ofNat (m + 2) - 1) (Int.ofNat n) x.2 y)))) = _
  rw [objEq_trans_apply, objEq_trans_apply, hcup]
  exact resObj_logTotCup D m n x₀ y

/-- Cohomological residue is the inverse of the logarithmic purity equivalence. -/
def logResidueEquiv (n : ℕ) :
    (KComplex.fib D.incl1).H (Int.ofNat (n + 2)) ≃ₗ[K]
      (cechDeRhamComplex sZ D.covZ).H (Int.ofNat n) :=
  (D.fibResMap_isQuasiIso.equiv (Int.ofNat (n + 2))).trans (D.shift2ZEquiv n)

/-- Evaluation of logarithmic residue on a represented class. -/
theorem logResidueEquiv_mkH (n : ℕ) (x : (KComplex.fib D.incl1).obj (Int.ofNat (n + 2)))
    (hx : (KComplex.fib D.incl1).d (Int.ofNat (n + 2)) x = 0) :
    logResidueEquiv D n ((KComplex.fib D.incl1).mkH (Int.ofNat (n + 2)) x hx) =
      (cechDeRhamComplex sZ D.covZ).mkH (Int.ofNat n)
        (D.fibResMap.f (Int.ofNat (n + 2)) x) (by
          change D.shift2Z.d (Int.ofNat (n + 2)) (D.fibResMap.f (Int.ofNat (n + 2)) x) = 0
          rw [D.fibResMap.comm_apply, hx, map_zero]) := rfl

/-- The logarithmic purity equivalence respects cup products with ambient classes. -/
theorem logResidueEquiv_cup (m n : ℕ)
    (x : (KComplex.fib D.incl1).H (Int.ofNat (m + 2)))
    (y : (cechDeRhamComplex sM D.covM).H (Int.ofNat n)) :
    logResidueEquiv D (m + n)
      ((KComplex.fib D.incl1).H_equiv (ofNat_add_shift m n)
        ((logFiberPairing D).mapH (Int.ofNat (m + 2)) (Int.ofNat n) x y)) =
      cechCupH sZ D.covZ m n (logResidueEquiv D m x)
        ((pullbackChainMap hi D.covZ D.covM id D.hZle).mapH (Int.ofNat n) y) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      have hx : (KComplex.fib D.incl1).d (Int.ofNat (m + 2)) x.1 = 0 := x.2
      have hy : (cechDeRhamComplex sM D.covM).d (Int.ofNat n) y.1 = 0 := y.2
      change logResidueEquiv D (m + n)
        ((KComplex.fib D.incl1).H_equiv (ofNat_add_shift m n)
          ((logFiberPairing D).mapH _ _
            ((KComplex.fib D.incl1).mkH _ x.1 hx)
            ((cechDeRhamComplex sM D.covM).mkH _ y.1 hy))) = _
      rw [(logFiberPairing D).mapH_mkH, KComplex.H_equiv_mkH,
        logResidueEquiv_mkH]
      change _ = cechCupH sZ D.covZ m n
        (logResidueEquiv D m ((KComplex.fib D.incl1).mkH _ x.1 hx))
        ((pullbackChainMap hi D.covZ D.covM id D.hZle).mapH _
          ((cechDeRhamComplex sM D.covM).mkH _ y.1 hy))
      rw [logResidueEquiv_mkH, KChainMap.mapH_mkH]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      apply congrArg (Submodule.Quotient.mk (p := _))
      exact Subtype.ext (fibResMap_cup D m n x.1 y.1)

/-- Forgetting logarithmic support is the ordinary Gysin pushforward in every degree. -/
theorem gysinPushforward_eq_logarithmic
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℕ) (z : H_dR sZ hZ (Int.ofNat n)) :
    D.gysinPushforward hM hU hZ n z =
      H_dR_equiv sM hM D.covM (Int.ofNat (n + 2))
        ((KComplex.fibProj D.incl1).mapH (Int.ofNat (n + 2))
          ((logResidueEquiv D n).symm ((H_dR_equiv sZ hZ D.covZ (Int.ofNat n)).symm z))) := by
  let x := (logResidueEquiv D n).symm
    ((H_dR_equiv sZ hZ D.covZ (Int.ofNat n)).symm z)
  have h := H_dR_support_to_H_dR_equiv hj hM hU D.covM D.covU id D.hUle
    (Int.ofNat (n + 2)) (D.fibIncl2Map.mapH (Int.ofNat (n + 2)) x)
  change D.gysinPushforward hM hU hZ n z = _ at h
  rw [h]
  congr 1
  exact (KComplex.fibMap_proj_mapH (KChainMap.id _) D.incl2
    (by rw [KChainMap.comp_id]; exact D.incl2_comp_incl1.symm) (Int.ofNat (n + 2)) x).trans
      (by rw [KChainMap.mapH_id]; rfl)

/-- Gysin evaluated using a logarithmic mapping-fiber representative. -/
theorem gysinPushforward_logResidueEquiv
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℕ)
    (x : (KComplex.fib D.incl1).H (Int.ofNat (n + 2))) :
    D.gysinPushforward hM hU hZ n
      (H_dR_equiv sZ hZ D.covZ (Int.ofNat n) (logResidueEquiv D n x)) =
      H_dR_equiv sM hM D.covM (Int.ofNat (n + 2))
        ((KComplex.fibProj D.incl1).mapH (Int.ofNat (n + 2)) x) := by
  rw [gysinPushforward_eq_logarithmic, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

omit [CharZero K] in
/-- Projection to the ambient complex commutes with the mapping-fiber cup. -/
theorem logFiberPairing_forget (m n : ℕ)
    (x : (KComplex.fib D.incl1).H (Int.ofNat (m + 2)))
    (y : (cechDeRhamComplex sM D.covM).H (Int.ofNat n)) :
    (KComplex.fibProj D.incl1).mapH (Int.ofNat (m + n + 2))
      ((KComplex.fib D.incl1).H_equiv (ofNat_add_shift m n)
        ((logFiberPairing D).mapH (Int.ofNat (m + 2)) (Int.ofNat n) x y)) =
      (cechDeRhamComplex sM D.covM).H_equiv (ofNat_add_shift m n)
        (cechCupH sM D.covM (m + 2) n
          ((KComplex.fibProj D.incl1).mapH (Int.ofNat (m + 2)) x) y) := by
  rw [KChainMap.mapH_H_equiv]
  apply congrArg ((cechDeRhamComplex sM D.covM).H_equiv (ofNat_add_shift m n))
  exact (KComplex.fibRightPairing_forget D.incl1 (cechGradedPairing sM D.covM)
    (logGradedPairing D) (logCupInt_incl1 D) (Int.ofNat (m + 2)) (Int.ofNat n) x y).trans
      (cechGradedPairing_mapH_nat D.covM (m + 2) n _ y)

/-- The projection formula on the chosen affine covers. -/
theorem gysinPushforward_cechCup
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (m n : ℕ)
    (x : (KComplex.fib D.incl1).H (Int.ofNat (m + 2)))
    (y : (cechDeRhamComplex sM D.covM).H (Int.ofNat n)) :
    D.gysinPushforward hM hU hZ (m + n)
      (H_dR_equiv sZ hZ D.covZ (Int.ofNat (m + n))
        (cechCupH sZ D.covZ m n (logResidueEquiv D m x)
          ((pullbackChainMap hi D.covZ D.covM id D.hZle).mapH (Int.ofNat n) y))) =
      H_dR_equiv sM hM D.covM (Int.ofNat (m + n + 2))
        ((cechDeRhamComplex sM D.covM).H_equiv (ofNat_add_shift m n)
          (cechCupH sM D.covM (m + 2) n
            ((KComplex.fibProj D.incl1).mapH (Int.ofNat (m + 2)) x) y)) := by
  rw [← logResidueEquiv_cup, gysinPushforward_logResidueEquiv, logFiberPairing_forget]

/-- The smooth-divisor Gysin projection formula for arbitrary ambient classes. -/
theorem gysinPushforward_cup_pullback
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (m n : ℕ)
    (z : H_dR sZ hZ (Int.ofNat m)) (w : H_dR sM hM (Int.ofNat n)) :
    D.gysinPushforward hM hU hZ (m + n)
      (H_dR_cup sZ hZ m n z (H_dR_pullback hi hZ hM (Int.ofNat n) w)) =
      H_dR_cast sM hM (ofNat_add_shift m n)
        (H_dR_cup sM hM (m + 2) n (D.gysinPushforward hM hU hZ m z) w) := by
  obtain ⟨x, rfl⟩ := ((logResidueEquiv D m).trans
    (H_dR_equiv sZ hZ D.covZ (Int.ofNat m))).surjective z
  obtain ⟨y, rfl⟩ := (H_dR_equiv sM hM D.covM (Int.ofNat n)).surjective w
  change D.gysinPushforward hM hU hZ (m + n)
    (H_dR_cup sZ hZ m n
      (H_dR_equiv sZ hZ D.covZ (Int.ofNat m) (logResidueEquiv D m x))
      (H_dR_pullback hi hZ hM (Int.ofNat n)
        (H_dR_equiv sM hM D.covM (Int.ofNat n) y))) = _
  rw [H_dR_pullback_eq_pullbackChainMap hi hZ hM D.covZ D.covM id D.hZle]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [H_dR_cup_eq_cechCupH sZ hZ D.covZ]
  simp only [LinearEquiv.symm_apply_apply]
  simp only [LinearEquiv.trans_apply]
  rw [gysinPushforward_cechCup, H_dR_equiv_cast, gysinPushforward_logResidueEquiv,
    H_dR_cup_eq_cechCupH sM hM D.covM]
  simp only [LinearEquiv.symm_apply_apply]
  rfl

/-- The supported purity map evaluated on a logarithmic representative. -/
theorem gysin_logResidueEquiv
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℕ)
    (x : (KComplex.fib D.incl1).H (Int.ofNat (n + 2))) :
    D.gysin hM hU hZ n
      (H_dR_equiv sZ hZ D.covZ (Int.ofNat n) (logResidueEquiv D n x)) =
      H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2))
        (D.fibIncl2Map.mapH (Int.ofNat (n + 2)) x) := by
  change H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (n + 2))
    (D.fibIncl2Map.mapH (Int.ofNat (n + 2))
      ((logResidueEquiv D n).symm
        ((H_dR_equiv sZ hZ D.covZ (Int.ofNat n)).symm
          (H_dR_equiv sZ hZ D.covZ (Int.ofNat n) (logResidueEquiv D n x))))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The projection formula before forgetting support, on the divisor's affine covers. -/
theorem gysin_cechCup
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (m n : ℕ)
    (x : (KComplex.fib D.incl1).H (Int.ofNat (m + 2)))
    (y : (cechDeRhamComplex sM D.covM).H (Int.ofNat n)) :
    D.gysin hM hU hZ (m + n)
      (H_dR_equiv sZ hZ D.covZ (Int.ofNat (m + n))
        (cechCupH sZ D.covZ m n (logResidueEquiv D m x)
          ((pullbackChainMap hi D.covZ D.covM id D.hZle).mapH (Int.ofNat n) y))) =
      H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle (Int.ofNat (m + n + 2))
        ((supportComplex hj D.covM D.covU id D.hUle).H_equiv (ofNat_add_shift m n)
          ((supportCupPairing hj D.covM D.covU id D.hUle).mapH
            (Int.ofNat (m + 2)) (Int.ofNat n)
            (D.fibIncl2Map.mapH (Int.ofNat (m + 2)) x) y)) := by
  rw [← logResidueEquiv_cup, gysin_logResidueEquiv,
    KChainMap.mapH_H_equiv, fibIncl2Map_logFiberPairing]

end DivisorProjection

private theorem pullback_comp_of_eq {K : Type u} [CommRing K]
    {X Y Z : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) (hk : k ≫ sZ = sX) (hfg : f ≫ g = k)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) (w : H_dR sZ hZ n) :
    H_dR_pullback hf hX hY n (H_dR_pullback hg hY hZ n w) =
      H_dR_pullback hk hX hZ n w := by
  subst k
  exact (LinearMap.congr_fun (H_dR_pullback_comp hf hg hX hY hZ n) w).symm

section ProjectiveProjection

open QcrSymbols QcrGysinClass QcrGysinBT QcrGysinBTFinal

/-- Product data for the projective ambient base change. -/
def projectiveProductData : KProdData sP sP5 sAmbientP5L :=
  KProdData.ofPullback sP sP5

theorem projectivePrP_comp_structure : projectivePrP ≫ sP = sAmbientP5L := rfl

theorem ambientPrP_comp_structure : prP ≫ sP = sAmbientXL := rfl

attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL

/-- The coefficient-field projection is unchanged by the hypersurface inclusion. -/
theorem ambientToProjective_pullback_prP (n : ℤ) (w : H_dR sP hP n) :
    H_dR_pullback (K := GenericField) (f := ambientToProjective) (sX := sAmbientXL) (sY := sAmbientP5L)
      ambientToProjective_comp_structure hAmbient hAmbientP5L n
      (H_dR_pullback (K := GenericField) (f := projectivePrP) (sX := sAmbientP5L) (sY := sP)
        projectivePrP_comp_structure hAmbientP5L hP n w) =
      H_dR_pullback (K := GenericField) (f := prP) (sX := sAmbientXL) (sY := sP)
        ambientPrP_comp_structure hAmbient hP n w := by
  apply pullback_comp_of_eq ambientToProjective_comp_structure projectivePrP_comp_structure
    ambientPrP_comp_structure
  exact ambientToProjective_comp_prP

attribute [local irreducible] projectiveHypersurfaceDivisorData
attribute [local irreducible] QcrHypersurfaceBridge.hypersurfaceDivisorData

/-- Base-change Gysin on a product with a coefficient-field class on the right. -/
theorem projectiveGysin_pullback_cup (m n : ℕ)
    (z : H_dR sX hX (Int.ofNat m)) (w : H_dR sP hP (Int.ofNat n)) :
    projectiveHypersurfaceDivisorData.gysinPushforward hAmbientP5L
      (hProjectiveOpen projectiveHypersurfaceComplement) hAmbient (m + n)
      (H_dR_cup sAmbientXL hAmbient m n
        (H_dR_pullback prX_comp_sX hAmbient hX (Int.ofNat m) z)
        (H_dR_pullback ambientPrP_comp_structure hAmbient hP (Int.ofNat n) w)) =
      H_dR_cast sAmbientP5L hAmbientP5L (ofNat_add_shift m n)
        (H_dR_cup sAmbientP5L hAmbientP5L (m + 2) n
          (H_dR_pullback projectivePr5_comp_structure hAmbientP5L hP5
            (Int.ofNat (m + 2))
            (QcrHypersurfaceBridge.hypersurfaceDivisorData.gysinPushforward hP5
              QcrHypersurfaceBridge.hU hX m z))
          (H_dR_pullback projectivePrP_comp_structure hAmbientP5L hP (Int.ofNat n) w)) := by
  have h := gysinPushforward_cup_pullback projectiveHypersurfaceDivisorData
    hAmbientP5L (hProjectiveOpen projectiveHypersurfaceComplement) hAmbient m n
    (H_dR_pullback prX_comp_sX hAmbient hX (Int.ofNat m) z)
    (H_dR_pullback projectivePrP_comp_structure hAmbientP5L hP (Int.ofNat n) w)
  rw [ambientToProjective_pullback_prP (Int.ofNat n) w,
    projectiveGysin_pullback m z] at h
  exact h

end ProjectiveProjection

section AffineCoefficientCommutation

open scoped BigOperators

/-- Homogeneous differential forms commute with the usual graded sign. -/
theorem deRham_form_mul_comm {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (p q : ℕ) (x : deRhamModule K A p) (y : deRhamModule K A q) :
    x.1 * y.1 = (-1 : ℤ) ^ (p * q) • (y.1 * x.1) := by
  rcases x with ⟨x, hxp⟩
  rcases y with ⟨y, hyq⟩
  change x * y = (-1 : ℤ) ^ (p * q) • (y * x)
  have hx : x ∈ Submodule.span A
      (Set.range (ExteriorAlgebra.ιMulti A p : (Fin p → KaehlerDifferential K A) → _)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]
    exact hxp
  have hy : y ∈ Submodule.span A
      (Set.range (ExteriorAlgebra.ιMulti A q : (Fin q → KaehlerDifferential K A) → _)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]
    exact hyq
  clear hxp hyq
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      simpa only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        mul_comm] using (ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm A v w)
    | zero => simp
    | add y z _ _ hy hz => simp only [mul_add, add_mul, hy, hz, smul_add]
    | smul a y _ hy => simp only [mul_smul_comm, hy, smul_mul_assoc, smul_comm a]
  | zero => simp
  | add x z _ _ hx hz => simp only [add_mul, mul_add, hx, hz, smul_add]
  | smul a x _ hx => simp only [smul_mul_assoc, hx, mul_smul_comm, smul_comm a]

namespace AugmentedCup

open TopologicalSpace

variable {K : Type u} [CommRing K] {Z : Scheme.{u}}
variable (sZ : Z ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Z)

private theorem restrict_sameTuple {p q : ℕ} (x : cechObj sZ W.open_ p q)
    (α β : Fin (q + 1) → Fin W.m) (h : β = α) (hle : W.inter α ≤ W.inter β) :
    deRhamAlgMap (secRes sZ hle) (x β).1 = (x α).1 := by
  subst β
  rw [secRes_id, deRhamAlgMap_id]
  rfl

private theorem cupPiece_aug_left (a p q : ℕ) (ω : deRhamSec sZ ⊤ a)
    (x : cechObj sZ W.open_ p q) (α : Fin (q + 1) → Fin W.m) :
    (cupPiece' sZ W (rfl : a + p = a + p) (Nat.zero_add q)
      (cechAugTot sZ W a ω a 0 ⟨by omega⟩) x α).1 =
      (deRhamSecRes sZ le_top a ω).1 * (x α).1 := by
  simp only [cupPiece', Nat.zero_mul, pow_zero, one_smul,
    castForm'_rfl, cechAugTot_zero_apply, deRhamMap_coe, deRhamWedge_coe, map_mul,
    deRhamAlgMap_secRes_comp]
  congr 1
  apply restrict_sameTuple
  funext k
  apply congrArg α
  apply Fin.ext
  simp only [awBack, finCongr_apply, Nat.zero_add, Fin.val_cast]

private theorem cupPiece_aug_left_cast (a p q r : ℕ) (hp : a + p = r)
    (ω : deRhamSec sZ ⊤ a) (x : cechObj sZ W.open_ p q)
    (α : Fin (q + 1) → Fin W.m) :
    (cupPiece' sZ W hp (Nat.zero_add q)
      (cechAugTot sZ W a ω a 0 ⟨by omega⟩) x α).1 =
      (deRhamSecRes sZ le_top a ω).1 * (x α).1 := by
  subst r
  exact cupPiece_aug_left sZ W a p q ω x α

private theorem castForm'_coe {A : Type u} [CommRing A] [Algebra K A]
    {a b : ℕ} (h : a = b) (x : deRhamModule K A a) : (castForm' h x).1 = x.1 := by
  subst b
  rfl

private theorem cupPiece_aug_right (a p q r : ℕ) (hp : p + a = r)
    (ω : deRhamSec sZ ⊤ a) (x : cechObj sZ W.open_ p q)
    (α : Fin (q + 1) → Fin W.m) :
    (cupPiece' sZ W hp (Nat.add_zero q) x
      (cechAugTot sZ W a ω a 0 ⟨by omega⟩) α).1 =
      (-1 : ℤ) ^ (q * a) • ((x α).1 * (deRhamSecRes sZ le_top a ω).1) := by
  simp only [cupPiece', Submodule.coe_smul_of_tower, castForm'_coe, cechAugTot_zero_apply,
    deRhamMap_coe, deRhamWedge_coe, map_mul, deRhamAlgMap_secRes_comp]
  congr 2
  apply restrict_sameTuple
  funext k
  apply congrArg α
  apply Fin.ext
  simp only [awFront, finCongr_apply, Fin.val_cast]

private theorem cechAugTot_succ (a p q : ℕ) (ω : deRhamSec sZ ⊤ a)
    (h : PLift (p + (q + 1) = a)) : cechAugTot sZ W a ω p (q + 1) h = 0 := rfl

private theorem cupPiece_aug_swap (a p₁ q₁ p₂ q₂ p q : ℕ)
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (h₁ : PLift (p₁ + q₁ = a))
    (ω : deRhamSec sZ ⊤ a) (x : cechObj sZ W.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin W.m) :
    cupPiece' sZ W hp hq (cechAugTot sZ W a ω p₁ q₁ h₁) x α =
      (-1 : ℤ) ^ (a * (p₂ + q₂)) •
        cupPiece' sZ W (by omega : p₂ + p₁ = p) (by omega : q₂ + q₁ = q)
          x (cechAugTot sZ W a ω p₁ q₁ h₁) α := by
  cases q₁ with
  | succ q₁ =>
    exact (cupPiece'_zero_left sZ W hp hq x α).trans
      ((congrArg ((-1 : ℤ) ^ (a * (p₂ + q₂)) • ·)
        (cupPiece'_zero_right sZ W (by omega : p₂ + p₁ = p)
          (by omega : q₂ + (q₁ + 1) = q) x α)).trans (smul_zero _)).symm
  | zero =>
    have ha : a = p₁ := by have := h₁.down; omega
    have hq' : q₂ = q := by omega
    cases hq'
    subst a
    apply Subtype.ext
    refine (cupPiece_aug_left_cast sZ W p₁ p₂ q₂ p hp ω x α).trans ?_
    refine (deRham_form_mul_comm p₁ p₂ (deRhamSecRes sZ le_top p₁ ω) (x α)).trans ?_
    have hs : (-1 : ℤ) ^ (p₁ * (p₂ + q₂)) * (-1 : ℤ) ^ (q₂ * p₁) =
        (-1 : ℤ) ^ (p₁ * p₂) := by
      rw [← pow_add, show p₁ * (p₂ + q₂) + q₂ * p₁ = p₁ * p₂ + 2 * (p₁ * q₂) by ring,
        pow_add, pow_mul (-1 : ℤ) 2 (p₁ * q₂), neg_one_sq, one_pow, mul_one]
    have hr := cupPiece_aug_right sZ W p₁ p₂ q₂ p (by omega) ω x α
    exact (congrArg ((-1 : ℤ) ^ (p₁ * (p₂ + q₂)) • ·) hr).trans
      (by rw [smul_smul, hs]) |>.symm

private theorem cupPiece_total_congr (a b p q : ℕ)
    (x : (cechDeRhamBicomplex sZ W).totObj a)
    (y : (cechDeRhamBicomplex sZ W).totObj b) (α : Fin (q + 1) → Fin W.m)
    {p₁ q₁ p₂ q₂ p₁' q₁' p₂' q₂' : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (hx : PLift (p₁ + q₁ = a)) (hy : PLift (p₂ + q₂ = b))
    (hp' : p₁' + p₂' = p) (hq' : q₁' + q₂' = q)
    (hx' : PLift (p₁' + q₁' = a)) (hy' : PLift (p₂' + q₂' = b))
    (he₁ : p₁ = p₁') (he₂ : q₁ = q₁') (he₃ : p₂ = p₂') (he₄ : q₂ = q₂') :
    cupPiece' sZ W hp hq (x p₁ q₁ hx) (y p₂ q₂ hy) α =
      cupPiece' sZ W hp' hq' (x p₁' q₁' hx') (y p₂' q₂' hy') α := by
  subst p₁' q₁' p₂' q₂'
  cases hx
  cases hx'
  cases hy
  cases hy'
  rfl

/-- A global form graded-commutes with every total Čech cochain. -/
theorem cechCup_aug_comm (a b : ℕ) (ω : deRhamSec sZ ⊤ a)
    (x : (cechDeRhamBicomplex sZ W).totObj b) :
    cechTotCast (cechDeRhamBicomplex sZ W) (Nat.add_comm a b)
      (cechCup sZ W a b (cechAugTot sZ W a ω) x) =
      (-1 : ℤ) ^ (a * b) • cechCup sZ W b a x (cechAugTot sZ W a ω) := by
  classical
  funext p q h α
  change cechCup sZ W a b (cechAugTot sZ W a ω) x p q
    ⟨h.down.trans (Nat.add_comm b a)⟩ α =
      (-1 : ℤ) ^ (a * b) • cechCup sZ W b a x (cechAugTot sZ W a ω) p q h α
  rw [cechCup_apply', cechCup_apply', Finset.smul_sum]
  refine Finset.sum_bij (fun k _ ↦ k.rev) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hk ↦ Fin.rev_injective hk)
    (fun k _ ↦ ⟨k.rev, Finset.mem_univ _, Fin.rev_rev k⟩) ?_
  intro k _
  have hkr : k.rev.val = p - k.val := by simp only [Fin.val_rev]; omega
  have hsum : p + q = a + b := h.down.trans (Nat.add_comm b a)
  by_cases hc : k.val ≤ a ∧ a - k.val ≤ q
  · have hc' : k.rev.val ≤ b ∧ b - k.rev.val ≤ q := by rw [hkr]; omega
    simp only [dite_eq_left hc, dite_eq_left hc']
    have hpback : p - (p - k.val) = k.val := by omega
    have hqback : b - (p - k.val) = q - (a - k.val) := by omega
    have hqback' : q - (q - (a - k.val)) = a - k.val := by omega
    have hb : (p - k.val) + (q - (a - k.val)) = b := by omega
    have hs := cupPiece_aug_swap sZ W a k.val (a - k.val) (p - k.val)
      (q - (a - k.val)) p q (by omega) (by omega) ⟨by omega⟩ ω
      (x (p - k.val) (q - (a - k.val)) ⟨hb⟩) α
    simp only [hb] at hs
    refine hs.trans ?_
    apply congrArg ((-1 : ℤ) ^ (a * b) • ·)
    apply cupPiece_total_congr
    · omega
    · omega
    · omega
    · omega
  · have hc' : ¬ (k.rev.val ≤ b ∧ b - k.rev.val ≤ q) := by
      rw [hkr]
      intro hh
      apply hc
      omega
    simp only [dite_eq_right hc, dite_eq_right hc', smul_zero]

private theorem totObjEq_nat (B : KBicomplex.{u, u} K) {a b : ℕ} (h : a = b)
    (x : B.totObj a) : B.tot.objEq (congrArg Int.ofNat h) x = cechTotCast B h x := by
  subst b
  rfl

/-- Graded commutation for a cohomology class represented by global forms. -/
theorem cechCupH_aug_comm (a b : ℕ)
    (ω : (deRhamComplex K (Sec sZ ⊤)).H (Int.ofNat a))
    (x : (cechDeRhamComplex sZ W).H (Int.ofNat b)) :
    (cechDeRhamComplex sZ W).H_equiv (congrArg Int.ofNat (Nat.add_comm a b))
      (cechCupH sZ W a b ((cechDeRhamAug sZ W).mapH (Int.ofNat a) ω) x) =
      (-1 : ℤ) ^ (a * b) •
        cechCupH sZ W b a x ((cechDeRhamAug sZ W).mapH (Int.ofNat a) ω) := by
  induction ω using Submodule.Quotient.induction_on with
  | H ω =>
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      have hω : (deRhamComplex K (Sec sZ ⊤)).d (Int.ofNat a) ω.1 = 0 := ω.2
      have hx : (cechDeRhamComplex sZ W).d (Int.ofNat b) x.1 = 0 := x.2
      have hω' : (cechDeRhamComplex sZ W).d (Int.ofNat a)
          ((cechDeRhamAug sZ W).f (Int.ofNat a) ω.1) = 0 := by
        rw [(cechDeRhamAug sZ W).comm_apply, hω, map_zero]
      have hl := (cechGradedPairing sZ W).closed (Int.ofNat a) (Int.ofNat b)
        ((cechDeRhamAug sZ W).f (Int.ofNat a) ω.1) x.1 hω' hx
      refine (KComplex.H_equiv_mkH (cechDeRhamComplex sZ W)
        (congrArg Int.ofNat (Nat.add_comm a b))
        (cechCup sZ W a b (cechAugTot sZ W a ω.1) x.1) hl).trans ?_
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      apply congrArg (Submodule.Quotient.mk (p := _))
      apply Subtype.ext
      change (cechDeRhamComplex sZ W).objEq (congrArg Int.ofNat (Nat.add_comm a b))
        (cechCup sZ W a b (cechAugTot sZ W a ω.1) x.1) =
          (-1 : ℤ) ^ (a * b) • cechCup sZ W b a x.1 (cechAugTot sZ W a ω.1)
      exact (totObjEq_nat (cechDeRhamBicomplex sZ W) (Nat.add_comm a b) _).trans
        (cechCup_aug_comm sZ W a b ω.1 x.1)

end AugmentedCup

/-- Pullbacks from an affine scheme graded-commute with all de Rham classes. -/
theorem H_dR_cup_affine_pullback_comm {K : Type u} [Field K]
    {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [IsAffine Y]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (a b : ℕ) (ω : H_dR sY hY (Int.ofNat a)) (x : H_dR sX hX (Int.ofNat b)) :
    H_dR_cast sX hX (congrArg Int.ofNat (Nat.add_comm a b))
      (H_dR_cup sX hX a b (H_dR_pullback hf hX hY (Int.ofNat a) ω) x) =
      (-1 : ℤ) ^ (a * b) •
        H_dR_cup sX hX b a x (H_dR_pullback hf hX hY (Int.ofNat a) ω) := by
  let V := Classical.choice hY
  obtain ⟨U, ρ, hρ⟩ := FinAffineCover.exists_refining_preimage hX f V
  obtain ⟨ω, rfl⟩ := (((cechDeRhamAug_isQuasiIso sY V).equiv (Int.ofNat a)).trans
    (H_dR_equiv sY hY V (Int.ofNat a))).surjective ω
  obtain ⟨x, rfl⟩ := (H_dR_equiv sX hX U (Int.ofNat b)).surjective x
  let η := (HodgeComputer.CechDeRham.deRhamComplexMap (secPullback hf (le_preimage_top f ⊤))).mapH (Int.ofNat a) ω
  have haug := congrArg (fun φ ↦ φ.mapH (Int.ofNat a))
    (cechDeRhamAug_pullback hf U V ρ hρ)
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at haug
  have hpull : H_dR_pullback hf hX hY (Int.ofNat a)
      (H_dR_equiv sY hY V (Int.ofNat a)
        ((cechDeRhamAug sY V).mapH (Int.ofNat a) ω)) =
      H_dR_equiv sX hX U (Int.ofNat a) ((cechDeRhamAug sX U).mapH (Int.ofNat a) η) := by
    rw [H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact congrArg (H_dR_equiv sX hX U (Int.ofNat a)) (LinearMap.congr_fun haug ω)
  change H_dR_cast sX hX (congrArg Int.ofNat (Nat.add_comm a b))
    (H_dR_cup sX hX a b
      (H_dR_pullback hf hX hY (Int.ofNat a)
        (H_dR_equiv sY hY V (Int.ofNat a) ((cechDeRhamAug sY V).mapH (Int.ofNat a) ω)))
      (H_dR_equiv sX hX U (Int.ofNat b) x)) =
    (-1 : ℤ) ^ (a * b) • H_dR_cup sX hX b a
      (H_dR_equiv sX hX U (Int.ofNat b) x)
      (H_dR_pullback hf hX hY (Int.ofNat a)
        (H_dR_equiv sY hY V (Int.ofNat a) ((cechDeRhamAug sY V).mapH (Int.ofNat a) ω)))
  rw [hpull, H_dR_cup_eq_cechCupH sX hX U a b,
    H_dR_cup_eq_cechCupH sX hX U b a]
  simp only [LinearEquiv.symm_apply_apply]
  rw [← H_dR_equiv_cast]
  exact (congrArg (H_dR_equiv sX hX U (Int.ofNat (b + a)))
    (AugmentedCup.cechCupH_aug_comm sX U a b η x)).trans (map_zsmul _ _ _)

end AffineCoefficientCommutation

section LeftDivisorProjection

variable {K : Type u} [Field K] [CharZero K]
variable {M U Z T : Scheme.{u}} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable [T.IsSeparated] [IsAffine T]
variable {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)} {sT : T ⟶ Spec (CommRingCat.of K)}
variable {j : U ⟶ M} {i : Z ⟶ M} {π : M ⟶ T}
variable {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
variable (D : SmoothDivisorData (K := K) hj hi)

/-- Gysin commutes with a change in the displayed natural-number degree. -/
theorem gysinPushforward_cast
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) {a b : ℕ} (h : a = b)
    (z : H_dR sZ hZ (Int.ofNat a)) :
    D.gysinPushforward hM hU hZ b (H_dR_cast sZ hZ (congrArg Int.ofNat h) z) =
      H_dR_cast sM hM (congrArg Int.ofNat (congrArg (· + 2) h))
        (D.gysinPushforward hM hU hZ a z) := by
  subst b
  rfl

/-- The left projection formula for coefficient classes pulled back from an affine scheme. -/
theorem gysinPushforward_affine_cup_left (hπ : π ≫ sT = sM)
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (hT : Nonempty (FinAffineCover T))
    (a b : ℕ) (ω : H_dR sT hT (Int.ofNat a)) (z : H_dR sZ hZ (Int.ofNat b)) :
    D.gysinPushforward hM hU hZ (a + b)
      (H_dR_cup sZ hZ a b
        (H_dR_pullback hi hZ hM (Int.ofNat a)
          (H_dR_pullback hπ hM hT (Int.ofNat a) ω)) z) =
      H_dR_cast sM hM (congrArg Int.ofNat (Nat.add_assoc a b 2).symm)
        (H_dR_cup sM hM a (b + 2) (H_dR_pullback hπ hM hT (Int.ofNat a) ω)
          (D.gysinPushforward hM hU hZ b z)) := by
  have hπZ : (i ≫ π) ≫ sT = sZ := by rw [Category.assoc, hπ, hi]
  have hcZ := H_dR_cup_affine_pullback_comm hπZ hZ hT a b ω z
  have hpull := pullback_comp_of_eq hi hπ hπZ rfl hZ hM hT (Int.ofNat a) ω
  rw [← hpull] at hcZ
  have hcM := H_dR_cup_affine_pullback_comm hπ hM hT a (b + 2) ω
    (D.gysinPushforward hM hU hZ b z)
  have hs : (-1 : ℤ) ^ (a * (b + 2)) = (-1 : ℤ) ^ (a * b) := by
    rw [Nat.mul_add, pow_add, Nat.mul_comm a 2, pow_mul (-1 : ℤ) 2 a,
      neg_one_sq, one_pow, mul_one]
  have hr := congrArg (H_dR_cast sM hM (ofNat_add_shift b a)) hcM
  rw [H_dR_cast_trans, map_zsmul, hs] at hr
  apply (H_dR_cast sM hM
    (congrArg Int.ofNat (congrArg (· + 2) (Nat.add_comm a b)))).injective
  rw [← gysinPushforward_cast D hM hU hZ (Nat.add_comm a b), hcZ, map_zsmul,
    gysinPushforward_cup_pullback, H_dR_cast_trans]
  exact hr.symm

end LeftDivisorProjection

/-- A trace projection kills every Künneth summand with the wrong first degree. -/
private theorem kunnethPushforward_single_cast_of_ne
    {K : Type u} [Field K] {X₁ Y₁ M₁ : Scheme.{u}}
    [X₁.IsSeparated] [Y₁.IsSeparated] [M₁.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)}
    {sY₁ : Y₁ ⟶ Spec (CommRingCat.of K)}
    {sM₁ : M₁ ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX₁ sY₁ sM₁)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hY₁ : Nonempty (FinAffineCover Y₁))
    (hM₁ : Nonempty (FinAffineCover M₁)) (p d p' q' : ℕ)
    (h : p' + q' = p + d) (hne : p ≠ p')
    (tr : H_dR sY₁ hY₁ (Int.ofNat d) →ₗ[K] K)
    (t : TensorProduct K (H_dR sX₁ hX₁ (Int.ofNat p'))
      (H_dR sY₁ hY₁ (Int.ofNat q'))) :
    kunnethPushforward D hX₁ hY₁ hM₁ p d tr
      (H_dR_cast sM₁ hM₁ (congrArg Int.ofNat h)
        (H_dR_kunnethMap D hX₁ hY₁ hM₁ (p' + q')
          (HdRTensor.single sX₁ hX₁ sY₁ hY₁ p' q' t))) = 0 := by
  rw [← H_dR_kunnethMap_cast D hX₁ hY₁ hM₁ h, kunnethPushforward_kunnethMap]
  change (TensorProduct.rid K (H_dR sX₁ hX₁ (Int.ofNat p)))
    (tr.lTensor _ (HdRTensor.proj sX₁ hX₁ sY₁ hY₁ p d h.symm
      (HdRTensor.single sX₁ hX₁ sY₁ hY₁ p' q' t))) = 0
  rw [HdRTensor.proj_single_ne sX₁ hX₁ sY₁ hY₁ h.symm hne,
    map_zero, map_zero]

section AbstractKunnethTrace

open scoped TensorProduct BigOperators

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_kunnethMap H_dR_kunnethEquiv kunnethPushforward
attribute [local irreducible] H_dR_cast HdRTensor.single HdRTensor.cast

/-- A degree-two map acting on the second Künneth factor commutes with the corresponding traces. -/
theorem kunnethPushforward_degreeTwo_map
    {K : Type u} [Field K] {A X Y M N : Scheme.{u}}
    [A.IsSeparated] [X.IsSeparated] [Y.IsSeparated] [M.IsSeparated] [N.IsSeparated]
    {sA : A ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sM : M ⟶ Spec (CommRingCat.of K)}
    {sN : N ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sA sX sM) (E : KProdData sA sY sN)
    (hA : Nonempty (FinAffineCover A)) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hM : Nonempty (FinAffineCover M))
    (hN : Nonempty (FinAffineCover N))
    (F : ∀ n : ℕ, H_dR sM hM (Int.ofNat n) →ₗ[K] H_dR sN hN (Int.ofNat (n + 2)))
    (G : ∀ n : ℕ, H_dR sX hX (Int.ofNat n) →ₗ[K] H_dR sY hY (Int.ofNat (n + 2)))
    (hF : ∀ (r s : ℕ) (ω : H_dR sA hA (Int.ofNat r)) (x : H_dR sX hX (Int.ofNat s)),
      F (r + s) (H_dR_kunnethMap D hA hX hM (r + s)
        (HdRTensor.single sA hA sX hX r s (ω ⊗ₜ[K] x))) =
      H_dR_cast sN hN (congrArg Int.ofNat (Nat.add_assoc r s 2).symm)
        (H_dR_kunnethMap E hA hY hN (r + (s + 2))
          (HdRTensor.single sA hA sY hY r (s + 2) (ω ⊗ₜ[K] G s x))))
    (p d : ℕ) (trY : H_dR sY hY (Int.ofNat (d + 2)) →ₗ[K] K)
    (trX : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (htrace : ∀ x, trY (G d x) = trX x) (z : H_dR sM hM (Int.ofNat (p + d))) :
    kunnethPushforward E hA hY hN p (d + 2) trY
      (H_dR_cast sN hN (congrArg Int.ofNat (Nat.add_assoc p d 2)) (F (p + d) z)) =
      kunnethPushforward D hA hX hM p d trX z := by
  have hcast (a b : ℕ) (h : a = b) (x : H_dR sM hM (Int.ofNat a)) :
      F b (H_dR_cast sM hM (congrArg Int.ofNat h) x) =
      H_dR_cast sN hN (congrArg Int.ofNat (congrArg (· + 2) h)) (F a x) := by
    subst b
    simp only [H_dR_cast_refl, LinearEquiv.refl_apply]
  have hsingle (r s : ℕ) (hrs : r + s = p + d)
      (ω : H_dR sA hA (Int.ofNat r)) (x : H_dR sX hX (Int.ofNat s)) :
      kunnethPushforward E hA hY hN p (d + 2) trY
        (H_dR_cast sN hN (congrArg Int.ofNat (Nat.add_assoc p d 2))
          (F (p + d) (H_dR_cast sM hM (congrArg Int.ofNat hrs)
            (H_dR_kunnethMap D hA hX hM (r + s)
              (HdRTensor.single sA hA sX hX r s (ω ⊗ₜ[K] x)))))) =
        kunnethPushforward D hA hX hM p d trX
          (H_dR_cast sM hM (congrArg Int.ofNat hrs)
            (H_dR_kunnethMap D hA hX hM (r + s)
              (HdRTensor.single sA hA sX hX r s (ω ⊗ₜ[K] x)))) := by
    rw [hcast (r + s) (p + d) hrs, hF, H_dR_cast_trans, H_dR_cast_trans]
    by_cases hr : r = p
    · have hs : s = d := by omega
      subst r
      subst s
      simp only [H_dR_cast_refl, LinearEquiv.refl_apply, kunnethPushforward_single_tmul,
        htrace]
    · rw [kunnethPushforward_single_cast_of_ne E hA hY hN p (d + 2) r (s + 2)
        (by omega) (by omega),
        kunnethPushforward_single_cast_of_ne D hA hX hM p d r s hrs (by omega)]
  obtain ⟨t, rfl⟩ := (H_dR_kunnethMap_bijective D hA hX hM (p + d)).2 z
  rw [HdRTensor.eq_sum_single sA hA sX hX (p + d) t]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [H_dR_kunnethMap_cast]
  generalize t a.val (p + d - a.val) ⟨by omega⟩ = v
  induction v using TensorProduct.inductionOn with
  | tmul ω x => exact hsingle a.val (p + d - a.val) (by omega) ω x
  | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Degree-ten specialization, with all numerical degree casts removed before specialization. -/
theorem kunnethPushforward_degreeTwo_map_ten
    {K : Type u} [Field K] {A X Y M N : Scheme.{u}}
    [A.IsSeparated] [X.IsSeparated] [Y.IsSeparated] [M.IsSeparated] [N.IsSeparated]
    {sA : A ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sM : M ⟶ Spec (CommRingCat.of K)}
    {sN : N ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sA sX sM) (E : KProdData sA sY sN)
    (hA : Nonempty (FinAffineCover A)) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hM : Nonempty (FinAffineCover M))
    (hN : Nonempty (FinAffineCover N))
    (F : ∀ n : ℕ, H_dR sM hM (Int.ofNat n) →ₗ[K] H_dR sN hN (Int.ofNat (n + 2)))
    (G : ∀ n : ℕ, H_dR sX hX (Int.ofNat n) →ₗ[K] H_dR sY hY (Int.ofNat (n + 2)))
    (hF : ∀ (r s : ℕ) (ω : H_dR sA hA (Int.ofNat r)) (x : H_dR sX hX (Int.ofNat s)),
      F (r + s) (H_dR_kunnethMap D hA hX hM (r + s)
        (HdRTensor.single sA hA sX hX r s (ω ⊗ₜ[K] x))) =
      H_dR_cast sN hN (congrArg Int.ofNat (Nat.add_assoc r s 2).symm)
        (H_dR_kunnethMap E hA hY hN (r + (s + 2))
          (HdRTensor.single sA hA sY hY r (s + 2) (ω ⊗ₜ[K] G s x))))
    (trY : H_dR sY hY 10 →ₗ[K] K) (trX : H_dR sX hX 8 →ₗ[K] K)
    (htrace : ∀ x, trY (G 8 x) = trX x) (z : H_dR sM hM 10) :
    kunnethPushforward E hA hY hN 2 10 trY (F 10 z) =
      kunnethPushforward D hA hX hM 2 8 trX z := by
  simpa only [H_dR_cast_refl, LinearEquiv.refl_apply] using
    (kunnethPushforward_degreeTwo_map D E hA hX hY hM hN F G hF 2 8 trY trX htrace z)

end AbstractKunnethTrace

section ProjectiveKunneth

open QcrSymbols QcrGysinClass QcrGysinBT QcrGysinBTFinal
open scoped TensorProduct BigOperators

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] H_dR_pullback H_dR_cup SmoothDivisorData.gysinPushforward
attribute [local irreducible] kunnethPushforward H_dR_cast HdRTensor.single HdRTensor.cast
attribute [local irreducible] H_dR_support H_dR_support_to_H_dR H_dR_support_cup_right
attribute [local irreducible] projectiveCurveSupportExcision traceP5

attribute [local irreducible] projectiveHypersurfaceDivisorData
attribute [local irreducible] QcrHypersurfaceBridge.hypersurfaceDivisorData
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL

/-- Base-change Gysin with the coefficient-field factor in Künneth order. -/
theorem projectiveGysin_cup_pullback (p q : ℕ)
    (ω : H_dR sP hP (Int.ofNat p)) (z : H_dR sX hX (Int.ofNat q)) :
    projectiveHypersurfaceDivisorData.gysinPushforward hAmbientP5L
      (hProjectiveOpen projectiveHypersurfaceComplement) hAmbient (p + q)
      (H_dR_cup sAmbientXL hAmbient p q
        (H_dR_pullback ambientPrP_comp_structure hAmbient hP (Int.ofNat p) ω)
        (H_dR_pullback prX_comp_sX hAmbient hX (Int.ofNat q) z)) =
      H_dR_cast sAmbientP5L hAmbientP5L (congrArg Int.ofNat (Nat.add_assoc p q 2).symm)
        (H_dR_cup sAmbientP5L hAmbientP5L p (q + 2)
          (H_dR_pullback projectivePrP_comp_structure hAmbientP5L hP (Int.ofNat p) ω)
          (H_dR_pullback projectivePr5_comp_structure hAmbientP5L hP5 (Int.ofNat (q + 2))
            (QcrHypersurfaceBridge.hypersurfaceDivisorData.gysinPushforward hP5
              QcrHypersurfaceBridge.hU hX q z))) := by
  have h := gysinPushforward_affine_cup_left projectiveHypersurfaceDivisorData
    projectivePrP_comp_structure hAmbientP5L
    (hProjectiveOpen projectiveHypersurfaceComplement) hAmbient hP p q ω
    (H_dR_pullback prX_comp_sX hAmbient hX (Int.ofNat q) z)
  rw [ambientToProjective_pullback_prP (Int.ofNat p) ω, projectiveGysin_pullback q z] at h
  exact h

/-- Hypersurface Gysin acts on the second factor of an elementary Künneth tensor. -/
theorem projectiveGysin_kunneth_single_tmul (p q : ℕ)
    (ω : H_dR sP hP (Int.ofNat p)) (z : H_dR sX hX (Int.ofNat q)) :
    projectiveHypersurfaceDivisorData.gysinPushforward hAmbientP5L
      (hProjectiveOpen projectiveHypersurfaceComplement) hAmbient (p + q)
      (H_dR_kunnethMap ambientProductData hP hX hAmbient (p + q)
        (HdRTensor.single sP hP sX hX p q (ω ⊗ₜ[GenericField] z))) =
      H_dR_cast sAmbientP5L hAmbientP5L (congrArg Int.ofNat (Nat.add_assoc p q 2).symm)
        (H_dR_kunnethMap projectiveProductData hP hP5 hAmbientP5L (p + (q + 2))
          (HdRTensor.single sP hP sP5 hP5 p (q + 2)
            (ω ⊗ₜ[GenericField]
              (QcrHypersurfaceBridge.hypersurfaceDivisorData.gysinPushforward hP5
                QcrHypersurfaceBridge.hU hX q z)))) := by
  let gz : H_dR sP5 hP5 (Int.ofNat (q + 2)) :=
    QcrHypersurfaceBridge.hypersurfaceDivisorData.gysinPushforward hP5
      QcrHypersurfaceBridge.hU hX q z
  change _ = H_dR_cast sAmbientP5L hAmbientP5L
    (congrArg Int.ofNat (Nat.add_assoc p q 2).symm)
    (H_dR_kunnethMap projectiveProductData hP hP5 hAmbientP5L (p + (q + 2))
      (HdRTensor.single sP hP sP5 hP5 p (q + 2) (ω ⊗ₜ[GenericField] gz)))
  have hS := H_dR_kunnethMap_single_tmul ambientProductData hP hX hAmbient p q ω z
  have hT := H_dR_kunnethMap_single_tmul projectiveProductData hP hP5 hAmbientP5L
    p (q + 2) ω gz
  exact (congrArg (projectiveHypersurfaceDivisorData.gysinPushforward hAmbientP5L
    (hProjectiveOpen projectiveHypersurfaceComplement) hAmbient (p + q)) hS).trans
      ((projectiveGysin_cup_pullback p q ω z).trans
        (congrArg (H_dR_cast sAmbientP5L hAmbientP5L
          (congrArg Int.ofNat (Nat.add_assoc p q 2).symm)) hT.symm))

/-- The two ambient traces agree after hypersurface Gysin in degree ten. -/
theorem kunnethPushforward_traceP5_projectiveGysin
    (z : H_dR sAmbientXL hAmbient 10) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 traceP5.toLinearMap
      (projectiveHypersurfaceDivisorData.gysinPushforward hAmbientP5L
        (hProjectiveOpen projectiveHypersurfaceComplement) hAmbient 10 z) =
      kunnethPushforward ambientProductData hP hX hAmbient 2 8
        QcrHypersurfaceBridge.traceX z := by
  apply kunnethPushforward_degreeTwo_map_ten ambientProductData projectiveProductData
    hP hX hP5 hAmbient hAmbientP5L
    (projectiveHypersurfaceDivisorData.gysinPushforward hAmbientP5L
      (hProjectiveOpen projectiveHypersurfaceComplement) hAmbient)
    (QcrHypersurfaceBridge.hypersurfaceDivisorData.gysinPushforward hP5
      QcrHypersurfaceBridge.hU hX)
  · exact projectiveGysin_kunneth_single_tmul
  · intro x
    change traceP5.toLinearMap ((show H_dR sX hX 8 →ₗ[GenericField] H_dR sP5 hP5 10 from
      QcrHypersurfaceBridge.hypersurfaceDivisorData.gysinPushforward
        hP5 QcrHypersurfaceBridge.hU hX 8) x) = QcrHypersurfaceBridge.traceX x
    have hG : QcrHypersurfaceBridge.gysinX =
        QcrHypersurfaceBridge.hypersurfaceDivisorData.gysinPushforward
          hP5 QcrHypersurfaceBridge.hU hX 8 := by
      unfold QcrHypersurfaceBridge.gysinX
      rfl
    have hT : QcrHypersurfaceBridge.traceX =
        traceP5.toLinearMap.comp QcrHypersurfaceBridge.gysinX := by
      unfold QcrHypersurfaceBridge.traceX
      rfl
    rw [hT, LinearMap.comp_apply, hG]

attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveRestrictedDivisorData

/-- Forgetting support and tracing commutes with the supported hypersurface Gysin.
The supported map is displayed by its defining expression, as in
`QcrGysinBTFinal.gysinX_L_support_forget`. -/
theorem kunnethPushforward_traceP5_gysinX_L_support
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 traceP5.toLinearMap
      (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
          (hProjectiveOpen projectiveCurveComplement) hAmbient hUC z)) =
      kunnethPushforward ambientProductData hP hX hAmbient 2 8 QcrHypersurfaceBridge.traceX
        (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 z) := by
  exact (congrArg (kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10
    traceP5.toLinearMap) (gysinX_L_support_forget z)).trans
      (kunnethPushforward_traceP5_projectiveGysin _)

end ProjectiveKunneth

end QcrGysinBTTheorem

end

end

section

/-!
# Bicomplex comparison and brutal Hodge truncation

For any first-quadrant bicomplex `B`, shifting the horizontal degree by `k` yields the brutal
Hodge truncation `shiftRow B k` whose total complex maps into `shiftComplex B.tot k`.
A bicomplex morphism that is a quasi-isomorphism on every column (fixed horizontal degree `p`)
induces a quasi-isomorphism on total complexes and on every truncation `shiftRow k`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham

namespace QcrGysinBTHodge

universe u v

/-! ## Section 1: Bicomplex Morphisms, Column-Wise Quasi-Isomorphisms, and `shiftRow` -/

section BicomplexTools

variable {K : Type u} [CommRing K]

private theorem ofNat_succ_sub_one (m : ℕ) : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
  change ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ)
  omega

private theorem tot_dEq_ofNat_succ (B : KBicomplex.{u, v} K) (m : ℕ)
    (y : B.tot.obj (Int.ofNat (m + 1) - 1)) :
    B.tot.dEq (sub_add_cancel (Int.ofNat (m + 1)) 1) y =
      B.totD m (B.tot.objEq (ofNat_succ_sub_one m) y) := by
  have h2 := KComplex.dEq_objEq_apply (C := B.tot) (ofNat_succ_sub_one m).symm
    (sub_add_cancel (Int.ofNat (m + 1)) 1) (B.tot.objEq (ofNat_succ_sub_one m) y)
  rw [KComplex.objEq_objEq_apply] at h2
  have h3 : B.tot.objEq ((ofNat_succ_sub_one m).trans (ofNat_succ_sub_one m).symm) y = y := rfl
  rw [h3] at h2
  exact h2

/-- A morphism of first-quadrant bicomplexes commuting with both differentials. -/
structure KBicomplexHom (B₁ B₂ : KBicomplex.{u, v} K) where
  map : ∀ p q : ℕ, B₁.obj p q →ₗ[K] B₂.obj p q
  commH : ∀ p q (x : B₁.obj p q), map (p + 1) q (B₁.dH p q x) = B₂.dH p q (map p q x)
  commV : ∀ p q (x : B₁.obj p q), map p (q + 1) (B₁.dV p q x) = B₂.dV p q (map p q x)

namespace KBicomplexHom

/-- The `p`-th vertical column complex of a bicomplex. -/
def colComplex (B : KBicomplex.{u, v} K) (p : ℕ) : KComplex.{u, v} K :=
  KComplex.ofNat (fun q ↦ B.obj p q) (fun q ↦ B.dV p q) (fun q ↦ B.dV_dV p q)

/-- The chain map induced on the `p`-th column. -/
def colMap {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) (p : ℕ) :
    KChainMap (colComplex B₁ p) (colComplex B₂ p) where
  f n := match n with
    | Int.ofNat q => f.map p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext fun x ↦ (f.commV p q x).symm
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- The total chain map induced by a morphism of bicomplexes. -/
def totMap {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) :
    KChainMap B₁.tot B₂.tot where
  f n := match n with
    | Int.ofNat m =>
      { toFun := fun x p q h ↦ f.map p q (x p q h)
        map_add' := fun x y ↦ by funext p q h; exact map_add _ _ _
        map_smul' := fun k x ↦ by funext p q h; exact map_smul _ _ _ }
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext fun x ↦ by
      funext p q h
      have hpq : p + q = m + 1 := h.down
      change B₂.totD m (fun p' q' h' ↦ f.map p' q' (x p' q' h')) p q h =
        f.map p q (B₁.totD m x p q h)
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q =>
          change 0 + (-1 : ℤ) ^ 0 • B₂.dV 0 q (f.map 0 q (x 0 q ⟨by omega⟩)) =
            f.map 0 (q + 1) (0 + (-1 : ℤ) ^ 0 • B₁.dV 0 q (x 0 q ⟨by omega⟩))
          simp only [pow_zero, one_zsmul, zero_add, f.commV]
      | succ p =>
        cases q with
        | zero =>
          change B₂.dH p 0 (f.map p 0 (x p 0 ⟨by omega⟩)) + 0 =
            f.map (p + 1) 0 (B₁.dH p 0 (x p 0 ⟨by omega⟩) + 0)
          simp only [add_zero, f.commH]
        | succ q =>
          change B₂.dH p (q + 1) (f.map p (q + 1) (x p (q + 1) ⟨by omega⟩)) +
              (-1 : ℤ) ^ (p + 1) • B₂.dV (p + 1) q (f.map (p + 1) q (x (p + 1) q ⟨by omega⟩)) =
            f.map (p + 1) (q + 1)
              (B₁.dH p (q + 1) (x p (q + 1) ⟨by omega⟩) +
                (-1 : ℤ) ^ (p + 1) • B₁.dV (p + 1) q (x (p + 1) q ⟨by omega⟩))
          rw [map_add, map_zsmul, f.commH, f.commV]
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      funext p q h
      change (0 : B₂.obj p q) = f.map p q 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- The mapping-fiber bicomplex of a morphism of bicomplexes, whose total complex is degreewise
bijective with `KComplex.fib f.totMap`. -/
def fibBicomplex {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) :
    KBicomplex.{u, v} K where
  obj p q := match q with
    | 0 => B₁.obj p 0
    | q + 1 => B₁.obj p (q + 1) × B₂.obj p q
  addCommGroup p q := match q with
    | 0 => inferInstance
    | _ + 1 => inferInstance
  module p q := match q with
    | 0 => inferInstance
    | _ + 1 => inferInstance
  dH p q := match q with
    | 0 => B₁.dH p 0
    | q + 1 =>
      { toFun := fun xy ↦ (B₁.dH p (q + 1) xy.1, -(B₂.dH p q xy.2))
        map_add' := fun a b ↦ by apply Prod.ext <;> simp [add_comm]
        map_smul' := fun k a ↦ by apply Prod.ext <;> simp }
  dV p q := match q with
    | 0 =>
      { toFun := fun x ↦ (B₁.dV p 0 x, (-1 : ℤ) ^ p • f.map p 0 x)
        map_add' := fun a b ↦ by apply Prod.ext <;> simp [smul_add]
        map_smul' := fun k a ↦ by
          apply Prod.ext
          · exact map_smul _ _ _
          · exact (congrArg (((-1 : ℤ) ^ p) • ·) (map_smul (f.map p 0) k a)).trans
              (smul_comm _ _ _) }
    | q + 1 =>
      { toFun := fun xy ↦ (B₁.dV p (q + 1) xy.1, (-1 : ℤ) ^ p • f.map p (q + 1) xy.1 - B₂.dV p q xy.2)
        map_add' := fun a b ↦ by
          apply Prod.ext
          · exact map_add _ _ _
          · simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel
        map_smul' := fun k a ↦ by
          apply Prod.ext
          · exact map_smul _ _ _
          · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub]
            rw [smul_comm ((-1 : ℤ) ^ p) k] }
  dH_dH p q := match q with
    | 0 => B₁.dH_dH p 0
    | q + 1 => LinearMap.ext fun xy ↦ by
      apply Prod.ext
      · exact B₁.dH_dH_apply p (q + 1) xy.1
      · change -(B₂.dH (p + 1) q (-(B₂.dH p q xy.2))) = 0
        rw [map_neg, neg_neg, B₂.dH_dH_apply]
  dV_dV p q := match q with
    | 0 => LinearMap.ext fun x ↦ by
      apply Prod.ext
      · exact B₁.dV_dV_apply p 0 x
      · change (-1 : ℤ) ^ p • f.map p 1 (B₁.dV p 0 x) - B₂.dV p 0 ((-1 : ℤ) ^ p • f.map p 0 x) = 0
        rw [f.commV, map_zsmul, sub_self]
    | q + 1 => LinearMap.ext fun xy ↦ by
      apply Prod.ext
      · exact B₁.dV_dV_apply p (q + 1) xy.1
      · change (-1 : ℤ) ^ p • f.map p (q + 2) (B₁.dV p (q + 1) xy.1) -
            B₂.dV p (q + 1) ((-1 : ℤ) ^ p • f.map p (q + 1) xy.1 - B₂.dV p q xy.2) = 0
        rw [f.commV, map_sub, map_zsmul, B₂.dV_dV_apply, sub_zero, sub_self]
  comm p q := match q with
    | 0 => LinearMap.ext fun x ↦ by
      apply Prod.ext
      · exact B₁.comm_apply p 0 x
      · change (-1 : ℤ) ^ (p + 1) • f.map (p + 1) 0 (B₁.dH p 0 x) =
          -(B₂.dH p 0 ((-1 : ℤ) ^ p • f.map p 0 x))
        rw [f.commH, map_zsmul, pow_succ, mul_neg_one, neg_smul]
    | q + 1 => LinearMap.ext fun xy ↦ by
      apply Prod.ext
      · exact B₁.comm_apply p (q + 1) xy.1
      · change (-1 : ℤ) ^ (p + 1) • f.map (p + 1) (q + 1) (B₁.dH p (q + 1) xy.1) -
            B₂.dV (p + 1) q (-(B₂.dH p q xy.2)) =
          -(B₂.dH p (q + 1) ((-1 : ℤ) ^ p • f.map p (q + 1) xy.1 - B₂.dV p q xy.2))
        rw [f.commH, map_neg, sub_neg_eq_add, map_sub, map_zsmul, B₂.comm_apply,
          pow_succ, mul_neg_one, neg_smul, neg_sub]
        abel

/-- Degreewise linear map from `(fibBicomplex f).tot` to `KComplex.fib f.totMap`. -/
def fibBicomplexToFibFun {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) :
    ∀ n : ℤ, (fibBicomplex f).tot.obj n →ₗ[K] (KComplex.fib f.totMap).obj n
  | Int.ofNat 0 =>
    { toFun := fun z ↦ (fun p q h ↦
        match q, h with
        | 0, h => z p 0 h
        | _ + 1, h => absurd h.down (by omega),
        (B₂.tot.objEq (show (Int.negSucc 0) = Int.ofNat 0 - 1 from rfl)) PUnit.unit)
      map_add' := fun a b ↦ by
        apply Prod.ext
        · funext p q h
          cases q with
          | zero => rfl
          | succ q => exact absurd h.down (by omega)
        · exact @Subsingleton.elim PUnit inferInstance _ _
      map_smul' := fun k a ↦ by
        apply Prod.ext
        · funext p q h
          cases q with
          | zero => rfl
          | succ q => exact absurd h.down (by omega)
        · exact @Subsingleton.elim PUnit inferInstance _ _ }
  | Int.ofNat (m + 1) =>
    { toFun := fun z ↦
        (fun p q h ↦ match q, h with
          | 0, h => z p 0 h
          | q + 1, h => (z p (q + 1) h).1,
         (B₂.tot.objEq (ofNat_succ_sub_one m).symm)
           (fun p q h ↦ (z p (q + 1) ⟨by have := h.down; omega⟩).2))
      map_add' := fun a b ↦ by
        apply Prod.ext
        · funext p q h; cases q <;> rfl
        · exact map_add (B₂.tot.objEq (ofNat_succ_sub_one m).symm) _ _
      map_smul' := fun k a ↦ by
        apply Prod.ext
        · funext p q h; cases q <;> rfl
        · exact map_smul (B₂.tot.objEq (ofNat_succ_sub_one m).symm) _ _ }
  | Int.negSucc _ => 0

/-- Degreewise bijection from `(fibBicomplex f).tot` to `KComplex.fib f.totMap`. -/
def fibBicomplexToFib {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) :
    KChainMap (fibBicomplex f).tot (KComplex.fib f.totMap) where
  f := fibBicomplexToFibFun f
  comm n := match n with
    | Int.ofNat 0 => LinearMap.ext fun z ↦ by
      apply Prod.ext
      · funext p q h
        have hpq : p + q = 1 := h.down
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q =>
            have hq : q = 0 := by omega
            subst q
            change (0 : B₁.obj 0 1) + (-1 : ℤ) ^ 0 • B₁.dV 0 0 (z 0 0 ⟨rfl⟩) =
              ((0 : B₁.obj 0 1 × B₂.obj 0 0) +
                (-1 : ℤ) ^ 0 • (B₁.dV 0 0 (z 0 0 ⟨rfl⟩), (-1 : ℤ) ^ 0 • f.map 0 0 (z 0 0 ⟨rfl⟩))).1
            simp
        | succ p =>
          cases q with
          | zero =>
            have hp : p = 0 := by omega
            subst p
            rfl
          | succ q => omega
      · apply (B₂.tot.objEq (ofNat_succ_sub_one 0)).injective
        change B₂.tot.objEq (ofNat_succ_sub_one 0)
            (B₂.tot.objEq (sub_add_cancel (0 : ℤ) 1).symm
              (f.totMap.f 0 ((fibBicomplexToFibFun f 0 z).1) -
                B₂.tot.dEq (sub_add_cancel (0 : ℤ) 1) ((fibBicomplexToFibFun f 0 z).2))) =
          B₂.tot.objEq (ofNat_succ_sub_one 0)
            (B₂.tot.objEq (ofNat_succ_sub_one 0).symm
              (fun p q h ↦ ((fibBicomplex f).totD 0 z p (q + 1) ⟨by have := h.down; omega⟩).2))
        erw [KComplex.objEq_objEq_apply, KComplex.objEq_objEq_apply]
        have h0 : B₂.tot.dEq (sub_add_cancel (0 : ℤ) 1) ((fibBicomplexToFibFun f 0 z).2) = 0 := rfl
        rw [h0, sub_zero]
        funext p q h
        have hp : p = 0 := by have := h.down; omega
        have hq : q = 0 := by have := h.down; omega
        subst p; subst q
        change f.map 0 0 (z 0 0 ⟨rfl⟩) =
          ((0 : B₁.obj 0 1 × B₂.obj 0 0) +
            (-1 : ℤ) ^ 0 • (B₁.dV 0 0 (z 0 0 ⟨rfl⟩), (-1 : ℤ) ^ 0 • f.map 0 0 (z 0 0 ⟨rfl⟩))).2
        simp
    | Int.ofNat (m + 1) => LinearMap.ext fun z ↦ by
      apply Prod.ext
      · funext p q h
        have hpq : p + q = m + 2 := h.down
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q => cases q <;> rfl
        | succ p =>
          cases q with
          | zero => rfl
          | succ q => cases q <;> rfl
      · apply (B₂.tot.objEq (ofNat_succ_sub_one (m + 1))).injective
        change B₂.tot.objEq (ofNat_succ_sub_one (m + 1))
            (B₂.tot.objEq (by change ((m + 1 : ℕ) : ℤ) = ((m + 1 + 1 : ℕ) : ℤ) - 1; omega)
              (f.totMap.f (Int.ofNat (m + 1)) ((fibBicomplexToFibFun f (Int.ofNat (m + 1)) z).1) -
                B₂.tot.dEq (sub_add_cancel (Int.ofNat (m + 1)) 1)
                  ((fibBicomplexToFibFun f (Int.ofNat (m + 1)) z).2))) =
          B₂.tot.objEq (ofNat_succ_sub_one (m + 1))
            (B₂.tot.objEq (ofNat_succ_sub_one (m + 1)).symm
              (fun p q h ↦ ((fibBicomplex f).totD (m + 1) z p (q + 1) ⟨by have := h.down; omega⟩).2))
        erw [KComplex.objEq_objEq_apply, KComplex.objEq_objEq_apply, tot_dEq_ofNat_succ]
        change (show B₂.totObj (m + 1) from
            f.totMap.f (Int.ofNat (m + 1)) ((fibBicomplexToFibFun f (Int.ofNat (m + 1)) z).1)) -
            B₂.totD m (B₂.tot.objEq (ofNat_succ_sub_one m)
              (B₂.tot.objEq (ofNat_succ_sub_one m).symm
                (fun p q h ↦ (z p (q + 1) ⟨by have := h.down; omega⟩).2))) = _
        erw [KComplex.objEq_objEq_apply]
        funext p q h
        have hpq : p + q = m + 1 := h.down
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q =>
            change f.map 0 (q + 1) (z 0 (q + 1) ⟨by omega⟩).1 -
                (0 + (-1 : ℤ) ^ 0 • B₂.dV 0 q (z 0 (q + 1) ⟨by omega⟩).2) =
              ((0 : B₁.obj 0 (q + 2) × B₂.obj 0 (q + 1)) +
                (-1 : ℤ) ^ 0 • (B₁.dV 0 (q + 1) (z 0 (q + 1) ⟨by omega⟩).1,
                  (-1 : ℤ) ^ 0 • f.map 0 (q + 1) (z 0 (q + 1) ⟨by omega⟩).1 -
                    B₂.dV 0 q (z 0 (q + 1) ⟨by omega⟩).2)).2
            simp
        | succ p =>
          cases q with
          | zero =>
            change f.map (p + 1) 0 (z (p + 1) 0 ⟨by omega⟩) -
                (B₂.dH p 0 (z p 1 ⟨by omega⟩).2 + 0) =
              (-(B₂.dH p 0 (z p 1 ⟨by omega⟩).2) +
                (-1 : ℤ) ^ (p + 1) • ((-1 : ℤ) ^ (p + 1) •
                  f.map (p + 1) 0 (z (p + 1) 0 ⟨by omega⟩)))
            rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
            simp only [add_zero]
            abel
          | succ q =>
            change f.map (p + 1) (q + 1) (z (p + 1) (q + 1) ⟨by omega⟩).1 -
                (B₂.dH p (q + 1) (z p (q + 2) ⟨by omega⟩).2 +
                  (-1 : ℤ) ^ (p + 1) • B₂.dV (p + 1) q (z (p + 1) (q + 1) ⟨by omega⟩).2) =
              (-(B₂.dH p (q + 1) (z p (q + 2) ⟨by omega⟩).2) +
                (-1 : ℤ) ^ (p + 1) • ((-1 : ℤ) ^ (p + 1) •
                  f.map (p + 1) (q + 1) (z (p + 1) (q + 1) ⟨by omega⟩).1 -
                    B₂.dV (p + 1) q (z (p + 1) (q + 1) ⟨by omega⟩).2))
            rw [smul_sub, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
            abel
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      change (KComplex.fib f.totMap).d (Int.negSucc 0) 0 = _
      rw [map_zero]
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ by
      change (KComplex.fib f.totMap).d _ 0 = 0
      exact map_zero _

theorem fibBicomplexToFib_bijective {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂)
    (n : ℤ) : Function.Bijective ((fibBicomplexToFib f).f n) := by
  cases n with
  | negSucc _ =>
    exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨PUnit.unit, rfl⟩⟩
  | ofNat m =>
    cases m with
    | zero =>
      constructor
      · intro z₁ z₂ h
        funext p q hpq
        have hq : q = 0 := by have := hpq.down; omega
        subst q
        exact congrFun (congrFun (congrFun (congrArg Prod.fst h) p) 0) hpq
      · intro ⟨x, y⟩
        refine ⟨fun p q h ↦ match q, h with
          | 0, h => x p 0 h
          | _ + 1, h => absurd h.down (by omega), ?_⟩
        apply Prod.ext
        · funext p q h
          cases q with
          | zero => rfl
          | succ q => exact absurd h.down (by omega)
        · apply (B₂.tot.objEq (show Int.ofNat 0 - 1 = Int.negSucc 0 from rfl)).injective
          rfl
    | succ m =>
      constructor
      · intro z₁ z₂ h
        funext p q hpq
        cases q with
        | zero => exact congrFun (congrFun (congrFun (congrArg Prod.fst h) p) 0) hpq
        | succ q =>
          apply Prod.ext
          · exact congrFun (congrFun (congrFun (congrArg Prod.fst h) p) (q + 1)) hpq
          · have h2 := congrArg (B₂.tot.objEq (ofNat_succ_sub_one m)) (congrArg Prod.snd h)
            change B₂.tot.objEq (ofNat_succ_sub_one m)
                (B₂.tot.objEq (ofNat_succ_sub_one m).symm _) =
              B₂.tot.objEq (ofNat_succ_sub_one m)
                (B₂.tot.objEq (ofNat_succ_sub_one m).symm _) at h2
            erw [KComplex.objEq_objEq_apply, KComplex.objEq_objEq_apply] at h2
            exact congrFun (congrFun (congrFun h2 p) q) ⟨by have := hpq.down; omega⟩
      · intro ⟨x, y⟩
        let y' : B₂.totObj m := B₂.tot.objEq (ofNat_succ_sub_one m) y
        refine ⟨fun p q h ↦ match q, h with
          | 0, h => x p 0 h
          | q + 1, h => (x p (q + 1) h, y' p q ⟨by have := h.down; omega⟩), ?_⟩
        apply Prod.ext
        · funext p q h; cases q <;> rfl
        · change B₂.tot.objEq (ofNat_succ_sub_one m).symm (B₂.tot.objEq (ofNat_succ_sub_one m) y) = y
          rw [KComplex.objEq_objEq_apply]; rfl

theorem fibBicomplexToFib_isQuasiIso {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) :
    (fibBicomplexToFib f).IsQuasiIso :=
  KChainMap.isQuasiIso_of_bijective (fibBicomplexToFib f) (fibBicomplexToFib_bijective f)

/-- A bicomplex morphism inducing a quasi-isomorphism on every column induces a
quasi-isomorphism on total complexes. -/
theorem totMap_isQuasiIso_of_col {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂)
    (hcol : ∀ p : ℕ, (f.colMap p).IsQuasiIso) : f.totMap.IsQuasiIso := by
  have hcol_acyclic (p : ℕ) :
      (∀ y : (fibBicomplex f).obj p 0, (fibBicomplex f).dV p 0 y = 0 → y = 0) ∧
      (∀ q (y : (fibBicomplex f).obj p (q + 1)), (fibBicomplex f).dV p (q + 1) y = 0 →
        ∃ z : (fibBicomplex f).obj p q, (fibBicomplex f).dV p q z = y) := by
    have hq := hcol p
    constructor
    · intro x hx
      have hx1 : B₁.dV p 0 x = 0 := congrArg Prod.fst hx
      have hx2 : (-1 : ℤ) ^ p • f.map p 0 x = 0 := congrArg Prod.snd hx
      have hfx : f.map p 0 x = 0 := by
        have := congrArg ((-1 : ℤ) ^ p • ·) hx2
        erw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul, smul_zero] at this
        exact this
      have hmk : (f.colMap p).mapH 0 ((colComplex B₁ p).mkH 0 x hx1) = 0 := by
        erw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff]
        change f.map p 0 x ∈ (colComplex B₂ p).boundaries 0
        erw [hfx]
        exact Submodule.zero_mem _
      have hzero : (colComplex B₁ p).mkH 0 x hx1 = 0 :=
        (hq 0).1 (hmk.trans (map_zero _).symm)
      obtain ⟨w, hw⟩ := ((colComplex B₁ p).mkH_eq_zero_iff 0 x hx1).mp hzero
      have hw0 : (colComplex B₁ p).dEq (sub_add_cancel (0 : ℤ) 1) w = 0 := by
        have : w = PUnit.unit := rfl
        subst this; rfl
      exact hw.symm.trans hw0
    · intro q ⟨x, y⟩ hxy
      have hx1 : B₁.dV p (q + 1) x = 0 := congrArg Prod.fst hxy
      have hy1 : (-1 : ℤ) ^ p • f.map p (q + 1) x - B₂.dV p q y = 0 := congrArg Prod.snd hxy
      have hfx : f.map p (q + 1) x = B₂.dV p q ((-1 : ℤ) ^ p • y) := by
        erw [map_zsmul]
        have := congrArg ((-1 : ℤ) ^ p • ·) (sub_eq_zero.mp hy1)
        erw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul] at this
        exact this
      have hmk : (f.colMap p).mapH (Int.ofNat (q + 1))
          ((colComplex B₁ p).mkH (Int.ofNat (q + 1)) x hx1) = 0 := by
        erw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff]
        exact ((colComplex B₂ p).mem_boundaries_succ_iff (Int.ofNat q) _).mpr
          ⟨(-1 : ℤ) ^ p • y, hfx.symm⟩
      have hzero : (colComplex B₁ p).mkH (Int.ofNat (q + 1)) x hx1 = 0 :=
        (hq (Int.ofNat (q + 1))).1 (hmk.trans (map_zero _).symm)
      obtain ⟨x₀, hx₀⟩ := ((colComplex B₁ p).mem_boundaries_succ_iff (Int.ofNat q) x).mp
        (((colComplex B₁ p).mkH_eq_zero_iff (Int.ofNat (q + 1)) x hx1).mp hzero)
      let y' : B₂.obj p q := y - (-1 : ℤ) ^ p • f.map p q x₀
      have hy' : B₂.dV p q y' = 0 := by
        dsimp only [y']
        erw [map_sub, map_zsmul, ← f.commV, hx₀, ← sub_eq_zero.mp hy1, sub_self]
      obtain ⟨c, hc⟩ := (hq (Int.ofNat q)).2 ((colComplex B₂ p).mkH (Int.ofNat q) y' hy')
      induction c using Submodule.Quotient.induction_on with
      | H c =>
        have hc' : f.map p q c.1 - y' ∈ (colComplex B₂ p).boundaries (Int.ofNat q) := by
          have := ((colComplex B₂ p).mkH_eq_mkH_iff (Int.ofNat q) (f.map p q c.1) y'
            (by erw [← f.commV]; exact (congrArg (f.map p (q + 1)) c.2).trans (map_zero _))
            hy').mp hc
          exact this
        cases q with
        | zero =>
          obtain ⟨w, hw⟩ := hc'
          have hw0 : (colComplex B₂ p).dEq (sub_add_cancel (0 : ℤ) 1) w = 0 := by
            have : w = PUnit.unit := rfl
            subst this; rfl
          have heq : f.map p 0 c.1 = y' := sub_eq_zero.mp (hw.symm.trans hw0)
          refine ⟨x₀ + (-1 : ℤ) ^ p • c.1, ?_⟩
          apply Prod.ext
          · change B₁.dV p 0 (x₀ + (-1 : ℤ) ^ p • c.1) = x
            erw [map_add, map_zsmul, hx₀, c.2]
            change x + (-1 : ℤ) ^ p • (0 : B₁.obj p 1) = x
            simp only [smul_zero, add_zero]
          · change (-1 : ℤ) ^ p • f.map p 0 (x₀ + (-1 : ℤ) ^ p • c.1) = y
            erw [map_add, map_zsmul, smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul,
              neg_one_sq, one_pow, one_zsmul, heq]
            dsimp only [y']; abel
        | succ q =>
          obtain ⟨w, hw⟩ := ((colComplex B₂ p).mem_boundaries_succ_iff (Int.ofNat q) _).mp hc'
          refine ⟨(x₀ + (-1 : ℤ) ^ p • c.1, w), ?_⟩
          apply Prod.ext
          · change B₁.dV p (q + 1) (x₀ + (-1 : ℤ) ^ p • c.1) = x
            erw [map_add, map_zsmul, hx₀, c.2]
            change x + (-1 : ℤ) ^ p • (0 : B₁.obj p (q + 2)) = x
            simp only [smul_zero, add_zero]
          · change (-1 : ℤ) ^ p • f.map p (q + 1) (x₀ + (-1 : ℤ) ^ p • c.1) -
                B₂.dV p q w = y
            erw [map_add, map_zsmul, smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul,
              neg_one_sq, one_pow, one_zsmul]
            have hwy : B₂.dV p q w = f.map p (q + 1) c.1 - y' := hw
            erw [hwy]
            dsimp only [y']; abel
  let A : ℕ → Type v := fun _ ↦ PUnit
  have haug : ((fibBicomplex f).augToTot A (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ ↦ 0)
      (fun _ ↦ LinearMap.ext fun _ ↦ by simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero])
      (fun _ ↦ LinearMap.ext fun _ ↦ map_zero _)).IsQuasiIso :=
    (fibBicomplex f).augToTot_isQuasiIso A (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ ↦ 0)
      (fun _ ↦ LinearMap.ext fun _ ↦ by simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero])
      (fun _ ↦ LinearMap.ext fun _ ↦ map_zero _)
      (fun _ _ _ _ ↦ rfl)
      (fun p y hy ↦ ⟨PUnit.unit, ((hcol_acyclic p).1 y hy).symm⟩)
      (fun p q y hy ↦ (hcol_acyclic p).2 q y hy)
  have hfib_sub (n : ℤ) : Subsingleton ((KComplex.fib f.totMap).H n) := by
    have h0 : Subsingleton ((KComplex.ofNat (K := K) A (fun _ ↦ 0) (fun _ ↦ rfl)).H n) := by
      cases n with
      | ofNat m =>
        refine ⟨fun x y ↦ ?_⟩
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction y using Submodule.Quotient.induction_on with | H y =>
        congr 1
        exact Subtype.ext (@Subsingleton.elim PUnit inferInstance x.1 y.1)
      | negSucc k =>
        refine ⟨fun x y ↦ ?_⟩
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction y using Submodule.Quotient.induction_on with | H y =>
        congr 1
        exact Subtype.ext (@Subsingleton.elim PUnit inferInstance x.1 y.1)
    have h1 : Subsingleton ((fibBicomplex f).tot.H n) := ((haug n).2).subsingleton
    exact ((fibBicomplexToFib_isQuasiIso f n).2).subsingleton
  intro n
  constructor
  · intro x y hxy
    have hsub : f.totMap.mapH n (x - y) = 0 := by erw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := (KComplex.fib_exact_at_A f.totMap n (x - y)).mp hsub
    have hz0 : z = 0 := (hfib_sub n).elim z 0
    erw [hz0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · have hs (m : ℤ) : Function.Surjective (f.totMap.mapH (m - 1)) := by
      intro y
      exact (KComplex.fib_exact_at_B f.totMap m y).mp ((hfib_sub m).elim _ _)
    exact Eq.mp (congrArg (fun j : ℤ ↦ Function.Surjective (f.totMap.mapH j))
      (show n + 1 - 1 = n by omega)) (hs (n + 1))

end KBicomplexHom

/-- Brutal horizontal truncation `F^k` of a bicomplex, reindexed so horizontal degree `p`
corresponds to original horizontal degree `k + p`. -/
def shiftRow (B : KBicomplex.{u, v} K) (k : ℕ) : KBicomplex.{u, v} K where
  obj p q := B.obj (k + p) q
  addCommGroup p q := B.addCommGroup (k + p) q
  module p q := B.module (k + p) q
  dH p q := B.dH (k + p) q
  dV p q := (-1 : ℤ) ^ k • B.dV (k + p) q
  dH_dH p q := B.dH_dH (k + p) q
  dV_dV p q := by
    ext x
    change (-1 : ℤ) ^ k • B.dV (k + p) (q + 1) ((-1 : ℤ) ^ k • B.dV (k + p) q x) = 0
    rw [map_zsmul, B.dV_dV_apply, smul_zero, smul_zero]
  comm p q := by
    ext x
    change (-1 : ℤ) ^ k • B.dV (k + p + 1) q (B.dH (k + p) q x) =
      B.dH (k + p) (q + 1) ((-1 : ℤ) ^ k • B.dV (k + p) q x)
    rw [map_zsmul, B.comm_apply]

/-- Restriction of a bicomplex morphism to the brutal truncation `shiftRow k`. -/
def KBicomplexHom.shiftRow {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) (k : ℕ) :
    KBicomplexHom (QcrGysinBTHodge.shiftRow B₁ k) (QcrGysinBTHodge.shiftRow B₂ k) where
  map p q := f.map (k + p) q
  commH p q x := f.commH (k + p) q x
  commV p q x := by
    change f.map (k + p) (q + 1) ((-1 : ℤ) ^ k • B₁.dV (k + p) q x) =
      (-1 : ℤ) ^ k • B₂.dV (k + p) q (f.map (k + p) q x)
    erw [map_zsmul, f.commV]

/-- If every column `p ≥ k` of `f` is a quasi-isomorphism, then `(f.shiftRow k).totMap` is a
quasi-isomorphism. -/
theorem KBicomplexHom.shiftRow_totMap_isQuasiIso {B₁ B₂ : KBicomplex.{u, v} K}
    (f : KBicomplexHom B₁ B₂) (k : ℕ) (hcol : ∀ p : ℕ, (f.colMap (k + p)).IsQuasiIso) :
    (f.shiftRow k).totMap.IsQuasiIso := by
  apply KBicomplexHom.totMap_isQuasiIso_of_col
  intro p
  let e (B : KBicomplex.{u, v} K) :
      KChainMap (KBicomplexHom.colComplex (QcrGysinBTHodge.shiftRow B k) p)
        (KBicomplexHom.colComplex B (k + p)) :=
    { f := fun n ↦ match n with
        | Int.ofNat q => ((-1 : ℤ) ^ (k * q)) • LinearMap.id
        | Int.negSucc _ => 0
      comm := fun n ↦ match n with
        | Int.ofNat q => LinearMap.ext fun x ↦ by
          change B.dV (k + p) q (((-1 : ℤ) ^ (k * q)) • x) =
            ((-1 : ℤ) ^ (k * (q + 1))) • ((-1 : ℤ) ^ k • B.dV (k + p) q x)
          erw [map_zsmul, smul_smul, ← pow_add, show k * (q + 1) + k = k * q + 2 * k by ring,
            pow_add, pow_mul (-1 : ℤ) 2 k, neg_one_sq, one_pow, mul_one]
        | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl }
  have he_qi (B : KBicomplex.{u, v} K) : (e B).IsQuasiIso := by
    apply KChainMap.isQuasiIso_of_bijective
    intro n
    cases n with
    | negSucc _ => exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨PUnit.unit, rfl⟩⟩
    | ofNat q =>
      have inv (x : B.obj (k + p) q) :
          ((-1 : ℤ) ^ (k * q)) • (((-1 : ℤ) ^ (k * q)) • x) = x := by
        erw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
      exact ⟨fun x y h ↦ by
        change ((-1 : ℤ) ^ (k * q)) • x = ((-1 : ℤ) ^ (k * q)) • y at h
        exact (inv x).symm.trans ((congrArg (((-1 : ℤ) ^ (k * q)) • ·) h).trans (inv y)),
        fun y ↦ ⟨((-1 : ℤ) ^ (k * q)) • y, inv y⟩⟩
  have hsq : (e B₂).comp ((f.shiftRow k).colMap p) = (f.colMap (k + p)).comp (e B₁) := by
    apply KChainMap.ext; intro n
    cases n with
    | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
    | ofNat q =>
      exact LinearMap.ext fun x ↦ by
        change ((-1 : ℤ) ^ (k * q)) • f.map (k + p) q x =
          f.map (k + p) q (((-1 : ℤ) ^ (k * q)) • x)
        erw [map_zsmul]
  exact KChainMap.isQuasiIso_of_comp_left (g := e B₂)
    (hsq ▸ (hcol p).comp (he_qi B₁)) (he_qi B₂)

/-- Shift a `KComplex` down by `k : ℕ`, so degree `n` of `shiftComplex C k` is degree `n + k` of `C`. -/
def shiftComplex (C : KComplex.{u, v} K) (k : ℕ) : KComplex.{u, v} K where
  obj n := C.obj (n + k)
  addCommGroup n := C.addCommGroup (n + k)
  module n := C.module (n + k)
  d n := (C.objEq (by omega : (n + k) + 1 = (n + 1) + k)).toLinearMap.comp (C.d (n + k))
  d_comp_d n := by
    ext x
    change C.objEq _ (C.d ((n + 1) + k) (C.objEq _ (C.d (n + k) x))) = 0
    rw [C.objEq_d, C.dEq_objEq_apply, C.d_d, map_zero]

/-- Transport the horizontal index of a bicomplex component. -/
def rowObjEq (B : KBicomplex.{u, v} K) {p p' : ℕ} (h : p = p') (q : ℕ) :
    B.obj p q ≃ₗ[K] B.obj p' q := h ▸ LinearEquiv.refl K _

/-- Extend a truncated total cochain by zero in horizontal degrees below `k`. -/
def shiftRowInclFun (B : KBicomplex.{u, v} K) (k m : ℕ) :
    (shiftRow B k).totObj m →ₗ[K] B.totObj (m + k) where
  toFun x p q h := if hp : k ≤ p then
    rowObjEq B (Nat.add_sub_of_le hp) q (x (p - k) q ⟨by have := h.down; omega⟩)
    else 0
  map_add' x y := by
    funext p q h
    simp only [Pi.add_apply]
    split_ifs with hp
    · exact map_add (rowObjEq B (Nat.add_sub_of_le hp) q) _ _
    · exact (zero_add _).symm
  map_smul' a x := by
    funext p q h
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs with hp
    · exact map_smul (rowObjEq B (Nat.add_sub_of_le hp) q) _ _
    · exact (smul_zero _).symm

theorem shiftRowInclFun_add (B : KBicomplex.{u, v} K) (k m : ℕ)
    (x : (shiftRow B k).totObj m) (p q : ℕ) (h : PLift (k + p + q = m + k)) :
    shiftRowInclFun B k m x (k + p) q h = x p q ⟨by have := h.down; omega⟩ := by
  have aux (r : ℕ) (hr : r = p) (he : k + r = k + p) (hq : PLift (r + q = m)) :
      rowObjEq B he q (x r q hq) = x p q ⟨by have := h.down; omega⟩ := by
    subst r
    rfl
  exact (dite_eq_left (Nat.le_add_right k p)).trans (aux _ (by omega) _ _)

theorem shiftRowInclFun_of_lt (B : KBicomplex.{u, v} K) (k m : ℕ)
    (x : (shiftRow B k).totObj m) (p q : ℕ) (h : PLift (p + q = m + k))
    (hp : ¬ k ≤ p) : shiftRowInclFun B k m x p q h = 0 := dite_eq_right hp

theorem shiftRowInclFun_comm (B : KBicomplex.{u, v} K) (k m : ℕ)
    (x : (shiftRow B k).totObj m) (p q : ℕ) (h : PLift (p + q = m + 1 + k)) :
    B.totD (m + k) (shiftRowInclFun B k m x) p q ⟨by have := h.down; omega⟩ =
      shiftRowInclFun B k (m + 1) ((shiftRow B k).totD m x) p q h := by
  have hpq := h.down
  by_cases hp : k ≤ p
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
    erw [shiftRowInclFun_add]
    cases r with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        have hl : B.totD (m + k) (shiftRowInclFun B k m x) k (q + 1)
            ⟨by omega⟩ = (-1 : ℤ) ^ k • B.dV k q (x 0 q ⟨by omega⟩) := by
          cases k with
          | zero =>
            rw [B.totD_zero_succ, shiftRowInclFun_add B 0 m x 0 q]
            simp only [pow_zero, one_zsmul]
          | succ k =>
            rw [B.totD_succ_succ,
              shiftRowInclFun_of_lt B (k + 1) m x k (q + 1) _ (by omega),
              shiftRowInclFun_add B (k + 1) m x 0 q, map_zero, zero_add]
        erw [KBicomplex.totD_zero_succ]
        exact hl
    | succ r =>
      cases q with
      | zero =>
        erw [B.totD_succ_zero, shiftRowInclFun_add, KBicomplex.totD_succ_zero]
        rfl
      | succ q =>
        erw [B.totD_succ_succ, shiftRowInclFun_add B k m x r (q + 1),
          shiftRowInclFun_add B k m x (r + 1) q,
          KBicomplex.totD_succ_succ]
        simp only [shiftRow]
        erw [smul_smul, ← pow_add, Nat.add_comm (r + 1) k]
        rfl
  · rw [shiftRowInclFun_of_lt B k (m + 1) _ p q h hp]
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        rw [B.totD_zero_succ, shiftRowInclFun_of_lt B k m x 0 q _ hp, map_zero]
    | succ p =>
      have hp' : ¬ k ≤ p := by omega
      cases q with
      | zero =>
        rw [B.totD_succ_zero, shiftRowInclFun_of_lt B k m x p 0 _ hp', map_zero]
      | succ q =>
        rw [B.totD_succ_succ, shiftRowInclFun_of_lt B k m x p (q + 1) _ hp',
          shiftRowInclFun_of_lt B k m x (p + 1) q _ hp, map_zero, map_zero,
          smul_zero, add_zero]

private theorem tot_objEq_ofNat (B : KBicomplex.{u, v} K) {a b : ℕ} (h : a = b)
    (x : B.totObj a) :
    (show B.totObj b from B.tot.objEq (congrArg Int.ofNat h) x) =
      fun p q hpq ↦ x p q ⟨hpq.down.trans h.symm⟩ := by
  subst b
  rfl

/-- Degree-shifting inclusion `(shiftRow B k).tot → shiftComplex B.tot k`. -/
def shiftRowIncl (B : KBicomplex.{u, v} K) (k : ℕ) :
    KChainMap (shiftRow B k).tot (shiftComplex B.tot k) where
  f n := match n with
    | Int.ofNat m => shiftRowInclFun B k m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext fun x ↦ by
      change (show B.totObj ((m + 1) + k) from
        B.tot.objEq (congrArg Int.ofNat (by omega : (m + k) + 1 = (m + 1) + k))
          (B.totD (m + k) (shiftRowInclFun B k m x))) =
        shiftRowInclFun B k (m + 1) ((shiftRow B k).totD m x)
      erw [tot_objEq_ofNat B (by omega : (m + k) + 1 = (m + 1) + k)]
      funext p q h
      exact shiftRowInclFun_comm B k m x p q h
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      change (shiftComplex B.tot k).d (Int.negSucc 0) 0 = _
      rw [map_zero]
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ by
      change (shiftComplex B.tot k).d _ 0 = 0
      exact map_zero _

end BicomplexTools

section CorrespondenceEvaluation

open QcrSymbols QcrGysinBT
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_cup kunnethPushforward

/-- Evaluation of the frozen correspondence map on a class. -/
theorem correspondenceTrace_apply
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (alpha : H_dR sX hX 4) :
    correspondenceTrace gammaSupp alpha =
      kunnethPushforward ambientProductData hP hX hAmbient 2 8 QcrHypersurfaceBridge.traceX
        (H_dR_cup sAmbientXL hAmbient 6 4
          (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 gammaSupp)
          (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)) := by
  unfold correspondenceTrace
  simp only [LinearMap.comp_apply]

end CorrespondenceEvaluation

end QcrGysinBTHodge

end

end

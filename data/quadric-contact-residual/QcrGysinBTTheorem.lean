import Proposal.QcrGysinBTSealed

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

set_option autoImplicit false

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

private lemma opensInter_finCongr' {m q₁ q₂ : ℕ} (V : Fin m → Z.Opens)
    (α : Fin (q₂ + 1) → Fin m) (h : q₁ + 1 = q₂ + 1) :
    opensInter V α = opensInter V (α ∘ finCongr h) := by
  apply Opens.ext; ext z
  change z ∈ opensInter V α ↔ z ∈ opensInter V (α ∘ finCongr h)
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun hz k => hz _, fun hz k => by
    have := hz ((finCongr h).symm k)
    simpa [Function.comp_apply] using this⟩

/-- Transport a `p₁`-form to a `p₂`-form along `h : p₁ = p₂`. -/
private def castForm' {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule K A p₁ →ₗ[K] deRhamModule K A p₂ :=
  h ▸ LinearMap.id

private lemma castForm'_rfl {A : Type u} [CommRing A] [Algebra K A] {p : ℕ}
    (ω : deRhamModule K A p) : castForm' (K := K) (rfl : p = p) ω = ω := rfl

/-- Single summand of `cechCup` (a public-file copy of the Alexander–Whitney piece). -/
private def cupPiece' {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ W.open_ p₁ q₁) (y : cechObj sZ W.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin W.m) : deRhamSec sZ (W.inter α) p :=
  let γ : Fin (q₁ + q₂ + 1) → Fin W.m := α ∘ finCongr (by omega)
  (-1 : ℤ) ^ (q₁ * p₂) •
    castForm' (K := K) hp
      (deRhamSecRes sZ (le_of_eq (opensInter_finCongr' W.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge K (Sec sZ (W.inter γ)) p₁ p₂
          (deRhamSecRes sZ (opensInter_le_awFront W.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sZ (opensInter_le_awBack W.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))))

private lemma cechCup_apply' (a b : ℕ) (x : (cechDeRhamBicomplex sZ W).totObj a)
    (y : (cechDeRhamBicomplex sZ W).totObj b) (p q : ℕ) (h : PLift (p + q = a + b))
    (α : Fin (q + 1) → Fin W.m) :
    cechCup sZ W a b x y p q h α =
      ∑ p₁ : Fin (p + 1),
        if hq₁ : p₁.1 ≤ a ∧ a - p₁.1 ≤ q then
          cupPiece' sZ W (p₁ := p₁.1) (q₁ := a - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (a - p₁.1))
            (by omega) (by omega)
            (x p₁.1 (a - p₁.1) ⟨by omega⟩)
            (y (p - p₁.1) (q - (a - p₁.1)) ⟨by have := h.down; omega⟩) α
        else 0 := rfl

private lemma cupPiece'_zero_left {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (y : cechObj sZ W.open_ p₂ q₂) (α : Fin (q + 1) → Fin W.m) :
    cupPiece' sZ W hp hq 0 y α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin W.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm' (K := K) hp
        (deRhamSecRes sZ (le_of_eq (opensInter_finCongr' W.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sZ (W.inter γ)) p₁ p₂
            (deRhamSecRes sZ (opensInter_le_awFront W.open_ γ) p₁ 0)
            (deRhamSecRes sZ (opensInter_le_awBack W.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))))) = 0
  simp only [map_zero, LinearMap.zero_apply, smul_zero]

private lemma cupPiece'_zero_right {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ W.open_ p₁ q₁) (α : Fin (q + 1) → Fin W.m) :
    cupPiece' sZ W hp hq x 0 α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin W.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm' (K := K) hp
        (deRhamSecRes sZ (le_of_eq (opensInter_finCongr' W.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sZ (W.inter γ)) p₁ p₂
            (deRhamSecRes sZ (opensInter_le_awFront W.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
            (deRhamSecRes sZ (opensInter_le_awBack W.open_ γ) p₂ 0))) = 0
  simp only [map_zero, smul_zero]

/-- The augmentation `Ω^a(Z) → Tot^a` as a total cochain. -/
private def cechAugTot (a : ℕ) (α : deRhamSec sZ ⊤ a) : (cechDeRhamBicomplex sZ W).totObj a :=
  (cechDeRhamAug sZ W).f (Int.ofNat a) α

private lemma cechAugTot_zero_apply (a : ℕ) (α : deRhamSec sZ ⊤ a) (h : PLift (a + 0 = a))
    (γ : Fin (0 + 1) → Fin W.m) :
    cechAugTot sZ W a α a 0 h γ =
      deRhamSecRes sZ (opensInter_le_of_le (V := W.open_) (W := ⊤) (fun _ => le_top) γ) a α :=
  rfl

private lemma deRhamAlgMap_secRes_comp {U V V' : Z.Opens} (h1 : U ≤ V) (h2 : V ≤ V')
    (x : DeRhamAlg K (Sec sZ V')) :
    deRhamAlgMap (secRes sZ h1) (deRhamAlgMap (secRes sZ h2) x) =
      deRhamAlgMap (secRes sZ (h1.trans h2)) x := by
  have := congrArg (fun φ => deRhamAlgMap φ x) (secRes_comp sZ h1 h2)
  simp only [deRhamAlgMap_comp, AlgHom.comp_apply] at this
  exact this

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

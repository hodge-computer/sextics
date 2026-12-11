import Proposal.QcrGysinBTMVSourceFactor
import Proposal.QcrGysinBTMVImageComplete

/-!
# Divisor residue normalization and Mayer–Vietoris certificates

Astra's verified degree-nine supported Gysin API and primitive-difference
certificate, together with the ordered logarithmic Čech primitive and its
right three-form product. The total differential has the normalization sign
`(-1)^7`; the four-normal right cup has the same sign.

The geometric divisor-model and canonical-cover comparison needed for local
supported transitivity are not yet supplied here.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrHypersurfaceResidue QcrGysinBTFinal QcrGysinBTSealed
open QcrGysinBTGlobalEnlargeDet
namespace QcrGysinBTDivisorNorm

attribute [local irreducible] Sec Sec.commRing Sec.algebra
section LocalResidue
variable {K A B C : Type} [Field K] [CharZero K]
variable [CommRing A] [CommRing B] [CommRing C]
variable [Algebra K A] [Algebra K B] [Algebra K C]
variable {f : A →ₐ[K] B} {g : A →ₐ[K] C} {t : A}
theorem threeNormal_residue (hf : IsAlgLocAway f t)
    (hg : IsAlgQuotBy g t) (hs : IsSmoothPrincipal K t)
    (v : Fin 3 → Aˣ) (theta : deRhamModule K A 3) :
    localRes f g t hf hg hs 6
      (localDlogLift hf 6
        (deRhamWedge K A 3 3 (regularImmersionTheta v) theta)) =
      deRhamMap g 6 (deRhamWedge K A 3 3 (regularImmersionTheta v) theta) :=
  localRes_localDlogLift hf hg hs 6 _
end LocalResidue
section LocalSigns
variable {K : Type} [CommRing K] {X : Scheme}
theorem threeNormalCupTerm
    (s : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X)
    (x : cechObj s V.open_ 3 2) (y : cechObj s V.open_ 3 0)
    (a : Fin 3 → Fin V.m) :
    cechCupTerm s V 3 2 3 0 x y a =
      deRhamWedge K (Sec s (V.inter a)) 3 3
        (deRhamSecRes s (opensInter_le_awFront (q₁ := 2) (q₂ := 0) V.open_ a) 3
          (x (a ∘ awFront 2 0)))
        (deRhamSecRes s (opensInter_le_awBack (q₁ := 2) (q₂ := 0) V.open_ a) 3
          (y (a ∘ awBack 2 0))) := by
  simp only [cechCupTerm, show (-1 : ℤ) ^ (2 * 3) = 1 from rfl, one_zsmul]
theorem local_normalization_sign :
    (-1 : ℤ)^7 * (-1 : ℤ)^(2 * 3) = (-1 : ℤ)^(3 * 3) := by decide
end LocalSigns
section PureDouble
variable {K : Type} [CommRing K] {A B C D : KComplex K}
theorem pureDouble_closed (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f)
    (omega : C.obj 10) (lambda : D.obj 9)
    (hOmega : C.dEq (by decide : (10 : ℤ) + 1 = 11) omega = 0)
    (hLambda : D.dEq (by decide : (9 : ℤ) + 1 = 10) lambda = -k.f 10 omega) :
    (KComplex.fib (KComplex.fibMap g h hsq)).d 11
      ((0, 0), (-omega, lambda)) = 0 := by
  change ((A.d 11 0,
    f.f 11 0 - B.dEq (by decide : (10 : ℤ) + 1 = 11) 0),
    (g.f 11 0 - C.dEq (by decide : (10 : ℤ) + 1 = 11) (-omega),
    h.f 10 0 - (k.f 10 (-omega) -
      D.dEq (by decide : (9 : ℤ) + 1 = 10) lambda))) = 0
  simp only [map_zero, map_neg, hOmega, hLambda, neg_zero, sub_self]
  rfl
end PureDouble
section Divisor
variable {K : Type} [Field K] [CharZero K]
variable {M₁ U₁ Z₁ M₂ U₂ Z₂ : Scheme}
variable [M₁.IsSeparated] [U₁.IsSeparated] [Z₁.IsSeparated]
variable [M₂.IsSeparated] [U₂.IsSeparated] [Z₂.IsSeparated]
variable {sM₁ : M₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
variable {sZ₁ : Z₁ ⟶ Spec (CommRingCat.of K)}
variable {sM₂ : M₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
variable {sZ₂ : Z₂ ⟶ Spec (CommRingCat.of K)}
variable {j₁ : U₁ ⟶ M₁} {i₁ : Z₁ ⟶ M₁} {j₂ : U₂ ⟶ M₂} {i₂ : Z₂ ⟶ M₂}
variable {hj₁ : j₁ ≫ sM₁ = sU₁} {hi₁ : i₁ ≫ sM₁ = sZ₁}
variable {hj₂ : j₂ ≫ sM₂ = sU₂} {hi₂ : i₂ ≫ sM₂ = sZ₂}
variable {D₁ : SmoothDivisorData (K := K) hj₁ hi₁}
variable {D₂ : SmoothDivisorData (K := K) hj₂ hi₂}
variable {fM : M₂ ⟶ M₁} {fU : U₂ ⟶ U₁} {fZ : Z₂ ⟶ Z₁}
variable {hfM : fM ≫ sM₁ = sM₂} {hfU : fU ≫ sU₁ = sU₂} {hfZ : fZ ≫ sZ₁ = sZ₂}
variable (F : SmoothDivisorHom D₁ D₂ hfM hfU hfZ)
def shiftedDivisorSupportEquivNine :
    (KComplex.fib F.shift2ZPullback).H 11 ≃ₗ[K]
      (KComplex.fib (divisorRestriction F)).H 9 :=
  LinearEquiv.refl K _
def supportedGysinCoverNine :
    (KComplex.fib (divisorRestriction F)).H 9 →ₗ[K]
      (KComplex.fib (ambientRestriction F)).H 11 :=
  ((doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
    F.logPullback F.incl1_natural).mapH 11).comp
      (((supportedResidueChain_isQuasiIso F).equiv 11).symm.toLinearMap.comp
        (shiftedDivisorSupportEquivNine F).symm.toLinearMap)
theorem supportedGysinCoverNine_residue
    (w : (KComplex.fib (logSupportRestriction F)).H 11) :
    supportedGysinCoverNine F
      (shiftedDivisorSupportEquivNine F ((supportedResidueChain F).mapH 11 w)) =
      (doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
        F.logPullback F.incl1_natural).mapH 11 w := by
  change (doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
    F.logPullback F.incl1_natural).mapH 11
      ((supportedResidueChain_isQuasiIso F).equiv 11 |>.symm
        ((shiftedDivisorSupportEquivNine F).symm
          (shiftedDivisorSupportEquivNine F
            (((supportedResidueChain_isQuasiIso F).equiv 11) w)))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

def supportedDivisorGysinNine
    (hM₁ : Nonempty (FinAffineCover M₁)) (hM₂ : Nonempty (FinAffineCover M₂))
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂)) :
    H_dR_support hfZ hZ₁ hZ₂ 9 →ₗ[K] H_dR_support hfM hM₁ hM₂ 11 :=
  (H_dR_support_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 11).toLinearMap.comp
    ((supportedGysinCoverNine F).comp
      (H_dR_support_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 9).symm.toLinearMap)

def supportedLogResidueEquivNine
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂)) :
    (KComplex.fib (logSupportRestriction F)).H 11 ≃ₗ[K] H_dR_support hfZ hZ₁ hZ₂ 9 :=
  (((supportedResidueChain_isQuasiIso F).equiv 11).trans
    (shiftedDivisorSupportEquivNine F)).trans
      (H_dR_support_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 9)

theorem supportedDivisorGysinNine_residue
    (hM₁ : Nonempty (FinAffineCover M₁)) (hM₂ : Nonempty (FinAffineCover M₂))
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂))
    (w : (KComplex.fib (logSupportRestriction F)).H 11) :
    supportedDivisorGysinNine F hM₁ hM₂ hZ₁ hZ₂
      (supportedLogResidueEquivNine F hZ₁ hZ₂ w) =
    H_dR_support_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 11
      ((doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
        F.logPullback F.incl1_natural).mapH 11 w) := by
  unfold supportedDivisorGysinNine supportedLogResidueEquivNine
  change H_dR_support_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 11
    (supportedGysinCoverNine F
      ((H_dR_support_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 9).symm
        (H_dR_support_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 9
          (shiftedDivisorSupportEquivNine F ((supportedResidueChain F).mapH 11 w))))) = _
  erw [LinearEquiv.symm_apply_apply]
  exact congrArg (H_dR_support_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 11)
    (supportedGysinCoverNine_residue F w)

theorem supportedGysinCoverNine_residue_mkH
    (w : (KComplex.fib (logSupportRestriction F)).obj 11)
    (hw : (KComplex.fib (logSupportRestriction F)).d 11 w = 0) :
    supportedGysinCoverNine F (shiftedDivisorSupportEquivNine F
      ((supportedResidueChain F).mapH 11
        ((KComplex.fib (logSupportRestriction F)).mkH 11 w hw))) =
    (KComplex.fib (ambientRestriction F)).mkH 11 (w.1.1, w.2.1)
      (by
        change (KComplex.fib (ambientRestriction F)).d 11
          ((doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
            F.logPullback F.incl1_natural).f 11 w) = 0
        rw [KChainMap.comm_apply, hw, map_zero]) := by
  rw [supportedGysinCoverNine_residue, KChainMap.mapH_mkH]
  rfl

theorem supportedResidueChain_entries_eleven
    (w : (KComplex.fib (logSupportRestriction F)).obj 11) :
    (supportedResidueChain F).f 11 w =
      (D₁.fibResMap.f 11 w.1, D₂.fibResMap.f 10 w.2) := rfl

omit [CharZero K] in
theorem pureDoubleFiberProjection
    (omega : (cechDeRhamComplex sM₂ D₂.covM).obj 10)
    (lambda : D₂.logComplex.obj 9) :
    (doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
      F.logPullback F.incl1_natural).f 11 ((0, 0), (-omega, lambda)) =
        (0, -omega) := rfl
end Divisor

section MV
variable {K : Type} [CommRing K]
theorem mv_of_primitive_difference (T : KChainSquare K)
    (hT : T.comparison.IsQuasiIso)
    (a : T.A.obj 12) (ha : T.A.d 12 a = 0)
    (b : T.B.obj 11) (c : T.C.obj 11)
    (hb : T.f.f 12 a = T.B.dEq (by decide : (11 : ℤ) + 1 = 12) b)
    (hc : T.g.f 12 a = T.C.dEq (by decide : (11 : ℤ) + 1 = 12) c)
    (x : T.D.obj 11) (hx : T.D.d 11 x = 0)
    (e : T.D.obj 10)
    (he : T.h.f 11 b - T.k.f 11 c - x = T.D.dEq (by decide : (10 : ℤ) + 1 = 11) e) :
    mayerVietorisConnecting T hT 11 (T.D.mkH 11 x hx) =
      T.A.mkH 12 a ha := by
  have hab : (KComplex.fib T.f).d 12 (a, b) = 0 := by
    exact Prod.ext ha (sub_eq_zero.mpr hb)
  have hclass : T.comparison.mapH 12 ((KComplex.fib T.f).mkH 12 (a, b) hab) =
      KComplex.fibBoundary T.k 11 (T.D.mkH 11 x hx) := by
    erw [KChainMap.mapH_mkH, QcrGysinBTMVImageEnd.fibBoundary_mkH]
    apply ((KComplex.fib T.k).mkH_eq_mkH_iff 12 _ _ _ _).mpr
    apply ((KComplex.fib T.k).mem_boundaries_succ_iff 11 _).mpr
    refine ⟨(c, -e), ?_⟩
    apply Prod.ext
    · change T.C.dEq (by decide : (11 : ℤ) + 1 = 12) c = T.g.f 12 a - 0
      simpa only [sub_zero] using hc.symm
    · change T.k.f 11 c - T.D.dEq (by decide : (10 : ℤ) + 1 = 11) (-e) =
        T.h.f 11 b - x
      rw [map_neg, ← he]
      abel
  exact (QcrGysinBTMVSourceFactor.mv_of_class T hT 11 _ _ hclass).trans
    (KChainMap.mapH_mkH (KComplex.fibProj T.f) 12 (a, b) hab)
end MV

section GlobalWedge
variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X)

/-- Wedge a Čech cochain on the right with the restriction of a global form. -/
def cechWedgeGlobal (p q r : ℕ) (θ : deRhamSec s ⊤ r)
    (x : cechObj s V.open_ p q) : cechObj s V.open_ (p + r) q :=
  fun α ↦ deRhamWedge K (Sec s (V.inter α)) p r (x α)
    (deRhamSecRes s le_top r θ)

theorem cechWedgeGlobal_dV (p q r : ℕ) (θ : deRhamSec s ⊤ r)
    (x : cechObj s V.open_ p q) :
    cechDiff s V.open_ (p + r) q (cechWedgeGlobal s V p q r θ x) =
      cechWedgeGlobal s V p (q + 1) r θ (cechDiff s V.open_ p q x) := by
  funext α
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    deRhamMap (secRes s (opensInter_le_face V.open_ α k)) (p + r)
      (deRhamWedge K _ p r (x (α ∘ k.succAbove)) (deRhamSecRes s le_top r θ))) =
    ((deRhamWedge K _ p r).flip (deRhamSecRes s le_top r θ))
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
        deRhamSecRes s (opensInter_le_face V.open_ α k) p (x (α ∘ k.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul, deRhamMap_wedge, deRhamSecRes_comp_apply]
  rfl
end GlobalWedge

section AlternatingWedge
variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X)
theorem cechWedgeGlobal_isAlt (p q r : ℕ) (θ : deRhamSec s ⊤ r)
    (x : cechObj s V.open_ p q) (hx : IsAltCech s V.open_ x) :
    IsAltCech s V.open_ (cechWedgeGlobal s V p q r θ x) := by
  constructor
  · intro α hα
    change ((deRhamWedge K _ p r).flip (deRhamSecRes s le_top r θ)) (x α) = 0
    rw [hx.1 α hα, map_zero]
  · intro α σ
    change ((deRhamWedge K _ p r).flip (deRhamSecRes s le_top r θ))
      (x (α ∘ σ)) = (Equiv.Perm.sign σ : ℤ) •
        deRhamMap (secRes s _) (p + r) (deRhamWedge K _ p r (x α)
          (deRhamSecRes s le_top r θ))
    rw [hx.2 α σ, map_zsmul, deRhamMap_wedge, deRhamSecRes_comp_apply]
    rfl
variable [CharZero K]
variable (t : Fin V.m → Sec s ⊤)
variable (ht : ∀ i, IsUnit (secRes s (show V.open_ i ≤ ⊤ from le_top) (t i)))
/-- Deleted-first-index face has positive Čech sign. -/
theorem principalLogPrimitive_dV (e : Fin 4 ≃ Fin V.m)
    (u : (Sec s ⊤)ˣ) (hu : (u : Sec s ⊤) = t (e 0)) :
    cechDiff s V.open_ 4 2 (logarithmicScalingPrimitive s V t ht u (e 0) 2) =
      logarithmicCech s V t ht 3 := by
  apply IsAltCech.ext_of_equiv s V.open_ e
    ((logarithmicScalingPrimitive_isAlt s V t ht u (e 0) 2).cechDiff s V)
    (logarithmicCech_isAlt s V t ht 3)
  rw [logarithmicScalingPrimitive_boundary_full]
  change regularImmersionTheta (Fin.cons (logarithmicGlobalUnit s u (V.inter e))
    (fun i ↦ logarithmicCechUnit s V t ht e i.succ)) =
      regularImmersionTheta (logarithmicCechUnit s V t ht e)
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  apply Units.ext
  rw [logarithmicCechUnit_val]
  exact congrArg (secRes s le_top) hu
/-- The ordered four-normal logarithmic primitive with a right three-form factor. -/
def principalLogCupPrimitive (e : Fin 4 ≃ Fin V.m) (u : (Sec s ⊤)ˣ)
    (θ : deRhamSec s ⊤ 3) : cechObj s V.open_ 7 2 :=
  cechWedgeGlobal s V 4 2 3 θ (logarithmicScalingPrimitive s V t ht u (e 0) 2)

theorem principalLogCupPrimitive_dV (e : Fin 4 ≃ Fin V.m)
    (u : (Sec s ⊤)ˣ) (hu : (u : Sec s ⊤) = t (e 0))
    (θ : deRhamSec s ⊤ 3) :
    cechDiff s V.open_ 7 2 (principalLogCupPrimitive s V t ht e u θ) =
      cechWedgeGlobal s V 4 3 3 θ (logarithmicCech s V t ht 3) := by
  rw [principalLogCupPrimitive, cechWedgeGlobal_dV s V 4 2 3 θ _, principalLogPrimitive_dV s V t ht e u hu]
variable [X.IsSeparated]
theorem principalLogCupPrimitive_totalDifferential
    (hZero : ∀ W : X.Opens, IsAffineOpen W → Subsingleton (deRhamSec s W 8))
    (e : Fin 4 ≃ Fin V.m) (u : (Sec s ⊤)ˣ) (hu : (u : Sec s ⊤) = t (e 0))
    (θ : deRhamSec s ⊤ 3) :
    (cechDeRhamBicomplex s V).totD 9
      ((cechDeRhamBicomplex s V).totSingle (by decide : 7 + 2 = 9)
        (principalLogCupPrimitive s V t ht e u θ)) =
      (cechDeRhamBicomplex s V).totSingle (by decide : 7 + 3 = 10)
        (-cechWedgeGlobal s V 4 3 3 θ (logarithmicCech s V t ht 3)) := by
  have hH : (cechDeRhamBicomplex s V).dH 7 2
      (principalLogCupPrimitive s V t ht e u θ) = 0 :=
    funext (affineFamily_deRham_closed s hZero V.open_ V.isAffine _)
  rw [KBicomplex.totD_totSingle_of_dH_eq_zero _ _ _ hH]
  change (cechDeRhamBicomplex s V).totSingle _
    ((-1 : ℤ)^7 • cechDiff s V.open_ 7 2 (principalLogCupPrimitive s V t ht e u θ)) = _
  rw [principalLogCupPrimitive_dV s V t ht e u hu θ,
    show (-1 : ℤ)^7 = -1 from by decide, neg_one_zsmul]
end AlternatingWedge

section OpenTopForms
attribute [local semireducible] Sec Sec.commRing Sec.algebra
variable {K : Type} [Field K] {X Y : Scheme}
theorem openPullback_topZero (j : Y ⟶ X) [IsOpenImmersion j]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (hj : j ≫ sX = sY) (p : ℕ)
    (hZero : ∀ W : X.Opens, IsAffineOpen W → Subsingleton (deRhamSec sX W p))
    (V : Y.Opens) (hV : IsAffineOpen V) : Subsingleton (deRhamSec sY V p) := by
  let φ := secPullback hj (j.preimage_image_eq V).ge
  have hφ : Function.Bijective φ :=
    KunnethPullbackAux.bijective_appLE_of_eq j rfl (j.preimage_image_eq V).ge
  have hs := deRhamMap_surjective_of_surjective hφ.surjective p
  exact ⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    exact congrArg (deRhamMap φ p)
      ((hZero _ (j.isAffineOpen_iff_of_isOpenImmersion.mpr hV)).elim a b)⟩
end OpenTopForms

section ThreeNormalCup
variable {K : Type} [Field K] [CharZero K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (hTop : IsAffineOpen (⊤ : X.Opens))
variable (t : Fin 3 → Sec s ⊤)

def localThreeNormalCupCochain (θ : deRhamSec s ⊤ 3) :
    cechObj ((basicOpenSup s t).ι ≫ s) (basicOpenCover s hTop t).open_ 6 2 :=
  cechWedgeGlobal ((basicOpenSup s t).ι ≫ s) (basicOpenCover s hTop t) 3 2 3
    (deRhamMap (secPullback (f := (basicOpenSup s t).ι) rfl
      (le_preimage_top _ ⊤)) 3 θ) (localRegularImmersionCech s hTop t).val

theorem localThreeNormalCupCochain_isAlt (θ : deRhamSec s ⊤ 3) :
    IsAltCech ((basicOpenSup s t).ι ≫ s) (basicOpenCover s hTop t).open_
      (localThreeNormalCupCochain s hTop t θ) :=
  cechWedgeGlobal_isAlt _ _ 3 2 3 _ _
    (logarithmicCech_isAlt _ _ _ _ 2)

theorem localThreeNormalCupCochain_cech_closed (θ : deRhamSec s ⊤ 3) :
    cechDiff ((basicOpenSup s t).ι ≫ s) (basicOpenCover s hTop t).open_ 6 2
      (localThreeNormalCupCochain s hTop t θ) = 0 :=
  congrArg Subtype.val
    ((cechAltSubmodule_subsingleton_of_ge ((basicOpenSup s t).ι ≫ s)
      (basicOpenCover s hTop t).open_ 6 3 (by change 3 ≤ 3; omega)).elim
        ((cechAltBicomplex ((basicOpenSup s t).ι ≫ s) (basicOpenCover s hTop t)).dV 6 2
          ⟨localThreeNormalCupCochain s hTop t θ,
            localThreeNormalCupCochain_isAlt s hTop t θ⟩) 0)

variable [X.IsSeparated]
variable (hTopZero : ∀ W : X.Opens, IsAffineOpen W → Subsingleton (deRhamSec s W 7))

def localThreeNormalCupClosed (θ : deRhamSec s ⊤ 3) :
    ClosedCech ((basicOpenSup s t).ι ≫ s) (basicOpenCover s hTop t) 6 2 where
  val := localThreeNormalCupCochain s hTop t θ
  cech_closed := localThreeNormalCupCochain_cech_closed s hTop t θ
  deRham_closed := funext fun α ↦
    (openPullback_topZero (basicOpenSup s t).ι rfl 7 hTopZero _
      ((basicOpenCover s hTop t).inter_isAffine α)).elim _ _

attribute [local irreducible] H_dR H_dR_support H_dR_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

def localThreeNormalCupSupportClass
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup s t).toScheme))
    (θ : deRhamSec s ⊤ 3) :
    H_dR_support (j := (basicOpenSup s t).ι) (sX := s) rfl hX hOff 9 :=
  positiveConnecting rfl hX hOff 8
    (H_dR_equiv _ hOff (basicOpenCover s hTop t) 8
      (localThreeNormalCupClosed s hTop t hTopZero θ).toTotalClass)
end ThreeNormalCup

section RowLift
variable {K : Type} [Field K] [CharZero K]
variable {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)} {j : U ⟶ M} {i : Z ⟶ M}
variable {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
variable (D : SmoothDivisorData (K := K) hj hi)

private def threeNormalLogForm (k₀ : Fin D.covM.m)
    (v : ∀ α : Fin 3 → Fin D.covM.m, Fin 3 → (Sec sM (D.covM.inter α))ˣ)
    (θ : cechObj sM D.covM.open_ 3 2) (α : Fin 3 → Fin D.covM.m) :
    logForms (K := K) (D.mapU α) (D.t α) 7 := by
  classical
  exact if ∀ k, α k ≠ k₀ then
    localDlogLift (D.hLoc α) 6
      (deRhamWedge K _ 3 3 (regularImmersionTheta (v α)) (θ α)) else 0

def threeNormalLogCechLift (k₀ : Fin D.covM.m)
    (v : ∀ α : Fin 3 → Fin D.covM.m, Fin 3 → (Sec sM (D.covM.inter α))ˣ)
    (θ : cechObj sM D.covM.open_ 3 2) : D.logBicomplex.obj 7 2 :=
  ⟨fun α ↦ (threeNormalLogForm D k₀ v θ α).1,
    fun α ↦ (threeNormalLogForm D k₀ v θ α).2⟩

theorem threeNormalLogCechLift_residue (k₀ : Fin D.covM.m)
    (v : ∀ α : Fin 3 → Fin D.covM.m, Fin 3 → (Sec sM (D.covM.inter α))ˣ)
    (θ : cechObj sM D.covM.open_ 3 2) :
    logCechResidue D 6 2 (threeNormalLogCechLift D k₀ v θ) =
      fun α ↦ if ∀ k, α k ≠ k₀ then
        deRhamMap (D.mapZ α) 6
          (deRhamWedge K _ 3 3 (regularImmersionTheta (v α)) (θ α)) else 0 := by
  classical
  have h : ∀ α : Fin 3 → Fin D.covM.m,
      localRes (D.mapU α) (D.mapZ α) (D.t α)
        (D.hLoc α) (D.hQuot α) (D.hSmooth α) 6
        (threeNormalLogForm D k₀ v θ α) =
      if ∀ k, α k ≠ k₀ then
        deRhamMap (D.mapZ α) 6
          (deRhamWedge K _ 3 3 (regularImmersionTheta (v α)) (θ α)) else 0 := by
    intro α
    simp only [threeNormalLogForm]
    by_cases hα : ∀ k, α k ≠ k₀
    · erw [ite_eq_left hα, ite_eq_left hα]
      exact threeNormal_residue (D.hLoc α) (D.hQuot α) (D.hSmooth α) _ _
    · erw [ite_eq_right hα, ite_eq_right hα]
      exact map_zero _
  exact funext h
end RowLift

end QcrGysinBTDivisorNorm

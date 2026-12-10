import Proposal.QcrGysinBTCoherentOverlapLift
import Proposal.QcrGysinBTMonicTraceEval
import Proposal.QcrGysinBTStdSeal
import Proposal.QcrAlphaFrameChart
import Proposal.QcrCartierHrel
import Proposal.QcrHypersurfaceFinal
import Proposal.QcrSeedTraceClose28
import Proposal.QcrPillar1
import Proposal.QcrGysinBTMVImageDone

/-!
# Consolidated closing bridge, certificate bridge, and sealed half-1 plug-in

Merges `QcrGysinBTClosingBridge`, `QcrGysinBTCertBridge`, and `QcrGysinBTHalf1Plugged`
into a single self-contained module with purely standard Lean 4 proofs.
-/

set_option autoImplicit false
noncomputable section

section ClosingBridge

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrGysinBTFourNormal QcrGysinBTGlobalBridge
open QcrGysinBTMVSource QcrGysinBTMVSourceFactor
open QcrGysinBTGlobalEnlargeDet
open QcrGysinBTMonicTraceEval
open QcrGysinBTProductEval (productInverseChange_comp_structure)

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
attribute [local irreducible] curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] supportedLogResidueEquiv logResidueCoverEquiv

namespace QcrGysinBTClosingBridge

private theorem closeByExcision
    {K A B S T : Type} [CommRing K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]
    (e : S ≃ₗ[K] T) (f r : A →ₗ[K] B)
    (z : A → S) (q : S → B) (p : T → B)
    (hf : ∀ a, f a = p (e (z a)))
    (hp : ∃ c : Kˣ, ∀ t, p t = (c : K) • q (e.symm t))
    (hq : ∃ u : Kˣ, ∀ a, q (z a) = (u : K) • r a) :
    ∃ c : Kˣ, f = (c : K) • r :=
  hp.elim fun c hc ↦ hq.elim fun u hu ↦
    ⟨c * u, LinearMap.ext fun a ↦
      (hf a).trans ((hc (e (z a))).trans
        ((congrArg (fun s ↦ (c : K) • q s) (e.symm_apply_apply (z a))).trans
          ((congrArg (fun b ↦ (c : K) • b) (hu a)).trans
            (smul_smul (c : K) (u : K) (r a)))))⟩

private theorem regularOverlapClass_eq_monicOverlapFractionClass
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    regularOverlapClass θ = QcrGysinBTMVImageClose.monicOverlapFractionClass
      (QcrGysinBTRegularNumeratorEnd.regularNumerator θ) := rfl

attribute [local irreducible] regularOverlapClass
attribute [local irreducible] QcrGysinBTMVImageClose.monicOverlapFractionClass
attribute [local irreducible] QcrGysinBTRegularNumeratorEnd.regularNumerator

private def pushValue {K : Type} [Field K] {X Y M : Scheme}
    [X.IsSeparated] [Y.IsSeparated] [M.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sM : M ⟶ Spec (CommRingCat.of K)} (D : KProdData sX sY sM)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hM : Nonempty (FinAffineCover M)) (p d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sM hM (Int.ofNat (p + d))) : H_dR sX hX (Int.ofNat p) :=
  kunnethPushforward D hX hY hM p d tr z

private theorem pushValue_congrField
    {K : Type} {X Y M : Scheme}
    (sx₁ sx₂ : X.IsSeparated) (sy₁ sy₂ : Y.IsSeparated) (sm₁ sm₂ : M.IsSeparated)
    (f₁ f₂ : Field K) (hf : f₁ = f₂)
    {sX₁ : X ⟶ Spec (@CommRingCat.of K f₁.toCommRing)}
    {sX₂ : X ⟶ Spec (@CommRingCat.of K f₂.toCommRing)}
    {sY₁ : Y ⟶ Spec (@CommRingCat.of K f₁.toCommRing)}
    {sY₂ : Y ⟶ Spec (@CommRingCat.of K f₂.toCommRing)}
    {sM₁ : M ⟶ Spec (@CommRingCat.of K f₁.toCommRing)}
    {sM₂ : M ⟶ Spec (@CommRingCat.of K f₂.toCommRing)}
    (hx : HEq sX₁ sX₂) (hy : HEq sY₁ sY₂) (hm : HEq sM₁ sM₂)
    (D₁ : @KProdData K f₁.toCommRing X Y M sX₁ sY₁ sM₁)
    (D₂ : @KProdData K f₂.toCommRing X Y M sX₂ sY₂ sM₂) (hD : HEq D₁ D₂)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hM : Nonempty (FinAffineCover M)) (p d : ℕ)
    (tr₁ : letI := f₁; H_dR sY₁ hY (Int.ofNat d) →ₗ[K] K)
    (tr₂ : letI := f₂; H_dR sY₂ hY (Int.ofNat d) →ₗ[K] K) (htr : HEq tr₁ tr₂)
    (z₁ : @H_dR K f₁.toCommRing M sM₁ hM (Int.ofNat (p + d)))
    (z₂ : @H_dR K f₂.toCommRing M sM₂ hM (Int.ofNat (p + d))) (hz : HEq z₁ z₂) :
    HEq (@pushValue K f₁ X Y M sx₁ sy₁ sm₁ sX₁ sY₁ sM₁ D₁ hX hY hM p d tr₁ z₁)
      (@pushValue K f₂ X Y M sx₂ sy₂ sm₂ sX₂ sY₂ sM₂ D₂ hX hY hM p d tr₂ z₂) := by
  cases Subsingleton.elim sx₁ sx₂
  cases Subsingleton.elim sy₁ sy₂
  cases Subsingleton.elim sm₁ sm₂
  casesm* _ = _, HEq _ _
  rfl

private def gysinValue :=
  fun {K : Type} [Field K] [CharZero K] {M₁ U₁ Z₁ M₂ U₂ Z₂ : AlgebraicGeometry.Scheme} [M₁.IsSeparated] [U₁.IsSeparated]
      [Z₁.IsSeparated] [M₂.IsSeparated] [U₂.IsSeparated] [Z₂.IsSeparated] {sM₁ : M₁ ⟶ AlgebraicGeometry.Spec ↧K}
      {sU₁ : U₁ ⟶ AlgebraicGeometry.Spec ↧K} {sZ₁ : Z₁ ⟶ AlgebraicGeometry.Spec ↧K} {sM₂ : M₂ ⟶ AlgebraicGeometry.Spec ↧K}
      {sU₂ : U₂ ⟶ AlgebraicGeometry.Spec ↧K} {sZ₂ : Z₂ ⟶ AlgebraicGeometry.Spec ↧K} {j₁ : U₁ ⟶ M₁} {i₁ : Z₁ ⟶ M₁}
      {j₂ : U₂ ⟶ M₂} {i₂ : Z₂ ⟶ M₂} {hj₁ : CategoryTheory.CategoryStruct.comp j₁ sM₁ = sU₁}
      {hi₁ : CategoryTheory.CategoryStruct.comp i₁ sM₁ = sZ₁} {hj₂ : CategoryTheory.CategoryStruct.comp j₂ sM₂ = sU₂}
      {hi₂ : CategoryTheory.CategoryStruct.comp i₂ sM₂ = sZ₂} {D₁ : QcrHypersurfaceResidue.SmoothDivisorData hj₁ hi₁}
      {D₂ : QcrHypersurfaceResidue.SmoothDivisorData hj₂ hi₂} {fM : M₂ ⟶ M₁} {fU : U₂ ⟶ U₁} {fZ : Z₂ ⟶ Z₁}
      {hfM : CategoryTheory.CategoryStruct.comp fM sM₁ = sM₂} {hfU : CategoryTheory.CategoryStruct.comp fU sU₁ = sU₂}
      {hfZ : CategoryTheory.CategoryStruct.comp fZ sZ₁ = sZ₂}
      (F : QcrHypersurfaceResidue.SmoothDivisorHom D₁ D₂ hfM hfU hfZ) (hM₁ : Nonempty (FinAffineCover M₁))
      (hM₂ : Nonempty (FinAffineCover M₂)) (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂))
      (z : H_dR_support hfZ hZ₁ hZ₂ 10) =>
    (supportedDivisorGysin F hM₁ hM₂ hZ₁ hZ₂) z

private theorem gysinValue_congr :
  ∀ (f : (type_of% @gysinValue)) (K K' : Type) (_e_1 : K = K') (inst : Field K) (inst' : Field K') (_e_2 : inst ≍ inst')
    (inst_1 : CharZero K) (inst'_1 : CharZero K') (_e_3 : inst_1 ≍ inst'_1) (M₁ M₁' : AlgebraicGeometry.Scheme)
    (_e_4 : M₁ = M₁') (U₁ U₁' : AlgebraicGeometry.Scheme) (_e_5 : U₁ = U₁') (Z₁ Z₁' : AlgebraicGeometry.Scheme)
    (_e_6 : Z₁ = Z₁') (M₂ M₂' : AlgebraicGeometry.Scheme) (_e_7 : M₂ = M₂') (U₂ U₂' : AlgebraicGeometry.Scheme)
    (_e_8 : U₂ = U₂') (Z₂ Z₂' : AlgebraicGeometry.Scheme) (_e_9 : Z₂ = Z₂') (inst_2 : M₁.IsSeparated)
    (inst'_2 : M₁'.IsSeparated) (_e_10 : inst_2 ≍ inst'_2) (inst_3 : U₁.IsSeparated) (inst'_3 : U₁'.IsSeparated)
    (_e_11 : inst_3 ≍ inst'_3) (inst_4 : Z₁.IsSeparated) (inst'_4 : Z₁'.IsSeparated) (_e_12 : inst_4 ≍ inst'_4)
    (inst_5 : M₂.IsSeparated) (inst'_5 : M₂'.IsSeparated) (_e_13 : inst_5 ≍ inst'_5) (inst_6 : U₂.IsSeparated)
    (inst'_6 : U₂'.IsSeparated) (_e_14 : inst_6 ≍ inst'_6) (inst_7 : Z₂.IsSeparated) (inst'_7 : Z₂'.IsSeparated)
    (_e_15 : inst_7 ≍ inst'_7) (sM₁ : M₁ ⟶ AlgebraicGeometry.Spec ↧K) (sM₁' : M₁' ⟶ AlgebraicGeometry.Spec ↧K')
    (_e_16 : sM₁ ≍ sM₁') (sU₁ : U₁ ⟶ AlgebraicGeometry.Spec ↧K) (sU₁' : U₁' ⟶ AlgebraicGeometry.Spec ↧K')
    (_e_17 : sU₁ ≍ sU₁') (sZ₁ : Z₁ ⟶ AlgebraicGeometry.Spec ↧K) (sZ₁' : Z₁' ⟶ AlgebraicGeometry.Spec ↧K')
    (_e_18 : sZ₁ ≍ sZ₁') (sM₂ : M₂ ⟶ AlgebraicGeometry.Spec ↧K) (sM₂' : M₂' ⟶ AlgebraicGeometry.Spec ↧K')
    (_e_19 : sM₂ ≍ sM₂') (sU₂ : U₂ ⟶ AlgebraicGeometry.Spec ↧K) (sU₂' : U₂' ⟶ AlgebraicGeometry.Spec ↧K')
    (_e_20 : sU₂ ≍ sU₂') (sZ₂ : Z₂ ⟶ AlgebraicGeometry.Spec ↧K) (sZ₂' : Z₂' ⟶ AlgebraicGeometry.Spec ↧K')
    (_e_21 : sZ₂ ≍ sZ₂') (j₁ : U₁ ⟶ M₁) (j₁' : U₁' ⟶ M₁') (_e_22 : j₁ ≍ j₁') (i₁ : Z₁ ⟶ M₁) (i₁' : Z₁' ⟶ M₁')
    (_e_23 : i₁ ≍ i₁') (j₂ : U₂ ⟶ M₂) (j₂' : U₂' ⟶ M₂') (_e_24 : j₂ ≍ j₂') (i₂ : Z₂ ⟶ M₂) (i₂' : Z₂' ⟶ M₂')
    (_e_25 : i₂ ≍ i₂') (hj₁ : CategoryTheory.CategoryStruct.comp j₁ sM₁ = sU₁)
    (hj₁' : CategoryTheory.CategoryStruct.comp j₁' sM₁' = sU₁') (_e_26 : hj₁ ≍ hj₁')
    (hi₁ : CategoryTheory.CategoryStruct.comp i₁ sM₁ = sZ₁) (hi₁' : CategoryTheory.CategoryStruct.comp i₁' sM₁' = sZ₁')
    (_e_27 : hi₁ ≍ hi₁') (hj₂ : CategoryTheory.CategoryStruct.comp j₂ sM₂ = sU₂)
    (hj₂' : CategoryTheory.CategoryStruct.comp j₂' sM₂' = sU₂') (_e_28 : hj₂ ≍ hj₂')
    (hi₂ : CategoryTheory.CategoryStruct.comp i₂ sM₂ = sZ₂) (hi₂' : CategoryTheory.CategoryStruct.comp i₂' sM₂' = sZ₂')
    (_e_29 : hi₂ ≍ hi₂') (D₁ : QcrHypersurfaceResidue.SmoothDivisorData hj₁ hi₁)
    (D₁' : QcrHypersurfaceResidue.SmoothDivisorData hj₁' hi₁') (_e_30 : D₁ ≍ D₁')
    (D₂ : QcrHypersurfaceResidue.SmoothDivisorData hj₂ hi₂) (D₂' : QcrHypersurfaceResidue.SmoothDivisorData hj₂' hi₂')
    (_e_31 : D₂ ≍ D₂') (fM : M₂ ⟶ M₁) (fM' : M₂' ⟶ M₁') (_e_32 : fM ≍ fM') (fU : U₂ ⟶ U₁) (fU' : U₂' ⟶ U₁')
    (_e_33 : fU ≍ fU') (fZ : Z₂ ⟶ Z₁) (fZ' : Z₂' ⟶ Z₁') (_e_34 : fZ ≍ fZ')
    (hfM : CategoryTheory.CategoryStruct.comp fM sM₁ = sM₂) (hfM' : CategoryTheory.CategoryStruct.comp fM' sM₁' = sM₂')
    (_e_35 : hfM ≍ hfM') (hfU : CategoryTheory.CategoryStruct.comp fU sU₁ = sU₂)
    (hfU' : CategoryTheory.CategoryStruct.comp fU' sU₁' = sU₂') (_e_36 : hfU ≍ hfU')
    (hfZ : CategoryTheory.CategoryStruct.comp fZ sZ₁ = sZ₂) (hfZ' : CategoryTheory.CategoryStruct.comp fZ' sZ₁' = sZ₂')
    (_e_37 : hfZ ≍ hfZ') (F : QcrHypersurfaceResidue.SmoothDivisorHom D₁ D₂ hfM hfU hfZ)
    (F' : QcrHypersurfaceResidue.SmoothDivisorHom D₁' D₂' hfM' hfU' hfZ') (_e_38 : F ≍ F')
    (hM₁ : Nonempty (FinAffineCover M₁)) (hM₁' : Nonempty (FinAffineCover M₁')) (_e_39 : hM₁ ≍ hM₁')
    (hM₂ : Nonempty (FinAffineCover M₂)) (hM₂' : Nonempty (FinAffineCover M₂')) (_e_40 : hM₂ ≍ hM₂')
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₁' : Nonempty (FinAffineCover Z₁')) (_e_41 : hZ₁ ≍ hZ₁')
    (hZ₂ : Nonempty (FinAffineCover Z₂)) (hZ₂' : Nonempty (FinAffineCover Z₂')) (_e_42 : hZ₂ ≍ hZ₂')
    (z : H_dR_support hfZ hZ₁ hZ₂ 10) (z' : H_dR_support hfZ' hZ₁' hZ₂' 10) (_e_43 : z ≍ z'),
    f F hM₁ hM₂ hZ₁ hZ₂ z ≍ f F' hM₁' hM₂' hZ₁' hZ₂' z' := by
  intro f a1 b1 e1 a2 b2 e2 a3 b3 e3 a4 b4 e4 a5 b5 e5 a6 b6 e6 a7 b7 e7 a8 b8 e8 a9 b9 e9 a10 b10 e10 a11 b11 e11 a12 b12 e12 a13 b13 e13 a14 b14 e14 a15 b15 e15 a16 b16 e16 a17 b17 e17 a18 b18 e18 a19 b19 e19 a20 b20 e20 a21 b21 e21 a22 b22 e22 a23 b23 e23 a24 b24 e24 a25 b25 e25 a26 b26 e26 a27 b27 e27 a28 b28 e28 a29 b29 e29 a30 b30 e30 a31 b31 e31 a32 b32 e32 a33 b33 e33 a34 b34 e34 a35 b35 e35 a36 b36 e36 a37 b37 e37 a38 b38 e38 a39 b39 e39 a40 b40 e40 a41 b41 e41 a42 b42 e42 a43 b43 e43
  cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7
  cases e8; cases e9; cases e10; cases e11; cases e12; cases e13; cases e14
  cases e15; cases e16; cases e17; cases e18; cases e19; cases e20; cases e21
  cases e22; cases e23; cases e24; cases e25; cases e26; cases e27; cases e28
  cases e29; cases e30; cases e31; cases e32; cases e33; cases e34; cases e35
  cases e36; cases e37; cases e38; cases e39; cases e40; cases e41; cases e42
  cases e43
  rfl

set_option linter.auxLemma false in
private theorem changedStdIncidenceTrace_eq_pushforward (alpha : H_dR sX hX 4) :
    changedStdIncidenceTrace alpha =
      kunnethPushforward (K := GenericField) projectiveProductData hP hP5 hAmbientP5L 2 10
      projChangedStdResidue (H_dR_support_to_H_dR (K := GenericField) (j := projectiveCurveComplement.ι)
        (sX := sAmbientP5L) rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        (supportedDivisorGysin (K := GenericField) projectiveDivisorRestrictionHom hAmbientP5L
          (hProjectiveOpen projectiveCurveComplement) hAmbient hUC (incidenceSupportedCup alpha))) := by
  refine @eq_of_heq (H_dR sP hP 2) _ _ ?_
  refine pushValue_congrField (K := GenericField) (X := P) (Y := QcrHypersurfaceResidue.P5_K)
    (M := ambientP5L) changedStdIncidenceTrace._proof_1 Scheme.instIsSeparatedOfIsAffine
    changedStdIncidenceTrace._proof_3 (Proj.instIsSeparated (QcrHypersurfaceResidue.ProjGrad GenericField 5))
    changedStdIncidenceTrace._proof_5 (pullback_isSeparated sP sP5)
    (@FractionRing.field ParamPoly _ CurveAlt._proof_1) (FractionRing.field ParamPoly)
    (congrArg (@FractionRing.field ParamPoly _) (Subsingleton.elim CurveAlt._proof_1
      (MvPolynomial.instIsDomainOfIsCancelAdd : IsDomain ParamPoly)))
    (sX₁ := sP) (sX₂ := sP) (sY₁ := sP5) (sY₂ := sP5)
    (sM₁ := sAmbientP5L) (sM₂ := sAmbientP5L) HEq.rfl HEq.rfl HEq.rfl
    projectiveProductData projectiveProductData HEq.rfl hP hP5 hAmbientP5L 2 10
    projChangedStdResidue projChangedStdResidue HEq.rfl _ _ ?_
  have hstruct := Subsingleton.elim changedStdIncidenceTrace._proof_7 (rfl : projectiveCurveComplement.ι ≫ sAmbientP5L = projectiveCurveComplement.ι ≫ sAmbientP5L)
  congrm H_dR_support_to_H_dR (K := GenericField) (j := projectiveCurveComplement.ι)
    (sX := sAmbientP5L) $hstruct hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 ?gs
  apply eq_of_heq
  apply gysinValue_congr (f := @gysinValue) (K := GenericField) (K' := GenericField)
    (M₁ := ambientP5L) (M₁' := ambientP5L)
    (U₁ := projectiveHypersurfaceComplement.toScheme) (U₁' := projectiveHypersurfaceComplement.toScheme)
    (Z₁ := ambientXL) (Z₁' := ambientXL)
    (M₂ := projectiveCurveComplement.toScheme) (M₂' := projectiveCurveComplement.toScheme)
    (U₂ := projectiveHypersurfaceComplement.toScheme) (U₂' := projectiveHypersurfaceComplement.toScheme)
    (Z₂ := U_C.toScheme) (Z₂' := U_C.toScheme)
  all_goals first
    | exact heq_of_eq (congrArg (@FractionRing.field ParamPoly _) (Subsingleton.elim _ _))
    | exact proof_irrel_heq _ _
    | rfl

set_option linter.auxLemma false in
private theorem ambientIncidenceClass_eq_forgetGysin (alpha : H_dR sX hX 4) :
    ambientIncidenceClass alpha = H_dR_support_to_H_dR (K := GenericField) (j := projectiveCurveComplement.ι)
        (sX := sAmbientP5L) rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        (supportedDivisorGysin (K := GenericField) projectiveDivisorRestrictionHom hAmbientP5L
          (hProjectiveOpen projectiveCurveComplement) hAmbient hUC (incidenceSupportedCup alpha)) := by
  unfold ambientIncidenceClass
  have hstruct := Subsingleton.elim ambientIncidenceClass._proof_4 (rfl : projectiveCurveComplement.ι ≫ sAmbientP5L = projectiveCurveComplement.ι ≫ sAmbientP5L)
  congrm H_dR_support_to_H_dR (K := GenericField) (j := projectiveCurveComplement.ι)
    (sX := sAmbientP5L) $hstruct hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 ?gs
  apply eq_of_heq
  apply gysinValue_congr (f := @gysinValue) (K := GenericField) (K' := GenericField)
    (M₁ := ambientP5L) (M₁' := ambientP5L)
    (U₁ := projectiveHypersurfaceComplement.toScheme) (U₁' := projectiveHypersurfaceComplement.toScheme)
    (Z₁ := ambientXL) (Z₁' := ambientXL)
    (M₂ := projectiveCurveComplement.toScheme) (M₂' := projectiveCurveComplement.toScheme)
    (U₂ := projectiveHypersurfaceComplement.toScheme) (U₂' := projectiveHypersurfaceComplement.toScheme)
    (Z₂ := U_C.toScheme) (Z₂' := U_C.toScheme)
  all_goals first
    | exact heq_of_eq (congrArg (@FractionRing.field ParamPoly _) (Subsingleton.elim _ _))
    | exact proof_irrel_heq _ _
    | rfl

private theorem changedStdIncidenceTrace_eq_prodResidueH (alpha : H_dR sX hX 4) :
    changedStdIncidenceTrace alpha =
      QcrGysinBTProductEvalClose.prodResidueH (changedAmbientIncidenceClass alpha) := by
  refine Eq.trans (α := H_dR sP hP 2) (changedStdIncidenceTrace_eq_pushforward alpha) ?_
  rw [← ambientIncidenceClass_eq_forgetGysin alpha]
  exact productTrace_changed (ambientIncidenceClass alpha)

attribute [local irreducible] Sec.commRing Sec.algebra cechAltComplex
attribute [local irreducible] δ_MV concreteMonicFractionClass

set_option linter.auxLemma false in
attribute [local instance] ambientIncidenceClass._proof_2

-- Cache the function projection so comparison hypotheses do not duplicate support instances.
private def mvBoundary := δ_MV.toFun
attribute [local irreducible] mvBoundary

abbrev SourceComparison (mvSourceUnit : GenericFieldˣ) : Prop :=
  ∀ (alpha : H_dR (K := GenericField) sX hX 4) (z : CurveAlt.obj (K := GenericField) 4) (hz : CurveAlt.d (K := GenericField) 4 z = 0),
    curveClass z hz = H_dR_pullback (K := GenericField) curveToX_comp_sX hCurve hX 4 alpha →
    ∀ L : TwoOpenLift (K := GenericField) curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
      3 (curveAltTopSlot z).val,
      ambientIncidenceClass alpha =
        (mvSourceUnit : GenericField) • mvBoundary (regularOverlapClass L.θ₀inf)

abbrev ImageComparison (mvImageUnit : GenericFieldˣ) : Prop :=
  ∀ θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3,
    H_dR_pullback (K := GenericField) productInverseChange_comp_structure hAmbientP5L hAmbientP5L 12
      (mvBoundary (QcrGysinBTMVImageClose.monicOverlapFractionClass
        (QcrGysinBTRegularNumeratorEnd.regularNumerator θ))) =
      (mvImageUnit : GenericField) • concreteMonicFractionClass θ

set_option linter.auxLemma false in
private theorem changedAmbientIncidenceClass_eq_pullback (alpha : H_dR sX hX 4) :
    changedAmbientIncidenceClass alpha =
      H_dR_pullback (K := GenericField) productInverseChange_comp_structure hAmbientP5L hAmbientP5L 12
        (ambientIncidenceClass alpha) := rfl

private theorem transport_units {K A : Type} [CommRing K] [AddCommGroup A] [Module K A]
    (p : A →ₗ[K] A) (s t : Kˣ) (x y c : A)
    (hs : x = (s : K) • y) (ht : p y = (t : K) • c) :
    p x = ((s * t : Kˣ) : K) • c := by
  rw [hs, map_smul, ht, smul_smul]
  rfl

private theorem image_regular (mvImageUnit : GenericFieldˣ) (himage : ImageComparison mvImageUnit)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    H_dR_pullback (K := GenericField) productInverseChange_comp_structure hAmbientP5L hAmbientP5L 12
      (mvBoundary (regularOverlapClass θ)) = (mvImageUnit : GenericField) • concreteMonicFractionClass θ :=
  (congrArg (fun x => H_dR_pullback (K := GenericField) productInverseChange_comp_structure
    hAmbientP5L hAmbientP5L 12 (mvBoundary x))
    (regularOverlapClass_eq_monicOverlapFractionClass θ)).trans (himage θ)

private theorem changedAmbient_units
    (s t : GenericFieldˣ) (alpha : H_dR (K := GenericField) sX hX 4)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (hs : ambientIncidenceClass alpha = (s : GenericField) • mvBoundary (regularOverlapClass θ))
    (ht : H_dR_pullback (K := GenericField) productInverseChange_comp_structure hAmbientP5L hAmbientP5L 12
      (mvBoundary (regularOverlapClass θ)) = (t : GenericField) • concreteMonicFractionClass θ) :
    changedAmbientIncidenceClass alpha = ((s * t : GenericFieldˣ) : GenericField) • concreteMonicFractionClass θ :=
  (changedAmbientIncidenceClass_eq_pullback alpha).trans
    (transport_units (K := GenericField) (A := H_dR (K := GenericField) sAmbientP5L hAmbientP5L 12)
      (H_dR_pullback (K := GenericField) productInverseChange_comp_structure hAmbientP5L hAmbientP5L 12)
      s t (ambientIncidenceClass alpha) (mvBoundary (regularOverlapClass θ))
      (concreteMonicFractionClass θ) hs ht)

theorem overlapGeometry_of_halves
    (mvSourceUnit mvImageUnit : GenericFieldˣ)
    (hsource : SourceComparison mvSourceUnit)
    (himage : ImageComparison mvImageUnit) :
    OverlapGeometry := by
  refine overlapGeometry_of_comparison (mvSourceUnit * mvImageUnit)
    concreteMonicFractionClass changedStdIncidenceTrace_eq_prodResidueH ?_
    concreteMonicFractionClass_eval
  intro alpha z hz hrep L
  exact changedAmbient_units mvSourceUnit mvImageUnit alpha L.θ₀inf
    (hsource alpha z hz hrep L) (image_regular mvImageUnit himage L.θ₀inf)

theorem exists_unit_changedStdResidue_eq_restrictedCurveTrace_of_halves
    (mvSourceUnit mvImageUnit : GenericFieldˣ)
    (hsource : SourceComparison mvSourceUnit)
    (himage : ImageComparison mvImageUnit) :
    ∃ u : GenericFieldˣ, ∀ alpha : H_dR sX hX 4,
      changedStdIncidenceTrace alpha = (u : GenericField) • restrictedCurveTrace alpha :=
  exists_changedStdResidue_of_overlap
    (overlapGeometry_of_halves mvSourceUnit mvImageUnit hsource himage)

theorem exists_unit_correspondenceTrace_eq_of_halves
    (mvSourceUnit mvImageUnit : GenericFieldˣ)
    (hsource : SourceComparison mvSourceUnit)
    (himage : ImageComparison mvImageUnit) :
    ∃ c₂ : GenericFieldˣ,
      correspondenceTrace QcrGysinClassClosing.gammaSupported =
        (c₂ : GenericField) • restrictedCurveTrace :=
  closeByExcision (K := GenericField) (projectiveCurveSupportExcision 12)
    (correspondenceTrace QcrGysinClassClosing.gammaSupported) restrictedCurveTrace
    (fun alpha ↦ supportedDivisorGysin (K := GenericField) projectiveDivisorRestrictionHom hAmbientP5L
      (hProjectiveOpen projectiveCurveComplement) hAmbient hUC (incidenceSupportedCup alpha))
    (fun z ↦ kunnethPushforward (K := GenericField) projectiveProductData hP hP5 hAmbientP5L 2 10
      projChangedStdResidue
      (H_dR_support_to_H_dR (K := GenericField) (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
        rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 z))
    projectiveExcisionTrace
    correspondenceTrace_gammaSupported_eq_excisionTrace
    exists_unit_projectiveExcisionTrace_eq_projChangedStdResidue
    ((exists_unit_changedStdResidue_eq_restrictedCurveTrace_of_halves
      mvSourceUnit mvImageUnit hsource himage).elim fun u hu ↦
        ⟨u, fun alpha ↦ (changedStdIncidenceTrace_eq_pushforward alpha).symm.trans (hu alpha)⟩)

end QcrGysinBTClosingBridge

end ClosingBridge

section CertBridge

open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTClosingBridge
open QcrGysinBindingFinal QcrTraceFormInstance

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] QcrGysinClassClosing.gammaSupported

namespace QcrGysinBTCertBridge

theorem genericFrameKernel_ne_bot_of_halves
    (mvSourceUnit mvImageUnit : GenericFieldˣ)
    (hsource : SourceComparison mvSourceUnit)
    (himage : ImageComparison mvImageUnit) :
    QcrSymbols.genericFrameKernel ≠ ⊥ :=
  QcrAlphaFrameChart.exists_unit_pullback_alphaFrame_HdR.elim fun c₁ hframe ↦
    (exists_unit_correspondenceTrace_eq_of_halves
      mvSourceUnit mvImageUnit hsource himage).elim fun c₂ hgeometry ↦
      (exists_nonzero_supported_chi_eigenvector_of_universal_trace
        QcrHypersurfaceFinal.alphaFrame_HdR QcrGysinClassClosing.gammaSupported
        c₁ c₂ hframe hgeometry QcrHypersurfaceFinal.alphaFrame_HdR_mem_chi
        (QcrCartierHrel.exists_traceFormClass_ne_zero_of_nonvanishing
          QcrSeedTraceClose28.reducedTargetNonvanishing)).elim fun beta hbeta ↦
        QcrHypersurfaceFinal.genericFrameKernel_ne_bot_of_nonzero_chi_supported
          beta hbeta.1 hbeta.2.1 hbeta.2.2

theorem hasCertificate_of_halves
    (mvSourceUnit mvImageUnit : GenericFieldˣ)
    (hsource : SourceComparison mvSourceUnit)
    (himage : ImageComparison mvImageUnit) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  QcrPillar1.hasCertificate_of_genericFrameKernel_ne_bot
    (genericFrameKernel_ne_bot_of_halves mvSourceUnit mvImageUnit hsource himage)

end QcrGysinBTCertBridge

end CertBridge

section Half1Plugged

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrGysinBTGlobalEnlargeDet QcrGysinBTMVImageClose QcrGysinBTMonicTraceEval
open QcrGysinBTClosingBridge QcrGysinBTCoherentOverlapLift QcrGysinBTMVImageDone QcrGysinBTCertBridge

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] δ_MV monicOverlapFractionClass concreteMonicFractionClass
attribute [local irreducible] QcrGysinBT.sAmbientP5L Sec.commRing Sec.algebra
attribute [local irreducible] QcrGysinBTRegularNumeratorEnd.regularNumerator
attribute [local irreducible] QcrGysinBTMVSourceFactor.regularOverlapClass
attribute [local irreducible] cechAltComplex cechObj

namespace QcrGysinBTHalf1Plugged

private theorem pullbackApply_congr
    {K : Type} [CommRing K] {X Y : Scheme}
    (sx₁ sx₂ : X.IsSeparated) (sy₁ sy₂ : Y.IsSeparated)
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ)
    (x y : H_dR sY hY n) (hxy : x = y) :
    @H_dR_pullback K _ X Y sx₁ sy₁ sX sY f hf hX hY n x =
      @H_dR_pullback K _ X Y sx₂ sy₂ sX sY f hf hX hY n y := by
  cases Subsingleton.elim sx₁ sx₂
  cases Subsingleton.elim sy₁ sy₂
  cases hxy
  rfl

private theorem supportLinearMap_toFun_eq_coe
    {K : Type} [CommRing K] {X U : Scheme}
    (sx₁ sx₂ : X.IsSeparated) (su₁ su₂ : U.IsSeparated)
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j₁ j₂ : U ⟶ X} (hj : j₁ = j₂)
    (h₁ : j₁ ≫ sX = sU) (h₂ : j₂ ≫ sX = sU)
    (hX₁ hX₂ : Nonempty (FinAffineCover X)) (hU₁ hU₂ : Nonempty (FinAffineCover U)) (n : ℤ)
    {N : Type} [AddCommGroup N] [Module K N]
    (f₁ : @LinearMap K K _ _ (RingHom.id K)
      (@H_dR_support K _ X U sx₁ su₁ sX sU j₁ h₁ hX₁ hU₁ n) N
      (@instAddCommGroupH_dR_support K _ X U sx₁ su₁ sX sU j₁ h₁ hX₁ hU₁ n).toAddCommMonoid _
      (@instModuleH_dR_support K _ X U sx₁ su₁ sX sU j₁ h₁ hX₁ hU₁ n) _)
    (f₂ : @LinearMap K K _ _ (RingHom.id K)
      (@H_dR_support K _ X U sx₂ su₂ sX sU j₂ h₂ hX₂ hU₂ n) N
      (@instAddCommGroupH_dR_support K _ X U sx₂ su₂ sX sU j₂ h₂ hX₂ hU₂ n).toAddCommMonoid _
      (@instModuleH_dR_support K _ X U sx₂ su₂ sX sU j₂ h₂ hX₂ hU₂ n) _)
    (hf : HEq f₁ f₂)
    (x₁ : @H_dR_support K _ X U sx₁ su₁ sX sU j₁ h₁ hX₁ hU₁ n)
    (x₂ : @H_dR_support K _ X U sx₂ su₂ sX sU j₂ h₂ hX₂ hU₂ n)
    (hx : HEq x₁ x₂) :
    f₁.toFun x₁ = f₂ x₂ := by
  cases Subsingleton.elim sx₁ sx₂
  cases Subsingleton.elim su₁ su₂
  cases hj
  cases Subsingleton.elim h₁ h₂
  cases Subsingleton.elim hX₁ hX₂
  cases Subsingleton.elim hU₁ hU₂
  cases hf
  cases hx
  rfl

private theorem twoOpenLift_θ₀inf_congr
    {K : Type} [CommRing K] {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : X.Opens) {m : ℕ} (W : Fin m → X.Opens) (p : ℕ)
    {c₁ c₂ : cechObj sX W p 1} (hc : c₁ = c₂)
    (L₁ : TwoOpenLift sX U V W p c₁) (L₂ : TwoOpenLift sX U V W p c₂) (hL : HEq L₁ L₂) :
    L₁.θ₀inf = L₂.θ₀inf := by
  cases hc
  cases hL
  rfl

private theorem curveAltTopSlot_val_congr
    {K : Type} (f₁ f₂ : Field K) (hf : f₁ = f₂)
    (c₁ : @CharZero K f₁.toAddMonoidWithOne) (c₂ : @CharZero K f₂.toAddMonoidWithOne)
    {X : Scheme} {s₁ : X ⟶ Spec (@CommRingCat.of K f₁.toCommRing)}
    {s₂ : X ⟶ Spec (@CommRingCat.of K f₂.toCommRing)} (hs : HEq s₁ s₂)
    (C : FinAffineCover X)
    {z₁ : (@KComplex.obj K f₁.toCommRing (@cechAltComplex K f₁ c₁ X s₁ C) 4)}
    {z₂ : (@KComplex.obj K f₂.toCommRing (@cechAltComplex K f₂ c₂ X s₂ C) 4)} (hz : HEq z₁ z₂)
    (g₁ : letI := f₁; letI := c₁; (cechAltComplex s₁ C).obj 4 →ₗ[K]
      ↥(cechAltSubmodule s₁ C.open_ 3 1))
    (g₂ : letI := f₂; letI := c₂; (cechAltComplex s₂ C).obj 4 →ₗ[K]
      ↥(cechAltSubmodule s₂ C.open_ 3 1)) (hg : HEq g₁ g₂) :
    HEq (g₁ z₁).val (g₂ z₂).val := by
  cases hf
  cases Subsingleton.elim c₁ c₂
  cases hs
  cases hz
  cases hg
  rfl

theorem imageComparison_sealed : ImageComparison mvImageUnit := by
  intro θ
  refine Eq.trans ?_ (δ_MV_regularNumerator θ)
  refine pullbackApply_congr _ _ _ _ _ _ _ _ _ _ ?_
  exact supportLinearMap_toFun_eq_coe _ _ _ _ (congrArg _ (Subsingleton.elim _ _))
    _ _ _ _ _ _ _ _ _ HEq.rfl _ _ HEq.rfl

theorem hasCertificate_of_source (hsource : SourceComparison mvSourceUnit) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  hasCertificate_of_halves mvSourceUnit mvImageUnit hsource imageComparison_sealed

theorem hasCertificate_of_globalSourceSealData (D : GlobalSourceSealData) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  apply hasCertificate_of_source
  intro alpha z hz hrep L
  refine (ambientIncidenceClass_eq_δ_MV_of_data D alpha z hz hrep L).trans ?_
  refine congrArg ((mvSourceUnit : QcrSymbols.GenericField) • ·) ?_
  refine (supportLinearMap_toFun_eq_coe _ _ _ _ (congrArg _ (Subsingleton.elim _ _))
    _ _ _ _ _ _ _ _ _ HEq.rfl _ _ ?_).symm
  refine heq_of_eq (congrArg QcrGysinBTMVSourceFactor.regularOverlapClass ?_)
  refine twoOpenLift_θ₀inf_congr _ _ _ _ _ ?_ _ _ HEq.rfl
  exact eq_of_heq (curveAltTopSlot_val_congr _ _
    (congrArg (@FractionRing.field QcrSymbols.ParamPoly _) (Subsingleton.elim _ _))
    _ _ HEq.rfl _ HEq.rfl _ _ HEq.rfl)

end QcrGysinBTHalf1Plugged

end Half1Plugged

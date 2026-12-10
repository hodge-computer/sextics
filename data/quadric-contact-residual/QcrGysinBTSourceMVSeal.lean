import Proposal.QcrGysinBTGlobalCupFinal
import Proposal.QcrGysinBTGlobalUnit
import Proposal.QcrGysinBTGlobalMVUncond
import Proposal.QcrGysinBTGluedOverlapEnd
import Proposal.QcrGysinBTMVEndpointAmbient
import Proposal.QcrGysinBTMVEndpointDivisor
import Proposal.QcrGysinBTCoherentOverlapLift

/-!
# Sealing the `G`, `hsource` and `hoverlap_mv` halves of `GlobalSourceSealData`

* `G_sealed`, `hsource_sealed`: unconditional.  The unit normalisation of the global curve Gysin
  map is proved here (`curveGlobalGysin_unit_sealed`), at an explicit refinement of the frozen
  incidence cover.
* `hboundary_sealed`: unconditional comparison of the two Mayer--Vietoris boundaries.
* `hoverlap_mv_sealed_of_comparisons`: the overlap Mayer--Vietoris identity for `G_sealed` and
  `overlapPushforward_sealed`, reduced to the three comparison statements
  `SourceMVComparison`, `UnionTransportComparison` and `OverlapTransportComparison` between
  the frozen eight-square model of `QcrGysinBTGlobalMVUncond` and the canonical classes.
  These three statements are *not* proved in this file.
* `globalSourceSealData_of_comparisons`: the three sealed fields assembled into
  `GlobalSourceSealData`, with the remaining fields as arguments.

All comparisons of applied maps go through formal lemmas whose maps are variables: the kernel
then only compares unapplied objects.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass hiding sX hX
open QcrGysinBT QcrGysinBTFinal QcrGysinBinding
open QcrGysinBTNormalCup QcrGysinBTGlobalBridge
open QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTCurveMVSign QcrGysinBTMVSourceFactor
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] sAmbientP5L sAmbientXL ambientToProjective
attribute [local irreducible] supportedDivisorGysin incidenceSupportedCup
attribute [local irreducible] H_dR_support_to_H_dR H_dR_support_equiv H_dR_equiv
attribute [local irreducible] projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement
attribute [local irreducible] ambientIncidenceClass
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] δ_MV monicMayerVietorisConnecting
attribute [local irreducible] curveToMonicSupportEnlarge

namespace QcrGysinBTSourceMVSeal

open QcrGysinBTMVConnectingBridge QcrGysinBTMVConnectingEnd QcrGysinBTMVConnectingSeal
open QcrGysinBTOverlapDivisorBridge QcrGysinBTCoherentEnlarge

attribute [local irreducible] ambientDivisorGysin G_of_curveGysin
attribute [local irreducible] curveGlobalToConcrete concreteCurveBoundary divisorAndEnlarge

open QcrGysinClassClosing QcrGysinClassFinal in
private theorem coverWithCurveComplement_refines {ι : Type} [Fintype ι]
    (W : ι → ambientXL.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hW : ∀ y : genericCurveScheme, iC y ∈ ⨆ i, W i) :
    ∃ ρ : Fin CW.m → Fin (coverWithCurveComplement W hWaff hW).m,
      ∀ i, CW.toAmbient i ≤ (coverWithCurveComplement W hWaff hW).open_ (ρ i) := by
  refine ⟨fun i ↦ Fintype.equivFin (ι ⊕ Fin CW.m) (Sum.inr i), fun i ↦ ?_⟩
  change CW.toAmbient i ≤
    (match (Fintype.equivFin (ι ⊕ Fin CW.m)).symm
        (Fintype.equivFin (ι ⊕ Fin CW.m) (Sum.inr i)) with
      | Sum.inl k => W k
      | Sum.inr k => U_C.ι ''ᵁ CW.open_ k)
  rw [Equiv.symm_apply_apply]
  exact le_rfl

open QcrGysinClassClosing in
/-- The complement charts of `CW` are members of the frozen incidence cover. -/
theorem curveCover_refinement :
    ∃ ρ : Fin CW.m → Fin curveCover.m, ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i) := by
  delta curveCover
  exact coverWithCurveComplement_refines _ _ _

open QcrGysinClassClosing in
def curveRefinementIndex : Fin CW.m → Fin curveCover.m := Classical.choose curveCover_refinement

open QcrGysinClassClosing in
theorem curveRefinementIndex_le (i : Fin CW.m) :
    CW.toAmbient i ≤ curveCover.open_ (curveRefinementIndex i) :=
  Classical.choose_spec curveCover_refinement i

section SourceUnit

open TopologicalSpace
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterNormal
open QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalOuterRestrictSeal
open QcrGysinBTGlobalNormalInst QcrGysinBTGlobalUnitFinal
open QcrGysinClassClosing
open QcrGysinBTGlobalCurveGysinBridge
open QcrGysinBTCoherentRowCompat QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTCoherentDescent QcrGysinBTGlobalOuterConcentrated
open QcrGysinBTGlobalOuterUnitClose QcrGysinBTGlobalUnitDone
open QcrGysinBTGlobalCurveGysinQuasiIso
open QcrGysinBTGlobalUnitRestrict

/-- Formal transport of an applied identity; every comparison is between
unapplied objects. -/
private theorem apply_bridge {F α β : Type} [FunLike F α β] (f' : F) (y : α) (b' : β)
    (h : f' y = b') (f : F) (hf : f = f') (x : α) (hxy : x = y) (b : β) (hb : b = b') :
    f x = b := by
  subst hf hxy hb
  exact h

private theorem intersectionUnit (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i)) :
    globalGysinFromIntersectionData sAmbientXL U_C CW.toAmbient CW.toAmbient_le
      CW.toAmbient_isAffine CW.toAmbient_iSup curveCover ρ hρ curveNormalData
      curveCover_outerConcentrated (fun i ↦ (curveCover.isAffine i).preimage iC)
      (iC.iSup_preimage_eq_top curveCover.covers) hAmbient hUC 0
      QcrGysinBTGlobalOuterUnitClose.curveGlobalUnit = gammaSupported := by
  refine curveGlobalGysin_one_eq_gammaSupported_of_oneOpenLocal_one ρ hρ (fun k hk ↦ ?_)
  refine apply_bridge _ _ _
    (QcrGysinBTGlobalUnitLocal.oneOpenSupportRowEquiv_localRegularImmersionClassOn
      (chartBase k) (chartFamily k) ?hV (chartTop_isAffine k)
      (chartComplement k) ?hVle ?hcov
      (chartGenerators k (curveDifferentialChart k hk))
      (chartGenerators_complement k (curveDifferentialChart k hk))
      (chartOneOpenConcentrated k (curveDifferentialChart k hk))
      ⟨chartSingleCover k⟩ ⟨chartComplementCover k⟩) _ ?hf _ ?hx _ ?hb
  case hf => rfl
  case hx => rfl
  case hb => rfl

end SourceUnit

section Source

open QcrGysinClassClosing

/-- Cancel a structure-change equivalence against its inverse in the unit slot.
The Gysin map and the equivalence family are variables. -/
private theorem unit_structure {K : Type} [CommRing K] {A B : ℤ → Type}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
    {C : Type} [AddCommGroup C] [Module K C]
    (D : ∀ n, A n ≃ₗ[K] B n) (Gi : A ((0 : ℕ) : ℤ) →ₗ[K] C) (u : A 0) (c : C)
    (h : Gi u = c)
    (Gt : B ((0 : ℕ) : ℤ) →ₗ[K] C) (hG : Gt = Gi.comp (D ((0 : ℕ) : ℤ)).symm.toLinearMap)
    (ut : B 0) (hu : ut = D 0 u) : Gt ut = c := by
  subst hG hu
  exact (congrArg Gi ((D 0).symm_apply_apply u)).trans h

/-- Unit normalization of the global curve Gysin map, with exact sign `+1`. -/
theorem curveGlobalGysin_unit_sealed (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i)) :
    QcrGysinBTGlobalCupFinal.curveGlobalGysin ρ hρ 0 QcrGysinBTGlobalCupFinal.curveGlobalUnit =
      gammaSupported := by
  refine unit_structure (K := GenericField)
    (A := fun n ↦ H_dR (iC ≫ sAmbientXL) hCurve n) (B := fun n ↦ H_dR curveToK hCurve n)
    ?D ?Gi ?u _ ?h _ ?hG _ ?hu
  case hG => delta QcrGysinBTGlobalCupFinal.curveGlobalGysin; exact rfl
  case hu => delta QcrGysinBTGlobalCupFinal.curveGlobalUnit; exact rfl
  case h =>
    refine apply_bridge _ _ _ (intersectionUnit ρ hρ) _ ?hf _ ?hx _ ?hb
    case hf => rfl
    case hx => rfl
    case hb => rfl

/-- The global curve Gysin map in degree four, at the chosen refinement. -/
def curveGysin4 : H_dR curveToK hCurve 4 →ₗ[GenericField] CurveGlobalSupport :=
  QcrGysinBTGlobalCupFinal.curveGlobalGysin curveRefinementIndex curveRefinementIndex_le 4

/-- The sealed global ambient map. -/
def G_sealed : H_dR curveToK hCurve 4 →ₗ[GenericField] H_dR sAmbientP5L hAmbientP5L 12 :=
  G_of_curveGysin curveGysin4

/-- The supported source identity for the sealed curve Gysin map. -/
theorem hsource_X_sealed (α : H_dR sX hX 4) :
    incidenceSupportedCup α = curveGysin4 (H_dR_pullback curveToX_comp_sX hCurve hX 4 α) :=
  QcrGysinBTGlobalCupFinal.hsource_X_of_unit curveRefinementIndex curveRefinementIndex_le
    (curveGlobalGysin_unit_sealed curveRefinementIndex curveRefinementIndex_le) α

/-- **Source half.** The exact type of `GlobalSourceSealData.hsource` at `G_sealed`. -/
theorem hsource_sealed : ∀ alpha : H_dR sX hX 4, ambientIncidenceClass alpha =
    G_sealed (H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha) :=
  ambientDivisorGysin_of_curveGysin_source curveGysin4 hsource_X_sealed

end Source

section Boundary

/-- **Boundary comparison.** The ambient divisor Gysin map carries the concrete curve
boundary lift to the monic Mayer--Vietoris connecting class. -/
theorem hboundary_sealed (x : CurveOverlapSupport hOff) :
    ambientDivisorGysin (concreteBoundaryLift x) = δ_MV (divisorAndEnlarge x) := by
  refine Eq.trans (QcrGysinBTMVEndpointDivisor.divisorMVConnecting_eq_concrete x).symm
    (Eq.trans ?_ (QcrGysinBTMVEndpointAmbient.ambientMVConnecting_eq_δ_MV x))
  unfold QcrGysinBTMVEndpointDivisor.roofDivisorBoundary
    QcrGysinBTMVEndpointAmbient.roofAmbientBoundary
    QcrGysinBTMVEndpointAmbient.roofCurveBoundary
    QcrGysinBTMVEndpointAmbient.roofOverlapGysin
  refine congrArg (fun c => forgetSupport_monicComplementEquiv
    (QcrGysinBTDivisorRoofClose.monicSupportEnlarge
      ((QcrGysinBTDivisorRoofClose.curveSupportExcision 12).symm c))) ?_
  have hnat := QcrGysinBTDivisorRoofClose.supportedDivisorGysin_mv_natural (curveOverlapToRoof x)
  refine Eq.trans ?_ (Eq.trans hnat ?_)
  · refine DFunLike.congr ?_ ?_
    · rfl
    · rfl
  · refine Eq.trans (b := QcrGysinBTDivisorRoofClose.ambientMVConnecting _)
      (congrFun (?_ : _ = QcrGysinBTDivisorRoofClose.ambientMVConnecting) _)
      (congrArg QcrGysinBTDivisorRoofClose.ambientMVConnecting (DFunLike.congr_fun ?_ _))
    · rfl
    · rfl

end Boundary

section MayerVietoris

open QcrGysinClassClosing
open QcrGysinBTGlobalMVUncond QcrGysinBTGlobalOuterMVDone QcrGysinBTGlobalOuterMVConcrete
open QcrGysinBTGlobalOuterNormal
open QcrGysinBTGluedOverlapEnd QcrGysinBTGluedOverlapClose

/-- Change of structure morphism along an equality. -/
private def structEquiv {K : Type} [CommRing K] {Z : Scheme} [Z.IsSeparated]
    {s t : Z ⟶ Spec (CommRingCat.of K)} (e : s = t)
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) : H_dR s hZ n ≃ₗ[K] H_dR t hZ n := by
  subst t
  exact LinearEquiv.refl K _

private theorem pullback_structEquiv {K : Type} [CommRing K] {Y Z : Scheme} [Y.IsSeparated]
    [Z.IsSeparated] {s t : Z ⟶ Spec (CommRingCat.of K)} (h : s = t)
    {r : Y ⟶ Spec (CommRingCat.of K)} {j : Y ⟶ Z} (e : j ≫ s = r)
    (hY : Nonempty (FinAffineCover Y)) (hZ : Nonempty (FinAffineCover Z)) (n : ℤ)
    (x : H_dR t hZ n) :
    H_dR_pullback e hY hZ n ((structEquiv h hZ n).symm.toLinearMap x) =
      H_dR_pullback (h ▸ e : j ≫ t = r) hY hZ n x := by
  subst h
  rfl

/-- The sealed degree-four Gysin map in the retained normal-base presentation. -/
private theorem curveGysin4_eq_comp :
    curveGysin4 =
      (QcrGysinBTGlobalMVUncond.curveGlobalGysin curveRefinementIndex
        curveRefinementIndex_le 4).comp
        (structEquiv (K := GenericField) (s := iC ≫ normalBase) (t := curveToK)
          iC_comp_sAmbientXL hCurve 4).symm.toLinearMap := by
  delta curveGysin4 QcrGysinBTGlobalCupFinal.curveGlobalGysin
  exact rfl

/-- The formal Mayer--Vietoris chain.  Every map is a variable. -/
private theorem mv_chain {S4 N4 GS US USrc OSrc OS CG CO Ov Θ : Type}
    (aθ : Θ → USrc) (smG : CG → CG)
    (cOC : Θ → S4) (G4 : S4 → GS) (Einv : S4 → N4) (Gn : N4 → GS)
    (gtc : GS → CG) (cSRU : GS → US) (uST : US → CG) (vGGu : USrc → US) (pull : N4 → USrc)
    (sC : OSrc → USrc) (oTC : Θ → OSrc) (sMVC : CO → CG) (oST : OS → CO) (vGGo : OSrc → OS)
    (cOTC : Ov → CO) (oGG cOG3 : Θ → Ov) (ccb : Ov → CG)
    (h2 : ∀ α, cSRU (Gn α) = vGGu (pull α))
    (h3 : ∀ θ, uST (vGGu (sC (oTC θ))) = sMVC (oST (vGGo (oTC θ))))
    (hglue : ∀ θ, oGG θ = cOG3 θ)
    (hG : ∀ x, G4 x = Gn (Einv x))
    (hB : ∀ z, uST (cSRU z) = gtc z)
    (hA : ∀ θ, pull (Einv (cOC θ)) = aθ θ)
    (hlin : ∀ θ, uST (vGGu (aθ θ)) = smG (uST (vGGu (sC (oTC θ)))))
    (hC : ∀ θ, oST (vGGo (oTC θ)) = cOTC (oGG θ))
    (hccb : ∀ x, ccb x = sMVC (cOTC x))
    (θ : Θ) : gtc (G4 (cOC θ)) = smG (ccb (cOG3 θ)) := by
  rw [hG, ← hB, h2, hA, hlin, h3, hC, hglue, hccb]

/-- An applied composite, with each coerced map compared unapplied. -/
private theorem comp_bridge {K : Type} {_ : Semiring K} {A B C : Type}
    {_ : AddCommMonoid A} {_ : Module K A} {_ : AddCommMonoid B} {_ : Module K B}
    {_ : AddCommMonoid C} {_ : Module K C}
    (F' : A →ₗ[K] C) (G' : B →ₗ[K] C) (E' : A →ₗ[K] B) (h : F' = G'.comp E')
    (F : A → C) (hF : F = ⇑F') (G : B → C) (hG : G = ⇑G') (E : A → B) (hE : E = ⇑E') (x : A) :
    F x = G (E x) := by
  subst hF hG hE h
  rfl

/-- Scalars across a change of degree index in a supported class. -/
private theorem support_smul_index {K : Type} [CommRing K] (w : NormalVertex K) (c : K)
    (n N : ℤ) (h : n = N) (b : w.supportClass n) (b' : w.supportClass N) (hb : HEq b' b) :
    HEq (c • b') (c • b) := by
  subst h
  cases hb
  rfl

/-- Linearity of a composite whose middle types agree only up to an index. -/
private theorem smul_two {K : Type} {_ : Semiring K} {A B B' C : Type}
    {_ : AddCommMonoid A} {_ : AddCommMonoid B} {_ : AddCommMonoid B'} {_ : AddCommMonoid C}
    {_ : Module K A} {_ : Module K B} {_ : Module K B'} {_ : Module K C}
    (f : A →ₗ[K] B) (g : B' →ₗ[K] C) (c : K) (x : A)
    (y1 y2 : B') (xs : A) (hxs : xs = c • x) (h1 : HEq y1 (f xs)) (h2 : HEq y2 (f x))
    (hs : ∀ (b : B) (b' : B'), HEq b' b → HEq (c • b') (c • b))
    (z : C) (hz : z = c • g y2) : g y1 = z := by
  subst hxs hz
  have e1 : HEq y1 (c • f x) := h1.trans (heq_of_eq (f.map_smul c x))
  have e2 : y1 = c • y2 := eq_of_heq (e1.trans (hs (f x) y2 h2).symm)
  rw [e2, g.map_smul]

/-- **Comparison (A), source side.**  The restriction to the union vertex of the curve
overlap class is the frozen source connecting class, at the inverse curve sign. -/
def SourceMVComparison : Prop :=
  ∀ (e : (iC ⁻¹ᵁ concreteVertexOpen .union).ι ≫ curveToK =
        concreteCurveImmersion .union ≫ concreteVertexStructure .union)
    (hZ : Nonempty (FinAffineCover (iC ⁻¹ᵁ concreteVertexOpen .union).toScheme))
    (θ : OverlapSource),
    H_dR_pullback e hZ hCurve 4 (curveOverlapClass θ) =
      (curveMVSign⁻¹ : GenericField) •
        geometricOuterMVDiagram.sourceConnecting 3 (overlapThreeClass θ)

/-- **Comparison (B), union vertex.**  The retained-row restriction to the union followed by
the frozen transport is the canonical supported excision. -/
def UnionTransportComparison : Prop :=
  ∀ z : CurveGlobalSupport,
    unionSupportTransport 10
        (curveSupportRestrictUnion curveRefinementIndex curveRefinementIndex_le 10 z) =
      curveGlobalToConcrete z

/-- **Comparison (C), overlap vertex.**  The frozen transport of the overlap vertex Gysin
class is the canonical image of the glued overlap Gysin class. -/
def OverlapTransportComparison : Prop :=
  ∀ θ : OverlapSource,
    overlapSupportTransport 9 (vertexGlobalGysin .overlap 3 (overlapThreeClass θ)) =
      curveOverlapToConcrete (overlapGlobalGysin θ)

/-- The curve Mayer--Vietoris identity for the sealed Gysin map, from the three comparisons. -/
theorem curveGysin4_mv_of_comparisons (hA : SourceMVComparison)
    (hB : UnionTransportComparison) (hC : OverlapTransportComparison) (θ : OverlapSource) :
    curveGlobalToConcrete (curveGysin4 (curveOverlapClass θ)) =
      (curveMVSign⁻¹ : GenericField) •
        concreteCurveBoundary (curveOverlapGysin3 gluedOverlapNormalImage θ) := by
  refine mv_chain
    (fun θ ↦ (curveMVSign⁻¹ : GenericField) •
      geometricOuterMVDiagram.sourceConnecting 3 (overlapThreeClass θ))
    (fun x ↦ (curveMVSign⁻¹ : GenericField) • x) _ _
    (⇑(structEquiv (K := GenericField) (s := iC ≫ normalBase) (t := curveToK)
      iC_comp_sAmbientXL hCurve 4).symm.toLinearMap) _ _ _ _ _ _ _ _ _ _ _
    (⇑curveOverlapToConcrete) _ _ _
    (fun α ↦ QcrGysinBTGlobalMVUncond.curveGlobalGysin_restrict_union
      curveRefinementIndex curveRefinementIndex_le α)
    (fun θ ↦ unconditionalGlobalCurveGysin_mv_three θ)
    (fun θ ↦ overlapGlobalGysin_eq_curveOverlapGysin3 θ)
    ?hG (fun z ↦ hB z) ?hA ?hlin (fun θ ↦ hC θ) ?hccb θ
  case hG =>
    intro x
    refine comp_bridge _ _ _ curveGysin4_eq_comp _ ?hF _ ?hG _ ?hE x
    case hF => rfl
    case hG => rfl
    case hE => rfl
  case hccb =>
    intro x
    refine comp_bridge concreteCurveBoundary ?G' curveOverlapToConcrete.toLinearMap ?h
      _ ?hF _ ?hG _ ?hE x
    case hG => rfl
    case hF => rfl
    case hE => rfl
    case h => delta concreteCurveBoundary; rfl
  case hA =>
    intro θ
    exact (pullback_structEquiv (s := iC ≫ normalBase) (t := curveToK) iC_comp_sAmbientXL
      _ _ hCurve 4 (curveOverlapClass θ)).trans (hA _ _ θ)
  case hlin =>
    intro θ
    exact smul_two (vertexGlobalGysin .union 4) (unionSupportTransport 10)
      (curveMVSign⁻¹ : GenericField)
      (geometricOuterMVDiagram.sourceConnecting 3 (overlapThreeClass θ))
      _ _ _ rfl HEq.rfl HEq.rfl
      (fun b b' h ↦ support_smul_index _ _ _ _ rfl b b' h) _ rfl

/-- The sealed overlap pushforward. -/
def overlapPushforward_sealed :
    deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] MonicOverlapSupport :=
  divisorAndEnlarge.comp (curveOverlapGysin3 gluedOverlapNormalImage)

private theorem final_bridge {F α β γ : Type} [FunLike F α β] (f f' : F) (hf : f = f') (x : α)
    (S : γ → β) (p q : γ) (hpq : p = q) (h : f' x = S q) : f x = S p := by
  subst hf hpq
  exact h

/-- **Overlap Mayer--Vietoris half, reduced.**  The statement of
`GlobalSourceSealData.hoverlap_mv` at `G_sealed` and `overlapPushforward_sealed`, from the
three comparisons. -/
theorem hoverlap_mv_sealed_of_comparisons (hA : SourceMVComparison)
    (hB : UnionTransportComparison) (hC : OverlapTransportComparison) :
    ∀ theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3,
      G_sealed (curveOverlapClass theta) =
        (curveMVSign⁻¹ : GenericField) • δ_MV (overlapPushforward_sealed theta) := by
  intro θ
  refine final_bridge _ _ ?hf _ (fun y ↦ (curveMVSign⁻¹ : GenericField) • δ_MV y) _ _ ?hpq
    (ambientDivisorGysin_of_curveGysin_mv_of_boundary_comparison hboundary_sealed curveGysin4
      (curveOverlapGysin3 gluedOverlapNormalImage) (curveGysin4_mv_of_comparisons hA hB hC) θ)
  case hf => rfl
  case hpq =>
    refine comp_bridge overlapPushforward_sealed divisorAndEnlarge
      (curveOverlapGysin3 gluedOverlapNormalImage) ?hP _ ?hF _ ?hG _ ?hE θ
    case hP => rfl
    case hF => rfl
    case hG => rfl
    case hE => rfl

/-- Transport of the overlap identity across respelled proof and instance arguments.  Each
hypothesis compares unapplied objects. -/
private theorem fit_bridge {K T M Θ F₁ F₁' F₂ F₂' : Type}
    (i i' : HSMul K T T) (hi : i = i') (ι ι' : Inv K) (hι : ι = ι') (x : K)
    (d₁ : DFunLike F₁ M (fun _ ↦ T)) (d₁' : DFunLike F₁' M (fun _ ↦ T)) (δ : F₁) (δ' : F₁')
    (hF₁ : F₁ = F₁') (hd₁ : HEq d₁ d₁') (hδ : HEq δ δ')
    (d₂ : DFunLike F₂ Θ (fun _ ↦ M)) (d₂' : DFunLike F₂' Θ (fun _ ↦ M)) (P : F₂) (P' : F₂')
    (hF₂ : F₂ = F₂') (hd₂ : HEq d₂ d₂') (hP : HEq P P') (θ : Θ) (a : T)
    (h : a = @HSMul.hSMul K T T i' (@Inv.inv K ι' x)
      (@DFunLike.coe F₁' M (fun _ ↦ T) d₁' δ' (@DFunLike.coe F₂' Θ (fun _ ↦ M) d₂' P' θ))) :
    a = @HSMul.hSMul K T T i (@Inv.inv K ι x)
      (@DFunLike.coe F₁ M (fun _ ↦ T) d₁ δ (@DFunLike.coe F₂ Θ (fun _ ↦ M) d₂ P θ)) := by
  subst hi hι hF₁ hF₂
  cases hd₁
  cases hd₂
  cases hδ
  cases hP
  exact h

/-- **The sealed `G`, `hsource` and `hoverlap_mv` fields, assembled.**  The coherent image and
the three remaining conditions are arguments; their types are the private conditions of
`QcrGysinBTCoherentOverlapLift` at `overlapPushforward_sealed`, and are inferred. -/
def globalSourceSealData_of_comparisons (hA : SourceMVComparison)
    (hB : UnionTransportComparison) (hC : OverlapTransportComparison)
    (F : _) (hcoh : _) (hchart : _) (hcomp : _) :=
  ({ G := G_sealed
     hsource := hsource_sealed
     overlapCoherentImage := F
     overlapPushforward := overlapPushforward_sealed
     hoverlap_mv := fun theta ↦ by
       refine fit_bridge _ _ ?_ _ _ ?_ _ _ _ _ _ ?_ ?_ ?_ _ _ _ _ ?_ ?_ ?_ theta _
         (hoverlap_mv_sealed_of_comparisons hA hB hC theta)
       · rfl
       · rfl
       · rfl
       · exact HEq.rfl
       · exact HEq.rfl
       · rfl
       · exact HEq.rfl
       · exact HEq.rfl
     hoverlap_coherent := hcoh
     hchart := hchart
     hcomp := hcomp } : QcrGysinBTCoherentOverlapLift.GlobalSourceSealData)

end MayerVietoris

end QcrGysinBTSourceMVSeal

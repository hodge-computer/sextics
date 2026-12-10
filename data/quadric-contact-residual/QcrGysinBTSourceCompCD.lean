import Proposal.QcrGysinBTSourceCompCRed

/-!
# Sealing `QcrGysinBTSourceCompC.SupportTransportStatement`

This module proves that the frozen overlap support transport `overlapSupportTransport 9` agrees
with the canonical isomorphism transport `curveOverlapToConcrete`.

The proof has two steps:
1. At chain-map level, `geometricSupportSquareMap.d` equals the cover-level pullback fiber map
   induced by the overlap isomorphisms `(eXO, eU)`. This follows by cancelling the degreewise
   bijective comparison `complementFiberComparison` on the right and comparing both components
   of the resulting `fibMap` composition (the ambient component is definitional; the complement
   component is `complementPullback_square`).
2. On canonical supported cohomology, `H_dR_support_iso_eq_supportMapOfCovers` identifies
   `curveOverlapToConcrete` with `supportMapOfCovers` for that exact cover-level pullback fiber
   map, matching `overlapSupportTransport 9`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinClassClosing
open QcrGysinBTCurveCoverMV QcrGysinBTOverlapDivisorBridge
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTHodge QcrGysinBTGlobalOuterNormal QcrGysinBTGlobalOuterFiber
open QcrGysinBTGlobalOuterUnitDone QcrGysinBTGlobalOuterUnitSeal
open QcrGysinBTGlobalOuterUnitEnd QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalOuterPrism
open QcrGysinBTGluedOverlapNormal QcrGysinBTGluedOverlapClose QcrGysinBTGluedOverlapEnd
open QcrGysinBTGlobalOuterSupport QcrGysinBTGlobalOuterRestrictSeal
open QcrGysinBTGlobalOuterMVDone QcrGysinBTGlobalOuterMVConcrete
open QcrGysinBTGlobalMVUncond
open QcrGysinBTGlobalOuterUnitClose QcrGysinBTGlobalOuterUnitFinal
open QcrGysinBTGlobalOuterSeal QcrGysinBTGlobalOuterLaws
open QcrGysinBTMVConnectingEnd QcrGysinBTCoherentEnlarge
open QcrGysinBTGlobalOuterMVEnd QcrGysinBTGlobalUnitRestrict QcrGysinBTSourceCompC

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_support_equiv H_dR_equiv
attribute [local irreducible] KChainMap.mapH
attribute [local irreducible] sAmbientXL

namespace QcrGysinBTSourceCompCD

section Generic

variable {K : Type} [CommRing K]

/-- Cancelling a degreewise bijective comparison on the right. -/
private theorem cancel_inverse {A B C : KComplex K} (e : KChainMap A B)
    (he : ∀ n, Function.Bijective (e.f n)) (r : KChainMap A C) (t : KChainMap B C)
    (q : KChainMap B C) (hq : q = r.comp (inverseOfBijective e he))
    (h : r = t.comp e) : q = t :=
  hq.trans ((congrArg (fun φ ↦ φ.comp (inverseOfBijective e he)) h).trans
    ((KChainMap.comp_assoc _ _ _).trans
      ((congrArg (t.comp ·) (comp_inverseOfBijective e he)).trans (KChainMap.comp_id t))))

section USquare

variable {X Y Z : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)}
variable (U : X.Opens) (Q : FinAffineCover Y) (V : Fin Q.m → X.Opens)
variable (hle : ∀ i, V i ≤ U) (haff : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
variable {f : Y ⟶ X} (hf : f ≫ sX = sY) (hQ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ V i)
variable {g : Z ⟶ Y} (hg : g ≫ sY = sZ) (R : FinAffineCover Z)
variable (σ : Fin R.m → Fin Q.m) (hR : ∀ i, R.open_ i ≤ g ⁻¹ᵁ Q.open_ (σ i))
variable {h : Z ⟶ U.toScheme} (hh : h ≫ U.ι ≫ sX = sZ)
variable (hR' : ∀ i, R.open_ i ≤ h ⁻¹ᵁ (complementCover U V hle haff hcov).open_ (σ i))

/-- Two routes from a refined complement family to a common pulled-back cover agree. -/
private theorem complementPullback_square (hgeom : h ≫ U.ι = g ≫ f) :
    (pullbackChainMap hg R Q σ hR).comp
        (QcrGysinBTGlobalOuterMVClose.familyPullback hf V Q.open_ id hQ).totMap =
      (pullbackChainMap hh R (complementCover U V hle haff hcov) σ hR').comp
        (familyComplementPullback sX U V hle haff hcov).totMap := by
  have hk : (g ≫ f) ≫ sX = sZ := by rw [Category.assoc, hf, hg]
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat d =>
    apply LinearMap.ext
    intro c
    funext p q e β
    have hall : R.inter β ≤ (g ≫ f) ⁻¹ᵁ opensInter V (σ ∘ β) := fun x hx ↦
      (mem_opensInter _ _ _).mpr fun i ↦
        hQ (σ (β i)) (hR (β i) ((mem_opensInter _ _ _).mp hx i))
    exact (forms_pullback_comp hf hg hk rfl _ _ hall p _).trans
      (forms_pullback_comp (f := U.ι) (sY := U.ι ≫ sX) rfl hh hk hgeom _ _ hall p _).symm

end USquare

section Refinement

variable {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable (P : FinAffineCover X) (Q : FinAffineCover Y) (V : Fin Q.m → X.Opens)
variable (ρ : Fin Q.m → Fin P.m) (hρ : ∀ i, V i ≤ P.open_ (ρ i))
variable (hQ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ V i)

private theorem refinementPullback_square :
    (pullbackChainMap hf Q P ρ (fun i ↦ (hQ i).trans (f.preimage_mono (hρ i)))).comp
        (ambientCoverComparison sX P).totMap =
      (QcrGysinBTGlobalOuterMVClose.familyPullback hf V Q.open_ id hQ).totMap.comp
        (ambientToComplement sX V P ρ hρ) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e β
    change deRhamMap (secPullback hf _) p (x p q e (ρ ∘ β)) =
      deRhamMap (secPullback hf _) p (deRhamSecRes sX _ p (x p q e (ρ ∘ β)))
    exact (forms_pullback_res hf _ _ p _).symm

end Refinement

section Bijective

variable {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
variable {m : ℕ} (V : Fin m → X.Opens) (hle : ∀ i, V i ≤ U)
variable (haff : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)

private theorem familyComplement_bijective (z : ℤ) :
    Function.Bijective ((familyComplementPullback s U V hle haff hcov).totMap.f z) := by
  cases z with
  | negSucc _ =>
    exact ⟨fun _ _ _ ↦ Subsingleton.elim (α := PUnit) _ _,
      fun _ ↦ ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  | ofNat n =>
    change Function.Bijective (Pi.map fun p ↦ Pi.map fun q ↦
      Pi.map fun (_ : PLift (p + q = n)) ↦ Pi.map fun β ↦
        deRhamMap (secPullback (f := U.ι) (sY := s) rfl (preimageInter U.ι V β).le) p)
    exact Function.Bijective.piMap fun p ↦ Function.Bijective.piMap fun q ↦
      Function.Bijective.piMap fun _ ↦ Function.Bijective.piMap fun β ↦
        openDeRhamPullback_bijective_of_eq s U (opensInter V β)
          ((opensInter_le V β 0).trans (hle (β 0))) (preimageInter U.ι V β) _ p

private theorem complementComparison_bijective (P : FinAffineCover X)
    (ρ : Fin m → Fin P.m) (hρ : ∀ i, V i ≤ P.open_ (ρ i)) (z : ℤ) :
    Function.Bijective ((complementFiberComparison s U V hle haff hcov P ρ hρ).f z) := by
  change Function.Bijective (Prod.map ((ambientCoverComparison s P).totMap.f z)
    ((familyComplementPullback s U V hle haff hcov).totMap.f (z - 1)))
  exact Function.Bijective.prodMap (by cases z <;> exact Function.bijective_id)
    (familyComplement_bijective s U V hle haff hcov (z - 1))

end Bijective

end Generic

section ConcreteOverlap

attribute [local implicit_reducible] concreteCoverSystem concreteComplementCoverSystem
attribute [local implicit_reducible] concreteSupportInclusion projectionOpenHom projectionVertex
attribute [local implicit_reducible] vertexOpen AffineOpenCoverSystem.complementSystem
attribute [local implicit_reducible] concreteVertexOpen concreteMVVertex concreteOuterMVDiagram
attribute [local implicit_reducible] concreteVertexCover FinAffineCover.ofOpensFamily
attribute [local implicit_reducible] concreteSupportSquareMap geometricOuterMVDiagram
attribute [local implicit_reducible] geometricSupportSquareMap

private abbrev lO : Fin 2 × Fin 2 := (0, 0)
private abbrev sO := concreteVertexStructure QcrGysinBTGlobalOuterMVDone.Vertex.overlap
private abbrev UO := concreteVertexSupportComplement QcrGysinBTGlobalOuterMVDone.Vertex.overlap
private abbrev WO := concreteVertexComplement QcrGysinBTGlobalOuterMVDone.Vertex.overlap
private abbrev PO := concreteVertexCover QcrGysinBTGlobalOuterMVDone.Vertex.overlap
private abbrev CUO := complementCover UO WO
  (concreteVertexComplement_le QcrGysinBTGlobalOuterMVDone.Vertex.overlap)
  (concreteVertexComplement_isAffine QcrGysinBTGlobalOuterMVDone.Vertex.overlap)
  (concreteVertexComplement_covers QcrGysinBTGlobalOuterMVDone.Vertex.overlap)
private abbrev QA := systemExcisionQuad concreteCoverSystem (1, 0) (0, 1)
private abbrev QF := systemExcisionQuad concreteComplementCoverSystem (1, 0) (0, 1)
private abbrev eXO := systemOverlapIso concreteCoverSystem (1, 0) (0, 1)
private abbrev eFO := systemOverlapIso concreteComplementCoverSystem (1, 0) (0, 1)

private theorem into_le :
    concreteComplementCoverSystem.open_ lO ≤ concreteVertexOpen .overlap :=
  concreteSupportInclusion.open_le lO

private theorem into_over :
    ambientXL.homOfLE into_le ≫ sO =
      (concreteComplementCoverSystem.open_ lO).ι ≫ sAmbientXL :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sAmbientXL) (Scheme.homOfLE_ι _ _))

private theorem cover_le (i : Fin (coverSize * CW.m)) :
    (concreteComplementCoverSystem.cover lO).open_ i ≤
      ambientXL.homOfLE into_le ⁻¹ᵁ WO i := by
  intro x hx
  change (ambientXL.homOfLE into_le ≫ (concreteVertexOpen .overlap).ι) x ∈
    concreteComplementFamily i
  rw [Scheme.homOfLE_ι]
  exact concreteComplementCoverSystem.chart_mono (show lO ≤ (1, 1) by decide) i hx

/-- The family fibre of the overlap vertex compared with the system supported square. -/
private def overlapFamilyMap :
    KChainMap
      (KComplex.fib (ambientToComplement sO WO PO concreteComplementIndex
        (concreteVertexComplement_refines .overlap)))
      concreteSupportedSquare.D :=
  KComplex.fibMap (ambientCoverComparison sO PO).totMap
    (QcrGysinBTGlobalOuterMVClose.familyPullback into_over WO
      (concreteComplementCoverSystem.cover lO).open_ id cover_le).totMap
    (refinementPullback_square into_over PO (concreteComplementCoverSystem.cover lO) WO
      concreteComplementIndex (concreteVertexComplement_refines .overlap) cover_le)

private abbrev overlapCfc :=
  complementFiberComparison sO UO WO
    (concreteVertexComplement_le .overlap) (concreteVertexComplement_isAffine .overlap)
    (concreteVertexComplement_covers .overlap) PO
    concreteComplementIndex (concreteVertexComplement_refines .overlap)

private theorem overlapCfc_bij : ∀ z, Function.Bijective (overlapCfc.f z) :=
  complementComparison_bijective _ _ _ _ _ _ _ _ _

private theorem geometricSupportSquareMap_d_eq :
    geometricSupportSquareMap.d =
      (concreteSupportedSquareMap.d.comp overlapFamilyMap).comp
        (inverseOfBijective overlapCfc overlapCfc_bij) := rfl

attribute [local irreducible] pullbackChainMap

/-! ### The isomorphisms of `curveOverlapToConcrete` -/

private theorem off_image : X₀₁.ι ''ᵁ curveOverlapOff = U_C ⊓ X₀₁ :=
  (Scheme.Hom.image_preimage_eq_opensRange_inf _ _).trans
    ((congrArg (· ⊓ U_C) (Scheme.Opens.opensRange_ι X₀₁)).trans (inf_comm _ _))

private def offIso : curveOverlapOff.toScheme ≅ (U_C ⊓ X₀₁).toScheme :=
  regularImmersionNestedOpenIso X₀₁ (U_C ⊓ X₀₁) curveOverlapOff off_image

private def eU :
    (systemLeft concreteComplementCoverSystem (1, 0) (0, 1) ⊓
      systemRight concreteComplementCoverSystem (1, 0) (0, 1)).toScheme ≅
    curveOverlapOff.toScheme :=
  eFO.trans offIso.symm

private theorem eX_fac : eXO.hom ≫ X₀₁.ι =
    (systemLeft concreteCoverSystem (1, 0) (0, 1) ⊓
      systemRight concreteCoverSystem (1, 0) (0, 1)).ι ≫ N_X.ι :=
  systemOverlapIso_fac concreteCoverSystem (1, 0) (0, 1)

private theorem offIso_inv_fac : offIso.inv ≫ curveOverlapOff.ι ≫ X₀₁.ι = (U_C ⊓ X₀₁).ι := by
  rw [← regularImmersionNestedOpenIso_fac X₀₁ (U_C ⊓ X₀₁) curveOverlapOff off_image]
  exact offIso.inv_hom_id_assoc _

private theorem eU_fac : eU.hom ≫ curveOverlapOff.ι ≫ X₀₁.ι =
    (systemLeft concreteComplementCoverSystem (1, 0) (0, 1) ⊓
      systemRight concreteComplementCoverSystem (1, 0) (0, 1)).ι ≫ (U_C ⊓ N_X).ι :=
  (Category.assoc eFO.hom offIso.inv (curveOverlapOff.ι ≫ X₀₁.ι)).trans
    ((congrArg (eFO.hom ≫ ·) offIso_inv_fac).trans
      (systemOverlapIso_fac concreteComplementCoverSystem (1, 0) (0, 1)))

private theorem eU_geom :
    eU.hom ≫ curveOverlapOff.ι = concreteSupportExcisionMap.jUV ≫ eXO.hom := by
  apply (cancel_mono X₀₁.ι).mp
  refine (Category.assoc eU.hom curveOverlapOff.ι X₀₁.ι).trans (eU_fac.trans ?_)
  symm
  refine (Category.assoc concreteSupportExcisionMap.jUV eXO.hom X₀₁.ι).trans ?_
  refine (congrArg (concreteSupportExcisionMap.jUV ≫ ·) eX_fac).trans ?_
  change (eFO.hom ≫ ambientXL.homOfLE _ ≫ eXO.inv) ≫
      (systemLeft concreteCoverSystem (1, 0) (0, 1) ⊓
        systemRight concreteCoverSystem (1, 0) (0, 1)).ι ≫ N_X.ι = _
  simp only [Category.assoc]
  rw [← eX_fac, eXO.inv_hom_id_assoc]
  refine (congrArg (eFO.hom ≫ ·) (Scheme.homOfLE_ι _ _)).trans ?_
  exact systemOverlapIso_fac concreteComplementCoverSystem (1, 0) (0, 1)

private theorem eU_into_geom :
    eU.hom ≫ UO.ι = eFO.hom ≫ ambientXL.homOfLE into_le := by
  apply (cancel_mono X₀₁.ι).mp
  refine (Category.assoc eU.hom UO.ι X₀₁.ι).trans (eU_fac.trans ?_)
  symm
  refine (Category.assoc eFO.hom (ambientXL.homOfLE into_le) X₀₁.ι).trans ?_
  refine (congrArg (eFO.hom ≫ ·) (Scheme.homOfLE_ι _ _)).trans ?_
  exact systemOverlapIso_fac concreteComplementCoverSystem (1, 0) (0, 1)

private theorem eX_over : eXO.hom ≫ X₀₁.ι ≫ sAmbientXL =
    (systemLeft concreteCoverSystem (1, 0) (0, 1) ⊓
      systemRight concreteCoverSystem (1, 0) (0, 1)).ι ≫ N_X.ι ≫ sAmbientXL :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ sAmbientXL) eX_fac).trans (Category.assoc _ _ _))

private theorem eU_over : eU.hom ≫ curveOverlapOff.ι ≫ X₀₁.ι ≫ sAmbientXL =
    (systemLeft concreteComplementCoverSystem (1, 0) (0, 1) ⊓
      systemRight concreteComplementCoverSystem (1, 0) (0, 1)).ι ≫
        (U_C ⊓ N_X).ι ≫ sAmbientXL :=
  (congrArg (eU.hom ≫ ·) (Category.assoc curveOverlapOff.ι X₀₁.ι sAmbientXL).symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sAmbientXL) eU_fac).trans (Category.assoc _ _ _)))

private theorem curveOverlapToConcrete_eq :
    curveOverlapToConcrete =
      H_dR_support_iso concreteSupportExcisionMap.overUV rfl eXO eU eX_over eU_over eU_geom
        _ overlapAmbientCover _ hOff 9 := rfl

/-! ### The cover-level model of `curveOverlapToConcrete` and chain-map agreement -/

private theorem tauX (i : Fin coverSize) :
    QA.CovUV.open_ i ≤ eXO.hom ⁻¹ᵁ PO.open_ (id i) := le_rfl

private theorem tauU (i : Fin (coverSize * CW.m)) :
    QF.CovUV.open_ i ≤ eU.hom ⁻¹ᵁ CUO.open_ (id i) := by
  intro x hx
  change (eU.hom ≫ curveOverlapOff.ι ≫ X₀₁.ι) x ∈ concreteComplementFamily i
  rw [eU_fac]
  have h : (eFO.hom ≫ (concreteComplementCoverSystem.open_ ((1, 0) ⊓ (0, 1))).ι) x ∈
      concreteComplementCoverSystem.chart ((1, 0) ⊓ (0, 1)) i := hx
  rw [systemOverlapIso_fac] at h
  exact concreteComplementCoverSystem.chart_mono
    (show ((1, 0) ⊓ (0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide) i h

private theorem rho2 (i : Fin (coverSize * CW.m)) :
    CUO.open_ i ≤ UO.ι ⁻¹ᵁ PO.open_ (concreteComplementIndex i) :=
  UO.ι.preimage_mono (concreteVertexComplement_refines .overlap i)

private theorem overlapPullback_square :
    (pullbackChainMap concreteSupportExcisionMap.overUV QF.CovUV QA.CovUV
        concreteSupportExcisionMap.rUV concreteSupportExcisionMap.hrUV).comp
        (pullbackChainMap eX_over QA.CovUV PO id tauX) =
      (pullbackChainMap eU_over QF.CovUV CUO id tauU).comp
        (pullbackChainMap (f := UO.ι) (sY := sO) rfl CUO PO concreteComplementIndex rho2) :=
  pullbackChainMap_square eX_over rfl concreteSupportExcisionMap.overUV eU_over eU_geom.symm
    PO QA.CovUV CUO QF.CovUV id tauX concreteComplementIndex rho2
    concreteSupportExcisionMap.rUV concreteSupportExcisionMap.hrUV id tauU rfl

private theorem overlapChainMap_eq :
    geometricSupportSquareMap.d =
      KComplex.fibMap (pullbackChainMap eX_over QA.CovUV PO id tauX)
        (pullbackChainMap eU_over QF.CovUV CUO id tauU) overlapPullback_square :=
  cancel_inverse overlapCfc overlapCfc_bij
    (concreteSupportedSquareMap.d.comp overlapFamilyMap)
    (KComplex.fibMap (pullbackChainMap eX_over QA.CovUV PO id tauX)
      (pullbackChainMap eU_over QF.CovUV CUO id tauU) overlapPullback_square)
    geometricSupportSquareMap.d geometricSupportSquareMap_d_eq
    (fib_square
      (ambientCoverComparison sO PO).totMap
      (QcrGysinBTGlobalOuterMVClose.familyPullback into_over WO
        (concreteComplementCoverSystem.cover lO).open_ id cover_le).totMap
      (refinementPullback_square into_over PO (concreteComplementCoverSystem.cover lO) WO
        concreteComplementIndex (concreteVertexComplement_refines .overlap) cover_le)
      (systemQuadMap concreteCoverSystem (1, 0) (0, 1) sAmbientXL).d
      (systemQuadMap concreteComplementCoverSystem (1, 0) (0, 1) sAmbientXL).d
      (systemSupportOverlap_comm (l := (1, 0)) (r := (0, 1)) concreteSupportInclusion sAmbientXL)
      (ambientCoverComparison sO PO).totMap
      (familyComplementPullback sO UO WO
        (concreteVertexComplement_le .overlap) (concreteVertexComplement_isAffine .overlap)
        (concreteVertexComplement_covers .overlap)).totMap
      _
      (pullbackChainMap eX_over QA.CovUV PO id tauX)
      (pullbackChainMap eU_over QF.CovUV CUO id tauU)
      overlapPullback_square
      rfl
      (complementPullback_square UO (concreteComplementCoverSystem.cover lO) WO
        (concreteVertexComplement_le .overlap) (concreteVertexComplement_isAffine .overlap)
        (concreteVertexComplement_covers .overlap) into_over cover_le
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ sAmbientXL)
            (systemOverlapIso_fac concreteComplementCoverSystem (1, 0) (0, 1))).trans
            (Category.assoc _ _ _)))
        QF.CovUV id (fun _ ↦ le_rfl) eU_over tauU eU_into_geom))

attribute [local irreducible] KComplex.fib KComplex.fibMap cechDeRhamComplex cechDeRhamBicomplex

private theorem overlapSupportTransport_eq_unapplied :
    overlapSupportTransport 9 =
      (concreteSupportExcisionMap.overlapEquiv 9).toLinearMap.comp
        ((geometricSupportSquareMap.d.mapH 9).comp
          (gv.supportEquiv 9).symm.toLinearMap) := rfl

private theorem supportMapOfCovers_eq_unapplied :
    supportMapOfCovers (j₁ := curveOverlapOff.ι) (sX₁ := overlapStructure) rfl
      concreteSupportExcisionMap.overUV
      overlapAmbientCover hOff ⟨QA.CovUV⟩ ⟨QF.CovUV⟩
      PO CUO QA.CovUV QF.CovUV
      concreteComplementIndex rho2
      concreteSupportExcisionMap.rUV concreteSupportExcisionMap.hrUV
      (pullbackChainMap eX_over QA.CovUV PO id tauX)
      (pullbackChainMap eU_over QF.CovUV CUO id tauU)
      overlapPullback_square 9 =
    (concreteSupportExcisionMap.overlapEquiv 9).toLinearMap.comp
      (((KComplex.fibMap (pullbackChainMap eX_over QA.CovUV PO id tauX)
          (pullbackChainMap eU_over QF.CovUV CUO id tauU) overlapPullback_square).mapH 9).comp
        (gv.supportEquiv 9).symm.toLinearMap) := rfl

attribute [local irreducible] H_dR_support_iso supportMapOfCovers
attribute [local irreducible] overlapSupportTransport curveOverlapToConcrete

/-- Statement (D): the frozen overlap support transport agrees with the canonical isomorphism
transport `curveOverlapToConcrete`. -/
theorem supportTransportStatement_sealed : QcrGysinBTSourceCompC.SupportTransportStatement := by
  intro y
  have hiso := H_dR_support_iso_eq_supportMapOfCovers
    concreteSupportExcisionMap.overUV (j₂ := curveOverlapOff.ι) (sX₂ := overlapStructure) rfl
    eXO eU eX_over eU_over eU_geom
    ⟨QA.CovUV⟩ overlapAmbientCover ⟨QF.CovUV⟩ hOff
    PO CUO QA.CovUV QF.CovUV
    concreteComplementIndex rho2
    concreteSupportExcisionMap.rUV concreteSupportExcisionMap.hrUV
    id tauX id tauU rfl overlapPullback_square 9 y
  have hcotc : curveOverlapToConcrete y =
      H_dR_support_iso concreteSupportExcisionMap.overUV rfl eXO eU eX_over eU_over eU_geom
        _ overlapAmbientCover _ hOff 9 y :=
    congrArg (fun e ↦ e y) curveOverlapToConcrete_eq
  have hmap : overlapSupportTransport 9 =
      supportMapOfCovers (j₁ := curveOverlapOff.ι) (sX₁ := overlapStructure) rfl
        concreteSupportExcisionMap.overUV
        overlapAmbientCover hOff ⟨QA.CovUV⟩ ⟨QF.CovUV⟩
        PO CUO QA.CovUV QF.CovUV
        concreteComplementIndex rho2
        concreteSupportExcisionMap.rUV concreteSupportExcisionMap.hrUV
        (pullbackChainMap eX_over QA.CovUV PO id tauX)
        (pullbackChainMap eU_over QF.CovUV CUO id tauU)
        overlapPullback_square 9 :=
    overlapSupportTransport_eq_unapplied.trans
      ((congrArg (fun φ ↦
          (concreteSupportExcisionMap.overlapEquiv 9).toLinearMap.comp
            ((φ.mapH 9).comp (gv.supportEquiv 9).symm.toLinearMap))
        overlapChainMap_eq).trans supportMapOfCovers_eq_unapplied.symm)
  exact (LinearMap.congr_fun hmap y).trans (hiso.symm.trans hcotc.symm)

end ConcreteOverlap

end QcrGysinBTSourceCompCD

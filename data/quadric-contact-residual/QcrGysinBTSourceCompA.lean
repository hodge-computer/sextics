import Proposal.QcrGysinBTSourceMVSeal

/-!
# Sealing `QcrGysinBTSourceMVSeal.SourceMVComparison`

Compares the canonical curve Mayer--Vietoris boundary on `{curveOpen0, curveOpen1}`
with the frozen source connecting map of `geometricOuterMVDiagram` on the projection
diamond `{iC ⁻¹ᵁ X₀, iC ⁻¹ᵁ X₁}`.

Because `iC ⁻¹ᵁ N_X = curveOpen0 ⊔ curveOpen1 = ⊤`, the four curve preimages form a
`CoherentQuadIso` against `(curveOpen0, curveOpen1)`.  Naturality of the canonical
Mayer--Vietoris connecting map (`CoherentQuadIso.mayerVietoris_natural`) transports
`curveMV_overlapClass` directly onto `geometricOuterMVDiagram.sourceConnecting 3`,
sealing `SourceMVComparison` with the exact inverse curve sign `curveMVSign⁻¹ = -1`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open QcrSymbols QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass QcrGysinClassClosing QcrGysinBT QcrGysinBinding
open QcrGysinBTCurveMVSign QcrGysinBTMVSourceFactor QcrGysinBTCurveCoverMV
open QcrGysinBTGlobalEnlargeDet QcrGysinBTGlobalOuterSupport QcrGysinBTGlobalOuterRestrictSeal
open QcrGysinBTGlobalOuterMVDone
open QcrGysinBTGlobalOuterMVConcrete QcrGysinBTGlobalOuterMVFinal
open QcrGysinBTGlobalOuterMVEnd QcrGysinBTGlobalMVUncond
open QcrGysinBTMVImageDone QcrGysinBTOverlapDivisorBridge QcrGysinBTSourceMVSeal

namespace QcrGysinBTSourceCompA

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_equiv H_dR_pullback
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KChainMap.mapH KBicomplex.tot
attribute [local irreducible] mayerVietorisConnecting H_dR_mayerVietoris
attribute [local irreducible] curveOverlapClass curveOverlapThreeClass
attribute [local irreducible] sAmbientXL iC affineFamily

attribute [local implicit_reducible] concreteVertexCover FinAffineCover.ofOpensFamily
attribute [local implicit_reducible] concreteMVVertex concreteSourceRestriction
attribute [local implicit_reducible] concreteVertexOpen concreteCoverVertex concreteCurveImmersion
attribute [local implicit_reducible] concreteSourceCover concreteCoverSystem normalSourceCover
attribute [local implicit_reducible] concreteCurveCoverSystem
attribute [local implicit_reducible] projectionOpenHom projectionVertex vertexOpen
attribute [local implicit_reducible] AffineOpenCoverSystem.cover AffineOpenCoverSystem.restrictionSystem
attribute [local implicit_reducible] KComplexRestrictionSystem.square SquareOn.square

section SourceDiamond

private theorem sourceRestriction_eq {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
    (h : concreteVertexOpen w ≤ concreteVertexOpen v) (D : ∀ u, ConcreteNormalData u) :
    concreteSourceRestriction h D =
      pullbackChainMap (concreteCurveRestriction_over h)
        (concreteSourceCover w) (concreteSourceCover v) id
        (fun i ↦ sourceOpenPullback (concreteRestriction_square h) (concreteCover_restrict h i)) :=
  QcrGysinBTGlobalOuterRestrictSeal.sourceFamilyPullback_eq_pullbackChainMap _ _ _ _ _ _
    (concreteSource_isAffine v) (concreteSource_covers v)
    (concreteSource_isAffine w) (concreteSource_covers w)

private theorem concreteSourceStructure (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    concreteCurveImmersion v ≫ concreteVertexStructure v =
      (iC ⁻¹ᵁ concreteVertexOpen v).ι ≫ (iC ≫ sAmbientXL) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f ↦ f ≫ sAmbientXL) (concreteCurveImmersion_fac v)).trans
      (Category.assoc _ _ _))

private theorem concreteSourceCover_open (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (i : Fin coverSize) :
    (concreteSourceCover v).open_ i =
      (iC ⁻¹ᵁ concreteVertexOpen v).ι ⁻¹ᵁ
        (iC ⁻¹ᵁ restrictedFamily (concreteCoverVertex v) i) := by
  change concreteCurveImmersion v ⁻¹ᵁ
      ((concreteVertexOpen v).ι ⁻¹ᵁ restrictedFamily (concreteCoverVertex v) i) = _
  rw [← Scheme.Hom.comp_preimage, concreteCurveImmersion_fac, Scheme.Hom.comp_preimage]

private def canonicalSourceCover (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    FinAffineCover (iC ⁻¹ᵁ concreteVertexOpen v).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun i ↦ iC ⁻¹ᵁ restrictedFamily (concreteCoverVertex v) i)
    (fun _ ↦ iC.preimage_mono (inf_le_left.trans (concreteVertexOpen_eq v).ge))
    (fun i ↦ (restrictedFamily_isAffine (concreteCoverVertex v) i).preimage iC)
    (by rw [← Scheme.Hom.preimage_iSup, restrictedFamily_covers, ← concreteVertexOpen_eq])

private theorem concreteSourceCover_eq (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    concreteSourceCover v = canonicalSourceCover v := by
  change (⟨coverSize, _, _, _⟩ : FinAffineCover (iC ⁻¹ᵁ concreteVertexOpen v).toScheme) =
    ⟨coverSize, _, _, _⟩
  congr 1
  exact funext (concreteSourceCover_open v)

private def cechDiamond {K : Type} [CommRing K] {A B C E : Scheme}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    {sC : C ⟶ Spec (CommRingCat.of K)} {sE : E ⟶ Spec (CommRingCat.of K)}
    {f : B ⟶ A} {g : C ⟶ A} {h : E ⟶ B} {k : E ⟶ C}
    (hf : f ≫ sA = sB) (hg : g ≫ sA = sC)
    (hh : h ≫ sB = sE) (hk : k ≫ sC = sE) (hsq : h ≫ f = k ≫ g)
    (CA : FinAffineCover A) (CB : FinAffineCover B)
    (CC : FinAffineCover C) (CE : FinAffineCover E)
    (rf : Fin CB.m → Fin CA.m) (hrf : ∀ i, CB.open_ i ≤ f ⁻¹ᵁ CA.open_ (rf i))
    (rg : Fin CC.m → Fin CA.m) (hrg : ∀ i, CC.open_ i ≤ g ⁻¹ᵁ CA.open_ (rg i))
    (rh : Fin CE.m → Fin CB.m) (hrh : ∀ i, CE.open_ i ≤ h ⁻¹ᵁ CB.open_ (rh i))
    (rk : Fin CE.m → Fin CC.m) (hrk : ∀ i, CE.open_ i ≤ k ⁻¹ᵁ CC.open_ (rk i))
    (hidx : rf ∘ rh = rg ∘ rk) : KChainSquare K where
  A := cechDeRhamComplex sA CA
  B := cechDeRhamComplex sB CB
  C := cechDeRhamComplex sC CC
  D := cechDeRhamComplex sE CE
  f := pullbackChainMap hf CB CA rf hrf
  g := pullbackChainMap hg CC CA rg hrg
  h := pullbackChainMap hh CE CB rh hrh
  k := pullbackChainMap hk CE CC rk hrk
  comm := (pullbackChainMap_square hf hg hh hk hsq CA CB CC CE
    rf hrf rg hrg rh hrh rk hrk hidx).symm

private theorem sourceDiamond_eq
    {sA : (iC ⁻¹ᵁ concreteVertexOpen .union).toScheme ⟶ Spec (CommRingCat.of GenericField)}
    {sB : (iC ⁻¹ᵁ concreteVertexOpen .left).toScheme ⟶ Spec (CommRingCat.of GenericField)}
    {sC : (iC ⁻¹ᵁ concreteVertexOpen .right).toScheme ⟶ Spec (CommRingCat.of GenericField)}
    {sE : (iC ⁻¹ᵁ concreteVertexOpen .overlap).toScheme ⟶ Spec (CommRingCat.of GenericField)}
    {PA : Fin coverSize → (iC ⁻¹ᵁ concreteVertexOpen .union).toScheme.Opens}
    {aA : ∀ i, IsAffineOpen (PA i)} {cA : ⨆ i, PA i = ⊤}
    {PB : Fin coverSize → (iC ⁻¹ᵁ concreteVertexOpen .left).toScheme.Opens}
    {aB : ∀ i, IsAffineOpen (PB i)} {cB : ⨆ i, PB i = ⊤}
    {PC : Fin coverSize → (iC ⁻¹ᵁ concreteVertexOpen .right).toScheme.Opens}
    {aC : ∀ i, IsAffineOpen (PC i)} {cC : ⨆ i, PC i = ⊤}
    {PE : Fin coverSize → (iC ⁻¹ᵁ concreteVertexOpen .overlap).toScheme.Opens}
    {aE : ∀ i, IsAffineOpen (PE i)} {cE : ⨆ i, PE i = ⊤}
    (hsA : sA = (iC ⁻¹ᵁ concreteVertexOpen .union).ι ≫ (iC ≫ sAmbientXL))
    (hsB : sB = (iC ⁻¹ᵁ concreteVertexOpen .left).ι ≫ (iC ≫ sAmbientXL))
    (hsC : sC = (iC ⁻¹ᵁ concreteVertexOpen .right).ι ≫ (iC ≫ sAmbientXL))
    (hsE : sE = (iC ⁻¹ᵁ concreteVertexOpen .overlap).ι ≫ (iC ≫ sAmbientXL))
    (hPA : PA = (canonicalSourceCover .union).open_)
    (hPB : PB = (canonicalSourceCover .left).open_)
    (hPC : PC = (canonicalSourceCover .right).open_)
    (hPE : PE = (canonicalSourceCover .overlap).open_)
    (hf : concreteCurveRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) ≫ sA = sB)
    (hg : concreteCurveRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) ≫ sA = sC)
    (hh : concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) ≫ sB = sE)
    (hk : concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) ≫ sC = sE)
    (hsq : concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) ≫
        concreteCurveRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) =
      concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) ≫
        concreteCurveRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (hrf : ∀ i, PB i ≤ concreteCurveRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) ⁻¹ᵁ PA i)
    (hrg : ∀ i, PC i ≤ concreteCurveRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) ⁻¹ᵁ PA i)
    (hrh : ∀ i, PE i ≤ concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) ⁻¹ᵁ PB i)
    (hrk : ∀ i, PE i ≤ concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) ⁻¹ᵁ PC i)
    : cechDiamond hf hg hh hk hsq
      ⟨coverSize, PA, aA, cA⟩ ⟨coverSize, PB, aB, cB⟩
      ⟨coverSize, PC, aC, cC⟩ ⟨coverSize, PE, aE, cE⟩
      id hrf id hrg id hrh id hrk rfl =
    ((concreteCurveCoverSystem.restrictionSystem (iC ≫ sAmbientXL)).square (1, 0) (0, 1)) := by
  subst sA sB sC sE PA PB PC PE
  rfl

attribute [local semireducible] KBicomplex.tot in
private theorem concreteSourceSquare_eq (D : ∀ u, ConcreteNormalData u) :
    (concreteSourceSquare D).square =
      ((concreteCurveCoverSystem.restrictionSystem (iC ≫ sAmbientXL)).square (1, 0) (0, 1)) := by
  let lf : concreteVertexOpen .left ≤ concreteVertexOpen .union := le_sup_left
  let rg : concreteVertexOpen .right ≤ concreteVertexOpen .union := le_sup_right
  let ih : concreteVertexOpen .overlap ≤ concreteVertexOpen .left := inf_le_left
  let ik : concreteVertexOpen .overlap ≤ concreteVertexOpen .right := inf_le_right
  let hsq : concreteCurveRestriction ih ≫ concreteCurveRestriction lf =
      concreteCurveRestriction ik ≫ concreteCurveRestriction rg := by
    simp only [concreteCurveRestriction, Scheme.homOfLE_homOfLE]
  have he : (concreteSourceSquare D).square = cechDiamond
      (concreteCurveRestriction_over lf) (concreteCurveRestriction_over rg)
      (concreteCurveRestriction_over ih) (concreteCurveRestriction_over ik) hsq
      (concreteSourceCover .union) (concreteSourceCover .left)
      (concreteSourceCover .right) (concreteSourceCover .overlap)
      id (fun i ↦ sourceOpenPullback (concreteRestriction_square lf) (concreteCover_restrict lf i))
      id (fun i ↦ sourceOpenPullback (concreteRestriction_square rg) (concreteCover_restrict rg i))
      id (fun i ↦ sourceOpenPullback (concreteRestriction_square ih) (concreteCover_restrict ih i))
      id (fun i ↦ sourceOpenPullback (concreteRestriction_square ik) (concreteCover_restrict ik i)) rfl := by
    unfold concreteSourceSquare SquareOn.square cechDiamond
    simp only [sourceRestriction_eq]
    rfl
  rw [he]
  exact sourceDiamond_eq (concreteSourceStructure .union)
    (concreteSourceStructure .left) (concreteSourceStructure .right)
    (concreteSourceStructure .overlap)
    (funext (concreteSourceCover_open .union)) (funext (concreteSourceCover_open .left))
    (funext (concreteSourceCover_open .right)) (funext (concreteSourceCover_open .overlap))
    (concreteCurveRestriction_over lf) (concreteCurveRestriction_over rg)
    (concreteCurveRestriction_over ih) (concreteCurveRestriction_over ik) hsq
    _ _ _ _

private theorem geometricSourceSquare_eq :
    geometricOuterMVDiagram.source.square =
      ((concreteCurveCoverSystem.restrictionSystem (iC ≫ sAmbientXL)).square (1, 0) (0, 1)) :=
  concreteSourceSquare_eq _

end SourceDiamond

attribute [local irreducible] geometricOuterMVDiagram concreteOuterMVDiagram

section CurveQuadIso

private theorem union_preimage : iC ⁻¹ᵁ N_X = ⊤ := by
  change iC ⁻¹ᵁ (X₀ ⊔ X₁) = ⊤
  rw [Scheme.Hom.preimage_sup, iC_preimage_ambientProjectionOpen, iC_preimage_ambientProjectionOpen]
  exact curveOpen_sup

private def curveUnionIso :
    genericCurveScheme ≅ (concreteCurveCoverSystem.open_ ((1, 0) ⊔ (0, 1))).toScheme :=
  IsOpenImmersion.isoOfRangeEq (𝟙 genericCurveScheme)
    (concreteCurveCoverSystem.open_ ((1, 0) ⊔ (0, 1))).ι
    (congrArg (fun O : genericCurveScheme.Opens ↦ (O : Set genericCurveScheme))
      (show Scheme.Hom.opensRange (𝟙 genericCurveScheme) =
          (concreteCurveCoverSystem.open_ ((1, 0) ⊔ (0, 1))).ι.opensRange by
        rw [Scheme.Opens.opensRange_ι]
        change Scheme.Hom.opensRange (𝟙 genericCurveScheme) = iC ⁻¹ᵁ N_X
        rw [union_preimage]
        ext x
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩))

private def curveLeftIso :
    curveOpen0.toScheme ≅ (concreteCurveCoverSystem.open_ (1, 0)).toScheme :=
  IsOpenImmersion.isoOfRangeEq curveOpen0.ι
    (concreteCurveCoverSystem.open_ (1, 0)).ι
    (congrArg (fun O : genericCurveScheme.Opens ↦ (O : Set genericCurveScheme))
      (show curveOpen0.ι.opensRange = (concreteCurveCoverSystem.open_ (1, 0)).ι.opensRange by
        rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
        exact (iC_preimage_ambientProjectionOpen 0).symm))

private def curveRightIso :
    curveOpen1.toScheme ≅ (concreteCurveCoverSystem.open_ (0, 1)).toScheme :=
  IsOpenImmersion.isoOfRangeEq curveOpen1.ι
    (concreteCurveCoverSystem.open_ (0, 1)).ι
    (congrArg (fun O : genericCurveScheme.Opens ↦ (O : Set genericCurveScheme))
      (show curveOpen1.ι.opensRange = (concreteCurveCoverSystem.open_ (0, 1)).ι.opensRange by
        rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
        exact (iC_preimage_ambientProjectionOpen 1).symm))

private def curveOverlapIso :
    (curveOpen0 ⊓ curveOpen1).toScheme ≅ (concreteCurveCoverSystem.open_ ((1, 0) ⊓ (0, 1))).toScheme :=
  IsOpenImmersion.isoOfRangeEq (curveOpen0 ⊓ curveOpen1).ι
    (concreteCurveCoverSystem.open_ ((1, 0) ⊓ (0, 1))).ι
    (congrArg (fun O : genericCurveScheme.Opens ↦ (O : Set genericCurveScheme))
      (show (curveOpen0 ⊓ curveOpen1).ι.opensRange =
          (concreteCurveCoverSystem.open_ ((1, 0) ⊓ (0, 1))).ι.opensRange by
        rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
        exact overlap_preimage.symm))

private theorem curveUnionIso_fac :
    curveUnionIso.hom ≫ (concreteCurveCoverSystem.open_ ((1, 0) ⊔ (0, 1))).ι = 𝟙 genericCurveScheme :=
  IsOpenImmersion.isoOfRangeEq_hom_fac (𝟙 genericCurveScheme)
    (concreteCurveCoverSystem.open_ ((1, 0) ⊔ (0, 1))).ι _

private theorem curveLeftIso_fac :
    curveLeftIso.hom ≫ (concreteCurveCoverSystem.open_ (1, 0)).ι = curveOpen0.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac curveOpen0.ι
    (concreteCurveCoverSystem.open_ (1, 0)).ι _

private theorem curveRightIso_fac :
    curveRightIso.hom ≫ (concreteCurveCoverSystem.open_ (0, 1)).ι = curveOpen1.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac curveOpen1.ι
    (concreteCurveCoverSystem.open_ (0, 1)).ι _

private theorem curveOverlapIso_fac :
    curveOverlapIso.hom ≫ (concreteCurveCoverSystem.open_ ((1, 0) ⊓ (0, 1))).ι =
      (curveOpen0 ⊓ curveOpen1).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac (curveOpen0 ⊓ curveOpen1).ι
    (concreteCurveCoverSystem.open_ ((1, 0) ⊓ (0, 1))).ι _

/-- Geometric identification of the concrete curve cover system with `(curveOpen0, curveOpen1)`. -/
private def curveQuadIso :
    CoherentQuadIso concreteCurveCoverSystem (1, 0) (0, 1)
      (iC ≫ sAmbientXL) curveToK curveOpen0 curveOpen1 where
  eX := curveUnionIso
  eU := curveLeftIso
  eV := curveRightIso
  eI := curveOverlapIso
  overX := by
    rw [← Category.assoc, curveUnionIso_fac, Category.id_comp, iC_comp_sAmbientXL]
  overU := by
    rw [← Category.assoc, curveLeftIso_fac, iC_comp_sAmbientXL]
  overV := by
    rw [← Category.assoc, curveRightIso_fac, iC_comp_sAmbientXL]
  overI := by
    rw [← Category.assoc, curveOverlapIso_fac, iC_comp_sAmbientXL]
  squareU := by
    apply (cancel_mono (concreteCurveCoverSystem.open_ ((1, 0) ⊔ (0, 1))).ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, curveLeftIso_fac, Category.assoc, curveUnionIso_fac,
      Category.comp_id]
  squareV := by
    apply (cancel_mono (concreteCurveCoverSystem.open_ ((1, 0) ⊔ (0, 1))).ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, curveRightIso_fac, Category.assoc, curveUnionIso_fac,
      Category.comp_id]
  squareLeft := by
    apply (cancel_mono (concreteCurveCoverSystem.open_ (1, 0)).ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, curveOverlapIso_fac, Category.assoc, curveLeftIso_fac,
      Scheme.homOfLE_ι]
  squareRight := by
    apply (cancel_mono (concreteCurveCoverSystem.open_ (0, 1)).ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, curveOverlapIso_fac, Category.assoc, curveRightIso_fac,
      Scheme.homOfLE_ι]

end CurveQuadIso

section TransportHelpers

private theorem H_dR_equiv_heq {X : Scheme} [X.IsSeparated]
    {s s' : X ⟶ Spec (CommRingCat.of GenericField)} (hs : s = s')
    {C C' : FinAffineCover X} (hC : C = C')
    (hX : Nonempty (FinAffineCover X)) (n : ℤ) :
    HEq (H_dR_equiv s hX C n) (H_dR_equiv s' hX C' n) := by
  subst hs hC
  exact HEq.rfl

private theorem pullback_sourceConnecting_of_square_eq
    {X Y Z W : Scheme} [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated] [W.IsSeparated]
    {sX sX' : X ⟶ Spec (CommRingCat.of GenericField)} (hsX : sX = sX')
    {sZ sZ' : Z ⟶ Spec (CommRingCat.of GenericField)} (hsZ : sZ = sZ')
    {sY : Y ⟶ Spec (CommRingCat.of GenericField)} {sW : W ⟶ Spec (CommRingCat.of GenericField)}
    {fX : Y ⟶ X} (hfX : fX ≫ sX = sY) (hfX' : fX ≫ sX' = sY)
    {fZ : W ⟶ Z} (hfZ : fZ ≫ sZ = sW) (hfZ' : fZ ≫ sZ' = sW)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (hW : Nonempty (FinAffineCover W))
    {S S' : KChainSquare GenericField} (hSq : S = S')
    (hS : S.comparison.IsQuasiIso) (hS' : S'.comparison.IsQuasiIso)
    (eA : S.A.H 4 ≃ₗ[GenericField] H_dR sX hX 4)
    (eA' : S'.A.H 4 ≃ₗ[GenericField] H_dR sX' hX 4) (heA : HEq eA eA')
    (eD : S.D.H 3 ≃ₗ[GenericField] H_dR sZ hZ 3)
    (eD' : S'.D.H 3 ≃ₗ[GenericField] H_dR sZ' hZ 3) (heD : HEq eD eD')
    (δ : H_dR sW hW 3 →ₗ[GenericField] H_dR sY hY 4)
    (hnat : ∀ b : S'.D.H 3,
      H_dR_pullback hfX' hY hX 4 (eA' (mayerVietorisConnecting S' hS' 3 b)) =
        δ (H_dR_pullback hfZ' hW hZ 3 (eD' b)))
    (α : H_dR sZ hZ 3) :
    H_dR_pullback hfX hY hX 4 (eA (mayerVietorisConnecting S hS 3 (eD.symm α))) =
      δ (H_dR_pullback hfZ hW hZ 3 α) := by
  subst hsX hsZ hSq
  cases heA
  cases heD
  simpa only [LinearEquiv.apply_symm_apply] using hnat (eD.symm α)

private theorem pullback_sourceConnecting_of_diagram
    {v : QcrGysinBTGlobalOuterMVDone.Vertex → NormalVertex GenericField}
    (M : OuterMVDiagram v)
    {Y W : Scheme} [Y.IsSeparated] [W.IsSeparated]
    {sX' : (v .union).Z ⟶ Spec (CommRingCat.of GenericField)}
    (hsX : (v .union).i ≫ (v .union).s = sX')
    {sZ' : (v .overlap).Z ⟶ Spec (CommRingCat.of GenericField)}
    (hsZ : (v .overlap).i ≫ (v .overlap).s = sZ')
    {sY : Y ⟶ Spec (CommRingCat.of GenericField)} {sW : W ⟶ Spec (CommRingCat.of GenericField)}
    {fX : Y ⟶ (v .union).Z} (hfX : fX ≫ ((v .union).i ≫ (v .union).s) = sY) (hfX' : fX ≫ sX' = sY)
    {fZ : W ⟶ (v .overlap).Z} (hfZ : fZ ≫ ((v .overlap).i ≫ (v .overlap).s) = sW) (hfZ' : fZ ≫ sZ' = sW)
    (hY : Nonempty (FinAffineCover Y)) (hW : Nonempty (FinAffineCover W))
    {S' : KChainSquare GenericField} (hSq : M.source.square = S')
    (hS' : S'.comparison.IsQuasiIso)
    (eA' : S'.A.H 4 ≃ₗ[GenericField] H_dR sX' (v .union).hZ 4)
    (heA : HEq ((v .union).sourceEquiv 4) eA')
    (eD' : S'.D.H 3 ≃ₗ[GenericField] H_dR sZ' (v .overlap).hZ 3)
    (heD : HEq ((v .overlap).sourceEquiv 3) eD')
    (δ : H_dR sW hW 3 →ₗ[GenericField] H_dR sY hY 4)
    (hnat : ∀ b : S'.D.H 3,
      H_dR_pullback hfX' hY (v .union).hZ 4 (eA' (mayerVietorisConnecting S' hS' 3 b)) =
        δ (H_dR_pullback hfZ' hW (v .overlap).hZ 3 (eD' b)))
    (α : (v .overlap).sourceClass 3) :
    H_dR_pullback hfX hY (v .union).hZ 4 (M.sourceConnecting 3 α) =
      δ (H_dR_pullback hfZ hW (v .overlap).hZ 3 α) := by
  change H_dR_pullback hfX hY (v .union).hZ 4
    ((v .union).sourceEquiv 4 (mayerVietorisConnecting M.source.square M.source_excision 3
      (((v .overlap).sourceEquiv 3).symm α))) = _
  exact pullback_sourceConnecting_of_square_eq hsX hsZ hfX hfX' hfZ hfZ'
    (v .union).hZ hY (v .overlap).hZ hW hSq M.source_excision hS'
    ((v .union).sourceEquiv 4) eA' heA ((v .overlap).sourceEquiv 3) eD' heD δ hnat α

private theorem pullback_left_inv_smul {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of GenericField)} {sY : Y ⟶ Spec (CommRingCat.of GenericField)}
    {f : X ⟶ Y} {g : Y ⟶ X} (hfg : f ≫ g = 𝟙 X)
    (hf : f ≫ sY = sX) (hg : g ≫ sX = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (c : GenericFieldˣ) (x : H_dR sX hX n) (y : H_dR sY hY n)
    (h : H_dR_pullback hg hY hX n x = (c : GenericField) • y) :
    H_dR_pullback hf hX hY n y = (c⁻¹ : GenericField) • x := by
  have h1 := congrArg (H_dR_pullback hf hX hY n) h
  rw [LinearMap.map_smul] at h1
  have hlhs : H_dR_pullback hf hX hY n (H_dR_pullback hg hY hX n x) = x := by
    have hc := (LinearMap.congr_fun (H_dR_pullback_comp hf hg hX hY hX n) x).symm
    have he := LinearMap.congr_fun
      (H_dR_pullback_hom_congr hfg (by rw [Category.assoc, hg, hf]) (Category.id_comp sX) hX hX n) x
    exact hc.trans (he.trans (LinearMap.congr_fun (H_dR_pullback_id sX hX n) x))
  rw [hlhs] at h1
  have h2 := congrArg (fun z ↦ (c⁻¹ : GenericField) • z) h1.symm
  rw [smul_smul, inv_mul_cancel₀ (Units.ne_zero c), one_smul] at h2
  exact h2

private theorem pullback_overlap_cast
    {U : genericCurveScheme.Opens} (hU : U = curveOpen0 ⊓ curveOpen1)
    {s : U.toScheme ⟶ Spec (CommRingCat.of GenericField)}
    (hs : s = U.ι ≫ curveToK)
    (f : (curveOpen0 ⊓ curveOpen1).toScheme ⟶ U.toScheme)
    (hf : f ≫ U.ι = (curveOpen0 ⊓ curveOpen1).ι)
    (hover : f ≫ s = (curveOpen0 ⊓ curveOpen1).ι ≫ curveToK)
    (hUcov : Nonempty (FinAffineCover U.toScheme))
    (hI : Nonempty (FinAffineCover (curveOpen0 ⊓ curveOpen1).toScheme))
    (x : H_dR s hUcov 3) (y : H_dR ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) hI 3)
    (hxy : HEq x y) :
    H_dR_pullback hover hI hUcov 3 x = y := by
  subst hU hs
  cases hxy
  have hf_id : f = 𝟙 (curveOpen0 ⊓ curveOpen1).toScheme :=
    (cancel_mono (curveOpen0 ⊓ curveOpen1).ι).mp (hf.trans (Category.id_comp _).symm)
  exact (LinearMap.congr_fun
    (H_dR_pullback_hom_congr hf_id hover (Category.id_comp _) hI hI 3) y).trans
    (LinearMap.congr_fun (H_dR_pullback_id _ hI 3) y)

private theorem eq_mpr_heq {α β : Type} (h : α = β) (a : β) : HEq (h.mpr a) a := by
  subst h
  exact HEq.rfl

private theorem id_eq_mpr_heq {α β : Type} (h : α = β) (a : β) : HEq (id (h.mpr a)) a := by
  subst h
  exact HEq.rfl

private theorem id_eq_ndrec_app_heq {α : Type} {a b : α} (h : a = b)
    {P : α → Prop} {Q : ∀ x, P x → Type}
    (f : ∀ ha : P a, Q a ha) (hb : P b) (ha : P a) :
    HEq (id ((@Eq.ndrec α a (fun x ↦ ∀ hx : P x, Q x hx) f b h) hb)) (f ha) := by
  subst h
  exact HEq.rfl

private theorem overlapThreeClass_heq (θ : OverlapSource) :
    HEq (overlapThreeClass θ) (curveOverlapThreeClass θ) := by
  unfold overlapThreeClass
  refine (id_eq_mpr_heq _ _).trans ((eq_mpr_heq _ _).trans ?_)
  exact id_eq_ndrec_app_heq overlap_preimage.symm
    (P := fun U : genericCurveScheme.Opens ↦ Nonempty (FinAffineCover U.toScheme))
    (Q := fun U hU ↦ H_dR (U.ι ≫ curveToK) hU 3)
    (fun _ ↦ curveOverlapThreeClass θ) _ ⟨curveMVQuad.CovUV⟩

private theorem pullback_overlapThreeClass (θ : OverlapSource)
    (overI : curveOverlapIso.hom ≫ (concreteCurveImmersion .overlap ≫ concreteVertexStructure .overlap) =
      (curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) :
    H_dR_pullback overI ⟨curveMVQuad.CovUV⟩ ⟨concreteSourceCover .overlap⟩ 3
      (overlapThreeClass θ) = curveOverlapThreeClass θ :=
  pullback_overlap_cast overlap_preimage
    ((concreteSourceStructure .overlap).trans
      (congrArg (fun g ↦ (iC ⁻¹ᵁ X₀₁).ι ≫ g) iC_comp_sAmbientXL))
    curveOverlapIso.hom curveOverlapIso_fac overI
    ⟨concreteSourceCover .overlap⟩ ⟨curveMVQuad.CovUV⟩
    (overlapThreeClass θ) (curveOverlapThreeClass θ) (overlapThreeClass_heq θ)

end TransportHelpers

/-- Pulling the frozen source connecting class back along `curveUnionIso` gives
`curveMVSign • curveOverlapClass θ`. -/
private theorem pullback_sourceConnecting (θ : OverlapSource)
    (overX : curveUnionIso.hom ≫ (concreteCurveImmersion .union ≫ concreteVertexStructure .union) =
      curveToK) :
    H_dR_pullback overX hCurve ⟨concreteSourceCover .union⟩ 4
      (geometricOuterMVDiagram.sourceConnecting 3 (overlapThreeClass θ)) =
      (curveMVSign : GenericField) • curveOverlapClass θ := by
  have overI : curveOverlapIso.hom ≫
      (concreteCurveImmersion .overlap ≫ concreteVertexStructure .overlap) =
      (curveOpen0 ⊓ curveOpen1).ι ≫ curveToK := by
    rw [concreteSourceStructure .overlap]
    exact curveQuadIso.overI
  have hstep := pullback_sourceConnecting_of_diagram geometricOuterMVDiagram
    (hsX := concreteSourceStructure .union)
    (hsZ := concreteSourceStructure .overlap)
    (hfX := overX) (hfX' := curveQuadIso.overX)
    (hfZ := overI) (hfZ' := curveQuadIso.overI)
    (hY := hCurve) (hW := ⟨curveMVQuad.CovUV⟩)
    (hSq := geometricSourceSquare_eq)
    (hS' := concreteCurveCoverSystem.restrictionSystem_excision (iC ≫ sAmbientXL) (1, 0) (0, 1))
    (eA' := H_dR_equiv ((iC ⁻¹ᵁ concreteVertexOpen .union).ι ≫ (iC ≫ sAmbientXL))
      ⟨concreteSourceCover .union⟩ (concreteCurveCoverSystem.cover (1, 1)) 4)
    (heA := H_dR_equiv_heq (concreteSourceStructure .union) (concreteSourceCover_eq .union) _ 4)
    (eD' := H_dR_equiv ((iC ⁻¹ᵁ concreteVertexOpen .overlap).ι ≫ (iC ≫ sAmbientXL))
      ⟨concreteSourceCover .overlap⟩ (concreteCurveCoverSystem.cover (0, 0)) 3)
    (heD := H_dR_equiv_heq (concreteSourceStructure .overlap) (concreteSourceCover_eq .overlap) _ 3)
    (δ := H_dR_mayerVietoris curveToK curveOpen_sup hCurve ⟨curveMVQuad.CovUV⟩ curveMVQuad 3)
    (hnat := fun b ↦ curveQuadIso.mayerVietoris_natural curveMVQuad curveOpen_sup
      hCurve ⟨curveMVQuad.CovUV⟩ ⟨concreteSourceCover .union⟩ ⟨concreteSourceCover .overlap⟩ 3 b)
    (overlapThreeClass θ)
  refine hstep.trans ?_
  rw [pullback_overlapThreeClass θ overI]
  delta curveOverlapThreeClass
  exact (H_dR_mayerVietoris_onCover curveToK curveOpen_sup hCurve ⟨curveMVQuad.CovUV⟩
    curveMVQuad 3 (curveOverlapThreeClass_on curveMVQuad θ)).trans
    (curveMV_overlapClass θ)

/-- **Comparison (A), sealed.** The restriction to the union vertex of the curve overlap class
is `(curveMVSign⁻¹ : GenericField) • geometricOuterMVDiagram.sourceConnecting 3 (overlapThreeClass θ)`,
with verified sign `curveMVSign⁻¹ = -1`. -/
theorem sourceMVComparison_sealed : QcrGysinBTSourceMVSeal.SourceMVComparison := by
  intro e hZ θ
  have overX : curveUnionIso.hom ≫ (concreteCurveImmersion .union ≫ concreteVertexStructure .union) =
      curveToK := by
    rw [concreteSourceStructure .union]
    exact curveQuadIso.overX
  have hcomp_id : (iC ⁻¹ᵁ concreteVertexOpen .union).ι ≫ curveUnionIso.hom =
      𝟙 (iC ⁻¹ᵁ concreteVertexOpen .union).toScheme := by
    apply (cancel_mono (iC ⁻¹ᵁ concreteVertexOpen .union).ι).mp
    change ((iC ⁻¹ᵁ concreteVertexOpen .union).ι ≫ curveUnionIso.hom) ≫
        (concreteCurveCoverSystem.open_ ((1, 0) ⊔ (0, 1))).ι = _
    rw [Category.assoc, curveUnionIso_fac, Category.comp_id, Category.id_comp]
  exact pullback_left_inv_smul hcomp_id e overX hZ hCurve 4 curveMVSign
    (geometricOuterMVDiagram.sourceConnecting 3 (overlapThreeClass θ)) (curveOverlapClass θ)
    (pullback_sourceConnecting θ overX)

end QcrGysinBTSourceCompA

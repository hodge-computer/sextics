import Proposal.QcrGysinBTMVImageTheorem

/-!
# Mayer–Vietoris image comparison for monic overlap classes

Consolidates the cover-independence, local prism comparison, coherent quad
transport, and boundary assembly proving that the Mayer–Vietoris boundary
`δ_MV` sends `monicOverlapFractionClass u` (and in particular
`monicOverlapFractionClass (regularNumerator θ)`) to
`mvImageUnit • concreteMonicFractionClass θ` with `mvImageUnit = -1`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open TopologicalSpace
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBT QcrHypersurfaceResidue
open QcrGysinBTProductEval hiding alternatingTop alternatingTop_closed alternatingTop_eval
open QcrGysinBTGlobalEnlargeDet QcrGysinBTGlobalSupportEnlarge
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTMonicCover QcrGysinBTRegularNumerator QcrGysinBTNumeratorBridge
open QcrGysinBTMonicProjectiveTrace QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBTMonicProjectiveTraceFinal QcrGysinBTMonicProjectiveTraceComplete
open QcrGysinBTMVImage QcrGysinBTMVImageClose QcrGysinBTMVImageSeal
open QcrGysinBTMVImageEnd QcrGysinBTMVImageFinal QcrGysinBTMVImageComplete
open QcrGysinBTMVImageTheorem
open QcrTraceForm QcrGysinBTRegularNumeratorEnd

namespace QcrGysinBTMonicCover

export QcrGysinBTRegularNumerator (B)

end QcrGysinBTMonicCover

namespace QcrGysinBTMVImageDone

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_equiv H_dR_pullback
attribute [local irreducible] KChainMap.mapH pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] Sec.commRing Sec.algebra

section CoverComparison

variable {K : Type} [CommRing K] {X Y : Scheme}
variable [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {U V : X.Opens} {U' V' : Y.Opens}

/-- Mayer–Vietoris is natural under a compatible geometric cover comparison. -/
theorem H_dR_mayerVietoris_natural
    {Q : ExcisionCoverQuad U V} {R : ExcisionCoverQuad U' V'}
    (E : SupportExcisionCoverMap sX sY Q R)
    (hUV : U ⊔ V = ⊤) (hUV' : U' ⊔ V' = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hI' : Nonempty (FinAffineCover (U' ⊓ V').toScheme))
    (n : ℤ) (b : (cechDeRhamComplex ((U ⊓ V).ι ≫ sX) Q.CovUV).H n) :
    H_dR_pullback E.overX hY hX (n + 1)
      (H_dR_equiv sX hX Q.CovX (n + 1)
        (mayerVietorisConnecting (Q.toChainSquare sX)
          (Q.comparison_isQuasiIso sX hUV) n b)) =
      H_dR_equiv sY hY R.CovX (n + 1)
        (mayerVietorisConnecting (R.toChainSquare sY)
          (R.comparison_isQuasiIso sY hUV') n
          ((H_dR_equiv ((U' ⊓ V').ι ≫ sY) hI' R.CovUV n).symm
            (H_dR_pullback E.overUV hI' hI n
              (H_dR_equiv ((U ⊓ V).ι ≫ sX) hI Q.CovUV n b)))) := by
  rw [H_dR_pullback_eq_pullbackChainMap E.overX hY hX R.CovX Q.CovX E.rX E.hrX,
    H_dR_pullback_eq_pullbackChainMap E.overUV hI' hI R.CovUV Q.CovUV E.rUV E.hrUV]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  erw [LinearEquiv.symm_apply_apply]
  exact congrArg (H_dR_equiv sY hY R.CovX (n + 1))
    (mayerVietorisConnecting_natural E.chainMap
      (Q.comparison_isQuasiIso sX hUV) (R.comparison_isQuasiIso sY hUV') n b)

end CoverComparison

section CoverIndependence

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}

/-- A strictly compatible refinement of all four covers. -/
def quadRefinement (Q R : ExcisionCoverQuad U V)
    (rX : Fin R.CovX.m → Fin Q.CovX.m)
    (rU : Fin R.CovU.m → Fin Q.CovU.m)
    (rV : Fin R.CovV.m → Fin Q.CovV.m)
    (rI : Fin R.CovUV.m → Fin Q.CovUV.m)
    (hX : ∀ i, R.CovX.open_ i ≤ Q.CovX.open_ (rX i))
    (hU : ∀ i, R.CovU.open_ i ≤ Q.CovU.open_ (rU i))
    (hV : ∀ i, R.CovV.open_ i ≤ Q.CovV.open_ (rV i))
    (hI : ∀ i, R.CovUV.open_ i ≤ Q.CovUV.open_ (rI i))
    (cU : Q.ρX ∘ rU = rX ∘ R.ρX) (cV : Q.πV ∘ rV = rX ∘ R.πV)
    (cL : Q.πUV ∘ rI = rU ∘ R.πUV) (cR : Q.ρV ∘ rI = rV ∘ R.ρV) :
    SupportExcisionCoverMap s s Q R where
  jX := 𝟙 X
  jU := 𝟙 U.toScheme
  jV := 𝟙 V.toScheme
  jUV := 𝟙 (U ⊓ V).toScheme
  overX := Category.id_comp _
  overU := Category.id_comp _
  overV := Category.id_comp _
  overUV := Category.id_comp _
  squareU := by simp only [Category.id_comp, Category.comp_id]
  squareV := by simp only [Category.id_comp, Category.comp_id]
  squareLeft := by simp only [Category.id_comp, Category.comp_id]
  squareRight := by simp only [Category.id_comp, Category.comp_id]
  rX := rX
  rU := rU
  rV := rV
  rUV := rI
  hrX := hX
  hrU := hU
  hrV := hV
  hrUV := hI
  indicesU := cU
  indicesV := cV
  indicesLeft := cL
  indicesRight := cR

/-- The left projection from the common refinement is a map of cover squares. -/
def quadInterLeft (Q R : ExcisionCoverQuad U V) :
    SupportExcisionCoverMap s s Q (Q.inter R) :=
  quadRefinement s Q (Q.inter R)
    (Q.CovX.interCoverLeft R.CovX) (Q.CovU.interCoverLeft R.CovU)
    (Q.CovV.interCoverLeft R.CovV) (Q.CovUV.interCoverLeft R.CovUV)
    (Q.CovX.interCoverLeft_le R.CovX) (Q.CovU.interCoverLeft_le R.CovU)
    (Q.CovV.interCoverLeft_le R.CovV) (Q.CovUV.interCoverLeft_le R.CovUV)
    (funext fun i ↦ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      (Q.ρX (finProdFinEquiv.symm i).1, R.ρX (finProdFinEquiv.symm i).2))).symm)
    (funext fun i ↦ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      (Q.πV (finProdFinEquiv.symm i).1, R.πV (finProdFinEquiv.symm i).2))).symm)
    (funext fun i ↦ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      (Q.πUV (finProdFinEquiv.symm i).1, R.πUV (finProdFinEquiv.symm i).2))).symm)
    (funext fun i ↦ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      (Q.ρV (finProdFinEquiv.symm i).1, R.ρV (finProdFinEquiv.symm i).2))).symm)

/-- The right projection from the common refinement is a map of cover squares. -/
def quadInterRight (Q R : ExcisionCoverQuad U V) :
    SupportExcisionCoverMap s s R (Q.inter R) :=
  quadRefinement s R (Q.inter R)
    (Q.CovX.interCoverRight R.CovX) (Q.CovU.interCoverRight R.CovU)
    (Q.CovV.interCoverRight R.CovV) (Q.CovUV.interCoverRight R.CovUV)
    (Q.CovX.interCoverRight_le R.CovX) (Q.CovU.interCoverRight_le R.CovU)
    (Q.CovV.interCoverRight_le R.CovV) (Q.CovUV.interCoverRight_le R.CovUV)
    (funext fun i ↦ (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
      (Q.ρX (finProdFinEquiv.symm i).1, R.ρX (finProdFinEquiv.symm i).2))).symm)
    (funext fun i ↦ (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
      (Q.πV (finProdFinEquiv.symm i).1, R.πV (finProdFinEquiv.symm i).2))).symm)
    (funext fun i ↦ (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
      (Q.πUV (finProdFinEquiv.symm i).1, R.πUV (finProdFinEquiv.symm i).2))).symm)
    (funext fun i ↦ (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
      (Q.ρV (finProdFinEquiv.symm i).1, R.ρV (finProdFinEquiv.symm i).2))).symm)

/-- The Mayer–Vietoris boundary expressed in canonical de Rham groups. -/
def H_dR_mayerVietoris (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (Q : ExcisionCoverQuad U V) (n : ℤ) :
    H_dR ((U ⊓ V).ι ≫ s) hI n →ₗ[K] H_dR s hX (n + 1) :=
  (H_dR_equiv s hX Q.CovX (n + 1)).toLinearMap.comp
    ((mayerVietorisConnecting (Q.toChainSquare s)
      (Q.comparison_isQuasiIso s hUV) n).comp
      (H_dR_equiv ((U ⊓ V).ι ≫ s) hI Q.CovUV n).symm.toLinearMap)

/-- A common refinement identifies the canonical Mayer–Vietoris boundaries. -/
theorem H_dR_mayerVietoris_coverIndependent (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (Q R : ExcisionCoverQuad U V) (n : ℤ) :
    H_dR_mayerVietoris s hUV hX hI Q n =
      H_dR_mayerVietoris s hUV hX hI R n := by
  ext b
  have hl := H_dR_mayerVietoris_natural (quadInterLeft s Q R)
    hUV hUV hX hX hI hI n ((H_dR_equiv _ hI Q.CovUV n).symm b)
  have hr := H_dR_mayerVietoris_natural (quadInterRight s Q R)
    hUV hUV hX hX hI hI n ((H_dR_equiv _ hI R.CovUV n).symm b)
  simp only [quadInterLeft, quadInterRight, quadRefinement,
    H_dR_pullback_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply] at hl hr
  exact hl.trans hr.symm

end CoverIndependence

section OverlapGeometry

theorem monicIntersection_chart (k : Fin 4) (a : Fin 2) :
    monicQuad.CovUV.open_ (finProdFinEquiv (k, a)) =
      monicIntersectionOpen.ι ⁻¹ᵁ
        (monicComplementFourCover.toAmbient k ⊓ projectiveProjectionCover.toAmbient a) := by
  change monicIntersectionOpen.ι ⁻¹ᵁ
    (monicComplementFourCover.toAmbient (finProdFinEquiv.symm (finProdFinEquiv (k, a))).1 ⊓
      projectiveProjectionCover.toAmbient (finProdFinEquiv.symm (finProdFinEquiv (k, a))).2) = _
  rw [Equiv.symm_apply_apply]

/-- The first suspension uses the actual two projection opens. -/
theorem firstOpen_eq_projection (a : Fin 2) :
    firstOpen a = monicIntersectionOpen.ι ⁻¹ᵁ
      (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a) := by
  apply Opens.ext
  ext x
  change (x ∈ ⨆ k : Fin 4, monicQuad.CovUV.open_ (finProdFinEquiv (k, a))) ↔
    x.val ∈ projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a
  simp_rw [monicIntersection_chart]
  rw [Opens.mem_iSup]
  change (∃ k : Fin 4, x.val ∈ monicComplementFourCover.toAmbient k ⊓
    projectiveProjectionCover.toAmbient a) ↔ _
  simp_rw [monicFour_toAmbient, projectionTwo_toAmbient, originalSixOpen_first,
    originalSixOpen_monic]
  constructor
  · rintro ⟨k, hk, ha⟩
    exact ha
  · intro ha
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp x.property.1
    exact ⟨k, hk, ha⟩

theorem monicOverlap_le_projectionNeighbourhood :
    monicOverlapOpen ≤ projectiveProjectionNeighbourhood :=
  inf_le_left.trans (le_iSup (fun a : Fin 2 ↦
    projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a) 0)

theorem firstOverlap_range :
    (((firstOpen 0) ⊓ (firstOpen 1)).ι ≫ monicIntersectionOpen.ι).opensRange =
      (monicOverlapComplement.ι ≫ monicOverlapOpen.ι).opensRange := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    firstOpen_eq_projection, firstOpen_eq_projection, ← Scheme.Hom.preimage_inf]
  change monicIntersectionOpen.ι ''ᵁ (monicIntersectionOpen.ι ⁻¹ᵁ monicOverlapOpen) =
    monicOverlapOpen.ι ''ᵁ (monicOverlapOpen.ι ⁻¹ᵁ monicComplementUnion)
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  change (monicComplementUnion ⊓ projectiveProjectionNeighbourhood) ⊓ monicOverlapOpen = _
  rw [inf_assoc, inf_eq_right.mpr monicOverlap_le_projectionNeighbourhood, inf_comm]

/-- The first suspension overlap and the denominator complement are the same
open subscheme of the ambient scheme. -/
def firstOverlapComplementIso :
    ((firstOpen 0) ⊓ (firstOpen 1)).toScheme ≅ monicOverlapComplement.toScheme :=
  IsOpenImmersion.isoOfRangeEq
    (((firstOpen 0) ⊓ (firstOpen 1)).ι ≫ monicIntersectionOpen.ι)
    (monicOverlapComplement.ι ≫ monicOverlapOpen.ι)
    (congrArg (fun U : ambientP5L.Opens ↦ (U : Set ambientP5L)) firstOverlap_range)

theorem firstOverlapComplementIso_fac :
    firstOverlapComplementIso.hom ≫ monicOverlapComplement.ι ≫ monicOverlapOpen.ι =
      (((firstOpen 0) ⊓ (firstOpen 1)).ι ≫ monicIntersectionOpen.ι) := by
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

end OverlapGeometry

section LocalPrismPullback

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {g : X ⟶ Y} (hg : g ≫ sY = sX)

/-- Evaluate a family cochain on a fixed open after pullback. -/
def pulledValue {a p q : ℕ} (A : Fin a → Y.Opens) (U : X.Opens)
    (c : cechObj sY A p q) (β : Fin (q + 1) → Fin a) : deRhamSec sX U p := by
  classical
  exact if h : U ≤ g ⁻¹ᵁ opensInter A β then
    deRhamMap (secPullback hg h) p (c β) else 0

theorem pulledValue_of_le {a p q : ℕ} (A : Fin a → Y.Opens)
    {U : X.Opens} {T : Y.Opens} (hU : U ≤ g ⁻¹ᵁ T)
    (c : cechObj sY A p q) (β : Fin (q + 1) → Fin a)
    (hT : T ≤ opensInter A β) :
    deRhamMap (secPullback hg hU) p (familyValue sY A T c β) =
      pulledValue hg A U c β := by
  simp only [familyValue, dite_eq_left hT, pulledValue,
    dite_eq_left (hU.trans (g.preimage_mono hT))]
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ p (c β))
  ext x
  change (Y.presheaf.map _ ≫ g.appLE _ _ _).hom x = (g.appLE _ _ _).hom x
  rw [Scheme.Hom.map_appLE]

theorem familyH_pullback_value {a b p q : ℕ}
    (A : Fin a → Y.Opens) (D : Fin b → Y.Opens)
    (r t : Fin b → Fin a) (hr : ∀ i, D i ≤ A (r i)) (ht : ∀ i, D i ≤ A (t i))
    {U : X.Opens} (α : Fin (q + 1) → Fin b) (hU : U ≤ g ⁻¹ᵁ opensInter D α)
    (c : cechObj sY A p (q + 1)) :
    deRhamMap (secPullback hg hU) p (familyH sY A D r t c α) =
      simplexH (pulledValue hg A U c) (r ∘ α) (t ∘ α) id := by
  simp only [familyH, simplexH, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg ((-1 : ℤ) ^ j.val • ·)
    (pulledValue_of_le hg A hU c (prismIndex r t α j)
      (prism_inter_le A D r t hr ht α j))

end LocalPrismPullback

section ComposedLocalPullback

variable {K : Type} [CommRing K] {X Y Z : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} {g : Y ⟶ Z}
variable (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)

theorem pulledValue_familyPullback {a b p q : ℕ}
    (A : Fin a → Z.Opens) (D : Fin b → Y.Opens)
    (ρ : Fin b → Fin a) (hρ : ∀ i, D i ≤ g ⁻¹ᵁ A (ρ i))
    {U : X.Opens} (β : Fin (q + 1) → Fin b) (hU : U ≤ f ⁻¹ᵁ opensInter D β)
    (c : cechObj sZ A p q) :
    pulledValue hf D U (familyCechPullback hg A D ρ hρ p q c) β =
      pulledValue (g := f ≫ g) (by rw [Category.assoc, hg, hf]) A U c (ρ ∘ β) := by
  have hI : U ≤ (f ≫ g) ⁻¹ᵁ opensInter A (ρ ∘ β) := by
    intro x hx
    exact (mem_opensInter A (ρ ∘ β) ((f ≫ g) x)).mpr fun i ↦
      hρ (β i) ((mem_opensInter D β (f x)).mp (hU hx) i)
  simp only [pulledValue, dite_eq_left hU, dite_eq_left hI]
  change deRhamMap _ p (deRhamMap _ p (c (ρ ∘ β))) = _
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ p (c (ρ ∘ β)))
  ext x
  change (g.appLE _ _ _ ≫ f.appLE _ _ _).hom x = ((f ≫ g).appLE _ _ _).hom x
  rw [Scheme.Hom.appLE_comp_appLE]

end ComposedLocalPullback

section ConcreteLocalPrisms

abbrev firstOverlapScheme := ((firstOpen 0) ⊓ (firstOpen 1)).toScheme
abbrev firstOverlapStructure := ((firstOpen 0) ⊓ (firstOpen 1)).ι ≫ firstStructure
abbrev firstOverlapAmbient : firstOverlapScheme ⟶ ambientP5L :=
  ((firstOpen 0) ⊓ (firstOpen 1)).ι ≫ monicIntersectionOpen.ι

theorem monicIntermediate_local_value (u : B) (U : firstOverlapScheme.Opens)
    (β : Fin 5 → Fin 8)
    (hU : U ≤ ((firstOpen 0) ⊓ (firstOpen 1)).ι ⁻¹ᵁ
      opensInter monicQuad.CovUV.open_ β) :
    pulledValue (g := ((firstOpen 0) ⊓ (firstOpen 1)).ι) rfl
      monicQuad.CovUV.open_ U (monicIntermediateOn u).val β =
      simplexH (pulledValue (g := firstOverlapAmbient)
        (Category.assoc _ _ _) originalSixOpen U (originalSixClosed u).val)
        monicIFirst monicISecond β := by
  have hA : ∀ i : Fin 8, monicQuad.CovUV.open_ i ≤ monicIntersectionOpen.ι ⁻¹ᵁ
      monicQuad.CovUV.toAmbient i := fun _ x hx ↦ ⟨x, hx, rfl⟩
  have hI : U ≤ firstOverlapAmbient ⁻¹ᵁ opensInter monicQuad.CovUV.toAmbient β := by
    intro x hx
    exact (mem_opensInter monicQuad.CovUV.toAmbient β (firstOverlapAmbient x)).mpr
      fun i ↦ hA (β i) ((mem_opensInter monicQuad.CovUV.open_ β _).mp (hU hx) i)
  change pulledValue (g := ((firstOpen 0) ⊓ (firstOpen 1)).ι) rfl
    monicQuad.CovUV.open_ U
    (familyCechPullback (g := monicIntersectionOpen.ι) rfl monicQuad.CovUV.toAmbient
      monicQuad.CovUV.open_ id hA 7 4 (monicIntermediate u)) β = _
  erw [pulledValue_familyPullback rfl rfl _ _ id hA β hU]
  change pulledValue (g := firstOverlapAmbient) (Category.assoc _ _ _)
    monicQuad.CovUV.toAmbient U (monicIntermediate u) β = _
  simp only [pulledValue, dite_eq_left hI]
  exact familyH_pullback_value (g := firstOverlapAmbient) (Category.assoc _ _ _)
    originalSixOpen monicQuad.CovUV.toAmbient monicIFirst monicISecond
    monicIFirst_le monicISecond_le β hI (originalSixClosed u).val

theorem monicFirstOverlapOn_value (u : B) (α : Fin 4 → Fin firstQuad.CovUV.m) :
    (monicFirstOverlapOn u).val α =
      pulledValue (g := firstOverlapAmbient) (Category.assoc _ _ _) originalSixOpen
        (firstQuad.CovUV.inter α) (originalSixClosed u).val
        ![Fin.natAdd 2 (firstIPair (α 0)).1, Fin.natAdd 2 (firstIPair (α 1)).1,
          Fin.natAdd 2 (firstIPair (α 2)).1, Fin.natAdd 2 (firstIPair (α 3)).1, 0, 1] := by
  let U := firstQuad.CovUV.inter α
  let F := pulledValue (g := firstOverlapAmbient) (Category.assoc _ _ _)
    originalSixOpen U (originalSixClosed u).val
  have hU : U ≤ ((firstOpen 0) ⊓ (firstOpen 1)).ι ⁻¹ᵁ
      opensInter firstQuad.CovUV.toAmbient α := by
    intro x hx
    exact (mem_opensInter firstQuad.CovUV.toAmbient α _).mpr fun i ↦
      ⟨x, (mem_opensInter firstQuad.CovUV.open_ α x).mp hx i, rfl⟩
  have hF (β : Fin 6 → Fin 6) (hβ : ¬Function.Injective β) : F β = 0 := by
    dsimp only [F, pulledValue]
    split_ifs
    · erw [originalSixClosed_noninjective u β hβ]
      exact (deRhamMap _ 7).map_zero
    · rfl
  change deRhamMap (secPullback (f := ((firstOpen 0) ⊓ (firstOpen 1)).ι)
    (sY := firstStructure) rfl hU) 7
    (monicFirstOverlap u α) = _
  calc
    _ = simplexH
        (pulledValue (g := ((firstOpen 0) ⊓ (firstOpen 1)).ι) rfl
          monicQuad.CovUV.open_ U (monicIntermediateOn u).val)
        (firstIFirst ∘ α) (firstISecond ∘ α) id :=
      familyH_pullback_value rfl monicQuad.CovUV.open_ firstQuad.CovUV.toAmbient
        firstIFirst firstISecond firstIFirst_le firstISecond_le α hU (monicIntermediateOn u).val
    _ = simplexH (simplexH F monicIFirst monicISecond)
        (firstIFirst ∘ α) (firstISecond ∘ α) id := by
      unfold simplexH
      refine Finset.sum_congr rfl fun j _ ↦ congrArg ((-1 : ℤ) ^ j.val • ·) ?_
      exact monicIntermediate_local_value u U (prismIndex firstIFirst firstISecond α j)
        (hU.trans (((firstOpen 0) ⊓ (firstOpen 1)).ι.preimage_mono
          (prism_inter_le monicQuad.CovUV.open_ firstQuad.CovUV.toAmbient
            firstIFirst firstISecond firstIFirst_le firstISecond_le α j)))
    _ = _ := doublePrism_fraction F hF (fun i ↦ (firstIPair (α i)).1)
      (fun i ↦ (firstIPair (α i)).2)

end ConcreteLocalPrisms

section PrincipalOverlapGeometry

abbrev overlapMonics := mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom
abbrev overlapPrincipalOpen := basicOpenSup (monicOverlapOpen.ι ≫ sAmbientP5L) overlapMonics
abbrev overlapPrincipalCover := basicOpenCover (monicOverlapOpen.ι ≫ sAmbientP5L)
  monicOverlap_top_isAffine overlapMonics

theorem firstOverlap_principal_range :
    firstOverlapAmbient.opensRange = (overlapPrincipalOpen.ι ≫ monicOverlapOpen.ι).opensRange := by
  rw [firstOverlap_range, Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
  exact congrArg (fun U ↦ monicOverlapOpen.ι ''ᵁ U) basicOpenSup_mappedOverlapMonics.symm

def firstOverlapPrincipalIso : firstOverlapScheme ≅ overlapPrincipalOpen.toScheme :=
  IsOpenImmersion.isoOfRangeEq firstOverlapAmbient
    (overlapPrincipalOpen.ι ≫ monicOverlapOpen.ι)
    (congrArg (fun U : ambientP5L.Opens ↦ (U : Set ambientP5L)) firstOverlap_principal_range)

theorem firstOverlapPrincipalIso_fac :
    firstOverlapPrincipalIso.hom ≫ overlapPrincipalOpen.ι ≫ monicOverlapOpen.ι =
      firstOverlapAmbient := by
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

def firstOverlapToOverlap : firstOverlapScheme ⟶ monicOverlapOpen.toScheme :=
  firstOverlapPrincipalIso.hom ≫ overlapPrincipalOpen.ι

theorem firstOverlapToOverlap_fac :
    firstOverlapToOverlap ≫ monicOverlapOpen.ι = firstOverlapAmbient := by
  rw [firstOverlapToOverlap, Category.assoc, firstOverlapPrincipalIso_fac]

theorem firstOverlapToOverlap_structure :
    firstOverlapToOverlap ≫ monicOverlapOpen.ι ≫ sAmbientP5L = firstOverlapStructure := by
  rw [← Category.assoc, firstOverlapToOverlap_fac, Category.assoc]

theorem firstOverlap_refines_principal (i : Fin firstQuad.CovUV.m) :
    firstQuad.CovUV.open_ i ≤ firstOverlapPrincipalIso.hom ⁻¹ᵁ
      overlapPrincipalCover.open_ (firstIPair i).1 := by
  change firstQuad.CovUV.open_ i ≤ firstOverlapPrincipalIso.hom ⁻¹ᵁ
    (overlapPrincipalOpen.ι ⁻¹ᵁ basicOpenFam (monicOverlapOpen.ι ≫ sAmbientP5L)
      overlapMonics (firstIPair i).1)
  rw [← Scheme.Hom.comp_preimage]
  change firstQuad.CovUV.open_ i ≤ firstOverlapToOverlap ⁻¹ᵁ
    monicOverlapOpen.toScheme.basicOpen
      (secToΓ (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ (overlapMonics (firstIPair i).1))
  rw [overlapRingHom_monic_basicOpen, ← Scheme.Hom.comp_preimage,
    firstOverlapToOverlap_fac]
  intro x hx
  have hh := firstIFirst_le i (show ((firstOpen 0) ⊓ (firstOpen 1)).ι x ∈
    firstQuad.CovUV.toAmbient i from ⟨x, hx, rfl⟩)
  change ((firstOpen 0) ⊓ (firstOpen 1)).ι x ∈
    monicQuad.CovUV.open_ (finProdFinEquiv ((firstIPair i).1, (0 : Fin 2))) at hh
  rw [monicIntersection_chart, monicFour_toAmbient, originalSixOpen_monic] at hh
  exact hh.1

end PrincipalOverlapGeometry

section OverlapOrientation

/-- Move the two projection indices past the four monic indices. -/
def overlapOrder : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 1 3 * Equiv.swap 3 5

theorem overlapOrder_apply : ⇑overlapOrder = ![2, 3, 4, 5, 0, 1] := by decide

theorem overlapOrder_sign : (Equiv.Perm.sign overlapOrder : ℤ) = 1 := by
  norm_num [overlapOrder, map_mul, Equiv.Perm.sign_swap]

end OverlapOrientation

section OverlapChartComparison

abbrev firstOverlapForward : firstOverlapScheme ⟶ ambientP5L :=
  firstOverlapAmbient ≫ productForwardChange

theorem firstOverlapForward_structure :
    firstOverlapForward ≫ sAmbientP5L = firstOverlapStructure := by
  rw [Category.assoc, productForwardChange_comp_structure, Category.assoc]

theorem firstOverlap_chart_square :
    firstOverlapToOverlap ≫ overlapChartMorphism = firstOverlapForward := by
  rw [overlapChartMorphism, ← Category.assoc, firstOverlapToOverlap_fac]

theorem overlapChart_zero : (⊤ : monicOverlapOpen.toScheme.Opens) ≤
    overlapChartMorphism ⁻¹ᵁ projectiveProductCover.open_ (0 : Fin 6) := by
  rw [overlapChartMorphism, Scheme.Hom.comp_preimage]
  erw [productForwardChange_preimage_first (0 : Fin 2)]
  intro x _
  exact x.property.1

theorem firstOverlapForward_zero (U : firstOverlapScheme.Opens) :
    U ≤ firstOverlapForward ⁻¹ᵁ projectiveProductCover.open_ (0 : Fin 6) := by
  rw [← firstOverlap_chart_square, Scheme.Hom.comp_preimage]
  exact (le_preimage_top firstOverlapToOverlap U).trans
    (firstOverlapToOverlap.preimage_mono overlapChart_zero)

private theorem appLE_hom_eq {X Y : Scheme} {f g : X ⟶ Y} (h : f = g)
    (A : Y.Opens) (B : X.Opens) (hf : B ≤ f ⁻¹ᵁ A) (hg : B ≤ g ⁻¹ᵁ A) :
    f.appLE A B hf = g.appLE A B hg := by
  cases h
  rfl

theorem firstOverlap_chartPolynomial (U : firstOverlapScheme.Opens) :
    (secPullback firstOverlapForward_structure (firstOverlapForward_zero U)).comp
        (productChartPolynomialEquiv 0).toAlgHom =
      (secPullback firstOverlapToOverlap_structure (le_preimage_top firstOverlapToOverlap U)).comp
        overlapChartPolynomial := by
  unfold overlapChartPolynomial
  erw [← AlgHom.comp_assoc]
  refine congrArg (fun (φ : Sec sAmbientP5L (projectiveProductCover.open_ (0 : Fin 6))
    →ₐ[GenericField] Sec firstOverlapStructure U) ↦
      φ.comp (productChartPolynomialEquiv 0).toAlgHom) ?_
  ext x
  change (firstOverlapForward.appLE _ _ _).hom x =
    (overlapChartMorphism.appLE _ _ _ ≫ firstOverlapToOverlap.appLE _ _ _).hom x
  rw [Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun (φ : Γ(ambientP5L, projectiveProductCover.open_ (0 : Fin 6)) ⟶
      Γ(firstOverlapScheme, U)) ↦ φ.hom x)
    (appLE_hom_eq firstOverlap_chart_square.symm _ U _ _)

end OverlapChartComparison

section StageDenominator

abbrev stageZeroCover := productStageCover monicHomogPoly concreteMonicData 0
abbrev stageZeroOpen := stageZeroCover.inter (id : Fin 6 → Fin 6)
abbrev stageZeroPolynomial := productChartPolynomialOn 0 stageZeroOpen
  (productStageIntersection_le_zero monicHomogPoly concreteMonicData 0)

theorem stageZero_generator_isUnit (i : Fin 6) :
    IsUnit (stageZeroPolynomial
      (dehomogPoly PfaffianField 5 0 (stageGenerators monicHomogPoly 0 i))) := by
  exact QcrGysinBTMonicProjectiveTraceEnd.productChartPolynomialOn_isUnit 0 stageZeroOpen
    (productStageIntersection_le_zero monicHomogPoly concreteMonicData 0)
    (stageGenerators monicHomogPoly 0 i) (stageDegrees monicHomogPoly concreteMonicData 0 i)
    (stageGenerators_homogeneous monicHomogPoly concreteMonicData 0 i)
    (opensInter_le stageZeroCover.open_ id i)

theorem stageZero_denominator_isUnit (a b : ℕ) :
    IsUnit (stageZeroPolynomial
      (dehomogPoly PfaffianField 5 0 (stageDenominator monicHomogPoly concreteMonicData 0 a b))) := by
  have hx : IsUnit (stageZeroPolynomial (dehomogPoly PfaffianField 5 0 (MvPolynomial.X 0))) :=
    stageZero_generator_isUnit 0
  have hz : IsUnit (stageZeroPolynomial (dehomogPoly PfaffianField 5 0 (MvPolynomial.X 1))) :=
    stageZero_generator_isUnit 1
  have hm (k : Fin 4) : IsUnit (stageZeroPolynomial
      (dehomogPoly PfaffianField 5 0 (monicHomogPoly k))) := by
    have hk := stageZero_generator_isUnit (Fin.natAdd 2 k)
    simpa only [stageGenerators, QcrGysinBTGenFracTransform.sixTuple,
      Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr,
      Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
      using hk
  simp only [stageDenominator, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte,
    map_mul, map_pow, map_prod]
  exact ((hx.pow a).mul (hz.pow b)).mul (IsUnit.prod_iff.mpr fun k _ ↦ hm k)

end StageDenominator

section FractionFormNaturality

variable {A C : Type} [CommRing A] [CommRing C]
variable [Algebra GenericField A] [Algebra GenericField C]

def chartSevenVolume (φ : MvPolynomial (Fin 5) PfaffianField →ₐ[GenericField] A)
    (β : deRhamModule GenericField PfaffianField 2) : deRhamModule GenericField A 7 :=
  deRhamWedge GenericField A 2 5
    (deRhamMap (φ.comp { toRingHom := MvPolynomial.C, commutes' := fun _ ↦ rfl }) 2 β)
    (exteriorPower.ιMulti A 5 (fun i ↦ KaehlerDifferential.D GenericField A (φ (MvPolynomial.X i))))

theorem chartSevenVolume_map
    (φ : MvPolynomial (Fin 5) PfaffianField →ₐ[GenericField] A) (ρ : A →ₐ[GenericField] C)
    (β : deRhamModule GenericField PfaffianField 2) :
    deRhamMap ρ 7 (chartSevenVolume φ β) = chartSevenVolume (ρ.comp φ) β := by
  unfold chartSevenVolume
  erw [deRhamMap_wedge ρ 2 5]
  apply congrArg₂ (fun α ω ↦ deRhamWedge GenericField C 2 5 α ω)
  · rw [← deRhamMap_comp_apply, AlgHom.comp_assoc]
  · rw [deRhamMap_ιMulti]
    congr 1
    funext i
    exact kaehlerMap_D _ _

theorem polynomialFraction_map
    (φ : MvPolynomial (Fin 5) PfaffianField →ₐ[GenericField] A) (ρ : A →ₐ[GenericField] C)
    (P F : MvPolynomial (Fin 5) PfaffianField) (hF : IsUnit (φ F))
    (β : deRhamModule GenericField PfaffianField 2) :
    deRhamMap ρ 7 ((φ P * Ring.inverse (φ F)) • chartSevenVolume φ β) =
      ((ρ.comp φ) P * Ring.inverse ((ρ.comp φ) F)) • chartSevenVolume (ρ.comp φ) β := by
  rw [deRhamMap_smul, map_mul, hF.map_ringInverse ρ, chartSevenVolume_map]
  rfl

end FractionFormNaturality

section StageOverlapFraction

private theorem secPullback_res {K : Type} [CommRing K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) {A D : Y.Opens} {U : X.Opens}
    (hAD : A ≤ D) (hU : U ≤ f ⁻¹ᵁ A) :
    (secPullback hf hU).comp (secRes sY hAD) =
      secPullback hf (hU.trans (f.preimage_mono hAD)) := by
  ext x
  change (Y.presheaf.map _ ≫ f.appLE _ _ _).hom x = (f.appLE _ _ _).hom x
  rw [Scheme.Hom.map_appLE]

theorem stageZero_polynomial_pullback (U : firstOverlapScheme.Opens)
    (hU : U ≤ firstOverlapForward ⁻¹ᵁ stageZeroOpen) :
    (secPullback firstOverlapForward_structure hU).comp stageZeroPolynomial =
      (secPullback firstOverlapToOverlap_structure (le_preimage_top firstOverlapToOverlap U)).comp
        overlapChartPolynomial := by
  change (secPullback firstOverlapForward_structure hU).comp
    ((secRes sAmbientP5L (productStageIntersection_le_zero monicHomogPoly concreteMonicData 0)).comp
      (productChartPolynomialEquiv 0).toAlgHom) = _
  erw [← AlgHom.comp_assoc, secPullback_res]
  exact firstOverlap_chartPolynomial U

def overlapLocalFraction (u : B) (U : firstOverlapScheme.Opens) :
    deRhamSec firstOverlapStructure U 7 :=
  let φ := secPullback firstOverlapToOverlap_structure (le_preimage_top firstOverlapToOverlap U)
  (φ (overlapRingHom (regularNormalForm u)) * ∏ k, Ring.inverse (φ (overlapMonics k))) •
    deRhamMap φ 7 overlapBaseVolume

theorem stageZero_form_pullback (u : B) (U : firstOverlapScheme.Opens)
    (hU : U ≤ firstOverlapForward ⁻¹ᵁ stageZeroOpen) :
    let h := boundedNumeratorOfB u
    let b := coordinatePole h
    deRhamMap (secPullback firstOverlapForward_structure hU) 7
      (stageTopForm monicHomogPoly concreteMonicData 0 b b (homogeneousNumerator h b b)
        canonicalPfaffianTwoForm) = overlapLocalFraction u U := by
  dsimp only
  simp only [stageTopForm, productChartFractionOn, Fin.val_zero, pow_zero, one_zsmul]
  change deRhamMap (secPullback firstOverlapForward_structure hU) 7
    ((stageZeroPolynomial (dehomogPoly PfaffianField 5 0
        (homogeneousNumerator (boundedNumeratorOfB u) (coordinatePole (boundedNumeratorOfB u))
          (coordinatePole (boundedNumeratorOfB u)))) *
      Ring.inverse (stageZeroPolynomial (dehomogPoly PfaffianField 5 0
        (stageDenominator monicHomogPoly concreteMonicData 0
          (coordinatePole (boundedNumeratorOfB u)) (coordinatePole (boundedNumeratorOfB u)))))) •
      chartSevenVolume stageZeroPolynomial canonicalPfaffianTwoForm) = _
  erw [polynomialFraction_map _ _ _ _ (stageZero_denominator_isUnit _ _),
    stageZero_polynomial_pullback U hU]
  let φ := secPullback firstOverlapToOverlap_structure (le_preimage_top firstOverlapToOverlap U)
  exact congrArg₂ (fun (a : Sec firstOverlapStructure U) (ω : deRhamSec firstOverlapStructure U 7) ↦ a • ω)
    (overlap_stage_fraction_coefficient u φ.toRingHom)
    (chartSevenVolume_map overlapChartPolynomial φ canonicalPfaffianTwoForm).symm

end StageOverlapFraction

section OrderedLocalFraction

theorem originalSix_inter_preimage {q : ℕ} (γ : Fin (q + 1) → Fin 6) :
    opensInter originalSixOpen γ = productForwardChange ⁻¹ᵁ opensInter stageZeroCover.open_ γ := by
  apply Opens.ext
  ext x
  change (x ∈ opensInter originalSixOpen γ) ↔
    productForwardChange x ∈ opensInter stageZeroCover.open_ γ
  erw [mem_opensInter, mem_opensInter]
  rfl

theorem stageAlt_eval_perm (u : B) (τ : Equiv.Perm (Fin 6)) :
    (stageAlt u).val τ = (Equiv.Perm.sign τ : ℤ) •
      deRhamSecRes sAmbientP5L (le_of_eq (opensInter_comp_perm stageZeroCover.open_ id τ)) 7
        (stageTopForm monicHomogPoly concreteMonicData 0
          (coordinatePole (boundedNumeratorOfB u)) (coordinatePole (boundedNumeratorOfB u))
          (homogeneousNumerator (boundedNumeratorOfB u) (coordinatePole (boundedNumeratorOfB u))
            (coordinatePole (boundedNumeratorOfB u))) canonicalPfaffianTwoForm) := by
  exact ((stageAlt u).property.2 id τ).trans (congrArg
    (fun ω ↦ (Equiv.Perm.sign τ : ℤ) • deRhamSecRes sAmbientP5L
      (le_of_eq (opensInter_comp_perm stageZeroCover.open_ id τ)) 7 ω)
    (alternatingTop_eval sAmbientP5L 7 stageZeroCover.open_ id _ Function.injective_id))

end OrderedLocalFraction

section MonicPermutation

def monicPermutation (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) :=
  (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).permCongr
    (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin 2)) σ)

theorem monicPermutation_monic (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    monicPermutation σ (Fin.natAdd 2 k) = Fin.natAdd 2 (σ k) := by
  let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv
  change e (Sum.map id (⇑σ) (e.symm (e (Sum.inr k)))) = e (Sum.inr (σ k))
  rw [e.symm_apply_apply]
  rfl

theorem monicPermutation_projection (σ : Equiv.Perm (Fin 4)) (a : Fin 2) :
    monicPermutation σ (Fin.castAdd 4 a) = Fin.castAdd 4 a := by
  let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv
  change e (Sum.map id (⇑σ) (e.symm (e (Sum.inl a)))) = e (Sum.inl a)
  rw [e.symm_apply_apply]
  rfl

def overlapPermutation (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) :=
  monicPermutation σ * overlapOrder

theorem overlapPermutation_tuple (σ : Equiv.Perm (Fin 4)) :
    ⇑(overlapPermutation σ) =
      ![Fin.natAdd 2 (σ 0), Fin.natAdd 2 (σ 1), Fin.natAdd 2 (σ 2), Fin.natAdd 2 (σ 3), 0, 1] := by
  funext i
  fin_cases i
  · exact monicPermutation_monic σ 0
  · exact monicPermutation_monic σ 1
  · exact monicPermutation_monic σ 2
  · exact monicPermutation_monic σ 3
  · exact monicPermutation_projection σ 0
  · exact monicPermutation_projection σ 1

theorem overlapPermutation_sign (σ : Equiv.Perm (Fin 4)) :
    (Equiv.Perm.sign (overlapPermutation σ) : ℤ) = (Equiv.Perm.sign σ : ℤ) := by
  have h : Equiv.Perm.sign (monicPermutation σ) = Equiv.Perm.sign σ := by
    simp [monicPermutation, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  rw [overlapPermutation, map_mul, Units.val_mul, h, overlapOrder_sign, mul_one]

end MonicPermutation

section FirstPowerTuples

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {g : X ⟶ Y} (hg : g ≫ sY = sX)
variable (f : Fin 4 → Sec sY ⊤) (C : FinAffineCover X)
variable (ρ : Fin C.m → Fin 4) (hρ : ∀ i, C.open_ i ≤ g ⁻¹ᵁ basicOpenFam sY f (ρ i))

theorem firstPower_pullback_noninjective (ω : deRhamSec sY ⊤ 7)
    (α : Fin 4 → Fin C.m) (hα : ¬Function.Injective (ρ ∘ α)) :
    familyCechPullback hg (basicOpenFam sY f) C.open_ ρ hρ 7 3
      (firstPowerCechCochain sY f ω) α = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hα
  have hd : ((1 : Matrix (Fin 4) (Fin 4) (Sec sY ⊤)).submatrix (ρ ∘ α) id).det = 0 :=
    Matrix.det_zero_of_row_eq hne (by
      ext k
      exact congrArg (fun a ↦ (1 : Matrix (Fin 4) (Fin 4) (Sec sY ⊤)) a k) hij)
  rw [firstPowerCech_pullback_apply hg f C ρ hρ ω α, hd]
  dsimp only
  rw [map_zero, zero_mul, zero_smul]

theorem firstPower_pullback_permutation (ω : deRhamSec sY ⊤ 7)
    (α : Fin 4 → Fin C.m) (σ : Equiv.Perm (Fin 4)) (hα : ρ ∘ α = σ) :
    let φ := secPullback hg (le_preimage_top g (C.inter α))
    familyCechPullback hg (basicOpenFam sY f) C.open_ ρ hρ 7 3
      (firstPowerCechCochain sY f ω) α =
      (Equiv.Perm.sign σ : ℤ) •
        ((∏ k, Ring.inverse (φ (f k))) • deRhamMap φ 7 ω) := by
  dsimp only
  have hd : ((1 : Matrix (Fin 4) (Fin 4) (Sec sY ⊤)).submatrix σ id).det =
      ((Equiv.Perm.sign σ : ℤ) : Sec sY ⊤) := by
    simpa only [Matrix.det_one, mul_one] using
      Matrix.det_permute σ (1 : Matrix (Fin 4) (Fin 4) (Sec sY ⊤))
  rw [firstPowerCech_pullback_apply hg f C ρ hρ ω α, hα, hd]
  dsimp only
  have hα' (i : Fin 4) : ρ (α i) = σ i := congrFun hα i
  simp_rw [hα']
  rw [map_intCast]
  let φ := secPullback hg (le_preimage_top g (C.inter α))
  rw [Equiv.prod_comp σ (fun k ↦ Ring.inverse (φ (f k))), mul_smul, Int.cast_smul_eq_zsmul]

end FirstPowerTuples

section LocalFractionNaturality

theorem secPullback_comp {K : Type} [CommRing K] {X Y Z : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) {A : Z.Opens} {D : Y.Opens} {U : X.Opens}
    (hD : D ≤ g ⁻¹ᵁ A) (hU : U ≤ f ⁻¹ᵁ D) :
    (secPullback hf hU).comp (secPullback hg hD) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (fun x hx ↦ hD (hU hx)) := by
  ext x
  change (g.appLE _ _ _ ≫ f.appLE _ _ _).hom x = ((f ≫ g).appLE _ _ _).hom x
  rw [Scheme.Hom.appLE_comp_appLE]

theorem originalSix_local_perm (u : B) (U : firstOverlapScheme.Opens)
    (τ : Equiv.Perm (Fin 6)) (hU : U ≤ firstOverlapForward ⁻¹ᵁ stageZeroOpen) :
    pulledValue (g := firstOverlapAmbient) (Category.assoc _ _ _) originalSixOpen U
        (originalSixClosed u).val τ =
      (Equiv.Perm.sign τ : ℤ) • overlapLocalFraction u U := by
  have hOriginal : U ≤ firstOverlapAmbient ⁻¹ᵁ opensInter originalSixOpen τ := by
    rw [originalSix_inter_preimage τ, ← Scheme.Hom.comp_preimage]
    exact hU.trans (firstOverlapForward.preimage_mono
      (opensInter_comp_perm stageZeroCover.open_ id τ).symm.le)
  let ρ := secPullback (f := firstOverlapAmbient) (sY := sAmbientP5L)
    (Category.assoc _ _ _) hOriginal
  let ψ := secPullback productForwardChange_comp_structure (originalSix_inter_preimage τ).le
  let r := secRes sAmbientP5L (opensInter_comp_perm stageZeroCover.open_ id τ).le
  have hcomp : (ρ.comp ψ).comp r = secPullback firstOverlapForward_structure hU := by
    refine (AlgHom.comp_assoc ρ ψ r).trans ?_
    refine (congrArg (fun q ↦ ρ.comp q) (secPullback_res productForwardChange_comp_structure
      (opensInter_comp_perm stageZeroCover.open_ id τ).le (originalSix_inter_preimage τ).le)).trans ?_
    exact secPullback_comp (f := firstOverlapAmbient) (g := productForwardChange)
      (sZ := sAmbientP5L) (Category.assoc _ _ _) productForwardChange_comp_structure _ hOriginal
  let η : deRhamSec sAmbientP5L stageZeroOpen 7 :=
    stageTopForm monicHomogPoly concreteMonicData 0
      (coordinatePole (boundedNumeratorOfB u)) (coordinatePole (boundedNumeratorOfB u))
      (homogeneousNumerator (boundedNumeratorOfB u) (coordinatePole (boundedNumeratorOfB u))
        (coordinatePole (boundedNumeratorOfB u))) canonicalPfaffianTwoForm
  have hη : deRhamMap ρ 7 (deRhamMap ψ 7 (deRhamMap r 7 η)) = overlapLocalFraction u U := by
    calc
      _ = deRhamMap (ρ.comp ψ) 7 (deRhamMap r 7 η) :=
        (deRhamMap_comp_apply ρ ψ 7 _).symm
      _ = deRhamMap ((ρ.comp ψ).comp r) 7 η :=
        (deRhamMap_comp_apply (ρ.comp ψ) r 7 η).symm
      _ = deRhamMap (secPullback firstOverlapForward_structure hU) 7 η :=
        congrArg (fun φ ↦ deRhamMap φ 7 η) hcomp
      _ = _ := stageZero_form_pullback u U hU
  simp only [pulledValue, dite_eq_left hOriginal]
  change deRhamMap ρ 7 (deRhamMap ψ 7 ((stageAlt u).val τ)) = _
  refine (congrArg (fun ω ↦ deRhamMap ρ 7 (deRhamMap ψ 7 ω))
    (stageAlt_eval_perm u τ)).trans ?_
  change deRhamMap ρ 7 (deRhamMap ψ 7 ((Equiv.Perm.sign τ : ℤ) • deRhamMap r 7 η)) = _
  rw [map_zsmul (deRhamMap ψ 7), map_zsmul (deRhamMap ρ 7)]
  exact congrArg ((Equiv.Perm.sign τ : ℤ) • ·) hη

end LocalFractionNaturality

section OverlapTuples

theorem firstOverlap_projection (a : Fin 2) :
    (⊤ : firstOverlapScheme.Opens) ≤ firstOverlapAmbient ⁻¹ᵁ originalSixOpen (Fin.castAdd 4 a) := by
  rw [originalSixOpen_first]
  intro x _
  fin_cases a
  · exact (firstOpen_eq_projection 0).le x.property.1
  · exact (firstOpen_eq_projection 1).le x.property.2

theorem firstOverlap_chart_monic (i : Fin firstQuad.CovUV.m) :
    firstQuad.CovUV.open_ i ≤ firstOverlapAmbient ⁻¹ᵁ
      originalSixOpen (Fin.natAdd 2 (firstIPair i).1) := by
  intro x hx
  have hh := firstIFirst_le i (show ((firstOpen 0) ⊓ (firstOpen 1)).ι x ∈
    firstQuad.CovUV.toAmbient i from ⟨x, hx, rfl⟩)
  change ((firstOpen 0) ⊓ (firstOpen 1)).ι x ∈
    monicQuad.CovUV.open_ (finProdFinEquiv ((firstIPair i).1, (0 : Fin 2))) at hh
  rw [monicIntersection_chart, monicFour_toAmbient] at hh
  exact hh.1

theorem firstOverlap_inter_stage (α : Fin 4 → Fin firstQuad.CovUV.m)
    (hα : Function.Surjective (fun i ↦ (firstIPair (α i)).1)) :
    firstQuad.CovUV.inter α ≤ firstOverlapForward ⁻¹ᵁ stageZeroOpen := by
  change firstQuad.CovUV.inter α ≤
    (firstOverlapAmbient ≫ productForwardChange) ⁻¹ᵁ stageZeroOpen
  rw [Scheme.Hom.comp_preimage, ← originalSix_inter_preimage (id : Fin 6 → Fin 6)]
  intro x hx
  apply (mem_opensInter originalSixOpen id (firstOverlapAmbient x)).mpr
  intro j
  refine Fin.addCases (m := 2) (n := 4) (fun a ↦ ?_) (fun k ↦ ?_) j
  · exact firstOverlap_projection a (show x ∈ (⊤ : firstOverlapScheme.Opens) from trivial)
  · obtain ⟨i, hi⟩ := hα k
    have hh := firstOverlap_chart_monic (α i)
      ((mem_opensInter firstQuad.CovUV.open_ α x).mp hx i)
    change x ∈ firstOverlapAmbient ⁻¹ᵁ originalSixOpen (Fin.natAdd 2 k)
    simpa only [hi] using hh

def overlapTuple (k : Fin 4 → Fin 4) : Fin 6 → Fin 6 :=
  ![Fin.natAdd 2 (k 0), Fin.natAdd 2 (k 1), Fin.natAdd 2 (k 2), Fin.natAdd 2 (k 3), 0, 1]

theorem overlapTuple_noninjective (k : Fin 4 → Fin 4) (hk : ¬Function.Injective k) :
    ¬Function.Injective (overlapTuple k) := by
  have he (i : Fin 4) : overlapTuple k (Fin.castAdd 2 i) = Fin.natAdd 2 (k i) := by
    fin_cases i <;> rfl
  intro h
  apply hk
  intro i j hij
  have hij' := h ((he i).trans ((congrArg (Fin.natAdd 2) hij).trans (he j).symm))
  exact Fin.ext (congrArg (fun t : Fin 6 ↦ t.val) hij')

theorem firstOverlap_refines_basic (i : Fin firstQuad.CovUV.m) :
    firstQuad.CovUV.open_ i ≤ firstOverlapToOverlap ⁻¹ᵁ
      basicOpenFam (monicOverlapOpen.ι ≫ sAmbientP5L) overlapMonics (firstIPair i).1 := by
  change firstQuad.CovUV.open_ i ≤ (firstOverlapPrincipalIso.hom ≫ overlapPrincipalOpen.ι) ⁻¹ᵁ
    basicOpenFam (monicOverlapOpen.ι ≫ sAmbientP5L) overlapMonics (firstIPair i).1
  rw [Scheme.Hom.comp_preimage]
  exact firstOverlap_refines_principal i

end OverlapTuples

section FirstPowerOverlap

def overlapNumeratorForm (u : B) : deRhamSec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ 7 :=
  overlapRingHom (regularNormalForm u) • overlapBaseVolume

def firstPowerOverlapOn (u : B) : ClosedCech firstOverlapStructure firstQuad.CovUV 7 3 :=
  familyClosedCechPullback firstOverlapToOverlap_structure
    (basicOpenFam (monicOverlapOpen.ι ≫ sAmbientP5L) overlapMonics) firstQuad.CovUV
    (fun i ↦ (firstIPair i).1) firstOverlap_refines_basic
    (firstPowerCechCochain (monicOverlapOpen.ι ≫ sAmbientP5L) overlapMonics (overlapNumeratorForm u))
    (firstPowerCechCochain_closed _ _ _)
    (affineFamily_deRham_closed _ (ambientChart_topZero monicOverlapOpen) _
      (fun k ↦ monicOverlap_top_isAffine.basicOpen (secToΓ _ ⊤ (overlapMonics k))) _)

/-- The first overlap representative has the positive first-power orientation. -/
theorem firstPowerOverlapOn_val (u : B) :
    (firstPowerOverlapOn u).val = (monicFirstOverlapOn u).val := by
  funext α
  let k : Fin 4 → Fin 4 := fun i ↦ (firstIPair (α i)).1
  let U := firstQuad.CovUV.inter α
  by_cases hk : Function.Injective k
  · let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective k ⟨hk, Finite.surjective_of_injective hk⟩
    let φ := secPullback firstOverlapToOverlap_structure (le_preimage_top firstOverlapToOverlap U)
    have hM : (monicFirstOverlapOn u).val α =
        (Equiv.Perm.sign σ : ℤ) • overlapLocalFraction u U := by
      rw [monicFirstOverlapOn_value]
      have h := originalSix_local_perm u U (overlapPermutation σ)
        (firstOverlap_inter_stage α (Finite.surjective_of_injective hk))
      rw [overlapPermutation_tuple, overlapPermutation_sign] at h
      exact h
    have hP := firstPower_pullback_permutation firstOverlapToOverlap_structure overlapMonics
      firstQuad.CovUV (fun i ↦ (firstIPair i).1) firstOverlap_refines_basic
      (overlapNumeratorForm u) α σ rfl
    calc
      _ = (Equiv.Perm.sign σ : ℤ) •
          ((∏ k, Ring.inverse (φ (overlapMonics k))) • deRhamMap φ 7 (overlapNumeratorForm u)) := hP
      _ = (Equiv.Perm.sign σ : ℤ) • overlapLocalFraction u U := by
        apply congrArg ((Equiv.Perm.sign σ : ℤ) • ·)
        change (∏ k, Ring.inverse (φ (overlapMonics k))) •
            deRhamMap φ 7 (overlapRingHom (regularNormalForm u) • overlapBaseVolume) =
          (φ (overlapRingHom (regularNormalForm u)) * ∏ k, Ring.inverse (φ (overlapMonics k))) •
            deRhamMap φ 7 overlapBaseVolume
        rw [deRhamMap_smul, smul_smul, mul_comm]
      _ = _ := hM.symm
  · have hP := firstPower_pullback_noninjective firstOverlapToOverlap_structure overlapMonics
      firstQuad.CovUV (fun i ↦ (firstIPair i).1) firstOverlap_refines_basic
      (overlapNumeratorForm u) α hk
    have hM : (monicFirstOverlapOn u).val α = 0 := by
      rw [monicFirstOverlapOn_value]
      change pulledValue (g := firstOverlapAmbient) (Category.assoc _ _ _)
        originalSixOpen U (originalSixClosed u).val (overlapTuple k) = 0
      unfold pulledValue
      split_ifs
      · erw [originalSixClosed_noninjective u _ (overlapTuple_noninjective k hk)]
        exact (deRhamMap _ 7).map_zero
      · rfl
    exact hP.trans hM.symm

end FirstPowerOverlap

section FirstPowerClass

theorem firstOverlapPrincipal_structure :
    firstOverlapPrincipalIso.hom ≫ overlapPrincipalOpen.ι ≫ monicOverlapOpen.ι ≫ sAmbientP5L =
      firstOverlapStructure := by
  rw [← Category.assoc]
  exact firstOverlapToOverlap_structure

/-- Canonical overlap transport identifies the two frozen representatives,
with orientation unit `+1`. -/
theorem firstPower_overlap_class (u : B)
    (hI : Nonempty (FinAffineCover firstOverlapScheme))
    (hF : Nonempty (FinAffineCover overlapPrincipalOpen.toScheme)) :
    H_dR_pullback firstOverlapPrincipal_structure hI hF 10
      (firstPowerDeRhamClass (monicOverlapOpen.ι ≫ sAmbientP5L)
        (ambientChart_topZero monicOverlapOpen) monicOverlap_top_isAffine overlapMonics hF
        (overlapNumeratorForm u)) =
      H_dR_equiv firstOverlapStructure hI firstQuad.CovUV 10
        (monicFirstOverlapOn u).toTotalClass := by
  rw [firstPowerDeRhamClass_eq]
  rw [H_dR_pullback_eq_pullbackChainMap firstOverlapPrincipal_structure hI hF
    firstQuad.CovUV overlapPrincipalCover (fun i ↦ (firstIPair i).1)
    firstOverlap_refines_principal 10]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [LinearEquiv.symm_apply_apply]
  apply congrArg (H_dR_equiv firstOverlapStructure hI firstQuad.CovUV 10)
  refine closedCech_toTotalClass_pullback firstOverlapPrincipal_structure firstQuad.CovUV
    overlapPrincipalCover (fun i ↦ (firstIPair i).1) firstOverlap_refines_principal
    (firstPowerClosedCech (monicOverlapOpen.ι ≫ sAmbientP5L) (ambientChart_topZero monicOverlapOpen)
      monicOverlap_top_isAffine overlapMonics (overlapNumeratorForm u)) (monicFirstOverlapOn u) ?_
  dsimp only [firstPowerClosedCech, familyClosedCechPullback]
  erw [familyCechPullback_comp]
  exact firstPowerOverlapOn_val u

end FirstPowerClass

section DegreeBookkeeping

variable {K : Type} [CommRing K]

theorem congrArg_11_12 {T : Type} (M : ℤ → Type) (f : M ((@OfNat.ofNat ℤ 12 (@_root_.instOfNat 12))) → T)
    {a b : M ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11)) + (@OfNat.ofNat ℤ 1 (@_root_.instOfNat 1)))} (h : a = b) : f a = f b := congrArg f h

theorem eq_10_11 (M : ℤ → Type) {a b : M ((@OfNat.ofNat ℤ 10 (@_root_.instOfNat 10)) + (@OfNat.ofNat ℤ 1 (@_root_.instOfNat 1)))} (h : a = b) :
    (show M ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11))) from a) = (show M ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11))) from b) := h

theorem eq_11_12 (M : ℤ → Type) {a b : M ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11)) + (@OfNat.ofNat ℤ 1 (@_root_.instOfNat 1)))} (h : a = b) :
    (show M ((@OfNat.ofNat ℤ 12 (@_root_.instOfNat 12))) from a) = (show M ((@OfNat.ofNat ℤ 12 (@_root_.instOfNat 12))) from b) := h

def degree10to11 (M : ℤ → Type) (a : M ((@OfNat.ofNat ℤ 10 (@_root_.instOfNat 10)) + (@OfNat.ofNat ℤ 1 (@_root_.instOfNat 1)))) : M ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11))) := a

def degree11to12 (M : ℤ → Type) (a : M ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11)) + (@OfNat.ofNat ℤ 1 (@_root_.instOfNat 1)))) : M ((@OfNat.ofNat ℤ 12 (@_root_.instOfNat 12))) := a

def linearMap_comp_11_12 {A T : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup T] [Module K T] (M : ℤ → Type)
    [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (f : M (@OfNat.ofNat ℤ 12 (@_root_.instOfNat 12)) →ₗ[K] T) (g : A →ₗ[K] M ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11)) + (@OfNat.ofNat ℤ 1 (@_root_.instOfNat 1)))) : A →ₗ[K] T := f.comp g

theorem linearMap_comp_11_12_apply {A T : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup T] [Module K T] (M : ℤ → Type)
    [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (f : M (@OfNat.ofNat ℤ 12 (@_root_.instOfNat 12)) →ₗ[K] T) (g : A →ₗ[K] M ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11)) + (@OfNat.ofNat ℤ 1 (@_root_.instOfNat 1)))) (a : A) :
    linearMap_comp_11_12 M f g a = f (degree11to12 M (g a)) := rfl

theorem degree_fun_apply_11_12 (M N : ℤ → Type) (f : ∀ n, M n → N n)
    (a : M ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11)) + (@OfNat.ofNat ℤ 1 (@_root_.instOfNat 1)))) :
    (show N ((@OfNat.ofNat ℤ 12 (@_root_.instOfNat 12))) from f ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11)) + (@OfNat.ofNat ℤ 1 (@_root_.instOfNat 1))) a) = f ((@OfNat.ofNat ℤ 12 (@_root_.instOfNat 12))) a := rfl

theorem degree_fun_apply_10_11 (M N : ℤ → Type) (f : ∀ n, M n → N n)
    (a : M ((@OfNat.ofNat ℤ 10 (@_root_.instOfNat 10)) + (@OfNat.ofNat ℤ 1 (@_root_.instOfNat 1)))) :
    (show N ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11))) from f ((@OfNat.ofNat ℤ 10 (@_root_.instOfNat 10)) + (@OfNat.ofNat ℤ 1 (@_root_.instOfNat 1))) a) = f ((@OfNat.ofNat ℤ 11 (@_root_.instOfNat 11))) a := rfl

end DegreeBookkeeping

section CoherentQuadComparison

theorem interCover_pullbackIso_le {A B C Z : Scheme} [C.IsSeparated] [Z.IsSeparated]
    (eA : C ≅ A) (eB : Z ≅ B) {f : B ⟶ A} {g : Z ⟶ C}
    (hsq : eB.hom ≫ f = g ≫ eA.hom)
    (CA : FinAffineCover A) (CB : FinAffineCover B)
    (RC : FinAffineCover C) (RZ : FinAffineCover Z)
    (ρ : Fin CB.m → Fin CA.m) (hρ : ∀ i, CB.open_ i ≤ f ⁻¹ᵁ CA.open_ (ρ i))
    (τ : Fin RZ.m → Fin RC.m) (hτ : ∀ i, RZ.open_ i ≤ g ⁻¹ᵁ RC.open_ (τ i))
    (i : Fin ((regularImmersionCoverPullbackIso eB CB).interCover RZ).m) :
    ((regularImmersionCoverPullbackIso eB CB).interCover RZ).open_ i ≤
      g ⁻¹ᵁ ((regularImmersionCoverPullbackIso eA CA).interCover RC).open_
        (finProdFinEquiv (ρ (finProdFinEquiv.symm i).1, τ (finProdFinEquiv.symm i).2)) := by
  intro x hx
  change eB.hom x ∈ CB.open_ (finProdFinEquiv.symm i).1 ∧
    x ∈ RZ.open_ (finProdFinEquiv.symm i).2 at hx
  change eA.hom (g x) ∈ CA.open_
      (finProdFinEquiv.symm
        (finProdFinEquiv (ρ (finProdFinEquiv.symm i).1, τ (finProdFinEquiv.symm i).2))).1 ∧
    g x ∈ RC.open_ (finProdFinEquiv.symm
      (finProdFinEquiv (ρ (finProdFinEquiv.symm i).1, τ (finProdFinEquiv.symm i).2))).2
  simp only [Equiv.symm_apply_apply]
  refine ⟨?_, hτ _ hx.2⟩
  have hh := hρ _ hx.1
  change f (eB.hom x) ∈ CA.open_ (ρ (finProdFinEquiv.symm i).1) at hh
  rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply] at hh
  exact hh

variable {K : Type} [CommRing K] {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
variable {L : Type} [DistribLattice L]

/-- Compatible geometric identifications of the four vertices of a coherent
restriction square with an ordinary two-open square. -/
structure CoherentQuadIso (D : AffineOpenCoverSystem Y L) (P Q : L)
    (sY : Y ⟶ Spec (CommRingCat.of K)) (sX : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens) where
  eX : X ≅ (D.open_ (P ⊔ Q)).toScheme
  eU : U.toScheme ≅ (D.open_ P).toScheme
  eV : V.toScheme ≅ (D.open_ Q).toScheme
  eI : (U ⊓ V).toScheme ≅ (D.open_ (P ⊓ Q)).toScheme
  overX : eX.hom ≫ (D.open_ (P ⊔ Q)).ι ≫ sY = sX
  overU : eU.hom ≫ (D.open_ P).ι ≫ sY = U.ι ≫ sX
  overV : eV.hom ≫ (D.open_ Q).ι ≫ sY = V.ι ≫ sX
  overI : eI.hom ≫ (D.open_ (P ⊓ Q)).ι ≫ sY = (U ⊓ V).ι ≫ sX
  squareU : eU.hom ≫ Y.homOfLE (OrderHomClass.mono D.open_ (le_sup_left : P ≤ P ⊔ Q)) =
    U.ι ≫ eX.hom
  squareV : eV.hom ≫ Y.homOfLE (OrderHomClass.mono D.open_ (le_sup_right : Q ≤ P ⊔ Q)) =
    V.ι ≫ eX.hom
  squareLeft : eI.hom ≫ Y.homOfLE (OrderHomClass.mono D.open_ (inf_le_left : P ⊓ Q ≤ P)) =
    X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ eU.hom
  squareRight : eI.hom ≫ Y.homOfLE (OrderHomClass.mono D.open_ (inf_le_right : P ⊓ Q ≤ Q)) =
    X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ eV.hom

namespace CoherentQuadIso

variable {D : AffineOpenCoverSystem Y L} {P Q : L}
variable {sY : Y ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
variable {U V : X.Opens} (e : CoherentQuadIso D P Q sY sX U V)

/-- Intersect the transported coherent covers with the four ordinary covers. -/
def toQuad (R : ExcisionCoverQuad U V) : ExcisionCoverQuad U V where
  CovX := (regularImmersionCoverPullbackIso e.eX (D.cover (P ⊔ Q))).interCover R.CovX
  CovU := (regularImmersionCoverPullbackIso e.eU (D.cover P)).interCover R.CovU
  CovV := (regularImmersionCoverPullbackIso e.eV (D.cover Q)).interCover R.CovV
  CovUV := (regularImmersionCoverPullbackIso e.eI (D.cover (P ⊓ Q))).interCover R.CovUV
  ρX i := finProdFinEquiv ((finProdFinEquiv.symm i).1, R.ρX (finProdFinEquiv.symm i).2)
  hρX := interCover_pullbackIso_le e.eX e.eU e.squareU
    (D.cover (P ⊔ Q)) (D.cover P) R.CovX R.CovU id (D.cover_restrict_le le_sup_left) R.ρX R.hρX
  πV i := finProdFinEquiv ((finProdFinEquiv.symm i).1, R.πV (finProdFinEquiv.symm i).2)
  hπV := interCover_pullbackIso_le e.eX e.eV e.squareV
    (D.cover (P ⊔ Q)) (D.cover Q) R.CovX R.CovV id (D.cover_restrict_le le_sup_right) R.πV R.hπV
  ρV i := finProdFinEquiv ((finProdFinEquiv.symm i).1, R.ρV (finProdFinEquiv.symm i).2)
  hρV := interCover_pullbackIso_le e.eV e.eI e.squareRight
    (D.cover Q) (D.cover (P ⊓ Q)) R.CovV R.CovUV id (D.cover_restrict_le inf_le_right) R.ρV R.hρV
  πUV i := finProdFinEquiv ((finProdFinEquiv.symm i).1, R.πUV (finProdFinEquiv.symm i).2)
  hπUV := interCover_pullbackIso_le e.eU e.eI e.squareLeft
    (D.cover P) (D.cover (P ⊓ Q)) R.CovU R.CovUV id (D.cover_restrict_le inf_le_left) R.πUV R.hπUV
  hidx := by
    funext i
    change finProdFinEquiv
        ((finProdFinEquiv.symm
          (finProdFinEquiv ((finProdFinEquiv.symm i).1, R.ρV (finProdFinEquiv.symm i).2))).1,
          R.πV (finProdFinEquiv.symm
            (finProdFinEquiv ((finProdFinEquiv.symm i).1, R.ρV (finProdFinEquiv.symm i).2))).2) =
      finProdFinEquiv
        ((finProdFinEquiv.symm
          (finProdFinEquiv ((finProdFinEquiv.symm i).1, R.πUV (finProdFinEquiv.symm i).2))).1,
          R.ρX (finProdFinEquiv.symm
            (finProdFinEquiv ((finProdFinEquiv.symm i).1, R.πUV (finProdFinEquiv.symm i).2))).2)
    simp only [Equiv.symm_apply_apply]
    exact congrArg finProdFinEquiv (Prod.ext rfl (congrFun R.hidx (finProdFinEquiv.symm i).2))

/-- Both projections of the intersected covers commute at the chain level. -/
def chainMap (R : ExcisionCoverQuad U V) :
    ((D.restrictionSystem sY).square P Q).Map ((e.toQuad R).toChainSquare sX) where
  a := pullbackChainMap e.overX (e.toQuad R).CovX (D.cover (P ⊔ Q))
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1)
  b := pullbackChainMap e.overU (e.toQuad R).CovU (D.cover P)
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1)
  c := pullbackChainMap e.overV (e.toQuad R).CovV (D.cover Q)
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1)
  d := pullbackChainMap e.overI (e.toQuad R).CovUV (D.cover (P ⊓ Q))
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1)
  comm_f := pullbackChainMap_square
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) e.overX e.overU rfl e.squareU
    (D.cover (P ⊔ Q)) (D.cover P) (e.toQuad R).CovX (e.toQuad R).CovU
    id (D.cover_restrict_le le_sup_left)
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1)
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1) (e.toQuad R).ρX (e.toQuad R).hρX
    (funext fun i ↦ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      ((finProdFinEquiv.symm i).1, R.ρX (finProdFinEquiv.symm i).2))).symm)
  comm_g := pullbackChainMap_square
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) e.overX e.overV rfl e.squareV
    (D.cover (P ⊔ Q)) (D.cover Q) (e.toQuad R).CovX (e.toQuad R).CovV
    id (D.cover_restrict_le le_sup_right)
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1)
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1) (e.toQuad R).πV (e.toQuad R).hπV
    (funext fun i ↦ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      ((finProdFinEquiv.symm i).1, R.πV (finProdFinEquiv.symm i).2))).symm)
  comm_h := pullbackChainMap_square
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) e.overU e.overI
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) e.squareLeft
    (D.cover P) (D.cover (P ⊓ Q)) (e.toQuad R).CovU (e.toQuad R).CovUV
    id (D.cover_restrict_le inf_le_left)
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1)
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1) (e.toQuad R).πUV (e.toQuad R).hπUV
    (funext fun i ↦ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      ((finProdFinEquiv.symm i).1, R.πUV (finProdFinEquiv.symm i).2))).symm)
  comm_k := pullbackChainMap_square
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) e.overV e.overI
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) e.squareRight
    (D.cover Q) (D.cover (P ⊓ Q)) (e.toQuad R).CovV (e.toQuad R).CovUV
    id (D.cover_restrict_le inf_le_right)
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1)
    (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1) (e.toQuad R).ρV (e.toQuad R).hρV
    (funext fun i ↦ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      ((finProdFinEquiv.symm i).1, R.ρV (finProdFinEquiv.symm i).2))).symm)

/-- Canonical de Rham transports commute with the coherent and ordinary
Mayer–Vietoris boundaries, independently of all four cover models. -/
theorem mayerVietoris_natural (R : ExcisionCoverQuad U V) (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hS : Nonempty (FinAffineCover (D.open_ (P ⊔ Q)).toScheme))
    (hJ : Nonempty (FinAffineCover (D.open_ (P ⊓ Q)).toScheme)) (n : ℤ)
    (b : (cechDeRhamComplex ((D.open_ (P ⊓ Q)).ι ≫ sY) (D.cover (P ⊓ Q))).H n) :
    H_dR_pullback e.overX hX hS (n + 1)
      (H_dR_equiv ((D.open_ (P ⊔ Q)).ι ≫ sY) hS (D.cover (P ⊔ Q)) (n + 1)
        (mayerVietorisConnecting ((D.restrictionSystem sY).square P Q)
          (D.restrictionSystem_excision sY P Q) n b)) =
      H_dR_mayerVietoris sX hUV hX hI R n
        (H_dR_pullback e.overI hI hJ n
          (H_dR_equiv ((D.open_ (P ⊓ Q)).ι ≫ sY) hJ (D.cover (P ⊓ Q)) n b)) := by
  rw [← H_dR_mayerVietoris_coverIndependent sX hUV hX hI (e.toQuad R) R n]
  unfold H_dR_mayerVietoris
  rw [H_dR_pullback_eq_pullbackChainMap e.overX hX hS (e.toQuad R).CovX (D.cover (P ⊔ Q))
      (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1),
    H_dR_pullback_eq_pullbackChainMap e.overI hI hJ (e.toQuad R).CovUV (D.cover (P ⊓ Q))
      (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ _ hx ↦ hx.1)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  change (H_dR_equiv sX hX (e.toQuad R).CovX (n + 1)) _ =
    (H_dR_equiv sX hX (e.toQuad R).CovX (n + 1))
      (mayerVietorisConnecting ((e.toQuad R).toChainSquare sX)
        ((e.toQuad R).comparison_isQuasiIso sX hUV) n
        ((H_dR_equiv ((U ⊓ V).ι ≫ sX) hI (e.toQuad R).CovUV n).symm
          (H_dR_equiv ((U ⊓ V).ι ≫ sX) hI (e.toQuad R).CovUV n _)))
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (H_dR_equiv sX hX (e.toQuad R).CovX (n + 1))
    (mayerVietorisConnecting_natural (e.chainMap R) (D.restrictionSystem_excision sY P Q)
      ((e.toQuad R).comparison_isQuasiIso sX hUV) n b)

theorem mayerVietoris_natural10 (R : ExcisionCoverQuad U V) (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hS : Nonempty (FinAffineCover (D.open_ (P ⊔ Q)).toScheme))
    (hJ : Nonempty (FinAffineCover (D.open_ (P ⊓ Q)).toScheme))
    (b : (cechDeRhamComplex ((D.open_ (P ⊓ Q)).ι ≫ sY) (D.cover (P ⊓ Q))).H 10) :
    H_dR_pullback e.overX hX hS 11
      (H_dR_equiv ((D.open_ (P ⊔ Q)).ι ≫ sY) hS (D.cover (P ⊔ Q)) 11
        (degree10to11 (fun k ↦
          (cechDeRhamComplex ((D.open_ (P ⊔ Q)).ι ≫ sY) (D.cover (P ⊔ Q))).H k)
          (mayerVietorisConnecting ((D.restrictionSystem sY).square P Q)
            (D.restrictionSystem_excision sY P Q) 10 b))) =
      degree10to11 (fun k ↦ H_dR sX hX k)
        (H_dR_mayerVietoris sX hUV hX hI R 10
          (H_dR_pullback e.overI hI hJ 10
            (H_dR_equiv ((D.open_ (P ⊓ Q)).ι ≫ sY) hJ (D.cover (P ⊓ Q)) 10 b))) := by
  let B := fun k ↦ (cechDeRhamComplex ((D.open_ (P ⊔ Q)).ι ≫ sY) (D.cover (P ⊔ Q))).H k
  let N := fun k ↦ H_dR sX hX k
  let F := fun k (c : B k) ↦ H_dR_pullback e.overX hX hS k
    (H_dR_equiv ((D.open_ (P ⊔ Q)).ι ≫ sY) hS (D.cover (P ⊔ Q)) k c)
  exact (degree_fun_apply_10_11 B N F
    (mayerVietorisConnecting ((D.restrictionSystem sY).square P Q)
      (D.restrictionSystem_excision sY P Q) 10 b)).symm.trans
        (eq_10_11 N (e.mayerVietoris_natural R hUV hX hI hS hJ 10 b))

end CoherentQuadIso

end CoherentQuadComparison

section ProjectionGeometry

abbrev projectionStructure := projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L

def projectionComplementCover : FinAffineCover projectionMonicComplement.toScheme :=
  regularImmersionCoverPullbackIso
    (projectiveProjectionNeighbourhood.ι.isoImage projectionMonicComplement)
    (Classical.choice (hProjectiveOpen
      (projectiveProjectionNeighbourhood.ι ''ᵁ projectionMonicComplement)))

abbrev projectionAmbientSystem := affineIntersectionCoverSystem projectiveProjectionCover
abbrev projectionComplementSystem :=
  projectionAmbientSystem.complementSystem projectionMonicComplement projectionComplementCover
abbrev projectionInclusion :=
  finiteAffineSupportInclusion projectiveProjectionCover projectionMonicComplement projectionComplementCover
abbrev projectionLabel (a : Fin 2) := affineChartLabel projectiveProjectionCover a

abbrev projectionLabelLattice : DistribLattice
    (LowerSet (AffineIntersectionIndex projectiveProjectionCover.m)) := inferInstance

abbrev projectionUnionLabel :=
  @Max.max (LowerSet (AffineIntersectionIndex projectiveProjectionCover.m))
    (@SemilatticeSup.toMax _ (@Lattice.toSemilatticeSup _
      (@DistribLattice.toLattice _ projectionLabelLattice))) (projectionLabel 0) (projectionLabel 1)

abbrev projectionOverlapLabel :=
  @Min.min (LowerSet (AffineIntersectionIndex projectiveProjectionCover.m))
    (@SemilatticeInf.toMin _ (@Lattice.toSemilatticeInf _
      (@DistribLattice.toLattice _ projectionLabelLattice))) (projectionLabel 0) (projectionLabel 1)

theorem projectionOpen_le_neighbourhood (a : Fin 2) :
    (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a) ≤ projectiveProjectionNeighbourhood :=
  le_iSup (fun a : Fin 2 ↦ projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a) a

theorem projectionLabel_sup : projectionUnionLabel = ⊤ := by
  apply le_antisymm le_top
  intro b _
  obtain ⟨i, hi⟩ := b.down.property
  have hb : b ∈ projectionLabel i := Finset.singleton_subset_iff.mpr hi
  fin_cases i
  · exact Or.inl hb
  · exact Or.inr hb

theorem projectionComplement_union_open :
    projectionComplementSystem.open_ (projectionUnionLabel) =
      projectionMonicComplement := by
  rw [projectionLabel_sup]
  change projectionMonicComplement ⊓ finiteBasisOpen (affineIntersectionHom projectiveProjectionCover) ⊤ = _
  rw [affineIntersection_open_top, inf_top_eq]

theorem projectionComplement_chart_open (a : Fin 2) :
    projectionComplementSystem.open_ (projectionLabel a) =
      projectionMonicComplement ⊓ projectiveProjectionCover.open_ a := by
  change projectionMonicComplement ⊓ finiteBasisOpen (affineIntersectionHom projectiveProjectionCover)
    (affineChartLabel projectiveProjectionCover a) = _
  erw [affineIntersection_open_chart]

theorem projectionComplement_overlap_open :
    projectionComplementSystem.open_ (projectionOverlapLabel) =
      projectionMonicComplement ⊓
        (projectiveProjectionCover.open_ (0 : Fin 2) ⊓ projectiveProjectionCover.open_ (1 : Fin 2)) :=
  congrArg (fun O ↦ projectionMonicComplement ⊓ O) monicOverlap_open

theorem projectionComplement_union_range :
    ((projectionComplementSystem.open_ (projectionUnionLabel)).ι ≫
      projectiveProjectionNeighbourhood.ι).opensRange = monicIntersectionOpen := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, projectionComplement_union_open]
  change projectiveProjectionNeighbourhood.ι ''ᵁ
    (projectiveProjectionNeighbourhood.ι ⁻¹ᵁ monicComplementUnion) = _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]

theorem projectionComplement_chart_range (a : Fin 2) :
    ((projectionComplementSystem.open_ (projectionLabel a)).ι ≫
      projectiveProjectionNeighbourhood.ι).opensRange =
        monicComplementUnion ⊓ (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a) := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, projectionComplement_chart_open]
  change projectiveProjectionNeighbourhood.ι ''ᵁ
    ((projectiveProjectionNeighbourhood.ι ⁻¹ᵁ monicComplementUnion) ⊓
      (projectiveProjectionNeighbourhood.ι ⁻¹ᵁ (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a))) = _
  rw [← Scheme.Hom.preimage_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_left_comm,
    inf_eq_right.mpr (projectionOpen_le_neighbourhood a)]

theorem firstOpen_ambient_range (a : Fin 2) :
    ((firstOpen a).ι ≫ monicIntersectionOpen.ι).opensRange =
      monicComplementUnion ⊓ (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a) := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, firstOpen_eq_projection,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  change (monicComplementUnion ⊓ projectiveProjectionNeighbourhood) ⊓ _ = _
  rw [inf_assoc, inf_eq_right.mpr (projectionOpen_le_neighbourhood a)]

theorem projectionComplement_overlap_range :
    ((projectionComplementSystem.open_ (projectionOverlapLabel)).ι ≫
      projectiveProjectionNeighbourhood.ι).opensRange = monicComplementUnion ⊓ monicOverlapOpen := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, projectionComplement_overlap_open]
  change projectiveProjectionNeighbourhood.ι ''ᵁ
    ((projectiveProjectionNeighbourhood.ι ⁻¹ᵁ monicComplementUnion) ⊓
      ((projectiveProjectionNeighbourhood.ι ⁻¹ᵁ (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen 0)) ⊓
        (projectiveProjectionNeighbourhood.ι ⁻¹ᵁ (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen 1)))) = _
  rw [← Scheme.Hom.preimage_inf, ← Scheme.Hom.preimage_inf,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  change projectiveProjectionNeighbourhood ⊓ (monicComplementUnion ⊓ monicOverlapOpen) = _
  rw [inf_left_comm, inf_eq_right.mpr monicOverlap_le_projectionNeighbourhood]

theorem firstOverlap_ambient_range :
    firstOverlapAmbient.opensRange = monicComplementUnion ⊓ monicOverlapOpen := by
  rw [firstOverlap_range, Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
  change monicOverlapOpen.ι ''ᵁ (monicOverlapOpen.ι ⁻¹ᵁ monicComplementUnion) = _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]

end ProjectionGeometry

section ProjectionIsomorphisms

def projectionUnionIso : monicIntersectionOpen.toScheme ≅
    (projectionComplementSystem.open_ (projectionUnionLabel)).toScheme :=
  IsOpenImmersion.isoOfRangeEq monicIntersectionOpen.ι
    ((projectionComplementSystem.open_ (projectionUnionLabel)).ι ≫
      projectiveProjectionNeighbourhood.ι)
    (congrArg (fun O : ambientP5L.Opens ↦ (O : Set ambientP5L))
      (show monicIntersectionOpen.ι.opensRange =
        ((projectionComplementSystem.open_ (projectionUnionLabel)).ι ≫
          projectiveProjectionNeighbourhood.ι).opensRange by
        rw [Scheme.Opens.opensRange_ι, projectionComplement_union_range]))

def projectionChartIso (a : Fin 2) : (firstOpen a).toScheme ≅
    (projectionComplementSystem.open_ (projectionLabel a)).toScheme :=
  IsOpenImmersion.isoOfRangeEq ((firstOpen a).ι ≫ monicIntersectionOpen.ι)
    ((projectionComplementSystem.open_ (projectionLabel a)).ι ≫ projectiveProjectionNeighbourhood.ι)
    (congrArg (fun O : ambientP5L.Opens ↦ (O : Set ambientP5L))
      (show ((firstOpen a).ι ≫ monicIntersectionOpen.ι).opensRange =
        ((projectionComplementSystem.open_ (projectionLabel a)).ι ≫
          projectiveProjectionNeighbourhood.ι).opensRange by
        rw [firstOpen_ambient_range, projectionComplement_chart_range]))

def projectionOverlapIso : firstOverlapScheme ≅
    (projectionComplementSystem.open_ (projectionOverlapLabel)).toScheme :=
  IsOpenImmersion.isoOfRangeEq firstOverlapAmbient
    ((projectionComplementSystem.open_ (projectionOverlapLabel)).ι ≫
      projectiveProjectionNeighbourhood.ι)
    (congrArg (fun O : ambientP5L.Opens ↦ (O : Set ambientP5L))
      (show firstOverlapAmbient.opensRange =
        ((projectionComplementSystem.open_ (projectionOverlapLabel)).ι ≫
          projectiveProjectionNeighbourhood.ι).opensRange by
        rw [firstOverlap_ambient_range, projectionComplement_overlap_range]))

theorem projectionUnionIso_fac :
    projectionUnionIso.hom ≫
      (projectionComplementSystem.open_ (projectionUnionLabel)).ι ≫
        projectiveProjectionNeighbourhood.ι = monicIntersectionOpen.ι := by
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem projectionChartIso_fac (a : Fin 2) :
    (projectionChartIso a).hom ≫ (projectionComplementSystem.open_ (projectionLabel a)).ι ≫
      projectiveProjectionNeighbourhood.ι = (firstOpen a).ι ≫ monicIntersectionOpen.ι := by
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem projectionOverlapIso_fac :
    projectionOverlapIso.hom ≫
      (projectionComplementSystem.open_ (projectionOverlapLabel)).ι ≫
        projectiveProjectionNeighbourhood.ι = firstOverlapAmbient := by
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

def projectionQuadIso : CoherentQuadIso projectionComplementSystem (projectionLabel 0) (projectionLabel 1)
    projectionStructure firstStructure (firstOpen 0) (firstOpen 1) where
  eX := projectionUnionIso
  eU := projectionChartIso 0
  eV := projectionChartIso 1
  eI := projectionOverlapIso
  overX := by
    simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sAmbientP5L) projectionUnionIso_fac
  overU := by
    simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sAmbientP5L) (projectionChartIso_fac 0)
  overV := by
    simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sAmbientP5L) (projectionChartIso_fac 1)
  overI := by
    simpa only [Category.assoc, firstOverlapAmbient] using
      congrArg (fun f ↦ f ≫ sAmbientP5L) projectionOverlapIso_fac
  squareU := by
    apply (cancel_mono ((projectionComplementSystem.open_ (projectionUnionLabel)).ι ≫
      projectiveProjectionNeighbourhood.ι)).mp
    simp only [Category.assoc, Scheme.homOfLE_ι_assoc, projectionChartIso_fac, projectionUnionIso_fac]
  squareV := by
    apply (cancel_mono ((projectionComplementSystem.open_ (projectionUnionLabel)).ι ≫
      projectiveProjectionNeighbourhood.ι)).mp
    simp only [Category.assoc, Scheme.homOfLE_ι_assoc, projectionChartIso_fac, projectionUnionIso_fac]
  squareLeft := by
    apply (cancel_mono ((projectionComplementSystem.open_ (projectionLabel 0)).ι ≫
      projectiveProjectionNeighbourhood.ι)).mp
    simp only [Category.assoc, Scheme.homOfLE_ι_assoc, projectionChartIso_fac,
      projectionOverlapIso_fac, firstOverlapAmbient]
  squareRight := by
    apply (cancel_mono ((projectionComplementSystem.open_ (projectionLabel 1)).ι ≫
      projectiveProjectionNeighbourhood.ι)).mp
    simp only [Category.assoc, Scheme.homOfLE_ι_assoc, projectionChartIso_fac,
      projectionOverlapIso_fac, firstOverlapAmbient]

end ProjectionIsomorphisms

section BoundaryTransport

attribute [local irreducible] H_dR_support H_dR_support_equiv H_dR_support_connecting H_dR_support_iso
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] ExcisionCoverQuad.ofCovers

section BoundaryHelpers

attribute [local irreducible] AffineOpenCoverSystem.Inclusion.globalSupportEquiv

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

omit [X.IsSeparated] in
theorem supportInclusion_structure (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U : L) :
    X.homOfLE (j.open_le U) ≫ (D.open_ U).ι ≫ s = (E.open_ U).ι ≫ s := by
  rw [← Category.assoc, Scheme.homOfLE_ι]

theorem supportEquiv_boundary10_raw (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U : L)
    (b : (cechDeRhamComplex ((E.open_ U).ι ≫ s) (E.cover U)).H 10) :
    j.supportEquiv s U 11 (KComplex.fibBoundary ((j.chainMap s).app U) 10 b) =
      H_dR_support_equiv (supportInclusion_structure j s U) ⟨D.cover U⟩ ⟨E.cover U⟩
        (D.cover U) (E.cover U) j.index (j.cover_le U) 11
        (KComplex.fibBoundary (pullbackChainMap (supportInclusion_structure j s U)
          (E.cover U) (D.cover U) j.index (j.cover_le U)) 10 b) := rfl

theorem globalSupportEquiv_cast_type (j : D.Inclusion E) (s : X ⟶ Spec (CommRingCat.of K))
    {U V : L} (h : U = V) (W : X.Opens)
    (hDU : D.open_ U = ⊤) (hEU : E.open_ U = W)
    (hDV : D.open_ V = ⊤) (hEV : E.open_ V = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme)) (n : ℤ)
    {A : Type} [AddCommGroup A] [Module K A]
    (ht : (A →ₗ[K] j.Support (K := K) s U n) = (A →ₗ[K] j.Support (K := K) s V n))
    (f : A →ₗ[K] j.Support (K := K) s U n) (a : A) :
    j.globalSupportEquiv s V W hDV hEV hX hW n (ht.mp f a) =
      j.globalSupportEquiv s U W hDU hEU hX hW n (f a) := by
  cases h
  have he : ht = rfl := Subsingleton.elim _ _
  cases he
  rfl

theorem globalSupportEquiv_cast_type_comp (j : D.Inclusion E) (s : X ⟶ Spec (CommRingCat.of K))
    {U V : L} (h : U = V) (W : X.Opens)
    (hDU : D.open_ U = ⊤) (hEU : E.open_ U = W)
    (hDV : D.open_ V = ⊤) (hEV : E.open_ V = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme)) (n : ℤ)
    {A T : Type} [AddCommGroup A] [Module K A] [AddCommGroup T] [Module K T]
    (e : T ≃ₗ[K] H_dR_support (j := W.ι) (sX := s) rfl hX hW n)
    (ht : (A →ₗ[K] j.Support (K := K) s U n) = (A →ₗ[K] j.Support (K := K) s V n))
    (f : A →ₗ[K] j.Support (K := K) s U n) (a : A) :
    (e.symm.toLinearMap.comp ((j.globalSupportEquiv s V W hDV hEV hX hW n).toLinearMap.comp (ht.mp f))) a =
      e.symm (j.globalSupportEquiv s U W hDU hEU hX hW n (f a)) := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg e.symm (globalSupportEquiv_cast_type j s h W hDU hEU hDV hEV hX hW n ht f a)

theorem globalSupportEquiv_cast_type11 (j : D.Inclusion E) (s : X ⟶ Spec (CommRingCat.of K))
    {U V : L} (h : U = V) (W : X.Opens)
    (hDU : D.open_ U = ⊤) (hEU : E.open_ U = W)
    (hDV : D.open_ V = ⊤) (hEV : E.open_ V = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    {A : Type} [AddCommGroup A] [Module K A]
    (ht : (A →ₗ[K] j.Support (K := K) s U ((11 : ℤ) + 1)) =
      (A →ₗ[K] j.Support (K := K) s V ((11 : ℤ) + 1)))
    (f : A →ₗ[K] j.Support (K := K) s U ((11 : ℤ) + 1)) (a : A) :
    j.globalSupportEquiv s V W hDV hEV hX hW 12 (ht.mp f a) =
      j.globalSupportEquiv s U W hDU hEU hX hW 12
        (degree11to12 (fun n ↦ j.Support (K := K) s U n) (f a)) := by
  let N := fun n ↦ H_dR_support (j := W.ι) (sX := s) rfl hX hW n
  let Fv := fun n ↦ (j.globalSupportEquiv s V W hDV hEV hX hW n : j.Support s V n → N n)
  let Fu := fun n ↦ (j.globalSupportEquiv s U W hDU hEU hX hW n : j.Support s U n → N n)
  have h0 := globalSupportEquiv_cast_type j s h W hDU hEU hDV hEV hX hW ((11 : ℤ) + 1) ht f a
  exact (degree_fun_apply_11_12 (fun n ↦ j.Support s V n) N Fv (ht.mp f a)).symm.trans
    ((eq_11_12 N h0).trans (degree_fun_apply_11_12 (fun n ↦ j.Support s U n) N Fu (f a)))

end BoundaryHelpers

section CanonicalBoundaries

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

theorem fibBoundary10_eq {A B : KComplex K} (f : KChainMap A B) (b : B.H 10) :
    KComplex.fibBoundary f 10 b = KComplex.fibConnecting f 11 b := rfl

theorem fibBoundary11_eq {A B : KComplex K} (f : KChainMap A B) (b : B.H 11) :
    KComplex.fibBoundary f 11 b = KComplex.fibConnecting f 12 b := rfl

theorem positiveConnecting10_eq {Y : Scheme} [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} (hj : j ≫ sX = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (b : H_dR sY hY 10) :
    (show H_dR_support hj hX hY 11 from
      positiveConnecting hj hX hY 10 b) = H_dR_support_connecting hj hX hY 11 b := by
  exact eq_10_11 (fun k ↦ H_dR_support hj hX hY k) rfl

theorem positiveConnecting11_eq {Y : Scheme} [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} (hj : j ≫ sX = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (b : H_dR sY hY 11) :
    (show H_dR_support hj hX hY 12 from
      positiveConnecting hj hX hY 11 b) = H_dR_support_connecting hj hX hY 12 b := by
  exact eq_11_12 (fun k ↦ H_dR_support hj hX hY k) rfl

theorem supportEquiv_positiveBoundary10 {Y : Scheme} [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} (hj : j ≫ sX = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (CX : FinAffineCover X) (CY : FinAffineCover Y)
    (ρ : Fin CY.m → Fin CX.m) (hρ : ∀ i, CY.open_ i ≤ j ⁻¹ᵁ CX.open_ (ρ i))
    (b : (cechDeRhamComplex sY CY).H 10) :
    H_dR_support_equiv hj hX hY CX CY ρ hρ 11
      (KComplex.fibBoundary (pullbackChainMap hj CY CX ρ hρ) 10 b) =
      positiveConnecting hj hX hY 10 (H_dR_equiv sY hY CY 10 b) := by
  exact (H_dR_support_connecting_equiv hj hX hY CX CY ρ hρ 11 b).trans
    (positiveConnecting10_eq hj hX hY (H_dR_equiv sY hY CY 10 b)).symm

theorem supportEquiv_positiveBoundary11 {Y : Scheme} [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} (hj : j ≫ sX = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (CX : FinAffineCover X) (CY : FinAffineCover Y)
    (ρ : Fin CY.m → Fin CX.m) (hρ : ∀ i, CY.open_ i ≤ j ⁻¹ᵁ CX.open_ (ρ i))
    (b : (cechDeRhamComplex sY CY).H 11) :
    H_dR_support_equiv hj hX hY CX CY ρ hρ 12
      (KComplex.fibBoundary (pullbackChainMap hj CY CX ρ hρ) 11 b) =
      positiveConnecting hj hX hY 11 (H_dR_equiv sY hY CY 11 b) := by
  exact (H_dR_support_connecting_equiv hj hX hY CX CY ρ hρ 12 b).trans
    (positiveConnecting11_eq hj hX hY (H_dR_equiv sY hY CY 11 b)).symm

theorem globalSupport_positiveBoundary (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U : L) (W : X.Opens)
    (hD : D.open_ U = ⊤) (hE : E.open_ U = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (b : (cechDeRhamComplex ((E.open_ U).ι ≫ s) (E.cover U)).H 11) :
    j.globalSupportEquiv s U W hD hE hX hW 12
      (H_dR_support_equiv (supportInclusion_structure j s U) ⟨D.cover U⟩ ⟨E.cover U⟩
        (D.cover U) (E.cover U) j.index (j.cover_le U) 12
        (KComplex.fibBoundary
          (pullbackChainMap (supportInclusion_structure j s U)
            (E.cover U) (D.cover U) j.index (j.cover_le U)) 11 b)) =
      positiveConnecting (jV := W.ι) (sX := s) rfl hX hW 11
        (H_dR_pullback (f := (X.isoOfEq hE).inv)
          (by rw [← Category.assoc, Scheme.isoOfEq_inv_ι]) hW ⟨E.cover U⟩ 11
          (H_dR_equiv ((E.open_ U).ι ≫ s) ⟨E.cover U⟩ (E.cover U) 11 b)) := by
  let gx : (D.open_ U).toScheme ≅ X :=
    IsOpenImmersion.isoOfRangeEq (D.open_ U).ι (𝟙 X) (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι, hD,
        ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_of_isIso])
  have hgx : gx.hom = (D.open_ U).ι := by
    simpa only [Category.comp_id] using IsOpenImmersion.isoOfRangeEq_hom_fac (D.open_ U).ι (𝟙 X) _
  have hx : gx.hom ≫ s = (D.open_ U).ι ≫ s := by rw [hgx]
  have hw : (X.isoOfEq hE).hom ≫ W.ι ≫ s = (E.open_ U).ι ≫ s := by
    rw [← Category.assoc, Scheme.isoOfEq_hom_ι]
  have hwi : (X.isoOfEq hE).inv ≫ (E.open_ U).ι ≫ s = W.ι ≫ s := by
    rw [← Category.assoc, Scheme.isoOfEq_inv_ι]
  have hsq : (X.isoOfEq hE).hom ≫ W.ι = X.homOfLE (j.open_le U) ≫ gx.hom := by
    rw [hgx, Scheme.isoOfEq_hom_ι, Scheme.homOfLE_ι]
  let F := H_dR_support_iso (j₂ := W.ι) (sX₂ := s)
    (supportInclusion_structure j s U) rfl gx (X.isoOfEq hE) hx hw hsq
    ⟨D.cover U⟩ hX ⟨E.cover U⟩ hW 12
  let c := H_dR_equiv ((E.open_ U).ι ≫ s) ⟨E.cover U⟩ (E.cover U) 11 b
  let bw := H_dR_pullback hwi hW ⟨E.cover U⟩ 11 c
  have hb : H_dR_pullback hw ⟨E.cover U⟩ hW 11 bw = c := by
    dsimp only [bw]
    rw [← LinearMap.comp_apply, ← H_dR_pullback_comp hw hwi ⟨E.cover U⟩ hW ⟨E.cover U⟩ 11]
    simp only [Iso.hom_inv_id, H_dR_pullback_id, LinearMap.id_apply]
  have hc := H_dR_support_iso_connecting (j₂ := W.ι) (sX₂ := s)
    (supportInclusion_structure j s U) rfl gx (X.isoOfEq hE) hx hw hsq
    ⟨D.cover U⟩ hX ⟨E.cover U⟩ hW 12 bw
  rw [← positiveConnecting11_eq, ← positiveConnecting11_eq] at hc
  change F.symm _ = positiveConnecting (jV := W.ι) (sX := s) rfl hX hW 11 bw
  apply F.symm_apply_eq.mpr
  exact (supportEquiv_positiveBoundary11 (supportInclusion_structure j s U)
    ⟨D.cover U⟩ ⟨E.cover U⟩ (D.cover U) (E.cover U) j.index (j.cover_le U) b).trans
    ((hc.trans (congrArg (positiveConnecting (supportInclusion_structure j s U)
      ⟨D.cover U⟩ ⟨E.cover U⟩ 11) hb)).symm)

theorem globalSupport_coherent_positiveBoundary (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U : L) (W : X.Opens)
    (hD : D.open_ U = ⊤) (hE : E.open_ U = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (b : (cechDeRhamComplex ((E.open_ U).ι ≫ s) (E.cover U)).H 11) :
    j.globalSupportEquiv s U W hD hE hX hW 12
      (j.supportEquiv s U 12
        (KComplex.fibBoundary ((j.chainMap s).app U) 11 b)) =
      positiveConnecting (jV := W.ι) (sX := s) rfl hX hW 11
        (H_dR_pullback (f := (X.isoOfEq hE).inv)
          (by rw [← Category.assoc, Scheme.isoOfEq_inv_ι]) hW ⟨E.cover U⟩ 11
          (H_dR_equiv ((E.open_ U).ι ≫ s) ⟨E.cover U⟩ (E.cover U) 11 b)) := by
  exact globalSupport_positiveBoundary j s U W hD hE hX hW b

def globalMV12 (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : L) (W : X.Opens)
    (hD : D.open_ (U ⊔ V) = ⊤) (hE : E.open_ (U ⊔ V) = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (a : j.Support s (U ⊓ V) 11) : H_dR_support (j := W.ι) (sX := s) rfl hX hW 12 :=
  j.globalSupportEquiv s (U ⊔ V) W hD hE hX hW 12
    (degree11to12 (fun n ↦ j.Support s (U ⊔ V) n)
      (supportSystemMayerVietorisConnecting j s U V 11 a))

theorem supportSystemGlobalBoundary12 (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : L) (W : X.Opens)
    (hD : D.open_ (U ⊔ V) = ⊤) (hE : E.open_ (U ⊔ V) = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (b : ((E.restrictionSystem s).obj (U ⊓ V)).H 10) :
    globalMV12 j s U V W hD hE hX hW
      (j.supportEquiv s (U ⊓ V) 11
        (KComplex.fibBoundary ((j.chainMap s).app (U ⊓ V)) 10 b)) =
      -degree11to12 (fun n ↦ H_dR_support (j := W.ι) (sX := s) rfl hX hW n)
        (positiveConnecting (jV := W.ι) (sX := s) rfl hX hW 11
          (H_dR_pullback (f := (X.isoOfEq hE).inv)
            (by rw [← Category.assoc, Scheme.isoOfEq_inv_ι]) hW ⟨E.cover (U ⊔ V)⟩ 11
            (H_dR_equiv ((E.open_ (U ⊔ V)).ι ≫ s) ⟨E.cover (U ⊔ V)⟩ (E.cover (U ⊔ V)) 11
              (degree10to11 (fun n ↦ ((E.restrictionSystem s).obj (U ⊔ V)).H n)
                (mayerVietorisConnecting ((E.restrictionSystem s).square U V)
                  (E.restrictionSystem_excision s U V) 10 b))))) := by
  let G := j.globalSupportEquiv s (U ⊔ V) W hD hE hX hW 12
  have hb := supportSystemMayerVietorisConnecting_boundary j s U V b
  have hG := congrArg_11_12 (fun n ↦ j.Support s (U ⊔ V) n) G hb
  rw [map_neg] at hG
  have hg := globalSupport_coherent_positiveBoundary j s (U ⊔ V) W hD hE hX hW
    (degree10to11 (fun n ↦ ((E.restrictionSystem s).obj (U ⊔ V)).H n)
      (mayerVietorisConnecting ((E.restrictionSystem s).square U V)
        (E.restrictionSystem_excision s U V) 10 b))
  exact hG.trans (congrArg Neg.neg hg)

end CanonicalBoundaries

section EqualComplement

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]

theorem openEq_positiveConnecting (s : X ⟶ Spec (CommRingCat.of K))
    {W W' : X.Opens} (h : W = W') (hX : Nonempty (FinAffineCover X))
    (hW : Nonempty (FinAffineCover W.toScheme)) (hW' : Nonempty (FinAffineCover W'.toScheme))
    (b : H_dR (W.ι ≫ s) hW 10) :
    H_dR_support_openEq s h hX hW hW' 11
      (positiveConnecting (jV := W.ι) (sX := s) rfl hX hW 10 b) =
      positiveConnecting (jV := W'.ι) (sX := s) rfl hX hW' 10
        (H_dR_pullback (f := (X.isoOfEq h).inv)
          (by rw [← Category.assoc, Scheme.isoOfEq_inv_ι]) hW' hW 10 b) := by
  subst W'
  simp only [Scheme.isoOfEq_rfl, Iso.refl_inv, H_dR_pullback_id, LinearMap.id_apply]
  rfl

end EqualComplement

section CanonicalExcision

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]

theorem H_dR_mayerVietoris_apply (s : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hUV : U ⊔ V = ⊤) (hX : Nonempty (FinAffineCover X))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme)) (R : ExcisionCoverQuad U V)
    (n : ℤ) (c : H_dR ((U ⊓ V).ι ≫ s) hI n) :
    H_dR_mayerVietoris s hUV hX hI R n c =
      H_dR_equiv s hX R.CovX (n + 1)
        (mayerVietorisConnecting (R.toChainSquare s) (R.comparison_isQuasiIso s hUV) n
          ((H_dR_equiv ((U ⊓ V).ι ≫ s) hI R.CovUV n).symm c)) := rfl

theorem openComplementExcision_forget_canonical
    (s : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme)) (R : ExcisionCoverQuad U V)
    (c : H_dR ((U ⊓ V).ι ≫ s) hI 11) :
    H_dR_support_to_H_dR (j := U.ι) (sX := s) rfl hX hU 12
      ((openComplementExcision s U V hUV hX hU hV hI hW 12).symm
        (positiveConnecting (jV := (V.ι ⁻¹ᵁ U).ι) (sX := V.ι ≫ s) rfl hV hW 11
          (H_dR_pullback (complementIntersectionIso_comp_structure s U V) hW hI 11 c))) =
      H_dR_mayerVietoris s hUV hX hI R 11 c := by
  let Q := ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)
  calc
    _ = H_dR_mayerVietoris s hUV hX hI Q 11 c := by
      rw [H_dR_mayerVietoris_apply]
      have h := openComplementExcision_forget_boundary s U V hUV hX hU hV hI hW
        ((H_dR_equiv ((U ⊓ V).ι ≫ s) hI Q.CovUV 11).symm c)
      dsimp only [Q] at h
      erw [LinearEquiv.apply_symm_apply] at h
      exact h
    _ = _ := LinearMap.congr_fun (H_dR_mayerVietoris_coverIndependent s hUV hX hI Q R 11) c

end CanonicalExcision

section SupportedProjectionGeometry

abbrev projectionUnionOpen := projectionComplementSystem.open_ (projectionUnionLabel)
abbrev projectionOverlapOpen := projectionComplementSystem.open_ (projectionOverlapLabel)
abbrev projectionAmbientOverlapOpen := projectionAmbientSystem.open_ (projectionOverlapLabel)

theorem projectionAmbient_union_open :
    projectionAmbientSystem.open_ (projectionUnionLabel) = ⊤ := by
  rw [projectionLabel_sup]
  exact affineIntersection_open_top projectiveProjectionCover

theorem projectionAmbient_overlap_open :
    projectionAmbientOverlapOpen = projectiveProjectionNeighbourhood.ι ⁻¹ᵁ monicOverlapOpen :=
  monicOverlap_open

theorem projectionAmbient_overlap_range :
    (projectionAmbientOverlapOpen.ι ≫ projectiveProjectionNeighbourhood.ι).opensRange = monicOverlapOpen := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, projectionAmbient_overlap_open]
  change projectiveProjectionNeighbourhood.ι ''ᵁ
    (projectiveProjectionNeighbourhood.ι ⁻¹ᵁ monicOverlapOpen) = _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr monicOverlap_le_projectionNeighbourhood]

def ambientOverlapIso : projectionAmbientOverlapOpen.toScheme ≅ monicOverlapOpen.toScheme :=
  IsOpenImmersion.isoOfRangeEq (projectionAmbientOverlapOpen.ι ≫ projectiveProjectionNeighbourhood.ι)
    monicOverlapOpen.ι (congrArg (fun O : ambientP5L.Opens ↦ (O : Set ambientP5L))
      (show (projectionAmbientOverlapOpen.ι ≫ projectiveProjectionNeighbourhood.ι).opensRange =
        monicOverlapOpen.ι.opensRange by
        rw [projectionAmbient_overlap_range, Scheme.Opens.opensRange_ι]))

def complementOverlapIso : projectionOverlapOpen.toScheme ≅ monicOverlapComplement.toScheme :=
  IsOpenImmersion.isoOfRangeEq (projectionOverlapOpen.ι ≫ projectiveProjectionNeighbourhood.ι)
    (monicOverlapComplement.ι ≫ monicOverlapOpen.ι)
    (congrArg (fun O : ambientP5L.Opens ↦ (O : Set ambientP5L))
      (show (projectionOverlapOpen.ι ≫ projectiveProjectionNeighbourhood.ι).opensRange =
        (monicOverlapComplement.ι ≫ monicOverlapOpen.ι).opensRange by
        rw [projectionComplement_overlap_range, ← firstOverlap_range, firstOverlap_ambient_range]))

theorem ambientOverlapIso_fac :
    ambientOverlapIso.hom ≫ monicOverlapOpen.ι =
      projectionAmbientOverlapOpen.ι ≫ projectiveProjectionNeighbourhood.ι := by
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem complementOverlapIso_fac :
    complementOverlapIso.hom ≫ monicOverlapComplement.ι ≫ monicOverlapOpen.ι =
      projectionOverlapOpen.ι ≫ projectiveProjectionNeighbourhood.ι := by
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem ambientOverlapIso_structure :
    ambientOverlapIso.hom ≫ monicOverlapOpen.ι ≫ sAmbientP5L =
      projectionAmbientOverlapOpen.ι ≫ projectionStructure := by
  simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sAmbientP5L) ambientOverlapIso_fac

theorem complementOverlapIso_structure :
    complementOverlapIso.hom ≫ monicOverlapComplement.ι ≫ monicOverlapOpen.ι ≫ sAmbientP5L =
      projectionOverlapOpen.ι ≫ projectionStructure := by
  simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sAmbientP5L) complementOverlapIso_fac

theorem complementOverlapIso_square :
    complementOverlapIso.hom ≫ monicOverlapComplement.ι =
      projectiveProjectionNeighbourhood.toScheme.homOfLE
        (projectionInclusion.open_le (projectionOverlapLabel)) ≫ ambientOverlapIso.hom := by
  apply (cancel_mono monicOverlapOpen.ι).mp
  simp only [Category.assoc, ambientOverlapIso_fac, complementOverlapIso_fac, Scheme.homOfLE_ι_assoc]

theorem hMonicOverlap : Nonempty (FinAffineCover monicOverlapOpen.toScheme) :=
  ⟨singleOpenCover monicOverlap_top_isAffine⟩

theorem hMonicOverlapComplement : Nonempty (FinAffineCover monicOverlapComplement.toScheme) := by
  rw [← basicOpenSup_mappedOverlapMonics]
  exact ⟨overlapPrincipalCover⟩

theorem monicOverlapSupportEquiv_eq :
    monicOverlapSupportEquiv =
      H_dR_support_iso (j₂ := monicOverlapComplement.ι) (sX₂ := monicOverlapOpen.ι ≫ sAmbientP5L)
        (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
        rfl ambientOverlapIso complementOverlapIso ambientOverlapIso_structure complementOverlapIso_structure
        complementOverlapIso_square ⟨projectionAmbientSystem.cover (projectionOverlapLabel)⟩
        hMonicOverlap ⟨projectionComplementSystem.cover (projectionOverlapLabel)⟩
        hMonicOverlapComplement 11 := rfl

end SupportedProjectionGeometry

section GlobalLabelTransport

attribute [local irreducible] supportSystemMayerVietorisConnecting
attribute [local irreducible] AffineOpenCoverSystem.Inclusion.globalSupportEquiv
attribute [local irreducible] finiteAffineGlobalSupportEquiv

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

theorem supportSystemMayerVietoris_global_cast12 (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U V T₀ : L) (h : U ⊔ V = T₀) (W : X.Opens)
    (hDU : D.open_ (U ⊔ V) = ⊤) (hEU : E.open_ (U ⊔ V) = W)
    (hDT : D.open_ T₀ = ⊤) (hET : E.open_ T₀ = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    {T : Type} [AddCommGroup T] [Module K T]
    (e : T ≃ₗ[K] H_dR_support (j := W.ι) (sX := s) rfl hX hW 12)
    (a : j.Support s (U ⊓ V) 11) :
    (e.symm.toLinearMap.comp ((j.globalSupportEquiv s T₀ W hDT hET hX hW 12).toLinearMap.comp
      ((congrArg (fun t ↦ j.Support s (U ⊓ V) 11 →ₗ[K] j.Support s t ((11 : ℤ) + 1)) h).mp
        (supportSystemMayerVietorisConnecting j s U V 11)))) a =
      e.symm (globalMV12 j s U V W hDU hEU hX hW a) := by
  unfold globalMV12
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  apply congrArg e.symm
  exact globalSupportEquiv_cast_type11 j s h W hDU hEU hDT hET hX hW
    (congrArg (fun t ↦ j.Support s (U ⊓ V) 11 →ₗ[K] j.Support s t ((11 : ℤ) + 1)) h)
    (supportSystemMayerVietorisConnecting j s U V 11) a

theorem finiteAffineGlobalSupportEquiv_eq {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
    (C : FinAffineCover X) (W : X.Opens) (CW : FinAffineCover W.toScheme)
    (s : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme)) (n : ℤ) :
    finiteAffineGlobalSupportEquiv C W CW s hX hW n =
      (finiteAffineSupportInclusion C W CW).globalSupportEquiv s ⊤ W
        (affineIntersection_open_top C)
        (by change W ⊓ finiteBasisOpen (affineIntersectionHom C) ⊤ = W
            rw [affineIntersection_open_top, inf_top_eq]) hX hW n := by
  unfold finiteAffineGlobalSupportEquiv
  rfl

theorem supportSystemMayerVietoris_global_cast12_via (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U V T₀ : L) (h : U ⊔ V = T₀) (W : X.Opens)
    (hDU : D.open_ (U ⊔ V) = ⊤) (hEU : E.open_ (U ⊔ V) = W)
    (hDT : D.open_ T₀ = ⊤) (hET : E.open_ T₀ = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    {T : Type} [AddCommGroup T] [Module K T]
    (e : T ≃ₗ[K] H_dR_support (j := W.ι) (sX := s) rfl hX hW 12)
    (F : j.Support s T₀ 12 ≃ₗ[K] H_dR_support (j := W.ι) (sX := s) rfl hX hW 12)
    (hF : F = j.globalSupportEquiv s T₀ W hDT hET hX hW 12)
    (a : j.Support s (U ⊓ V) 11) :
    (e.symm.toLinearMap.comp (F.toLinearMap.comp
      ((congrArg (fun t ↦ j.Support s (U ⊓ V) 11 →ₗ[K] j.Support s t ((11 : ℤ) + 1)) h).mp
        (supportSystemMayerVietorisConnecting j s U V 11)))) a =
      e.symm (globalMV12 j s U V W hDU hEU hX hW a) := by
  cases hF
  exact supportSystemMayerVietoris_global_cast12 j s U V T₀ h W hDU hEU hDT hET hX hW e a

def globalMV12LinearMap (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : L) (W : X.Opens)
    (hD : D.open_ (U ⊔ V) = ⊤) (hE : E.open_ (U ⊔ V) = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme)) :
    j.Support s (U ⊓ V) 11 →ₗ[K] H_dR_support (j := W.ι) (sX := s) rfl hX hW 12 :=
  linearMap_comp_11_12 (fun n ↦ j.Support s (U ⊔ V) n)
    (j.globalSupportEquiv s (U ⊔ V) W hD hE hX hW 12).toLinearMap
    (supportSystemMayerVietorisConnecting j s U V 11)

theorem globalMV12LinearMap_apply (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : L) (W : X.Opens)
    (hD : D.open_ (U ⊔ V) = ⊤) (hE : E.open_ (U ⊔ V) = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (a : j.Support s (U ⊓ V) 11) :
    globalMV12LinearMap j s U V W hD hE hX hW a = globalMV12 j s U V W hD hE hX hW a :=
  linearMap_comp_11_12_apply (fun n ↦ j.Support s (U ⊔ V) n)
    (j.globalSupportEquiv s (U ⊔ V) W hD hE hX hW 12).toLinearMap
    (supportSystemMayerVietorisConnecting j s U V 11) a

theorem supportSystemMayerVietoris_global_cast12_map (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U V T₀ : L) (h : U ⊔ V = T₀) (W : X.Opens)
    (hDU : D.open_ (U ⊔ V) = ⊤) (hEU : E.open_ (U ⊔ V) = W)
    (hDT : D.open_ T₀ = ⊤) (hET : E.open_ T₀ = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    {T : Type} [AddCommGroup T] [Module K T]
    (e : T ≃ₗ[K] H_dR_support (j := W.ι) (sX := s) rfl hX hW 12)
    (F : j.Support s T₀ 12 ≃ₗ[K] H_dR_support (j := W.ι) (sX := s) rfl hX hW 12)
    (hF : F = j.globalSupportEquiv s T₀ W hDT hET hX hW 12)
    :
    (e.symm.toLinearMap.comp (F.toLinearMap.comp
      ((congrArg (fun t ↦ j.Support s (U ⊓ V) 11 →ₗ[K] j.Support s t ((11 : ℤ) + 1)) h).mp
        (supportSystemMayerVietorisConnecting j s U V 11)))) =
      e.symm.toLinearMap.comp (globalMV12LinearMap j s U V W hDU hEU hX hW) := by
  ext a
  exact (supportSystemMayerVietoris_global_cast12_via j s U V T₀ h W hDU hEU hDT hET
    hX hW e F hF a).trans (congrArg e.symm (globalMV12LinearMap_apply j s U V W hDU hEU hX hW a).symm)

end GlobalLabelTransport

section CoverBoundaryEvaluation

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]

theorem H_dR_mayerVietoris_onCover (s : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hUV : U ⊔ V = ⊤) (hX : Nonempty (FinAffineCover X))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme)) (R : ExcisionCoverQuad U V)
    (n : ℤ) (b : (cechDeRhamComplex ((U ⊓ V).ι ≫ s) R.CovUV).H n) :
    H_dR_mayerVietoris s hUV hX hI R n
      (H_dR_equiv ((U ⊓ V).ι ≫ s) hI R.CovUV n b) =
      H_dR_equiv s hX R.CovX (n + 1)
        (mayerVietorisConnecting (R.toChainSquare s) (R.comparison_isQuasiIso s hUV) n b) := by
  rw [H_dR_mayerVietoris_apply, LinearEquiv.symm_apply_apply]

theorem H_dR_mayerVietoris_onCover10 (s : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hUV : U ⊔ V = ⊤) (hX : Nonempty (FinAffineCover X))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme)) (R : ExcisionCoverQuad U V)
    (b : (cechDeRhamComplex ((U ⊓ V).ι ≫ s) R.CovUV).H 10) :
    degree10to11 (fun k ↦ H_dR s hX k)
      (H_dR_mayerVietoris s hUV hX hI R 10
      (H_dR_equiv ((U ⊓ V).ι ≫ s) hI R.CovUV 10 b)) =
      H_dR_equiv s hX R.CovX 11
        (degree10to11 (fun k ↦ (cechDeRhamComplex s R.CovX).H k)
          (mayerVietorisConnecting (R.toChainSquare s) (R.comparison_isQuasiIso s hUV) 10 b)) := by
  let B := fun k ↦ (cechDeRhamComplex s R.CovX).H k
  let N := fun k ↦ H_dR s hX k
  let F := fun k ↦ (H_dR_equiv s hX R.CovX k : B k → N k)
  exact (eq_10_11 N (H_dR_mayerVietoris_onCover s hUV hX hI R 10 b)).trans
    (degree_fun_apply_10_11 B N F
      (mayerVietorisConnecting (R.toChainSquare s) (R.comparison_isQuasiIso s hUV) 10 b))

theorem H_dR_mayerVietoris_onCover11 (s : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hUV : U ⊔ V = ⊤) (hX : Nonempty (FinAffineCover X))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme)) (R : ExcisionCoverQuad U V)
    (b : (cechDeRhamComplex ((U ⊓ V).ι ≫ s) R.CovUV).H 11) :
    degree11to12 (fun k ↦ H_dR s hX k)
      (H_dR_mayerVietoris s hUV hX hI R 11
      (H_dR_equiv ((U ⊓ V).ι ≫ s) hI R.CovUV 11 b)) =
      H_dR_equiv s hX R.CovX 12
        (degree11to12 (fun k ↦ (cechDeRhamComplex s R.CovX).H k)
          (mayerVietorisConnecting (R.toChainSquare s) (R.comparison_isQuasiIso s hUV) 11 b)) := by
  let B := fun k ↦ (cechDeRhamComplex s R.CovX).H k
  let N := fun k ↦ H_dR s hX k
  let F := fun k ↦ (H_dR_equiv s hX R.CovX k : B k → N k)
  exact (eq_11_12 N (H_dR_mayerVietoris_onCover s hUV hX hI R 11 b)).trans
    (degree_fun_apply_11_12 B N F
      (mayerVietorisConnecting (R.toChainSquare s) (R.comparison_isQuasiIso s hUV) 11 b))

theorem H_dR_mayerVietoris_onCover11_output (s : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hUV : U ⊔ V = ⊤) (hX : Nonempty (FinAffineCover X))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme)) (R : ExcisionCoverQuad U V)
    (CX : FinAffineCover X) (hC : R.CovX = CX)
    (b : (cechDeRhamComplex ((U ⊓ V).ι ≫ s) R.CovUV).H 11) :
    degree11to12 (fun k ↦ H_dR s hX k)
      (H_dR_mayerVietoris s hUV hX hI R 11
        (H_dR_equiv ((U ⊓ V).ι ≫ s) hI R.CovUV 11 b)) =
      H_dR_equiv s hX CX 12
        ((congrArg (fun C ↦ (cechDeRhamComplex s C).H 12) hC).mp
          (degree11to12 (fun n ↦ (cechDeRhamComplex s R.CovX).H n)
            (mayerVietorisConnecting (R.toChainSquare s) (R.comparison_isQuasiIso s hUV) 11 b))) := by
  cases hC
  exact H_dR_mayerVietoris_onCover11 s hUV hX hI R b

end CoverBoundaryEvaluation

attribute [local irreducible] AffineOpenCoverSystem.Inclusion.globalSupportEquiv
attribute [local irreducible] H_dR_mayerVietoris positiveConnecting
attribute [local irreducible] finiteAffineGlobalSupportEquiv
attribute [local irreducible] supportSystemMayerVietorisConnecting
attribute [local irreducible] regularImmersionCoverPullbackIso affineIntersectionCoverSystem

section ProjectionOverlapBoundary

abbrev projectionOverlapCover := projectionComplementSystem.cover (projectionOverlapLabel)
abbrev projectionUnionCover := projectionComplementSystem.cover (projectionUnionLabel)
abbrev projectionAmbientOverlapCover := projectionAmbientSystem.cover (projectionOverlapLabel)
abbrev projectionOverlapStructure := projectionOverlapOpen.ι ≫ projectionStructure
abbrev projectionUnionStructure := projectionUnionOpen.ι ≫ projectionStructure

def principalOverlapIso : projectionOverlapOpen.toScheme ≅ overlapPrincipalOpen.toScheme :=
  complementOverlapIso.trans
    (monicOverlapOpen.toScheme.isoOfEq basicOpenSup_mappedOverlapMonics).symm

theorem principalOverlapIso_fac :
    principalOverlapIso.hom ≫ overlapPrincipalOpen.ι ≫ monicOverlapOpen.ι =
      projectionOverlapOpen.ι ≫ projectiveProjectionNeighbourhood.ι := by
  simp only [principalOverlapIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Scheme.isoOfEq_inv_ι_assoc, complementOverlapIso_fac]

theorem principalOverlapIso_structure :
    principalOverlapIso.hom ≫ overlapPrincipalOpen.ι ≫ monicOverlapOpen.ι ≫ sAmbientP5L =
      projectionOverlapStructure := by
  simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sAmbientP5L) principalOverlapIso_fac

theorem principalOpen_inverse_structure :
    (monicOverlapOpen.toScheme.isoOfEq basicOpenSup_mappedOverlapMonics).inv ≫
      overlapPrincipalOpen.ι ≫ monicOverlapOpen.ι ≫ sAmbientP5L =
      monicOverlapComplement.ι ≫ monicOverlapOpen.ι ≫ sAmbientP5L := by
  rw [Scheme.isoOfEq_inv_ι_assoc]

theorem projectionOverlapIso_principal :
    projectionOverlapIso.hom ≫ principalOverlapIso.hom = firstOverlapPrincipalIso.hom := by
  apply (cancel_mono (overlapPrincipalOpen.ι ≫ monicOverlapOpen.ι)).mp
  simp only [Category.assoc, principalOverlapIso_fac, projectionOverlapIso_fac,
    firstOverlapPrincipalIso_fac]

def overlapFirstPowerClass (u : B) :
    H_dR (overlapPrincipalOpen.ι ≫ monicOverlapOpen.ι ≫ sAmbientP5L) ⟨overlapPrincipalCover⟩ 10 :=
  firstPowerDeRhamClass (monicOverlapOpen.ι ≫ sAmbientP5L)
    (ambientChart_topZero monicOverlapOpen) monicOverlap_top_isAffine overlapMonics
    ⟨overlapPrincipalCover⟩ (overlapNumeratorForm u)

def projectionOverlapClass (u : B) :
    (cechDeRhamComplex projectionOverlapStructure projectionOverlapCover).H 10 :=
  (H_dR_equiv projectionOverlapStructure ⟨projectionOverlapCover⟩ projectionOverlapCover 10).symm
    (H_dR_pullback principalOverlapIso_structure ⟨projectionOverlapCover⟩ ⟨overlapPrincipalCover⟩ 10
      (overlapFirstPowerClass u))

theorem monicOverlapFractionClass_boundary (u : B) :
    monicOverlapFractionClass u =
      H_dR_support_equiv
        (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
        ⟨projectionAmbientOverlapCover⟩ ⟨projectionOverlapCover⟩
        projectionAmbientOverlapCover projectionOverlapCover projectionInclusion.index
        (projectionInclusion.cover_le (projectionOverlapLabel)) 11
        (KComplex.fibBoundary (pullbackChainMap
          (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
          projectionOverlapCover projectionAmbientOverlapCover projectionInclusion.index
          (projectionInclusion.cover_le (projectionOverlapLabel))) 10
          (projectionOverlapClass u)) := by
  let b := H_dR_pullback principalOpen_inverse_structure hMonicOverlapComplement
    ⟨overlapPrincipalCover⟩ 10 (overlapFirstPowerClass u)
  have hc := H_dR_support_iso_connecting
    (j₂ := monicOverlapComplement.ι) (sX₂ := monicOverlapOpen.ι ≫ sAmbientP5L)
    (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
    rfl ambientOverlapIso complementOverlapIso ambientOverlapIso_structure complementOverlapIso_structure
    complementOverlapIso_square ⟨projectionAmbientOverlapCover⟩ hMonicOverlap
    ⟨projectionOverlapCover⟩ hMonicOverlapComplement 11 b
  rw [← positiveConnecting10_eq, ← positiveConnecting10_eq] at hc
  have hcomp : H_dR_pullback complementOverlapIso_structure ⟨projectionOverlapCover⟩
      hMonicOverlapComplement 10 b =
      H_dR_pullback principalOverlapIso_structure ⟨projectionOverlapCover⟩ ⟨overlapPrincipalCover⟩ 10
        (overlapFirstPowerClass u) :=
    (LinearMap.congr_fun (H_dR_pullback_comp complementOverlapIso_structure principalOpen_inverse_structure
      ⟨projectionOverlapCover⟩ hMonicOverlapComplement ⟨overlapPrincipalCover⟩ 10)
        (overlapFirstPowerClass u)).symm
  change monicOverlapSupportEquiv
    (H_dR_support_openEq (monicOverlapOpen.ι ≫ sAmbientP5L) basicOpenSup_mappedOverlapMonics
      hMonicOverlap ⟨overlapPrincipalCover⟩ hMonicOverlapComplement 11
      (positiveConnecting (jV := overlapPrincipalOpen.ι) (sX := monicOverlapOpen.ι ≫ sAmbientP5L)
        rfl hMonicOverlap ⟨overlapPrincipalCover⟩ 10 (overlapFirstPowerClass u))) = _
  rw [openEq_positiveConnecting, monicOverlapSupportEquiv_eq]
  exact (hc.trans (congrArg (positiveConnecting
    (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
    ⟨projectionAmbientOverlapCover⟩ ⟨projectionOverlapCover⟩ 10) hcomp)).trans
      ((supportEquiv_positiveBoundary10
        (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
        ⟨projectionAmbientOverlapCover⟩ ⟨projectionOverlapCover⟩ projectionAmbientOverlapCover projectionOverlapCover
        projectionInclusion.index (projectionInclusion.cover_le (projectionOverlapLabel))
        (projectionOverlapClass u)).trans
          (congrArg (positiveConnecting
            (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
            ⟨projectionAmbientOverlapCover⟩ ⟨projectionOverlapCover⟩ 10)
            ((H_dR_equiv projectionOverlapStructure ⟨projectionOverlapCover⟩ projectionOverlapCover 10).apply_symm_apply _))).symm

theorem H_dR_pullback_hom_congr {K : Type} [CommRing K] {X Y : Scheme}
    [X.IsSeparated] [Y.IsSeparated] {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f g : X ⟶ Y} (h : f = g)
    (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR_pullback hf hX hY n = H_dR_pullback hg hX hY n := by
  cases h
  rfl

theorem projectionOverlapClass_transport (u : B) :
    H_dR_pullback projectionQuadIso.overI ⟨firstQuad.CovUV⟩ ⟨projectionOverlapCover⟩ 10
      (H_dR_equiv projectionOverlapStructure ⟨projectionOverlapCover⟩ projectionOverlapCover 10
        (projectionOverlapClass u)) =
      H_dR_equiv firstOverlapStructure ⟨firstQuad.CovUV⟩ firstQuad.CovUV 10
        (monicFirstOverlapOn u).toTotalClass := by
  dsimp only [projectionOverlapClass]
  erw [LinearEquiv.apply_symm_apply]
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp projectionQuadIso.overI
    principalOverlapIso_structure ⟨firstQuad.CovUV⟩ ⟨projectionOverlapCover⟩ ⟨overlapPrincipalCover⟩ 10]
  exact (LinearMap.congr_fun
    (H_dR_pullback_hom_congr projectionOverlapIso_principal
      (by rw [Category.assoc, principalOverlapIso_structure]; exact projectionQuadIso.overI)
      firstOverlapPrincipal_structure ⟨firstQuad.CovUV⟩ ⟨overlapPrincipalCover⟩ 10)
      (overlapFirstPowerClass u)).trans
        (firstPower_overlap_class u ⟨firstQuad.CovUV⟩ ⟨overlapPrincipalCover⟩)

def projectionConnectingClass (u : B) :
    (cechDeRhamComplex projectionUnionStructure projectionUnionCover).H 11 :=
  degree10to11 (fun n ↦ (cechDeRhamComplex projectionUnionStructure projectionUnionCover).H n)
    (mayerVietorisConnecting ((projectionComplementSystem.restrictionSystem projectionStructure).square
    (projectionLabel 0) (projectionLabel 1))
    (projectionComplementSystem.restrictionSystem_excision projectionStructure (projectionLabel 0) (projectionLabel 1))
    10 (projectionOverlapClass u))

def firstConnectingClass (u : B) :
    (cechDeRhamComplex firstStructure monicQuad.CovUV).H 11 :=
  degree10to11 (fun n ↦ (cechDeRhamComplex firstStructure monicQuad.CovUV).H n)
    (mayerVietorisConnecting (firstQuad.toChainSquare firstStructure)
      (firstQuad.comparison_isQuasiIso firstStructure firstOpen_covers) 10 (monicFirstOverlapOn u).toTotalClass)

theorem projectionConnectingClass_transport (u : B) :
    H_dR_pullback projectionQuadIso.overX ⟨monicQuad.CovUV⟩ ⟨projectionUnionCover⟩ 11
      (H_dR_equiv projectionUnionStructure ⟨projectionUnionCover⟩ projectionUnionCover 11
        (projectionConnectingClass u)) =
      H_dR_equiv firstStructure ⟨monicQuad.CovUV⟩ monicQuad.CovUV 11 (firstConnectingClass u) := by
  have h := projectionQuadIso.mayerVietoris_natural10 (K := GenericField) firstQuad firstOpen_covers
    ⟨monicQuad.CovUV⟩ ⟨firstQuad.CovUV⟩ ⟨projectionUnionCover⟩ ⟨projectionOverlapCover⟩
    (projectionOverlapClass u)
  exact h.trans
    ((eq_10_11 (fun n ↦ H_dR firstStructure ⟨monicQuad.CovUV⟩ n)
      (congrArg (H_dR_mayerVietoris (K := GenericField) firstStructure firstOpen_covers ⟨monicQuad.CovUV⟩
      ⟨firstQuad.CovUV⟩ firstQuad 10) (projectionOverlapClass_transport u))).trans
        (H_dR_mayerVietoris_onCover10 (K := GenericField) firstStructure firstOpen_covers ⟨monicQuad.CovUV⟩
          ⟨firstQuad.CovUV⟩ firstQuad (monicFirstOverlapOn u).toTotalClass))

end ProjectionOverlapBoundary

section ProjectionUnionBoundary

theorem projection_global_inverse_eq :
    (complementIntersectionIso monicComplementUnion projectiveProjectionNeighbourhood).hom ≫
      projectionUnionIso.hom =
      (projectiveProjectionNeighbourhood.toScheme.isoOfEq projectionComplement_union_open).inv := by
  apply (cancel_mono (projectionUnionOpen.ι ≫ projectiveProjectionNeighbourhood.ι)).mp
  simp only [Category.assoc, projectionUnionIso_fac, Scheme.isoOfEq_inv_ι_assoc,
    complementIntersectionIso_comp_ι]

theorem projectionConnectingClass_global (u : B) :
    H_dR_pullback (f := (projectiveProjectionNeighbourhood.toScheme.isoOfEq
        projectionComplement_union_open).inv)
      (by rw [← Category.assoc, Scheme.isoOfEq_inv_ι])
      ⟨projectionComplementCover⟩ ⟨projectionUnionCover⟩ 11
      (H_dR_equiv projectionUnionStructure ⟨projectionUnionCover⟩ projectionUnionCover 11
        (projectionConnectingClass u)) =
      H_dR_pullback (complementIntersectionIso_comp_structure sAmbientP5L
        monicComplementUnion projectiveProjectionNeighbourhood)
        ⟨projectionComplementCover⟩ ⟨monicQuad.CovUV⟩ 11
        (H_dR_equiv firstStructure ⟨monicQuad.CovUV⟩ monicQuad.CovUV 11 (firstConnectingClass u)) := by
  have h := congrArg (H_dR_pullback (complementIntersectionIso_comp_structure sAmbientP5L
    monicComplementUnion projectiveProjectionNeighbourhood)
    ⟨projectionComplementCover⟩ ⟨monicQuad.CovUV⟩ 11) (projectionConnectingClass_transport u)
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp
    (complementIntersectionIso_comp_structure sAmbientP5L monicComplementUnion projectiveProjectionNeighbourhood)
    projectionQuadIso.overX ⟨projectionComplementCover⟩ ⟨monicQuad.CovUV⟩ ⟨projectionUnionCover⟩ 11] at h
  exact (LinearMap.congr_fun (H_dR_pullback_hom_congr projection_global_inverse_eq
    ((Category.assoc _ _ _).trans
      ((congrArg (fun f ↦ (complementIntersectionIso monicComplementUnion projectiveProjectionNeighbourhood).hom ≫ f)
        projectionQuadIso.overX).trans
        (complementIntersectionIso_comp_structure sAmbientP5L monicComplementUnion projectiveProjectionNeighbourhood)))
    (by rw [← Category.assoc, Scheme.isoOfEq_inv_ι])
    ⟨projectionComplementCover⟩ ⟨projectionUnionCover⟩ 11)
      (H_dR_equiv projectionUnionStructure ⟨projectionUnionCover⟩ projectionUnionCover 11
        (projectionConnectingClass u))).symm.trans h

def projectionPositiveBoundary12
    (b : H_dR (projectionMonicComplement.ι ≫ projectionStructure) ⟨projectionComplementCover⟩ 11) :
    H_dR_support (j := projectionMonicComplement.ι) (sX := projectionStructure) rfl
      (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionComplementCover⟩ 12 :=
  degree11to12 (fun n ↦ H_dR_support (j := projectionMonicComplement.ι) (sX := projectionStructure) rfl
    (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionComplementCover⟩ n)
    (positiveConnecting (jV := projectionMonicComplement.ι) (sX := projectionStructure) rfl
      (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionComplementCover⟩ 11 b)

def projectionGlobalMV (a : MonicOverlapSupport) :=
  globalMV12 projectionInclusion projectionStructure (projectionLabel 0) (projectionLabel 1)
    projectionMonicComplement projectionAmbient_union_open projectionComplement_union_open
    (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionComplementCover⟩ a

theorem projectionGlobalMV_boundary_raw (u : B) :
    projectionGlobalMV (monicOverlapFractionClass u) =
      -projectionPositiveBoundary12
        (H_dR_pullback (f := (projectiveProjectionNeighbourhood.toScheme.isoOfEq
            projectionComplement_union_open).inv)
          (by rw [← Category.assoc, Scheme.isoOfEq_inv_ι])
          ⟨projectionComplementCover⟩ ⟨projectionUnionCover⟩ 11
          (H_dR_equiv projectionUnionStructure ⟨projectionUnionCover⟩ projectionUnionCover 11
            (projectionConnectingClass u))) := by
  have hi := (monicOverlapFractionClass_boundary u).trans
    (supportEquiv_boundary10_raw projectionInclusion projectionStructure
      (projectionOverlapLabel) (projectionOverlapClass u)).symm
  have hb := supportSystemGlobalBoundary12 projectionInclusion projectionStructure
    (projectionLabel 0) (projectionLabel 1) projectionMonicComplement
    projectionAmbient_union_open projectionComplement_union_open
    (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionComplementCover⟩ (projectionOverlapClass u)
  exact (congrArg projectionGlobalMV hi).trans hb

attribute [local semireducible] affineIntersectionCoverSystem

theorem monicMayerVietorisConnecting_global_map :
    monicMayerVietorisConnecting = (monicSupportExcision 12).symm.toLinearMap.comp
      (globalMV12LinearMap projectionInclusion projectionStructure (projectionLabel 0) (projectionLabel 1)
        projectionMonicComplement projectionAmbient_union_open projectionComplement_union_open
        (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionComplementCover⟩) := by
  unfold monicMayerVietorisConnecting
  exact supportSystemMayerVietoris_global_cast12_map projectionInclusion projectionStructure
    (projectionLabel 0) (projectionLabel 1) ⊤ projectionLabel_sup projectionMonicComplement
    projectionAmbient_union_open projectionComplement_union_open
    (affineIntersection_open_top projectiveProjectionCover)
    (by change projectionMonicComplement ⊓ finiteBasisOpen
          (affineIntersectionHom projectiveProjectionCover) ⊤ = projectionMonicComplement
        rw [affineIntersection_open_top, inf_top_eq])
    (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionComplementCover⟩
    (monicSupportExcision 12) _
    (finiteAffineGlobalSupportEquiv_eq projectiveProjectionCover projectionMonicComplement
      projectionComplementCover projectionStructure
      (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionComplementCover⟩ 12)

attribute [local irreducible] affineIntersectionCoverSystem

theorem monicMayerVietorisConnecting_global (a : MonicOverlapSupport) :
    monicMayerVietorisConnecting a = (monicSupportExcision 12).symm (projectionGlobalMV a) := by
  have h := DFunLike.congr_fun monicMayerVietorisConnecting_global_map a
  exact h.trans (congrArg (monicSupportExcision 12).symm
    (globalMV12LinearMap_apply projectionInclusion projectionStructure
      (projectionLabel 0) (projectionLabel 1) projectionMonicComplement
      projectionAmbient_union_open projectionComplement_union_open
      (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionComplementCover⟩ a))

end ProjectionUnionBoundary

section FinalImageAssembly

theorem δ_MV_of_boundary (a : MonicOverlapSupport)
    (c : H_dR firstStructure ⟨monicQuad.CovUV⟩ 11)
    (ha : monicMayerVietorisConnecting a = (monicSupportExcision 12).symm
      (-projectionPositiveBoundary12
        (H_dR_pullback (complementIntersectionIso_comp_structure sAmbientP5L
          monicComplementUnion projectiveProjectionNeighbourhood)
          ⟨projectionComplementCover⟩ ⟨monicQuad.CovUV⟩ 11 c))) :
    δ_MV a = -degree11to12 (fun k ↦ H_dR sAmbientP5L hAmbientP5L k)
      (H_dR_mayerVietoris sAmbientP5L monicComplement_sup_projectionNeighbourhood
        hAmbientP5L ⟨monicQuad.CovUV⟩ monicQuad 11 c) := by
  change H_dR_support_to_H_dR (j := monicComplementUnion.ι) (sX := sAmbientP5L)
    rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12 (monicMayerVietorisConnecting a) = _
  rw [ha, map_neg, map_neg]
  exact congrArg Neg.neg (openComplementExcision_forget_canonical (K := GenericField)
    sAmbientP5L monicComplement_sup_projectionNeighbourhood hAmbientP5L ⟨monicComplementFourCover⟩
    (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨monicQuad.CovUV⟩
    ⟨projectionComplementCover⟩ monicQuad c)

def mvImageUnit : GenericFieldˣ := -1

theorem mvImageUnit_value : (mvImageUnit : GenericField) = -1 := rfl

theorem δ_MV_monicOverlapFractionClass (u : QcrGysinBTMonicCover.B) :
    H_dR_pullback productInverseChange_comp_structure hAmbientP5L hAmbientP5L 12
      (δ_MV (monicOverlapFractionClass u)) =
      (mvImageUnit : GenericField) •
        monicFractionClass monicHomogPoly concreteMonicData canonicalPfaffianTwoForm
          (boundedNumeratorOfB u) := by
  have hg := (projectionGlobalMV_boundary_raw u).trans
    (congrArg (fun c ↦ -projectionPositiveBoundary12 c) (projectionConnectingClass_global u))
  have ha := (monicMayerVietorisConnecting_global (monicOverlapFractionClass u)).trans
    (congrArg (monicSupportExcision 12).symm hg)
  have hδ := δ_MV_of_boundary (monicOverlapFractionClass u)
    (H_dR_equiv firstStructure ⟨monicQuad.CovUV⟩ monicQuad.CovUV 11 (firstConnectingClass u)) ha
  have hδ' := hδ.trans (congrArg Neg.neg (H_dR_mayerVietoris_onCover11_output (K := GenericField)
    sAmbientP5L monicComplement_sup_projectionNeighbourhood hAmbientP5L ⟨monicQuad.CovUV⟩
    monicQuad originalSixCover rfl (firstConnectingClass u)))
  rw [hδ', map_neg, mvImageUnit_value, neg_one_smul]
  exact congrArg Neg.neg (monicDouble_suspension_pullback u)

theorem δ_MV_regularNumerator
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    H_dR_pullback productInverseChange_comp_structure hAmbientP5L hAmbientP5L 12
      (δ_MV (monicOverlapFractionClass (regularNumerator θ))) =
      (mvImageUnit : GenericField) •
        QcrGysinBTMonicTraceEval.concreteMonicFractionClass θ := by
  exact δ_MV_monicOverlapFractionClass (regularNumerator θ)

end FinalImageAssembly

end BoundaryTransport

end QcrGysinBTMVImageDone

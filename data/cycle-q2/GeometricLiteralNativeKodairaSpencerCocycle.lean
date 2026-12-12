import Proposal.GeometricLiteralProjectiveIntersectionComplex
import Proposal.GeometricLocalizedDifferentials
import Proposal.GeometricLiteralNativeTangentEvaluation

/-!
# The Kodaira–Spencer cocycle in the tangent sheaf

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Native intersection restrictions are actual localizations

For a nonempty native source intersection, restriction to a further
intersection inverts the standard degree-zero homogeneous fraction.
The actual localization theorem for Kähler modules consequently shows
that linear contractions on the larger intersection are determined by
their values on differentials from the original intersection ring.
-/

noncomputable section

namespace CycleQ2LiteralNativeRestrictionLocalization

open HomogeneousLocalization CycleQ2CartierSurfaceGrading
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionComplex

attribute [local instance] CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule

def restrictionElement (s t : Finset Vertex) : ClosedRing s :=
  Away.isLocalizationElem (closedProduct_homogeneous s) (closedProduct_homogeneous (t \ s))

theorem closedRestriction_isLocalization {s t : Finset Vertex} (hst : s ⊆ t) (hs : s.Nonempty) :
    letI := (closedRestrictionAlgHom hst).toRingHom.toAlgebra
    IsLocalization.Away (restrictionElement s t) (ClosedRing t) := by
  exact Away.isLocalization_mul (closedProduct_homogeneous s) (closedProduct_homogeneous (t \ s))
    (closedProduct_factor hst) (Nat.ne_of_gt (productDegree_pos hs))

theorem nativeDifferential_ext {s t : Finset Vertex} (hst : s ⊆ t) (hs : s.Nonempty)
    (f g : KaehlerDifferential ℂ (ClosedRing t) →ₗ[ClosedRing t] ClosedRing t)
    (h : ∀ a : ClosedRing s,
      f (KaehlerDifferential.D ℂ (ClosedRing t) (closedRestrictionAlgHom hst a)) =
        g (KaehlerDifferential.D ℂ (ClosedRing t) (closedRestrictionAlgHom hst a))) : f = g := by
  let := (closedRestrictionAlgHom hst).toRingHom.toAlgebra
  let : IsScalarTower ℂ (ClosedRing s) (ClosedRing t) :=
    IsScalarTower.of_algHom (closedRestrictionAlgHom hst)
  let : IsLocalization.Away (restrictionElement s t) (ClosedRing t) :=
    closedRestriction_isLocalization hst hs
  apply LinearMap.restrictScalars_injective (ClosedRing s)
  apply IsLocalizedModule.linearMap_ext (Submonoid.powers (restrictionElement s t))
    (KaehlerDifferential.map ℂ ℂ (ClosedRing s) (ClosedRing t)) (Algebra.linearMap (ClosedRing s) (ClosedRing t))
  apply Derivation.liftKaehlerDifferential_unique
  apply DFunLike.ext
  intro a
  change f (KaehlerDifferential.map ℂ ℂ (ClosedRing s) (ClosedRing t)
      (KaehlerDifferential.D ℂ (ClosedRing s) a)) =
    g (KaehlerDifferential.map ℂ ℂ (ClosedRing s) (ClosedRing t)
      (KaehlerDifferential.D ℂ (ClosedRing s) a))
  rw [KaehlerDifferential.map_D]
  exact h a

end CycleQ2LiteralNativeRestrictionLocalization

end

/-!
## The actual native tangent maps commute with restriction

The genuine local universal property detects equality of tangent sections
on the native affine ring. Localization of Kähler modules then proves
that compatible native derivations induce the same restricted tangent
section, on all subopens and all differential-sheaf sections.
-/

noncomputable section

namespace CycleQ2LiteralNativeTangentNaturality

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2GeometricDifferentialSheaf
  CycleQ2GeometricIntrinsicNormal CycleQ2GeometricDifferentialRestriction
  CycleQ2GeometricDifferentialChartTransport CycleQ2GeometricAffineChartSections
  CycleQ2GeometricAffineOverlap CycleQ2LiteralNativeDifferentialSections
  CycleQ2LiteralNativeTangentEvaluation CycleQ2LiteralNativeRestrictionLocalization

attribute [local instance] CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralNativeDifferentialSections.sectionComplexAlgebra
  CycleQ2LiteralNativeDifferentialSections.sectionComplexSMul
  CycleQ2LiteralNativeDifferentialSections.sectionComplexModule

local instance sectionRingSelfModule (U : Surface.Opens) :
    Module (CycleQ2GeometricSectionDifferentials.SectionRing Surface.sheaf U) Γ(Surface,U) :=
  inferInstanceAs (Module (CycleQ2GeometricSectionDifferentials.SectionRing Surface.sheaf U)
    (CycleQ2GeometricSectionDifferentials.SectionRing Surface.sheaf U))

theorem nativeTangent_ext (s : Finset Vertex) (hs : s.Nonempty)
    (x y : tangentSheaf.val.obj (op (closedOpen s)))
    (h : ∀ a : ClosedRing s,
      evaluateTangent (closedOpen s) x (nativeFormToSheaf s hs (KaehlerDifferential.D ℂ (ClosedRing s) a)) =
        evaluateTangent (closedOpen s) y (nativeFormToSheaf s hs (KaehlerDifferential.D ℂ (ClosedRing s) a))) : x = y := by
  apply (localLinearHomEquiv Surface.sheaf DifferentialSheaf structureModule (closedOpen s)).injective
  apply restrictedLift_unique Surface.sheaf globalCoefficient (closedOpen s) (structureModule.over (closedOpen s))
  apply chartDerivation_ext (nativeChart s hs)
    (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1) (nativeChart_coefficient s hs)
    (structureModule.over (closedOpen s))
  intro a
  change evaluateTangent (closedOpen s) x
      ((universalDifferential Surface.sheaf globalCoefficient).d
        (CycleQ2GeometricAffineChartSections.chartSection (nativeChart s hs) (chartTop (closedOpen s)) a)) =
    evaluateTangent (closedOpen s) y
      ((universalDifferential Surface.sheaf globalCoefficient).d
        (CycleQ2GeometricAffineChartSections.chartSection (nativeChart s hs) (chartTop (closedOpen s)) a))
  have ha := (nativeFormToSheaf_D s hs a).trans
    (congrArg ((universalDifferential Surface.sheaf globalCoefficient).d (X := op (closedOpen s)))
      (nativeChart_section s hs a).symm)
  exact (congrArg (evaluateTangent (closedOpen s) x) ha).symm.trans
    ((h a).trans (congrArg (evaluateTangent (closedOpen s) y) ha))

def nativeContraction (s : Finset Vertex) (hs : s.Nonempty)
    (x : tangentSheaf.val.obj (op (closedOpen s))) :
    KaehlerDifferential ℂ (ClosedRing s) →ₗ[ClosedRing s] ClosedRing s where
  toFun ω := (nativeSectionsAlgEquiv s hs).symm
    (evaluateTangent (closedOpen s) x (nativeFormToSheaf s hs ω))
  map_add' ω η := by rw [map_add, map_add, map_add]
  map_smul' a ω := by
    calc
      _ = (nativeSectionsAlgEquiv s hs).symm
          (evaluateTangent (closedOpen s) x
            (nativeSectionsAlgEquiv s hs a • nativeFormToSheaf s hs ω)) :=
        congrArg (fun z => (nativeSectionsAlgEquiv s hs).symm (evaluateTangent (closedOpen s) x z))
          (nativeFormToSheaf_smul s hs a ω)
      _ = (nativeSectionsAlgEquiv s hs).symm
          ((nativeSectionsAlgEquiv s hs a : Γ(Surface,closedOpen s)) •
            evaluateTangent (closedOpen s) x (nativeFormToSheaf s hs ω)) :=
        congrArg (nativeSectionsAlgEquiv s hs).symm
          ((evaluateTangent (closedOpen s) x).map_smul
            (nativeSectionsAlgEquiv s hs a : Γ(Surface,closedOpen s)) _)
      _ = _ := by
        change (nativeSectionsAlgEquiv s hs).symm
          (nativeSectionsAlgEquiv s hs a * _) = a * _
        rw [map_mul, AlgEquiv.symm_apply_apply]

theorem nativeContraction_injective (s : Finset Vertex) (hs : s.Nonempty) :
    Function.Injective (nativeContraction s hs) := by
  intro x y h
  apply nativeTangent_ext s hs x y
  intro a
  apply (nativeSectionsAlgEquiv s hs).symm.injective
  exact LinearMap.congr_fun h (KaehlerDifferential.D ℂ (ClosedRing s) a)

theorem nativeContraction_nativeTangent (s : Finset Vertex) (hs : s.Nonempty)
    (δ : Derivation ℂ (ClosedRing s) (ClosedRing s)) :
    nativeContraction s hs (nativeTangent s hs δ) = δ.liftKaehlerDifferential := by
  apply LinearMap.ext
  intro ω
  change (nativeSectionsAlgEquiv s hs).symm
    (evaluateTangent (closedOpen s) (nativeTangent s hs δ) (nativeFormToSheaf s hs ω)) = _
  rw [nativeTangent_on_form, AlgEquiv.symm_apply_apply]

theorem nativeContraction_restrict_on_forms {s t : Finset Vertex} (hst : s ⊆ t)
    (hs : s.Nonempty) (ht : t.Nonempty) (δ : Derivation ℂ (ClosedRing s) (ClosedRing s))
    (ω : KaehlerDifferential ℂ (ClosedRing s)) :
    nativeContraction t ht
        (tangentSheaf.val.map (homOfLE (closedOpen_mono hst)).op (nativeTangent s hs δ))
        (differentialMap (closedRestrictionAlgHom hst) ω) =
      closedRestrictionAlgHom hst (δ.liftKaehlerDifferential ω) := by
  apply (nativeSectionsAlgEquiv t ht).injective
  change (nativeSectionsAlgEquiv t ht) ((nativeSectionsAlgEquiv t ht).symm
    (evaluateTangent (closedOpen t)
      (tangentSheaf.val.map (homOfLE (closedOpen_mono hst)).op (nativeTangent s hs δ))
      (nativeFormToSheaf t ht (differentialMap (closedRestrictionAlgHom hst) ω)))) = _
  rw [AlgEquiv.apply_symm_apply]
  calc
    _ = evaluateTangent (closedOpen t)
        (tangentSheaf.val.map (homOfLE (closedOpen_mono hst)).op (nativeTangent s hs δ))
        (DifferentialSheaf.val.map (homOfLE (closedOpen_mono hst)).op (nativeFormToSheaf s hs ω)) :=
      congrArg (evaluateTangent (closedOpen t) _)
        (nativeFormToSheaf_restrict hst hs ht ω).symm
    _ = Surface.presheaf.map (homOfLE (closedOpen_mono hst)).op
        (evaluateTangent (closedOpen s) (nativeTangent s hs δ) (nativeFormToSheaf s hs ω)) :=
      localLinearHomEvaluate_restrict Surface.sheaf DifferentialSheaf structureModule
        (homOfLE (closedOpen_mono hst)) (nativeTangent s hs δ) (nativeFormToSheaf s hs ω)
    _ = Surface.presheaf.map (homOfLE (closedOpen_mono hst)).op
        (nativeSectionsAlgEquiv s hs (δ.liftKaehlerDifferential ω)) :=
      congrArg (Surface.presheaf.map (homOfLE (closedOpen_mono hst)).op)
        (nativeTangent_on_form s hs δ ω)
    _ = _ := nativeSectionsAlgEquiv_restrict hst hs ht _

theorem nativeTangent_restrict {s t : Finset Vertex} (hst : s ⊆ t) (hs : s.Nonempty) (ht : t.Nonempty)
    (δ : Derivation ℂ (ClosedRing s) (ClosedRing s)) (η : Derivation ℂ (ClosedRing t) (ClosedRing t))
    (h : ∀ a : ClosedRing s, closedRestrictionAlgHom hst (δ a) = η (closedRestrictionAlgHom hst a)) :
    tangentSheaf.val.map (homOfLE (closedOpen_mono hst)).op (nativeTangent s hs δ) =
      nativeTangent t ht η := by
  apply nativeContraction_injective t ht
  rw [nativeContraction_nativeTangent]
  apply nativeDifferential_ext hst hs
  intro a
  rw [← differentialMap_D (closedRestrictionAlgHom hst) a,
    nativeContraction_restrict_on_forms hst hs ht δ, differentialMap_D,
    δ.liftKaehlerDifferential_comp_D, η.liftKaehlerDifferential_comp_D]
  exact h a

end CycleQ2LiteralNativeTangentNaturality

end

/-!
## The actual native Kodaira--Spencer tangent-sheaf cocycle

The same original, faithfully normalized splitting differences now give
sections of the genuine internal Hom(Ω,O) sheaf. Compatibility of native
derivations under localization proves their actual sheaf restrictions.
Their additive cocycle therefore holds on every common subopen of the
original twelve-open cover.
-/

noncomputable section

namespace CycleQ2LiteralNativeKodairaSpencerCocycle

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2LiteralNativeKodairaSpencer
  CycleQ2LiteralNativeDifferentialSections CycleQ2LiteralNativeTangentEvaluation
  CycleQ2LiteralNativeTangentNaturality CycleQ2LiteralNativeGaugeSections
  CycleQ2LiteralNativeCupSectionValues

attribute [local instance] CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule

abbrev tangentAddSheaf := CycleQ2GeometricModuleLocalIso.addSheaf tangentSheaf

theorem evaluateTangent_add (U : Surface.Opens)
    (x y : tangentSheaf.val.obj (op U)) (ω : DifferentialSheaf.val.obj (op U)) :
    evaluateTangent U (x + y) ω = evaluateTangent U x ω + evaluateTangent U y ω := rfl

theorem nativeTangent_add (s : Finset Vertex) (hs : s.Nonempty)
    (δ η : Derivation ℂ (ClosedRing s) (ClosedRing s)) :
    nativeTangent s hs (δ + η) = nativeTangent s hs δ + nativeTangent s hs η := by
  apply nativeTangent_ext s hs
  intro a
  have hD (d : Derivation ℂ (ClosedRing s) (ClosedRing s)) :
      evaluateTangent (closedOpen s) (nativeTangent s hs d)
        (nativeFormToSheaf s hs (KaehlerDifferential.D ℂ (ClosedRing s) a)) =
        nativeSectionsAlgEquiv s hs (d a) :=
    (nativeTangent_on_form s hs d _).trans
      (congrArg (nativeSectionsAlgEquiv s hs) (d.liftKaehlerDifferential_comp_D a))
  rw [evaluateTangent_add, hD (δ + η), hD δ, hD η]
  exact map_add (nativeSectionsAlgEquiv s hs) (δ a) (η a)

theorem nativeKodairaSpencerSection_restrict {s t : Finset Vertex} (hst : s ⊆ t)
    (hs : s.Nonempty) (ht : t.Nonempty) (u v : Vertex) (hu : u ∈ s) (hv : v ∈ s) :
    res tangentAddSheaf (closedOpen_mono hst) (nativeKodairaSpencerSection s hs u v hu hv) =
      nativeKodairaSpencerSection t ht u v (hst hu) (hst hv) :=
  nativeTangent_restrict hst hs ht (vertexKodairaSpencer s u v hu hv)
    (vertexKodairaSpencer t u v (hst hu) (hst hv))
    (kodairaSpencer_restrict hst u.1 v.1 ⟨u.2,hu⟩ ⟨v.2,hv⟩)

theorem nativeKodairaSpencerSection_cocycle (s : Finset Vertex) (hs : s.Nonempty) (u v w : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    nativeKodairaSpencerSection s hs u w hu hw =
      nativeKodairaSpencerSection s hs u v hu hv + nativeKodairaSpencerSection s hs v w hv hw :=
  (congrArg (nativeTangent s hs) (vertexKodairaSpencer_cocycle s u v w hu hv hw)).trans
    (nativeTangent_add s hs _ _)

def kodairaSpencerValue (u v : Vertex) (W : Surface.Opens) (hu : W ≤ cover u) (hv : W ≤ cover v) :
    Sections tangentAddSheaf W :=
  res tangentAddSheaf (common_le_pair u v W hu hv)
    (nativeKodairaSpencerSection {u,v} (by simp) u v (by simp) (by simp))

theorem kodairaSpencerValue_restrict (u v : Vertex) {W V : Surface.Opens} (hVW : V ≤ W)
    (hu : W ≤ cover u) (hv : W ≤ cover v) :
    res tangentAddSheaf hVW (kodairaSpencerValue u v W hu hv) =
      kodairaSpencerValue u v V (hVW.trans hu) (hVW.trans hv) := res_comp tangentAddSheaf _ _ _

theorem kodairaSpencerValue_common (s : Finset Vertex) (hs : s.Nonempty) (u v : Vertex)
    (hu : u ∈ s) (hv : v ∈ s) (W : Surface.Opens) (hW : W ≤ closedOpen s)
    (hU : W ≤ cover u) (hV : W ≤ cover v) :
    kodairaSpencerValue u v W hU hV =
      res tangentAddSheaf hW (nativeKodairaSpencerSection s hs u v hu hv) := by
  have hpair : ({u,v} : Finset Vertex) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  rw [← nativeKodairaSpencerSection_restrict hpair (by simp) hs u v (by simp) (by simp)]
  exact (res_comp tangentAddSheaf _ _ _).symm

def kodairaSpencerOne : One tangentAddSheaf cover := fun u v =>
  kodairaSpencerValue u v (cover u ⊓ cover v) inf_le_left inf_le_right

theorem edgeValue_kodairaSpencerOne (u v : Vertex) (W : Surface.Opens)
    (hu : W ≤ cover u) (hv : W ≤ cover v) :
    edgeValue tangentAddSheaf cover kodairaSpencerOne u v W hu hv = kodairaSpencerValue u v W hu hv :=
  kodairaSpencerValue_restrict u v (le_inf hu hv) inf_le_left inf_le_right

theorem kodairaSpencerOne_closed : IsOneCocycle tangentAddSheaf cover kodairaSpencerOne := by
  intro u v w W hu hv hw
  change edgeValue tangentAddSheaf cover kodairaSpencerOne u w W hu hw =
    edgeValue tangentAddSheaf cover kodairaSpencerOne u v W hu hv +
      edgeValue tangentAddSheaf cover kodairaSpencerOne v w W hv hw
  rw [edgeValue_kodairaSpencerOne, edgeValue_kodairaSpencerOne, edgeValue_kodairaSpencerOne,
    kodairaSpencerValue_common {u,v,w} (by simp) u w (by simp) (by simp) W (common_le_triple u v w W hu hv hw),
    kodairaSpencerValue_common {u,v,w} (by simp) u v (by simp) (by simp) W (common_le_triple u v w W hu hv hw),
    kodairaSpencerValue_common {u,v,w} (by simp) v w (by simp) (by simp) W (common_le_triple u v w W hu hv hw),
    nativeKodairaSpencerSection_cocycle, map_add]

def kodairaSpencerCocycle : CartierCechCoverTransfer.OneCocycle tangentAddSheaf cover where
  val := kodairaSpencerOne
  condition u v w W hu hv hw := (kodairaSpencerOne_closed u v w W hu hv hw).symm

end CycleQ2LiteralNativeKodairaSpencerCocycle

end

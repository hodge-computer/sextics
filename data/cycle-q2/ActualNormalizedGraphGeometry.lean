import Proposal.ActualNormalizedCurveRestriction
import Proposal.GeometricMarkedFundamentalClass

/-!
# Retaining the actual normalized curve through the full graph construction

Elaborated with the pinned toolchain, after two repairs taken over from the corresponding
statements in `GeometricMarkedFundamentalClass.lean` (with Claude assistance). The declarations
up to and including `exists_compatible_marked_point_with_geometry` also pass the kernel check.
The kernel check of `exists_full_product_class_with_geometry` was stopped at a 6.5 GB memory
limit and is still pending.

The original normalization, marked point, and supported full graph are
retained together with the original valuation stalk and affine dimension
facts. Restriction injectivity therefore applies to that same curve.
The existence statements below follow the pinned construction verbatim,
with the two geometric facts carried through its witness tuple.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2ActualNormalizedGraphGeometry

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham

/-- Native geometry of the actual normalized parameter curve. -/
def Geometry (C : Scheme.{0}) : Prop :=
  ∃ hC : IsIntegral C,
    letI : IsIntegral C := hC
    (∀ x : C, ValuationRing (C.presheaf.stalk x)) ∧
    (∀ U : C.affineOpens, Ring.KrullDimLE 1 Γ(C,U.1))

/-- Injectivity for the original public restriction map on that same curve. -/
theorem H_dR_pullback_one_injective
    {k : Type} [Field k] [CharZero k] {C D : Scheme.{0}}
    [C.IsSeparated] [D.IsSeparated] [Nonempty D]
    (c : C ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (hC : Geometry C) (j : D ⟶ C) [IsOpenImmersion j]
    (hD : Nonempty (FinAffineCover D)) (hCover : Nonempty (FinAffineCover C)) :
    Function.Injective
      (H_dR_pullback (f := j) (sX := j ≫ c) (sY := c) rfl hD hCover 1) := by
  obtain ⟨hI, hv, hd⟩ := hC
  letI : IsIntegral C := hI
  exact CycleQ2CurveNormalGeometry.H_dR_pullback_one_injective c j hv hd hD hCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Order Set
open CycleQ2LiteralIncidenceRelativeSpread CycleQ2LiteralIncidenceNormalizedSlice
  CycleQ2LiteralIncidenceRelativeCompletion CycleQ2LiteralIncidenceRelativeCorrespondence
  CycleQ2LiteralIncidenceGenericCorrespondence CycleQ2IncidenceEtaleParameter
  CycleQ2GenericSmoothCurveGraph CycleQ2MarkedGenericCylinderDetector
  CycleQ2MarkedClosureBoundaryDimension CycleQ2MarkedImageDimensionLower
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2MarkedCylinderQuasiFinite

open CycleQ2LiteralIncidenceGenericModel (Fiber TimeFiber projection genericMorphism)
open CycleQ2LiteralIncidenceGenericSmoothCurve (testMap)
open CycleQ2LiteralIncidenceRelativeNormalization (normalizedMap toCompletion)

open CycleQ2MarkedGenericSurvives (SeedCompatible)

theorem exists_compatible_marked_point_with_geometry :
    ∃ (t : Fin 3 → ℂ), AlgebraicIndependent ℚ t ∧ ∃ (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V),
      ∃ (C : Scheme) (c : C ⟶ Spec (CommRingCat.of genericField)) (r : C ⟶ Completion V)
        (hc : r ≫ structureMap V = c ≫ CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint)
        (D : Scheme) (j : D ⟶ C) (a : D ⟶ Time toRaw V)
        (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V),
        SeedCompatible t V hV c r j a ∧ Geometry C ∧
        let m := fromTest V t r j a ha
        let g := target V t r c hc
        let B := (m.imageι ≫ g) '' (Set.range m.toImage)ᶜ
        IsIntegral C ∧ IsProper c ∧ SmoothOfRelativeDimension 1 c ∧
        (∃ q : C ⟶ CycleQ2LaurentProjectiveLine.line genericField, IsFinite q ∧ IsDominant q ∧
          q ≫ CycleQ2ProjectiveLineStructure.structureMap genericField = c) ∧
        IsOpenImmersion j ∧ IsDominant j ∧ SmoothOfRelativeDimension 1 (curveMap toRaw V t) ∧
        IsProper (m.imageι ≫ g) ∧ topologicalKrullDim B ≤ 1 ∧
        (2 : WithBot ℕ∞) ≤ topologicalKrullDim (Set.range (m ≫ g)) ∧
        ∃ z : TestSurface V t a, g.QuasiFiniteAt (m z) ∧ g (m z) ∉ B := by
  obtain ⟨t,ht,htrace,V,hV,hsCurve,U,hUA,hmark,hUI,hUK,hε,hq⟩ := CycleQ2MarkedParameterSpread.exists_detected
  obtain ⟨C,rK,hC,hp,hc₁,hvaluation,hdimension,hqCurve,D,k,j,hk,hkd,hj,hjd,hkj⟩ :=
    CycleQ2ActualNormalizedCurveRestriction.normalized_completion_with_geometry V U
  have hGeometry : Geometry C := ⟨hC, hvaluation, hdimension⟩
  let c := rK ≫ projection V
  let n := pullback.snd genericMorphism (normalizedMap V) ≫ toCompletion V
  let r := rK ≫ n
  let a := k ≫ ((testMap V) ⁻¹ᵁ U).ι ≫ testMap V
  have hc : r ≫ structureMap V = c ≫ CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint := by
    change (rK ≫ _ ≫ _) ≫ _ = (rK ≫ _) ≫ _
    simp only [Category.assoc]
    change rK ≫ pullback.snd _ _ ≫ normalizedMap V = rK ≫ pullback.fst _ _ ≫ genericMorphism
    rw [pullback.condition]
  have ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V := by
    change j ≫ rK ≫ n = _
    rw [← Category.assoc j rK,← hkj]
    simp only [a,n,Category.assoc,CycleQ2LiteralIncidenceGenericModel.inclusion,testMap,
      pullback.condition_assoc,CycleQ2LiteralIncidenceRelativeNormalization.open_toCompletion]
  have hCompat : SeedCompatible t V hV c r j a :=
    ⟨htrace,U,hUA,hmark,hUI,hUK,hε,rK,k,hk,hkd,rfl,hkj,rfl,rfl⟩
  have : LocallyQuasiFinite genericMorphism :=
    (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mpr
      (RingHom.quasiFinite_algebraMap.mpr (inferInstance : Algebra.QuasiFinite MonicRing genericField))
  have : LocallyQuasiFinite (testMap V) := by dsimp only [testMap]; infer_instance
  have : LocallyQuasiFinite a := by dsimp only [a]; infer_instance
  have hW' : Set.range a ⊆ (U : Set (Time toRaw V)) := by rintro _ ⟨w,rfl⟩; exact (k w).property
  obtain ⟨d,_⟩ := j.denseRange.exists_mem_open isOpen_univ (Set.univ_nonempty : (Set.univ : Set C).Nonempty)
  have : SmoothOfRelativeDimension 1 (pullback.fst a (curveMap toRaw V t)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback a (curveMap toRaw V t)).flip hsCurve
  have : SmoothOfRelativeDimension 1 (j ≫ c) := smoothOfRelativeDimension_comp 0 1 j c
  have hd := smoothOfRelativeDimension_comp 1 1 (pullback.fst a (curveMap toRaw V t)) (j ≫ c)
  obtain ⟨z,_,hrel⟩ := hq a hW' d
  have hz := marked_target_quasiFinite V t r c hc j a ha z hrel
  let m := fromTest V t r j a ha
  let g := target V t r c hc
  have : IsOpenImmersion m := MorphismProperty.of_isPullback (test_square V t r j a ha) inferInstance
  have : IsProper g := target_proper V t r c hc
  let B := (m.imageι ≫ g) '' (Set.range m.toImage)ᶜ
  have hB : topologicalKrullDim B ≤ 1 := (boundary_dimensions V t r c j a ha hc hsCurve).2
  let p := pullback.fst a (curveMap toRaw V t) ≫ j ≫ c
  have : SmoothOfRelativeDimension 2 p := hd
  have hdim (U : (TestSurface V t a).Opens) (hU : (U : Set (TestSurface V t a)).Nonempty) :
      (2 : WithBot ℕ∞) ≤ topologicalKrullDim U.toScheme :=
    by
      have : Nonempty U.toScheme := hU.to_subtype
      have : SmoothOfRelativeDimension 2 (U.ι ≫ p) := smoothOfRelativeDimension_comp 0 2 U.ι p
      exact CycleQ2SmoothDimensionLower.le_topologicalKrullDim 2 (U.ι ≫ p)
  obtain ⟨himage,w,hw,hout⟩ := dimension_and_outside_of_quasiFiniteAt (m ≫ g) z
    (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion.mpr hz) B hB hdim
  exact ⟨t,ht,V,hV,C,c,r,hc,D,j,a,ha,hCompat,hGeometry,hC,hp,hc₁,hqCurve,hj,hjd,hsCurve,inferInstance,hB,himage,w,
    Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion.mp hw,hout⟩

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open CycleQ2LiteralIncidenceRelativeSpread CycleQ2LiteralIncidenceNormalizedSlice
open CycleQ2LiteralIncidenceRelativeCompletion CycleQ2LiteralIncidenceRelativeCorrespondence
open CycleQ2LiteralIncidenceGenericCorrespondence CycleQ2GenericSmoothCurveGraph
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)
open CycleQ2ClosedGraphSupport (complement)
open CycleQ2MarkedClosureOpen (goodOpen)
open CycleQ2MarkedOpenGysin (Normalized)
open CycleQ2MarkedGenericSurvives (SeedCompatible)
open CycleQ2SurvivingProductGysin (SupportedClass)
open CycleQ2InjectiveCech (AbSheaf freeOpenMap)

local instance derived (X : TopCat.{0}) : HasDerivedCategory.{1} (AbSheaf X) :=
  HasDerivedCategory.standard _

theorem exists_full_product_class_with_geometry :
    ∃ (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
      (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
      (C : Scheme) (c : C ⟶ Spec (CommRingCat.of genericField))
      (r : C ⟶ Completion V) (hc : r ≫ structureMap V = c ≫ genericPoint)
      (D : Scheme) (j : D ⟶ C) (a : D ⟶ Time toRaw V)
      (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V),
      let m := fromTest V t r j a ha
      let g := target V t r c hc
      let b := m.imageι ≫ embeddingGeneric V t r c hc
      let q := productBase c ambientToField
      let π := pullback.snd c ambientToField
      let B := (m.imageι ≫ g) '' (Set.range m.toImage)ᶜ
      SeedCompatible t V hV c r j a ∧ Geometry C ∧
      IsIntegral C ∧ IsProper c ∧ SmoothOfRelativeDimension 1 c ∧
      (∃ f : C ⟶ CycleQ2LaurentProjectiveLine.line genericField, IsFinite f ∧ IsDominant f ∧
        f ≫ CycleQ2ProjectiveLineStructure.structureMap genericField = c) ∧
      IsOpenImmersion j ∧ IsDominant j ∧ SmoothOfRelativeDimension 1 (curveMap toRaw V t) ∧
      IsProper (b ≫ π) ∧
      topologicalKrullDim ((Set.range m.toImage)ᶜ : Set m.image) ≤ 1 ∧
      topologicalKrullDim B ≤ 1 ∧
      (2 : WithBot ℕ∞) ≤ topologicalKrullDim (Set.range (m ≫ g)) ∧
      ∃ (hm : IsOpenImmersion m.toImage) (hb : IsClosedImmersion b)
        (h₄ : SmoothOfRelativeDimension 4 q),
        letI := hm
        letI := hb
        letI := h₄
        ∃ w : TestSurface V t a, g.QuasiFiniteAt (m w) ∧ g (m w) ∉ B ∧
          ∃ Γ : SupportedClass q b, Γ ≠ 0 ∧
            Normalized q b (goodOpen b m.toImage)
              (CycleQ2NoetherianSupport.res (complement b)
                (show goodOpen b m.toImage ≤ ⊤ from le_top) Γ) ∧
            ∃ A : genericAmbient.Opens,
              Set.range CycleQ2GenericGraphFunctionStalk.functionPoint ⊆ (A : Set genericAmbient) ∧
              π ⁻¹ᵁ A ≤ complement b ∧
              let E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from genericProduct c)) 0
              E.map (freeOpenMap (show π ⁻¹ᵁ A ≤ ⊤ from le_top)) ≫
                E.map (CycleQ2SupportMV.π (complement b) ⊤) ≫ Γ = 0 := by
  obtain ⟨t,ht,V,hV,C,c,r,hc,D,j,a,ha,hCompatible,hGeometry,hC,hp,hc₁,hproj,hj,hjd,hs,
    _,hB,hd,w,hw,hout⟩ :=
    exists_compatible_marked_point_with_geometry
  letI : IsIntegral C := hC
  letI : IsProper c := hp
  letI : SmoothOfRelativeDimension 1 c := hc₁
  letI : IsOpenImmersion j := hj
  let m := fromTest V t r j a ha
  let G := embeddingGeneric V t r c hc
  let b := m.imageι ≫ G
  let q := productBase c ambientToField
  let π := pullback.snd c ambientToField
  letI : IsOpenImmersion m :=
    MorphismProperty.of_isPullback (test_square V t r j a ha) hj
  letI : NoetherianSpace (Graph V t r) :=
    CycleQ2LiteralIncidenceGenericModel.noetherian_of_proper (toCurve V t r ≫ c)
  letI : NoetherianSpace (TestSurface V t a) := m.isOpenEmbedding.isInducing.noetherianSpace
  letI : IsClosedImmersion b := inferInstanceAs (IsClosedImmersion (m.imageι ≫ G))
  letI : SmoothOfRelativeDimension 3 ambientToField := CycleQ2NativeGenericSmooth.ambient_smooth
  letI : IsProper ambientToField := CycleQ2NativeWeightedCover.ambient_proper
  letI : NoetherianSpace (genericProduct c) :=
    CycleQ2LiteralIncidenceGenericModel.noetherian_of_proper q
  letI : SmoothOfRelativeDimension 4 q := CycleQ2ProductFramedOpen.smooth_product c ambientToField 3
  have h : m.toImage ≫ b ≫ q =
      pullback.fst a (curveMap toRaw V t) ≫ (j ≫ c) := by
    change m.toImage ≫ (m.imageι ≫ G) ≫ pullback.fst c ambientToField ≫ c = _
    calc
      _ = m ≫ G ≫ pullback.fst c ambientToField ≫ c := by
        simp only [Category.assoc,Scheme.Hom.toImage_imageι_assoc]
      _ = m ≫ toCurve V t r ≫ c := by
        rw [show G ≫ pullback.fst c ambientToField ≫ c = toCurve V t r ≫ c from
          embeddingGeneric_toCurve_assoc V t r c hc c]
      _ = _ := by rw [← Category.assoc m,← (test_square V t r j a ha).w,Category.assoc]
  letI : SmoothOfRelativeDimension 2 (m.toImage ≫ b ≫ q) := by
    rw [h]
    letI : SmoothOfRelativeDimension 1 (pullback.fst a (curveMap toRaw V t)) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
        (IsPullback.of_hasPullback a (curveMap toRaw V t)).flip hs
    letI : SmoothOfRelativeDimension 1 (j ≫ c) := smoothOfRelativeDimension_comp 0 1 j c
    exact smoothOfRelativeDimension_comp 1 1 _ _
  have hdim := (CycleQ2MarkedClosureBoundaryDimension.boundary_dimensions
    V t r c j a ha hc hs).1
  obtain ⟨Γ,hΓ,hNorm⟩ :=
    CycleQ2MarkedClosureExtension.exists_nonzero_normalized q b m.toImage hdim w
  obtain ⟨A,hpoint,hoff⟩ := CycleQ2SeedCompatibleClosureClass.full_product_avoiding V t r c hc j a ha hs
  refine ⟨t,ht,V,hV,C,c,r,hc,D,j,a,ha,hCompatible,hGeometry,hC,hp,hc₁,hproj,hj,hjd,hs,
    inferInstance,hdim,hB,hd,inferInstance,inferInstance,inferInstance,w,hw,hout,
    Γ,hΓ,hNorm,A,hpoint,hoff,?_⟩
  exact CycleQ2MarkedFunctionPoint.forget_off b (π ⁻¹ᵁ A) hoff Γ

end CycleQ2ActualNormalizedGraphGeometry
end

#print axioms CycleQ2ActualNormalizedGraphGeometry.H_dR_pullback_one_injective
#print axioms CycleQ2ActualNormalizedGraphGeometry.exists_full_product_class_with_geometry

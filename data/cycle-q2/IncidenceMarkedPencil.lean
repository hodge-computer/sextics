import Proposal.GlobalIncidenceCup
import Proposal.IncidenceTraceExtensionMarked
import Proposal.IncidenceCurveIntegration
import Proposal.IncidenceFinitePencil
import Proposal.IncidenceLocalCurve
import Proposal.ActualNormalizedGraphGeometry
import Proposal.IncidenceAtlasCup
import Proposal.IncidencePencilLine
import Proposal.IncidenceTimeReduction
import Proposal.IncidenceGenericTest

/-!
# Regularity and nonvanishing of the marked pencil trace

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Testing the incidence trace on the marked chart

A single differential must account for the marked value, the generic cup
modulo exact forms, and regularity at the points omitted by the test open.
The restriction to a smaller affine can be chosen freely for the computation.
-/

noncomputable section

namespace CycleQ2IncidenceMarkedTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2IncidenceTraceExtension
open CycleQ2MarkedTimeDifferential (chartAlgebra)
open CycleQ2MarkedCoefficient (markedCoefficient tangentValue)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing toRaw)
open CycleQ2LiteralIncidenceRelativeSpread (Time timeMap curveMap)
open CycleQ2LiteralIncidenceGenericSmoothCurve (testMap)
open CycleQ2LiteralIncidenceGenericModel (inclusion projection)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericPoint)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2IncidenceCupFormula (theta)
open CycleQ2CurveCupRow (onAffine)
open CycleQ2GlobalIncidenceCup (exists_incidence_global_row)
open scoped KaehlerDifferential

local notation "K" => FractionRing MonicRing

variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (reg : ∀ i, ChartRegular t i)
  {C D : Scheme.{0}} [IsIntegral C] [C.IsSeparated] [Nonempty D] [D.IsSeparated]
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of K))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))
  {U : (Time toRaw V).Opens} (hU : IsAffineOpen U)
  [IsIntegral U.toScheme] [IsIntegral ((testMap V) ⁻¹ᵁ U).toScheme]
  (e : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ U.toScheme) (he : e ≫ U.ι = tangent V hV)
  (v : D ⟶ ((testMap V) ⁻¹ᵁ U).toScheme) [IsOpenImmersion v]
  (hv : v ≫ ((testMap V) ⁻¹ᵁ U).ι ≫ inclusion V ≫ projection V = j ≫ c)
  {X : Scheme.{0}} [Nonempty X] [IsAffine X] [X.IsSeparated] (f : X ⟶ D) [IsOpenImmersion f]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ O : C.affineOpens, Ring.KrullDimLE 1 Γ(C, O.1))
  (W : FinAffineCover C) [∀ i, Nonempty (W.open_ i)] (i : Fin W.m)
  (hi : ⊤ ≤ (f ≫ j) ⁻¹ᵁ W.open_ i)

local notation "covX" => Nonempty.intro (FinAffineCover.ofAffine X)
local notation "θ" => theta V t r c hc j a ha hs hD hT
local notation "η" => markedForm V hU c j v hv

attribute [local irreducible] H_dR H_dR_pullback genericClass onAffine theta

include hstalk hdim hi in
/-- The required value is the residue of the signed marked graph. The omitted
points alone need a regularity proof, even if the comparison with the incidence
class was made on a smaller affine. -/
theorem theta_ne_zero_of_marked_form :
    letI := chartAlgebra (timeMap toRaw V) U
    ∀ ω : Ω[markedRing V U⁄MonicRing],
      tangentValue V hV hU e he ω = markedCoefficient t ht V hV reg →
      (∀ x, x ∉ j.opensRange → RegularAt c x (η ω)) →
      genericClass c (f ≫ j) (onAffine ((f ≫ j) ≫ c) covX
        (H_dR_pullback (f := f) (Eq.symm (Category.assoc f j c)) covX hD 1 θ)) =
        (exactForms K (GenericField c) 1).mkQ (η ω) →
      θ ≠ 0 := by
  let := chartAlgebra (timeMap toRaw V) U
  intro ω hm hb hc'
  have hr (x : C) : RegularAt c x (η ω) := by
    by_cases hx : x ∈ j.opensRange
    · exact markedForm_regularOn V hU c j v hv ω x hx
    · exact hb x hx
  have h := exists_incidence_global_row V t r c hc j a ha hs hD hT f hstalk hdim W i hi
    (η ω) hr hc'
  exact h.1 (markedForm_ne_zero V hU c j v hv hV e he t ht reg ω hm)

end CycleQ2IncidenceMarkedTrace

end

/-!
## The pencil trace of the first incidence column at all omitted points

Use the closure of the test surface and the projection to the monic
threefold. The common pencil produces a nonempty family of traces of
the actual first upper column on the generic incidence curve. Every
sum of these traces with constant coefficients extends across the
complement of the test open.
-/

section

noncomputable section
namespace CycleQ2IncidenceBoundaryRegular

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham HodgeComputer.CechDeRham.IntegralTrace
open CycleQ2IncidenceTraceExtension CycleQ2CurveGenericSections
open CycleQ2IncidenceBoundaryTrace CycleQ2IncidenceBoundaryGenericFiber
open CycleQ2IncidenceBoundaryProjection CycleQ2IncidenceBoundaryDimension
open CycleQ2LiteralIncidenceRelativeSpread CycleQ2LiteralIncidenceNormalizedSlice
  CycleQ2LiteralIncidenceRelativeCompletion CycleQ2LiteralIncidenceGenericCorrespondence
  CycleQ2GenericSmoothCurveGraph
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2IncidenceTraceRow (column)

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  [IsIntegral C] [Nonempty D]
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))

local notation "m" => fromTest V t r j a ha
local notation "line" => CycleQ2ProjectiveLineStructure.structureMap genericField

open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2RelativeHodgePencil (lineMap)

include hs hstalk hdim in
/-- One finite projection works for every component of the generic incidence
curve and for every omitted point of the same normalized time curve.
Its line coordinate is the pencil of two explicit linear forms. -/
theorem exists_regular_projection_linear [Nonempty (TestSurface V t a)]
    (x₀ : C) (hx₀ : x₀ ∉ j.opensRange) :
    let p := 𝟙 (m).image ≫ (m).imageι ≫ toCurve V t r
    letI : IsProper p := inferInstance
    let q := spatialMap V t r c hc j a ha (𝟙 (m).image)
    let hq := spatialMap_over V t r c hc j a ha (𝟙 (m).image)
    ∃ (f : XL c p ⟶ pullback (fromGeneric c ≫ c) (line)) (_ : IsFinite f)
      (hf : f ≫ pullback.fst _ _ = pullback.snd p (fromGeneric c)),
      (∃ a₀ a₁ : Fin 4 → genericField, ∃ h,
        f ≫ pullback.snd _ _ = lineMap coeff (pullback.fst p (fromGeneric c) ≫ q) a₀ a₁ h) ∧
      let S := componentValues c p q hq gradientCover column f hf
      S.Nonempty ∧ ∀ ξ ∈ Submodule.span genericField S, ∀ x, x ∉ j.opensRange → RegularAt c x ξ := by
  let p := 𝟙 (m).image ≫ (m).imageι ≫ toCurve V t r
  let : IsProper p := inferInstanceAs (IsProper (𝟙 (m).image ≫ (m).imageι ≫ toCurve V t r))
  let q := spatialMap V t r c hc j a ha (𝟙 (m).image)
  have hq := spatialMap_over V t r c hc j a ha (𝟙 (m).image)
  obtain ⟨f, hfin, hf, hlinear, haff⟩ :=
    exists_simultaneous_projection_linear V t r c hc j a ha hs (𝟙 (m).image) x₀ hx₀
  refine ⟨f, hfin, hf, hlinear, ?_, ?_⟩
  · have : Algebra.FormallyEtale (Stalk c x₀) (GenericField c) :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := GenericField c)
        (nonZeroDivisors (Stalk c x₀))
    apply componentValues_nonempty c p q hq gradientCover column f hf
      (baseChangeKaehlerBasis (stalkBasis c hstalk hdim x₀))
    have h : p = (m).imageι ≫ toCurve V t r := Category.id_comp _
    exact (congrArg (fun w : (m).image ⟶ C => 1 ≤ topologicalKrullDim (XL c w)) h).mpr
      (generic_dimension V t r c j a ha hs)
  · intro ξ hξ x hx
    obtain ⟨b, hfb, hb, _, hbs⟩ := haff x hx
    let b' : pullback p (C.fromSpecStalk x) ⟶ pullback (localMap c x ≫ c) (line) := b
    let : IsFinite b' := hfb
    exact regularAt_pencil c p q hq gradientCover column f hf j hstalk hdim x hx b' hb hbs ξ hξ

include hs hstalk hdim in
/-- One finite projection works for every component of the generic incidence
curve and for every omitted point of the same normalized time curve. -/
theorem exists_regular_projection [Nonempty (TestSurface V t a)]
    (x₀ : C) (hx₀ : x₀ ∉ j.opensRange) :
    let p := 𝟙 (m).image ≫ (m).imageι ≫ toCurve V t r
    letI : IsProper p := inferInstance
    let q := spatialMap V t r c hc j a ha (𝟙 (m).image)
    let hq := spatialMap_over V t r c hc j a ha (𝟙 (m).image)
    ∃ (f : XL c p ⟶ pullback (fromGeneric c ≫ c) (line)) (_ : IsFinite f)
      (hf : f ≫ pullback.fst _ _ = pullback.snd p (fromGeneric c)),
      let S := componentValues c p q hq gradientCover column f hf
      S.Nonempty ∧ ∀ ξ ∈ Submodule.span genericField S, ∀ x, x ∉ j.opensRange → RegularAt c x ξ := by
  obtain ⟨f, hfin, hf, _, h⟩ :=
    exists_regular_projection_linear V t r c hc j a ha hs hstalk hdim x₀ hx₀
  exact ⟨f, hfin, hf, h⟩

end CycleQ2IncidenceBoundaryRegular

end

/-!
### A common projection for the marked trace test

The finite projection is chosen before the differential. For this
projection it suffices to compare the differential on the marked
chart to the generic component traces and to the generic image of
the incidence cup. There are no remaining stalk conditions in this test.
-/

noncomputable section
namespace CycleQ2IncidenceBoundaryRegular

open CategoryTheory.Limits CycleQ2IncidenceBoundaryGenericFiber
open CycleQ2IncidenceBoundaryTrace CycleQ2IncidenceBoundaryProjection
open CycleQ2GenericSmoothCurveGraph (fromTest toCurve)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2IncidenceTraceRow (column)
open CycleQ2IncidenceMarkedTrace (theta_ne_zero_of_marked_form)
open CycleQ2IncidenceBoundaryPoint (exists_of_chart)
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2IncidenceTraceExtension
open CycleQ2MarkedTimeDifferential (chartAlgebra)
open CycleQ2MarkedCoefficient (markedCoefficient tangentValue)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing toRaw)
open CycleQ2LiteralIncidenceRelativeSpread (Time timeMap curveMap)
open CycleQ2LiteralIncidenceGenericSmoothCurve (testMap)
open CycleQ2LiteralIncidenceGenericModel (inclusion projection)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericPoint)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2IncidenceCupFormula (theta)
open CycleQ2CurveCupRow (onAffine)
open CycleQ2GenericHodgeModel (genericHodgeIso_over)
open CycleQ2GeometricHodgeThreefold (toBase)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2IncidenceTraceRow (coordinates coefficientTrace)
open CycleQ2IncidenceSupported (incidenceAtlas common_cover modelRow modelRow_descent modelCup_on_descent)
attribute [local instance] CycleQ2SharedNativeTraceLinear.separated
open scoped KaehlerDifferential

local notation "K" => FractionRing MonicRing

open CycleQ2MarkedGenericSurvives (SeedCompatible)
open CycleQ2ActualNormalizedGraphGeometry (exists_compatible_marked_point_with_geometry)
open CycleQ2MarkedCoefficient (markedCoefficient_ne_zero)

/-- The marked construction supplies a generic pencil on the same curve.
At least one field component exists, and all the component traces are
regular at every omitted point. Nonvanishing here concerns the marked
coefficient, before comparison with the generic values. -/
theorem exists_marked_pencil :
    ∃ (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
      (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) (reg : ∀ i, ChartRegular t i)
      (C D : Scheme.{0}) (_ : IsIntegral C) (r : C ⟶ Completion V)
      (c : C ⟶ Spec (CommRingCat.of K)) (hc : r ≫ structureMap V = c ≫ genericPoint)
      (j : D ⟶ C) (a : D ⟶ Time toRaw V)
      (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V)
      (_ : IsOpenImmersion j) (_ : IsProper c) (_ : SmoothOfRelativeDimension 1 c)
      (_ : SmoothOfRelativeDimension 1 (curveMap toRaw V t)),
      SeedCompatible t V hV c r j a ∧ markedCoefficient t ht V hV reg ≠ 0 ∧
      let m := fromTest V t r j a ha
      let p := 𝟙 m.image ≫ m.imageι ≫ toCurve V t r
      letI : IsProper p := inferInstance
      let q := spatialMap V t r c hc j a ha (𝟙 m.image)
      let hq := spatialMap_over V t r c hc j a ha (𝟙 m.image)
      ∃ (b : XL c p ⟶ pullback (fromGeneric c ≫ c) (CycleQ2ProjectiveLineStructure.structureMap K))
        (_ : IsFinite b) (hb : b ≫ pullback.fst _ _ = pullback.snd p (fromGeneric c)),
        let S := componentValues c p q hq gradientCover column b hb
        S.Nonempty ∧ ∀ ξ ∈ Submodule.span K S, ∀ x, x ∉ j.opensRange → RegularAt c x ξ := by
  obtain ⟨t, ht, V, hV, C, c, r, hc, D, j, a, ha, seed, ⟨hC, hs, hd⟩,
    _, hp, hc₁, _, hj, _, hsm, _, _, _, z, _⟩ := exists_compatible_marked_point_with_geometry
  obtain ⟨reg, _⟩ := seed.1
  let : Nonempty (CycleQ2GenericSmoothCurveGraph.TestSurface V t a) := ⟨z⟩
  let : Nonempty D := ⟨pullback.fst a (curveMap toRaw V t) z⟩
  obtain ⟨x, hx⟩ := CycleQ2IncidenceBoundaryPoint.exists_of_seed t V hV c r j a seed
  exact ⟨t, ht, V, hV, reg, C, D, hC, r, c, hc, j, a, ha, hj, hp, hc₁, hsm, seed,
    markedCoefficient_ne_zero t ht V hV reg,
    exists_regular_projection V t r c hc j a ha hsm hs hd x hx⟩

variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (reg : ∀ i, ChartRegular t i)
  {C D : Scheme.{0}} [IsIntegral C] [C.IsSeparated] [Nonempty D] [D.IsSeparated]
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of K))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))
  {U : (Time toRaw V).Opens} (hU : IsAffineOpen U)
  [IsIntegral U.toScheme] [IsIntegral ((testMap V) ⁻¹ᵁ U).toScheme]
  (e : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ U.toScheme) (he : e ≫ U.ι = tangent V hV)
  (v : D ⟶ ((testMap V) ⁻¹ᵁ U).toScheme) [IsOpenImmersion v]
  (hv : v ≫ ((testMap V) ⁻¹ᵁ U).ι ≫ inclusion V ≫ projection V = j ≫ c)
  {X : Scheme.{0}} [Nonempty X] [IsAffine X] [X.IsSeparated] (f : X ⟶ D) [IsOpenImmersion f]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ O : C.affineOpens, Ring.KrullDimLE 1 Γ(C, O.1))
  (W : FinAffineCover C) [∀ i, Nonempty (W.open_ i)] (i : Fin W.m)
  (hi : ⊤ ≤ (f ≫ j) ⁻¹ᵁ W.open_ i)

local notation "covX" => Nonempty.intro (FinAffineCover.ofAffine X)
local notation "θ" => theta V t r c hc j a ha hs hD hT
local notation "η" => markedForm V hU c j v hv

attribute [local irreducible] H_dR H_dR_pullback genericClass onAffine theta

local notation "m" => fromTest V t r j a ha
local notation "line" => CycleQ2ProjectiveLineStructure.structureMap K

local notation "s" => (f ≫ j) ≫ c
local notation "M" => KProdData.ofPullback (s) (toBase coeff)
local notation "Q" => pullback.fst (s) (toBase coeff) ≫ (s)
local notation "prodCover" => KProdData.cover (M) (FinAffineCover.ofAffine X) coordinates
local notation "F" => KProdHom.ofPullbacks (Eq.symm (Category.assoc f j c)) genericHodgeIso_over
local notation "L" => incidenceAtlas V t r c hc j a ha hs

include hstalk hdim hi in
/-- Choose the pencil and an explicit Čech descent of the normalized cup.
For a marked differential whose generic value is a sum of component traces,
the remaining comparison takes place in the ordinary module of one-forms
of the time function field, with no stalk hypotheses on that differential. -/
theorem exists_pencil_test
    [Nonempty (CycleQ2GenericSmoothCurveGraph.TestSurface V t a)] :
    let p := 𝟙 (m).image ≫ (m).imageι ≫ toCurve V t r
    letI : IsProper p := inferInstance
    let q := spatialMap V t r c hc j a ha (𝟙 (m).image)
    let hq := spatialMap_over V t r c hc j a ha (𝟙 (m).image)
    ∃ (b : XL c p ⟶ pullback (fromGeneric c ≫ c) (line)) (_ : IsFinite b)
      (hb : b ≫ pullback.fst _ _ = pullback.snd p (fromGeneric c)),
      let S := componentValues c p q hq gradientCover column b hb
      S.Nonempty ∧
      ∃ (A : FinAffineCover (pullback (s) (toBase coeff))) (ν : Refinement (prodCover) A)
        (ρ : Fin A.m → Fin (L).V.m) (hρ : ∀ k, A.open_ k ≤ (F).fP ⁻¹ᵁ (L).V.open_ (ρ k))
        (σ : Fin A.m → Fin gradientCover.m) (hσ : ∀ k, A.open_ k ≤ (M).π₂ ⁻¹ᵁ gradientCover.open_ (σ k))
        (w : cechObj (Q) (prodCover).open_ 4 3) (d : cechObj (Q) A.open_ 4 2),
      cechDiff (Q) (prodCover).open_ 4 3 w = 0 ∧
      ν.cochainMap 4 3 w - modelRow V t r c hc j a ha hs f A ρ hρ σ hσ =
        cechDiff (Q) A.open_ 4 2 d ∧
      letI := chartAlgebra (timeMap toRaw V) U
      ∀ ω : Ω[markedRing V U⁄MonicRing],
        tangentValue V hV hU e he ω = markedCoefficient t ht V hV reg →
        η ω ∈ Submodule.span K S →
        genericForm c (f ≫ j)
          ((M).traceRow (FinAffineCover.ofAffine X) coordinates (0 : Fin 1) coefficientTrace 1 w) -
            η ω ∈ exactForms K (GenericField c) 1 →
        θ ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_of_chart V hU c j v hv
  obtain ⟨b, hfin, hb, hne, hreg⟩ :=
    exists_regular_projection V t r c hc j a ha hs hstalk hdim x hx
  obtain ⟨A, ν, ρ, σ, hρ, hσ⟩ := common_cover (F).fP (M).π₂ (L).V gradientCover (prodCover)
  obtain ⟨w, hw, d, hd⟩ := modelRow_descent V t r c hc j a ha hs f A ν ρ hρ σ hσ
  have hh := (modelCup_on_descent V t r c hc j a ha hs hD hT f A ν ρ hρ σ hσ w hw d hd).2
  refine ⟨b, hfin, hb, hne, A, ν, ρ, hρ, σ, hσ, w, d, hw, hd, ?_⟩
  let := chartAlgebra (timeMap toRaw V) U
  intro ω hω hS heq
  refine theta_ne_zero_of_marked_form V hV t ht reg r c hc j a ha hs hD hT hU e he v hv
    f hstalk hdim W i hi ω hω (hreg _ hS) ?_
  refine (congrArg (genericClass c (f ≫ j)) hh).trans ?_
  exact (genericClass_mkQ c (f ≫ j) _).trans ((Submodule.Quotient.eq _).mpr heq)

end CycleQ2IncidenceBoundaryRegular

end

end

section

/-!
## Nonvanishing on the finite pencil of the marked incidence family

The same time stalk has a map to the dual numbers and a fraction map to
the function field of the test curve. The former detects the first column
modulo the maximal ideal. The latter carries that column to the spatial
edge in the generic pencil calculation. This proves nonvanishing for
each component without any assumption on the family cohomology.
-/

noncomputable section

namespace CycleQ2IncidenceBoundaryRegular

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2IncidenceTraceExtension CycleQ2CurveGenericSections
open CycleQ2IncidenceBoundaryTrace CycleQ2IncidenceBoundaryGenericFiber
open CycleQ2IncidenceBoundaryProjection CycleQ2IncidenceBoundaryDimension
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField genericPoint)
open CycleQ2GenericSmoothCurveGraph (fromTest toCurve TestSurface)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2IncidenceTraceRow (column)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2MarkedGenericSurvives (SeedCompatible)
open CycleQ2MarkedParameterSpread (marked)
open CycleQ2MarkedTimeCohomology (timeComplex forgetTime)
open CycleQ2IncidenceTimeTrace (marked_stalk_properties exists_generic_generator logClass)
open CycleQ2IncidenceBoundaryColumn (edgeClass)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2RelativeHodgePencil (lineMap)
open scoped KaehlerDifferential

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  [IsIntegral C] [Nonempty D]
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (ht : AlgebraicIndependent ℚ t) (reg : ∀ i, ChartRegular t i)
  (hV : seedBasePoint ∈ V) (seed : SeedCompatible t V hV c r j a)

section Family

local notation "m" => fromTest V t r j a ha
local notation "p" => 𝟙 (Scheme.Hom.image (m)) ≫ Scheme.Hom.imageι (m) ≫ toCurve V t r
local notation "q" => spatialMap V t r c hc j a ha (𝟙 (Scheme.Hom.image (m)))
local notation "hq" => spatialMap_over V t r c hc j a ha (𝟙 (Scheme.Hom.image (m)))
local notation "Y" => XL c (p)
local notation "x₁" => pullback.fst (p) (fromGeneric c)
local notation "x₂" => pullback.snd (p) (fromGeneric c)
local notation "sZ" => (x₂) ≫ fromGeneric c ≫ c
local notation "sL" => fromGeneric c ≫ c
local notation "line" => CycleQ2ProjectiveLineStructure.structureMap genericField
local notation "L" => GenericField c
local notation "hsp" => spatial_over c (p) (q) (hq) (fromGeneric c)

include ht reg in
omit [IsOpenImmersion j] [Nonempty D] in
private theorem span_of_properties {B : Type} [CommRing B] [IsLocalRing B]
    (u : Spec (CommRingCat.of B) ⟶ Time toRaw V)
    (v : Spec (CommRingCat.of (L)) ⟶ D) (hv : v ≫ j = fromGeneric c)
    (b : B →+* DualNumber ℂ)
    (hb : Spec.map (CommRingCat.ofHom b) ≫ u = CycleQ2MarkedParameterSpread.tangent V hV)
    (φ : B →+* L) (hfrac : letI := φ.toAlgebra; IsFractionRing B L)
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫ u = v ≫ a)
    (h : CycleQ2IncidenceTimeTrace.MarkedStalkProperties t V u)
    (π : (Y) ⟶ pullback (sL) (line))
    (hπ : π ≫ pullback.fst (sL) (line) = (x₂)) :
    ∃ (W : FinAffineCover (Y)) (σ : Fin W.m → Fin gradientCover.m)
      (hσ : ∀ i, W.open_ i ≤ ((x₁) ≫ (q)) ⁻¹ᵁ gradientCover.open_ (σ i)),
      ∀ z : (timeComplex (sZ) (π ≫ pullback.fst (sL) (line)) W.open_ 2).H 1,
        ∃ d : L, d • (forgetTime (sZ) (π ≫ pullback.fst (sL) (line)) W.open_ 2).symm
          (edgeClass (hsp) W gradientCover σ hσ column) = z := by
  obtain ⟨hdom, hn, hfin, hd⟩ := h
  let := φ.toAlgebra
  exact exists_generic_generator V t r c hc j a ha u v hv hφ π hπ ht reg hV b hb hd

include hs ht reg seed in
/-- No finiteness or rank assumption remains on the marked family. -/
theorem marked_span (π : (Y) ⟶ pullback (sL) (line))
    (hπ : π ≫ pullback.fst (sL) (line) = (x₂)) :
    ∃ (W : FinAffineCover (Y)) (σ : Fin W.m → Fin gradientCover.m)
      (hσ : ∀ i, W.open_ i ≤ ((x₁) ≫ (q)) ⁻¹ᵁ gradientCover.open_ (σ i)),
      ∀ z : (timeComplex (sZ) (π ≫ pullback.fst (sL) (line)) W.open_ 2).H 1,
        ∃ d : L, d • (forgetTime (sZ) (π ≫ pullback.fst (sL) (line)) W.open_ 2).symm
          (edgeClass (hsp) W gradientCover σ hσ column) = z := by
  obtain ⟨v, hv⟩ := generic_lift c j
  obtain ⟨b, hb⟩ := CycleQ2IncidenceMarkedFraction.exists_dual V hV
  obtain ⟨_, φ, hfrac, hφ⟩ :=
    CycleQ2IncidenceMarkedFraction.exists_of_seed t V hV c r j a seed v hv
  exact @span_of_properties V t C D _ r c hc j a ha ht reg hV
    ((Time toRaw V).presheaf.stalk (marked V hV)) _ (CycleQ2IncidenceTimeTrace.marked_stalk_local V hV)
    ((Time toRaw V).fromSpecStalk (marked V hV)) v hv b hb φ hfrac hφ
    (marked_stalk_properties t ht V hV reg hs b hb) π hπ

variable [IsProper c] [SmoothOfRelativeDimension 1 c]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))

include hs ht reg seed hstalk hdim in
/-- A single linear pencil yields a nonempty set of nonzero component
traces. Each extends across all omitted points of the completed curve. -/
theorem marked_pencil [Nonempty (TestSurface V t a)] :
    letI : IsProper (p) := inferInstance
    ∃ (π : (Y) ⟶ pullback (sL) (line)) (_ : IsFinite π)
      (hπ : π ≫ pullback.fst _ _ = (x₂)),
      (∃ a₀ a₁ : Fin 4 → genericField, ∃ h,
        π ≫ pullback.snd _ _ = lineMap coeff ((x₁) ≫ (q)) a₀ a₁ h) ∧
      let S := componentValues c (p) (q) (hq) gradientCover column π hπ
      S.Nonempty ∧ (∀ ξ ∈ S, ξ ≠ 0) ∧
        ∀ ξ ∈ Submodule.span genericField S, ∀ x, x ∉ j.opensRange → RegularAt c x ξ := by
  let : IsProper (p) := inferInstance
  obtain ⟨x, hx⟩ := CycleQ2IncidenceBoundaryPoint.exists_of_seed t V hV c r j a seed
  obtain ⟨π, hfin, hπ, hlinear, hne, hreg⟩ :=
    exists_regular_projection_linear V t r c hc j a ha hs hstalk hdim x hx
  refine ⟨π, hfin, hπ, hlinear, hne, ?_, hreg⟩
  obtain ⟨W, σ, hσ, hg⟩ := marked_span V t r c hc j a ha hs ht reg hV seed π hπ
  intro ξ hξ
  exact (component_log c (p) (q) (hq) gradientCover column π hπ W σ hσ hg hξ).1

end Family

open CycleQ2ActualNormalizedGraphGeometry (exists_compatible_marked_point_with_geometry)
open CycleQ2MarkedCoefficient (markedCoefficient markedCoefficient_ne_zero)
local notation "K" => genericField

/-- The marked geometry giving a nonzero coefficient also gives a
nonzero differential on every field component of one common pencil. -/
theorem exists_nonzero_pencil :
    ∃ (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
      (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) (reg : ∀ i, ChartRegular t i)
      (C D : Scheme.{0}) (_ : IsIntegral C) (r : C ⟶ Completion V)
      (c : C ⟶ Spec (CommRingCat.of K)) (hc : r ≫ structureMap V =
        c ≫ CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint)
      (j : D ⟶ C) (a : D ⟶ Time toRaw V)
      (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V)
      (_ : IsOpenImmersion j) (_ : IsProper c) (_ : SmoothOfRelativeDimension 1 c)
      (_ : SmoothOfRelativeDimension 1 (curveMap toRaw V t)),
      SeedCompatible t V hV c r j a ∧ markedCoefficient t ht V hV reg ≠ 0 ∧
      let m := fromTest V t r j a ha
      let p := 𝟙 m.image ≫ m.imageι ≫ toCurve V t r
      letI : IsProper p := inferInstance
      let q := spatialMap V t r c hc j a ha (𝟙 m.image)
      let hq := spatialMap_over V t r c hc j a ha (𝟙 m.image)
      ∃ (b : XL c p ⟶ pullback (fromGeneric c ≫ c) (CycleQ2ProjectiveLineStructure.structureMap K))
        (_ : IsFinite b) (hb : b ≫ pullback.fst _ _ = pullback.snd p (fromGeneric c)),
        (∃ a₀ a₁ : Fin 4 → K, ∃ h,
          b ≫ pullback.snd _ _ = lineMap coeff (pullback.fst p (fromGeneric c) ≫ q) a₀ a₁ h) ∧
        let S := componentValues c p q hq gradientCover column b hb
        S.Nonempty ∧ (∀ ξ ∈ S, ξ ≠ 0) ∧
          ∀ ξ ∈ Submodule.span K S, ∀ x, x ∉ j.opensRange → RegularAt c x ξ := by
  obtain ⟨t, ht, V, hV, C, c, r, hc, D, j, a, ha, seed, ⟨hC, hs, hd⟩,
    _, hp, hc₁, _, hj, _, hsm, _, _, _, z, _⟩ := exists_compatible_marked_point_with_geometry
  obtain ⟨reg, _⟩ := seed.1
  let : Nonempty (CycleQ2GenericSmoothCurveGraph.TestSurface V t a) := ⟨z⟩
  let : Nonempty D := ⟨pullback.fst a (curveMap toRaw V t) z⟩
  exact ⟨t, ht, V, hV, reg, C, D, hC, r, c, hc, j, a, ha, hj, hp, hc₁, hsm, seed,
    markedCoefficient_ne_zero t ht V hV reg,
    marked_pencil V t r c hc j a ha hsm ht reg hV seed hs hd⟩

end CycleQ2IncidenceBoundaryRegular
end

end

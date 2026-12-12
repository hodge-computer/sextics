import Proposal.IncidencePencilLine
import Proposal.IncidenceTimeReduction
import Proposal.IncidenceGenericTest
import Proposal.IncidencePencilComparison

section

/-!
# Nonvanishing on the finite pencil of the marked incidence family

The same time stalk has a map to the dual numbers and a fraction map to
the function field of the test curve. The former detects the first column
modulo the maximal ideal. The latter carries that column to the spatial
edge in the generic pencil calculation. This proves nonvanishing for
each component without any assumption on the family cohomology.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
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

#print axioms CycleQ2IncidenceBoundaryRegular.marked_span
#print axioms CycleQ2IncidenceBoundaryRegular.marked_pencil
#print axioms CycleQ2IncidenceBoundaryRegular.exists_nonzero_pencil

end

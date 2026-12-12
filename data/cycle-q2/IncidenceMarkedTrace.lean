import Proposal.GlobalIncidenceCup
import Proposal.IncidenceTraceExtensionMarked

/-!
# Testing the incidence trace on the marked chart

A single differential must account for the marked value, the generic cup
modulo exact forms, and regularity at the points omitted by the test open.
The restriction to a smaller affine can be chosen freely for the computation.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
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

#print axioms CycleQ2IncidenceMarkedTrace.theta_ne_zero_of_marked_form

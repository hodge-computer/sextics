import Proposal.SharedNativeTraceLinear
import Proposal.GeometricGenericDoublePoleCover
import HodgeComputer.Constructions.CechDeRham.CornerSlant

/-!
# The canonical trace as a corner functional

The canonical trace `originalTrace` of the generic threefold is the section trace on the
intersection of the four coordinate charts of the monic model, transported along the model
isomorphism. This file records it as a corner functional of the shared library: on the model
(`modelCorner`) and, transported to the generic ambient threefold, on the image of the
coordinate cover (`genericCorner`). With `chartClass_kunnethPushforward` this describes the
curve-valued cup trace of `exists_incidence_cup_trace` on cochains: restricted to a chart of
the parameter curve and taken modulo exact one-forms, it is the slant corner functional of
`genericCorner` evaluated on a representative over the product cover.

Prepared for `fqlx` with AI assistance (Claude).
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2GenericTraceCorner

open CategoryTheory AlgebraicGeometry Limits HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K genericCoeff_vertex)
open CycleQ2MonicGenericSmooth (coeff explicit_projective_smooth)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField ambient_separated)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over)
open CycleQ2GenericHodgeCanonicalTrace (normalGradient_span)
open CycleQ2GenericSharedCanonicalTrace (modelTrace hasCoordinateCover originalTrace)

/-- Smoothness of the monic generic model. -/
local instance modelSmooth : SmoothOfRelativeDimension 3 (toBase coeff) :=
  explicit_projective_smooth

/-- Separatedness of the generic ambient threefold. -/
local instance ambientSeparated : genericAmbient.IsSeparated := ambient_separated

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

/-- The four coordinate charts of the monic model. -/
abbrev modelCover : FinAffineCover (threefold coeff) :=
  CycleQ2SharedNativeTraceLinear.coordinateCover coeff genericCoeff_vertex

/-- The section trace on the intersection of the four coordinate charts of the model, as a
corner functional in form degree three and Čech degree three. -/
def modelCorner : CornerFunctional (toBase coeff) modelCover 2 2 K where
  index := CycleQ2SharedNativeTraceLinear.I coeff genericCoeff_vertex
  toLinearMap :=
    CycleQ2SharedNativeTraceLinear.orderedSectionTrace coeff normalGradient_span genericCoeff_vertex
  exact := CycleQ2SharedNativeTraceLinear.orderedSectionTrace_differential coeff
    normalGradient_span genericCoeff_vertex
  face := CycleQ2SharedNativeTraceLinear.orderedSectionTrace_face coeff normalGradient_span
    genericCoeff_vertex

/-- The model trace is induced by the corner functional. -/
theorem modelTrace_eq_corner : modelTrace = modelCorner.onH_dR hasCoordinateCover 5 rfl :=
  rfl

/-- The image of the coordinate cover in the generic ambient threefold. -/
abbrev genericCover : FinAffineCover genericAmbient :=
  CycleQ2GenericDoublePoleAtlas.transport genericHodgeIso modelCover

/-- The section trace transported to the image of the four coordinate charts. -/
def genericCorner : CornerFunctional ambientToField genericCover 2 2 K :=
  modelCorner.comap (sY := ambientToField) genericHodgeIso_over genericCover id
    (fun k => (CycleQ2GenericDoublePoleAtlas.transport_preimage genericHodgeIso modelCover k).ge)

/-- **The canonical trace is induced by a corner functional** on any cover carrier. -/
theorem originalTrace_eq_corner (cov : Nonempty (FinAffineCover genericAmbient)) :
    originalTrace cov = genericCorner.onH_dR cov 5 rfl :=
  (CornerFunctional.comap_onH_dR modelCorner (sY := ambientToField) hasCoordinateCover cov
    genericHodgeIso_over genericCover id
    (fun k => (CycleQ2GenericDoublePoleAtlas.transport_preimage genericHodgeIso modelCover k).ge)
    5 rfl).symm

/-- **The curve-valued trace on cochains.** For a separated `K`-scheme `D` and a class `z` of
degree seven on `D × T`, the pushforward of `z` along the canonical trace, restricted to a
chart `i` of a cover of `D` and taken modulo exact one-forms, is the slant corner functional of
`genericCorner` evaluated on `z`. That functional reads the component of a representative over
the product cover on `D_i × T_{0123}` in Čech degree three and form degree four, and applies the
section trace to its `(1, 3)` summand. -/
theorem chartClass_traceKunnethPushforward {D : Scheme.{0}} [D.IsSeparated]
    (c : D ⟶ Spec (CommRingCat.of K)) (coverD : Nonempty (FinAffineCover D))
    (coverT : Nonempty (FinAffineCover genericAmbient))
    (covP : Nonempty (FinAffineCover (pullback c ambientToField)))
    (UD : FinAffineCover D) (i : Fin UD.m)
    (z : H_dR (pullback.fst c ambientToField ≫ c) covP (Int.ofNat 7)) :
    chartClass UD i 1 ((H_dR_equiv c coverD UD (Int.ofNat 1)).symm
        (kunnethPushforward (KProdData.ofPullback c ambientToField) coverD coverT covP 1 6
          (originalTrace coverT) z)) =
      ((KProdData.ofPullback c ambientToField).cornerSlant UD genericCover i genericCorner 1).onH_dR
        covP (1 + 5) rfl z := by
  rw [originalTrace_eq_corner coverT]
  exact chartClass_kunnethPushforward (KProdData.ofPullback c ambientToField) coverD coverT covP
    UD genericCover i genericCorner 1 5 rfl z

end CycleQ2GenericTraceCorner

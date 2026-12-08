import Proposal.GeometricRelativeColumn

/-! The marked two-form class on the first-order incidence curve.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2GeometricModuleLocalIso CycleQ2GeometricSheafLocalIso CycleQ2InjectiveCech
open CycleQ2FiniteCechHOne CycleQ2FiniteCechOrbitPullback CycleQ2FiniteInjectiveCech
open CycleQ2LiteralAbelJacobiQPullbackDerived (pullH pullH_cech)
open CycleQ2LiteralAbelJacobiQEvaluationTransport (alongSquare)
local instance (Z : Scheme.{0}) : HasExt.{1} (AbSheaf Z) := HasExt.standard _
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The underlying additive sheaf map of a module map into a pushforward. -/
abbrev additiveModuleMap {X Y : Scheme.{0}} (j : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (u : M ⟶ (Scheme.Modules.pushforward j).obj N) :
    addSheaf M ⟶ push j.base (addSheaf N) := (SheafOfModules.toSheaf Y.ringCatSheaf).map u

/-- Pulling a finite Čech class through a commutative triangle composes its coefficient maps. -/
private theorem pullH_alongSquare_cech {X G Y : Scheme.{0}} (r : X ⟶ G) (b : G ⟶ Y) (c : X ⟶ Y) (e : r ≫ b = c)
    {M : Y.Modules} {N : G.Modules} {P : X.Modules} (u : M ⟶ (Scheme.Modules.pushforward b).obj N)
    (v : N ⟶ (Scheme.Modules.pushforward r).obj P) {ι : Type} [Fintype ι] (U : ι → Y.Opens)
    (hU : (⨆ i, U i) = ⊤) (z : One (addSheaf M) U) (hz : IsOneCocycle _ U z) :
    pullH c.base (additiveModuleMap c (alongSquare r b c e u v)) 1 (cechOneClass U hU z hz) =
      pullH r.base (additiveModuleMap r v) 1 (pullH b.base (additiveModuleMap b u) 1 (cechOneClass U hU z hz)) := by
  subst c
  rw [pullH_cech, pullH_cech, pullH_cech]
  congr 1
  funext i j
  change ((Scheme.Modules.pushforwardCongr (rfl : r ≫ b = r ≫ b)).hom.app P).val.app (op (U i ⊓ U j))
    (v.val.app _ (u.val.app _ (z i j))) = _
  rw [CycleQ2LiteralAbelJacobiEvaluationChartTransport.pushforwardCongr_apply]
  change P.val.map (𝟙 _) _ = _
  simp
  rfl

open CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiEvaluationGlobal
  CycleQ2LiteralAbelJacobiEvaluationGerm CycleQ2LiteralAbelJacobiQPullbackDerived
  CycleQ2LiteralMovingResidueCurve CycleQ2LiteralMovingCurveDifferentialNonzero
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralAbelJacobiEvaluationFiber
  CycleQ2FirstOrderCurveSeedFiber

/-- The marked upper class already survives on the original first-order germ
as a class of two-forms, before contraction with the time tangent. -/
theorem marked_germ_class_ne_zero (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    pullH (germToTime t V hV).base (additiveModuleMap _ (toGerm t V hV)) 1
      (qHodge V t CycleQ2MarkedColumnSpread.markedClass) ≠ 0 := by
  intro h
  have hn := (CycleQ2MarkedColumnSpread.marked_trace t ht V hV hreg).2
  have re := pullH_cech (toThreefold V t).base (qAdd V t) CycleQ2MarkedGradientCover.patch
    CycleQ2MarkedGradientCover.cover CycleQ2MarkedColumnSpread.markedCochain CycleQ2MarkedColumnSpread.marked_closed
  change qHodge V t CycleQ2MarkedColumnSpread.markedClass = _ at re
  let q := toThreefold V t
  have eq := pullH_alongSquare_cech (seedCurveToFirstOrderCurve t) (germToTime t V hV) (seedToTime t V hV)
    (seed_germ_to_time t V hV) (toGerm t V hV) (germEvaluation t ht)
    (cover q.base CycleQ2MarkedGradientCover.patch) (cover_top _ _ CycleQ2MarkedGradientCover.cover)
    (pullOne q.base (qAdd V t) _ CycleQ2MarkedColumnSpread.markedCochain)
    (pullOne_closed _ _ _ _ CycleQ2MarkedColumnSpread.marked_closed)
  rw [← re] at eq
  change differentialTrace t hreg (pullH _ (additiveModuleMap _ (alongSquare _ _ _ _ _ _)) 1 _) ≠ 0 at hn
  have hseed := eq.trans ((congrArg _ h).trans (map_zero _))
  exact hn ((congrArg (differentialTrace t hreg) hseed).trans (map_zero _))

open CycleQ2FiniteCechDescent

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

abbrev markedGermCover := cover (germToTime t V hV).base
  (cover (toThreefold V t).base CycleQ2MarkedGradientCover.patch)

abbrev markedGermEdges := pullOne (germToTime t V hV).base (additiveModuleMap _ (toGerm t V hV)) _
  (pullOne (toThreefold V t).base (qAdd V t) _ CycleQ2MarkedColumnSpread.markedCochain)

/-- The pulled two-form row on the first-order curve admits no sheaf Čech primitive. -/
theorem markedGerm_no_primitive (ht : AlgebraicIndependent ℚ t)
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    ¬ ∃ p : CycleQ2FiniteCechDescent.Zero (addSheaf (germTwoForms t)) (markedGermCover t V hV),
      ∀ i j W hi hj, res _ hj (p j) - res _ hi (p i) =
        edgeValue _ (markedGermCover t V hV) (markedGermEdges t V hV) i j W hi hj := by
  rintro ⟨p, hp⟩
  have hn := marked_germ_class_ne_zero t ht V hV hreg
  change pullH _ (additiveModuleMap _ (toGerm t V hV)) 1
    (pullH _ (qAdd V t) 1 (cechOneClass CycleQ2MarkedGradientCover.patch
      CycleQ2MarkedGradientCover.cover CycleQ2MarkedColumnSpread.markedCochain
      CycleQ2MarkedColumnSpread.marked_closed)) ≠ 0 at hn
  rw [pullH_cech, pullH_cech] at hn
  exact hn (cechOneClass_eq_zero_of_primitive _ _ _ _ p hp)

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.marked_germ_class_ne_zero
#print axioms CycleQ2RelativeColumn.markedGerm_no_primitive

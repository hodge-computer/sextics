import Proposal.GeometricMarkedMovingTest
import Proposal.GeometricLiteralIncidenceTimeCurve
import Proposal.GeometricLiteralThreefoldDeformedTransition
import Proposal.GeometricLiteralThreefoldTestEdges
import Proposal.GeometricLiteralThreefoldChartVolume

/-! The actual relative sextic test edge specialized along the marked time map.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2LiteralThreefoldDeformedCocycle
open Module CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldResidueFrame CycleQ2LiteralThreefoldResidueMinors
  CycleQ2LiteralThreefoldDeformedTransition CycleQ2LiteralThreefoldTestEdges
  CycleQ2ExteriorSectionNaturality

namespace MarkedEdge
open CycleQ2GeometricExteriorSheaf CycleQ2LiteralThreefoldTestEdges
open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldResidueChartMaps
open CycleQ2LiteralThreefoldResidueMinors (coordIndex)
open MarkedSpread MarkedDifference
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiber
open CycleQ2LiteralThreefoldChartVolume.Relative (baseChangeWithD)
open CycleQ2IncidenceTimeCurve CycleQ2IncidenceFirstOrder
open CycleQ2LiteralAbelJacobiEquations
open MvPolynomial
open scoped DualNumber

/-- The signed coordinate expansion of contraction commutes with base
change for both the differentials and the tangent coefficients. -/
theorem map_contractedOmitted {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (φ : R →+* S) (d : M →ₛₗ[φ] N) (e : Fin 4 → M) (v : Fin 4 → R) (j : Fin 4) :
    exteriorMap φ d 2 (contractedOmitted e v j) =
      contractedOmitted (fun a => d (e a)) (fun a => φ (v a)) j := by
  simp only [contractedOmitted, map_smulₛₗ, map_sum, map_zsmul, exteriorMap_wedge, map_pow, map_neg, map_one]

theorem map_oriented_edge {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (φ : R →+* S) (d : M →ₛₗ[φ] N) (t : ℕ) (c v : Fin 4 → R) (e : Fin 4 → M)
    (c' v' : Fin 4 → S) (e' : Fin 4 → N)
    (hc : ∀ a, φ (c a) = c' a) (hv : ∀ a, φ (v a) = v' a) (he : ∀ a, d (e a) = e' a) :
    exteriorMap φ d 2 ((-1 : R)^t • ∑ a, c a • contractedOmitted e v a) =
      (-1 : S)^t • ∑ a, c' a • contractedOmitted e' v' a := by
  simp only [map_smulₛₗ, map_neg, map_one, map_pow, map_sum, hc, map_contractedOmitted, he, hv]

private abbrev mapKaehlerEdge {R S T B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing B]
    [Algebra R S] [Algebra T B] (φ : S →+* B)
    (d : KaehlerDifferential R S →ₛₗ[φ] KaehlerDifferential T B)
    (t : ℕ) (c v : Fin 4 → S) (e : Fin 4 → KaehlerDifferential R S)
    (c' v' : Fin 4 → B) (e' : Fin 4 → KaehlerDifferential T B)
    (hc : ∀ a, φ (c a) = c' a) (hv : ∀ a, φ (v a) = v' a) (he : ∀ a, d (e a) = e' a) :=
  map_oriented_edge φ d t c v e c' v' e' hc hv he

abbrev sexticSeed : SexticRing →ₐ[ℂ] ℂ :=
  seedAlgHom.comp (IsScalarTower.toAlgHom ℂ SexticRing ParameterAlgebra)

variable {U : Type} [CommRing U] [Algebra ℂ U]
variable (b : ℂ[ε] →ₐ[ℂ] U) (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)

abbrev timePoint := MarkedDifference.timeMap (b.comp firstOrderMap) (firstOrder_fixesSextic b) i k g

theorem timePoint_sextic (r : SexticRing) :
    timePoint b i k g (@algebraMap SexticRing (MarkedDifference.Ring i k) _ _ (sexticOverlapAlgebra i k) r) =
      algebraMap ℂ U (sexticSeed r) := by
  have h := MarkedDifference.timeMap_scalar (b.comp firstOrderMap) (firstOrder_fixesSextic b) i k g
    (sexticToParameter r)
  have hs := DFunLike.congr_fun CycleQ2LiteralIncidenceTimeCurve.firstOrder_constant_sextic r
  change firstOrderMap (sexticToParameter r) = algebraMap ℂ ℂ[ε] (seedMap (sexticToParameter r)) at hs
  exact h.trans ((congrArg b hs).trans (b.commutes _))

theorem timePoint_time :
    timePoint b i k g (algebraMap ParameterAlgebra (MarkedDifference.Ring i k)
      (algebraMap CycleQ2IncidenceTraceFamily.TraceRing ParameterAlgebra CycleQ2IncidenceTraceFamily.traceParameter)) =
      b ε :=
  (MarkedDifference.timeMap_scalar (b.comp firstOrderMap) (firstOrder_fixesSextic b) i k g _).trans
    (congrArg b firstOrderMap_traceParameter)

private def mapExterior {R T S B : Type} [CommRing R] [CommRing T] [CommRing S] [CommRing B]
    [Algebra ℂ R] [Algebra ℂ T] (a : Algebra R S) [Algebra T B] (σ : R →ₐ[ℂ] T) (π : S →+* B)
    (h : ∀ r, π (@algebraMap R S _ _ a r) = algebraMap T B (σ r)) (n : ℕ) :=
  letI := a
  exteriorMap π (baseChangeWithD σ π h).val n

abbrev timeDifferential :=
  @baseChangeWithD SexticRing _ _ ℂ _ _ sexticSeed (MarkedDifference.Ring i k) U _ _
    (sexticOverlapAlgebra i k) _ (timePoint b i k g) (timePoint_sextic b i k g)

def timeForms (n : ℕ) := mapExterior (sexticOverlapAlgebra i k) sexticSeed (timePoint b i k g)
  (timePoint_sextic b i k g) n

/-- Pulling the sextic-relative edge to the actual time fiber gives the
ordinary fixed-sextic edge on that moving point. -/
theorem sexticEdge_time : timeForms b i k g 2 (sexticEdge i k) = edgeAt i k g := by
  let s := b.comp firstOrderMap
  let hs := firstOrder_fixesSextic b
  let j := targetIndex i k
  let f := g.comp (fixedTargetMap i k)
  let φ := timePoint b i k g
  let d := timeDifferential b i k g
  let ρ := targetRestriction i k
  have hw (a : Fin 4) : φ (ρ (familyWeight j (coordIndex a))) = f (seedWeights j (coordIndex a)) :=
    (timeMap_target s hs i k g _).trans (movingChart_weight s hs j f _)
  have he (a : Fin 4) : d.val (@KaehlerDifferential.D SexticRing (MarkedDifference.Ring i k) _ _ (sexticOverlapAlgebra i k)
      (ρ (familyBasePoint j (X (coordIndex a))))) =
        KaehlerDifferential.D ℂ U (f (q j (X (coordIndex a)))) := by
    refine (d.property _).trans (congrArg (KaehlerDifferential.D ℂ U) ?_)
    exact (timeMap_target s hs i k g _).trans
      (RelativeTaylor.movingPoint_jet_fst s (familyEquation j) _ (CycleQ2LiteralThreefoldKodairaSpencer.test j)
        (seedWeights j) f (hs j) (seedWeights_identity j) (coordIndex a))
  have h := @mapKaehlerEdge SexticRing (MarkedDifference.Ring i k) ℂ U _ _ _ _ (sexticOverlapAlgebra i k) _
    φ d.val j.val _ _ _ _ _ _ hw
    (fun a => coefficient_time s hs i k g (coordIndex a)) he
  exact h.trans (edgeAt_expansion i k g).symm

end MarkedEdge

end CycleQ2LiteralThreefoldDeformedCocycle
end
#print axioms CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.sexticEdge_time

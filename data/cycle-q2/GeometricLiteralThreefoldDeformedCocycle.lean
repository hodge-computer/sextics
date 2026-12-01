import Proposal.GeometricLiteralThreefoldDeformedFrame
import Proposal.GeometricLiteralThreefoldDeformedTransition
import Proposal.GeometricLiteralThreefoldCartanEdge
import Mathlib.RingTheory.Localization.Ideal
import Proposal.GeometricLiteralThreefoldExteriorDerivative
import Proposal.GeometricLiteralThreefoldVolumeVariationRestriction
import Proposal.GeometricLiteralThreefoldDeformedOverlap

/-! The actual Čech–de Rham coboundary of the first-order volume.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldDeformedCocycle
open Module CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldResidueFrame CycleQ2LiteralThreefoldResidueMinors
  CycleQ2LiteralThreefoldSurfaceNormal CycleQ2LiteralThreefoldDeformedVolume
  CycleQ2LiteralThreefoldDeformedFrame CycleQ2LiteralThreefoldDeformedTransition
  CycleQ2LiteralThreefoldCartan CycleQ2LiteralThreefoldCartanLift
  CycleQ2LiteralThreefoldCartanEdge CycleQ2LiteralThreefoldExteriorDerivative
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldVolumeVariationPatch
  CycleQ2LiteralThreefoldVolumeVariationEvaluation CycleQ2LiteralThreefoldVolumeVariationRestriction
  CycleQ2ExteriorSectionNaturality

variable {S : Type} [CommRing S] [Algebra ℂ S]

/-- The coefficient of ε in the split oriented volume on a weight-one chart. -/
def chartThreeForm (i : Fin 4) := chartCoefficient i • orientedVolume i


section Marked
open CycleQ2LiteralThreefoldVolumeVariation CycleQ2LiteralThreefoldChartVolume
  CycleQ2LiteralAbelJacobiEquations MarkedSpread

/-- The oriented degree-three vertex of the varying test on its marked chart. -/
def familyChartThreeForm (i : Fin 4) :=
  let ψ := RelativeTaylor.quotientMap (familyEquation i) (seedF i) (seedWeights i)
  ψ (familyDivergence i) • ((-1 : FamilyChart i)^i.val • familyChartVolume i)

/-- Base change carries the actual vertex, with its projective orientation,
to the vertex used in the original marked Čech–de Rham test. -/
theorem familyChartThreeForm_seed (i : Fin 4) :
    familyExteriorSpecialization i 3 (familyChartThreeForm i) = chartThreeForm i := by
  obtain ⟨V, hV⟩ := exists_representatives i
  obtain ⟨H, hH⟩ := exists_multiplier hV
  have he : seedRestriction i (familyDivergence i) = chartCoefficient i :=
    (familyDivergence_seed i V H hV hH).trans (chartCoefficient_spec V H hV hH)
  rw [familyChartThreeForm, map_smulₛₗ, map_smulₛₗ, familyChartVolume_seed, map_pow, map_neg, map_one]
  change seedRestriction i (familyDivergence i) •
    ((-1 : T i)^i.val • chartVolume i) = chartCoefficient i • ((-1 : T i)^i.val • chartVolume i)
  rw [he]

end Marked

namespace MarkedEdge
open CycleQ2GeometricExteriorSheaf CycleQ2LiteralThreefoldTestEdges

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

open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldResidueChartMaps
open CycleQ2LiteralThreefoldResidueMinors (coordIndex)
open MarkedSpread MarkedDifference
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiber
open CycleQ2LiteralThreefoldChartVolume.Relative (baseChangeWithD)
open MvPolynomial

/-- The moving edge two-form on the common chart of the two lifts, written
in the target coordinates using the tangent difference on that overlap. -/
def familyEdge (i : Fin 4) (k : Fin 3) :
    ⋀[MarkedDifference.Ring i k]^2 (KaehlerDifferential ParameterAlgebra (MarkedDifference.Ring i k)) :=
  let j := targetIndex i k
  let ρ := targetRestriction i k
  let e := fun a : Fin 4 => KaehlerDifferential.D ParameterAlgebra (MarkedDifference.Ring i k)
    (ρ (familyBasePoint j (X (coordIndex a))))
  let v := fun a : Fin 4 => MarkedDifference.coefficient i k (X (coordIndex a))
  (-1 : MarkedDifference.Ring i k)^j.val •
    ∑ a, ρ (familyWeight j (coordIndex a)) • contractedOmitted e v a

variable {U : Type} [CommRing U] [Algebra ℂ U]

abbrev overlapDifferential (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U) :=
  baseChangeWithD seedAlgHom (MarkedDifference.specialize i k g) (specialize_coefficientScalar i k g)

/-- Exterior specialization on the common marked overlap. -/
abbrev specializeForms (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U) (n : ℕ) :=
  exteriorMap (MarkedDifference.specialize i k g) (overlapDifferential i k g).val n

/-- The relative edge restricts to the original marked edge after any
further fixed-overlap restriction. -/
theorem familyEdge_seed (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U) :
    specializeForms i k g 2 (familyEdge i k) = edgeAt i k g := by
  let j := targetIndex i k
  let f := g.comp (fixedTargetMap i k)
  let d := overlapDifferential i k g
  let φ := MarkedDifference.specialize i k g
  let ρ := targetRestriction i k
  have hw (a : Fin 4) : φ (ρ (familyWeight j (coordIndex a))) = f (seedWeights j (coordIndex a)) :=
    (specialize_targetRestriction i k g _).trans (congrArg f (familyWeight_seed j (coordIndex a)))
  have he (a : Fin 4) : d.val (KaehlerDifferential.D ParameterAlgebra (MarkedDifference.Ring i k)
      (ρ (familyBasePoint j (X (coordIndex a))))) =
        KaehlerDifferential.D ℂ U (f (q j (X (coordIndex a)))) := by
    refine (d.property _).trans (congrArg (KaehlerDifferential.D ℂ U) ?_)
    refine (specialize_targetRestriction i k g _).trans (congrArg f ?_)
    rw [closedSeedMap_basePoint, MvPolynomial.map_X]
  have hv (a : Fin 4) : φ (MarkedDifference.coefficient i k (X (coordIndex a))) =
      ((normalizedLift i k g).x (coordIndex a)).snd - ((canonical j f).x (coordIndex a)).snd :=
    coefficient_seed i k g (coordIndex a)
  rw [edgeAt_expansion]
  exact map_oriented_edge φ d.val j.val _ _ _ _ _ _ hw hv he

section Time
open CycleQ2IncidenceTimeCurve CycleQ2IncidenceFirstOrder
open scoped DualNumber

open CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartSeedFiber CycleQ2GeometricIncidenceProj
  CycleQ2LiteralIncidenceCylinderMap CycleQ2IncidenceImageLine CycleQ2LiteralAbelJacobiEquations

/-- The fixed-coordinate polynomial with only the independent sextic coefficients. -/
abbrev rawEquation (i : Fin 4) := dehomogenize i (pointEquationF universalPoint)
private abbrev rawToParameters := IsScalarTower.toAlgHom ℂ SexticRing ParameterAlgebra

theorem rawEquation_to_family (i : Fin 4) :
    map rawToParameters.toRingHom (rawEquation i) = familyEquation i := by
  change map sexticToParameter (dehomogenize i (pointEquationF universalPoint)) =
    dehomogenize i (pointEquationF incidencePoint)
  rw [map_dehomogenize, universal_to_incidence]

abbrev rawChart (i : Fin 4) := RelativeTaylor.ClosedChart (rawEquation i) (seedF i) (seedWeights i)

abbrev rawChartToFamily (i : Fin 4) : rawChart i →+* FamilyChart i :=
  RelativeTaylor.coeffChartTo rawToParameters (rawEquation i) (familyEquation i)
    (rawEquation_to_family i) (seedF i) (seedWeights i)

theorem rawChartToFamily_weight (i : Fin 4) (a : RelativeLift.Index) :
    rawChartToFamily i (RelativeTaylor.closedWeight (rawEquation i) (seedF i) (seedWeights i) a) =
      familyWeight i a :=
  RelativeTaylor.coeffChartTo_weight _ _ _ _ _ _ _

theorem rawChartToFamily_jet (i : Fin 4) (a : RelativeLift.Index) :
    let x := RelativeTaylor.chartTaylor (rawEquation i) (seedF i) (CycleQ2LiteralThreefoldKodairaSpencer.test i)
      (seedWeights i) (X a)
    ((rawChartToFamily i x.fst, rawChartToFamily i x.snd) : Jet (FamilyChart i)) = familyTaylor i (X a) :=
  RelativeTaylor.coeffChartTo_jet _ _ _ _ _ _ _ _

/-- The same coordinate expression over the sextic coefficients. On this
base the incidence time can contribute an ordinary differential. -/
abbrev sexticOverlapAlgebra (i : Fin 4) (k : Fin 3) : Algebra SexticRing (MarkedDifference.Ring i k) :=
  ((algebraMap ParameterAlgebra (MarkedDifference.Ring i k)).comp sexticToParameter).toAlgebra

attribute [local instance] sexticOverlapAlgebra

def sexticEdge (i : Fin 4) (k : Fin 3) :
    ⋀[MarkedDifference.Ring i k]^2 (KaehlerDifferential SexticRing (MarkedDifference.Ring i k)) :=
  let j := targetIndex i k
  let ρ := targetRestriction i k
  let e := fun a : Fin 4 => KaehlerDifferential.D SexticRing (MarkedDifference.Ring i k)
    (ρ (familyBasePoint j (X (coordIndex a))))
  let v := fun a : Fin 4 => MarkedDifference.coefficient i k (X (coordIndex a))
  (-1 : MarkedDifference.Ring i k)^j.val •
    ∑ a, ρ (familyWeight j (coordIndex a)) • contractedOmitted e v a

/-- Passing to differentials relative to the whole incidence base
recovers the edge of the previously constructed relative cocycle. -/
def forgetTimeForms (i : Fin 4) (k : Fin 3) (n : ℕ) :=
  let R := MarkedDifference.Ring i k
  exteriorMap (RingHom.id R) (baseChangeWithD
    (IsScalarTower.toAlgHom ℂ SexticRing ParameterAlgebra) (RingHom.id R) (fun _ => rfl)).val n

theorem sexticEdge_relative (i : Fin 4) (k : Fin 3) :
    forgetTimeForms i k 2 (sexticEdge i k) = familyEdge i k := by
  let R := MarkedDifference.Ring i k
  let d := baseChangeWithD (IsScalarTower.toAlgHom ℂ SexticRing ParameterAlgebra)
    (RingHom.id R) (fun _ => rfl)
  exact map_oriented_edge (RingHom.id R) d.val (targetIndex i k).val _ _ _ _ _ _
    (fun _ => rfl) (fun _ => rfl) (fun _ => d.property _)

abbrev sexticSeed : SexticRing →ₐ[ℂ] ℂ :=
  seedAlgHom.comp (IsScalarTower.toAlgHom ℂ SexticRing ParameterAlgebra)

theorem rawEquation_seed (i : Fin 4) : map sexticSeed.toRingHom (rawEquation i) = seedF i := by
  change map (seedAlgHom.toRingHom.comp rawToParameters.toRingHom) (rawEquation i) = _
  rw [← map_map, rawEquation_to_family, equation_seed]

/-- On the original sextic chart, extension to the incidence algebra and
evaluation along moving time agree with the point of the fixed sextic on
every element of the localized quotient. -/
theorem rawChartToFamily_time (b : ℂ[ε] →ₐ[ℂ] U) (i : Fin 4) (g : T i →ₐ[ℂ] U) :
    (movingChart (b.comp firstOrderMap) (firstOrder_fixesSextic b) i g).comp (rawChartToFamily i) =
      g.toRingHom.comp (RelativeTaylor.evalClosed (rawEquation i) (seedF i) (seedWeights i)
        sexticSeed (rawEquation_seed i) (seedWeights_identity i)) := by
  apply RelativeTaylor.movingPoint_comp_coeffChartTo
  intro x
  have h := DFunLike.congr_fun CycleQ2LiteralIncidenceTimeCurve.firstOrder_constant_sextic x
  change firstOrderMap (sexticToParameter x) = algebraMap ℂ ℂ[ε] (seedMap (sexticToParameter x)) at h
  exact (congrArg b h).trans (b.commutes _)

variable (b : ℂ[ε] →ₐ[ℂ] U) (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)

abbrev timePoint := MarkedDifference.timeMap (b.comp firstOrderMap) (firstOrder_fixesSextic b) i k g

theorem timePoint_sextic (r : SexticRing) :
    timePoint b i k g (algebraMap SexticRing (MarkedDifference.Ring i k) r) =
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

abbrev timeDifferential := baseChangeWithD sexticSeed _ (timePoint_sextic b i k g)

def timeForms (n : ℕ) := exteriorMap (timePoint b i k g) (timeDifferential b i k g).val n

/-- Pulling the sextic-relative edge to the actual time fiber gives the
ordinary fixed-sextic edge on that moving point. -/
theorem sexticEdge_time : timeForms b i k g 2 (sexticEdge i k) = edgeAt i k g := by
  let s := b.comp firstOrderMap
  let hs := firstOrder_fixesSextic b
  let j := targetIndex i k
  let f := g.comp (fixedTargetMap i k)
  let φ := timePoint b i k g
  let d := baseChangeWithD sexticSeed φ (timePoint_sextic b i k g)
  let ρ := targetRestriction i k
  have hw (a : Fin 4) : φ (ρ (familyWeight j (coordIndex a))) = f (seedWeights j (coordIndex a)) :=
    (timeMap_target s hs i k g _).trans (movingChart_weight s hs j f _)
  have he (a : Fin 4) : d.val (KaehlerDifferential.D SexticRing (MarkedDifference.Ring i k)
      (ρ (familyBasePoint j (X (coordIndex a))))) =
        KaehlerDifferential.D ℂ U (f (q j (X (coordIndex a)))) := by
    refine (d.property _).trans (congrArg (KaehlerDifferential.D ℂ U) ?_)
    exact (timeMap_target s hs i k g _).trans
      (RelativeTaylor.movingPoint_jet_fst s (familyEquation j) _ (CycleQ2LiteralThreefoldKodairaSpencer.test j)
        (seedWeights j) f (hs j) (seedWeights_identity j) (coordIndex a))
  rw [edgeAt_expansion]
  exact map_oriented_edge φ d.val j.val _ _ _ _ _ _ hw (fun a => coefficient_time s hs i k g (coordIndex a)) he

end Time

end MarkedEdge

private theorem sign_variation (b : Basis (Fin 3) S (OneForms S)) (n : ℕ) (w : JetForms S 3) :
    firstVariation b ((-1 : Jet S)^n • w) = (-1 : S)^n • firstVariation b w := by
  have he : (-1 : Jet S)^n = algebraMap S (Jet S) ((-1 : S)^n) := by simp
  rw [firstVariation, map_smul, smul_eq_mul, he, firstVariation, smul_smul]
  congr 1
  change (-1 : S)^n * _ + 0 * _ = _
  rw [zero_mul, add_zero]
  rfl

private theorem sign_d (b : Basis (Fin 3) S (OneForms S)) (n : ℕ)
    (w : CycleQ2LiteralThreefoldCartan.Forms S 2) :
    exteriorD2 b ((-1 : S)^n • w) = (-1 : S)^n • exteriorD2 b w := by
  change (additive b) ((-1 : S)^n • w) = (-1 : S)^n • (additive b) w
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, mul_neg_one]
    exact (congrArg (additive b) (neg_smul ((-1 : S)^n) w)).trans
      (((additive b).map_neg (((-1 : S)^n) • w)).trans
        ((congrArg Neg.neg ih).trans (neg_smul ((-1 : S)^n) ((additive b) w)).symm))

private theorem canonical_oriented (i j : Fin 4) (f : T i →ₐ[ℂ] S)
    (h : IsUnit (f (CycleQ2LiteralThreefoldResidueFrame.gradient i j)))
    (b : Basis (Fin 3) S (OneForms S)) (u : Fin 3 → S)
    (hu : ∀ l, b l = KaehlerDifferential.D ℂ S (u l)) :
    firstVariation b ((-1 : Jet S)^i.val • volume (canonical i f) f (canonical_liesOver i f)) =
      exteriorDifferentialMap f 3 (chartThreeForm i) := by
  have hc := canonical_variation_of_unit i j f h b u hu
  rw [sign_variation, hc, chartThreeForm, orientedVolume, map_smulₛₗ, map_smulₛₗ]
  simp only [map_pow, map_neg, map_one]
  exact smul_comm _ _ _

section Cartan

variable {i : Fin 4} [Algebra (T i) S] [IsScalarTower ℂ (T i) S]
variable (M : Submonoid (T i)) [hM : IsLocalization M S]
variable (x y : Lift i S) (hx : LiesOver x chartPoint) (hy : LiesOver y chartPoint)
variable (j : Fin 4) (h : IsUnit (fixedGradient (i := i) (S := S) j))
variable (b : Basis (Fin 3) S (OneForms S))
variable (hb : ∀ k, b k = KaehlerDifferential.D ℂ S (chartPoint (coord i (j.succAbove k))))

include hM h hb

private theorem oriented_difference :
    firstVariation b ((-1 : Jet S)^i.val • volume x chartPoint hx) -
      firstVariation b ((-1 : Jet S)^i.val • volume y chartPoint hy) =
      exteriorD2 b (value x y (fun a => (hx a).trans (hy a).symm)) := by
  rw [← contraction_eq_value M x y hx hy, orientedVolume, map_smulₛₗ, map_pow, map_neg, map_one,
    map_smul, sign_d, sign_variation, sign_variation]
  refine (smul_sub ((-1 : S)^i.val) _ _).symm.trans ?_
  apply congrArg (fun z => (-1 : S)^i.val • z)
  rw [firstVariation, firstVariation]
  exact (sub_smul _ _ (orderedVolume b)).symm.trans (actual_volume_difference M x y hx hy j h b hb)

private theorem oriented_difference_over (f : T i →ₐ[ℂ] S) (hf : f = chartPoint)
    (x y : Lift i S) (hx : LiesOver x f) (hy : LiesOver y f) :
    firstVariation b ((-1 : Jet S)^i.val • volume x f hx) -
      firstVariation b ((-1 : Jet S)^i.val • volume y f hy) =
      exteriorD2 b (value x y (fun a => (hx a).trans (hy a).symm)) := by
  subst f
  exact oriented_difference M x y hx hy j h b hb

end Cartan

/-- On the intersection of two weight-one charts, whenever both chosen
pivots are invertible, the differential of the original test edge is the
source variation minus the target variation. -/
theorem pair (i : Fin 4) (k : Fin 3) [Algebra (T (i.succAbove k)) S]
    [IsScalarTower ℂ (T (i.succAbove k)) S] (M : Submonoid (T (i.succAbove k)))
    [IsLocalization M S] (g : FixedOverlap i k →ₐ[ℂ] S) (hg : g.comp (fixedTargetMap i k) = chartPoint)
    (a j : Fin 4) (ha : IsUnit ((g.comp (sourceMap i k)) (CycleQ2LiteralThreefoldResidueFrame.gradient i a)))
    (hj : IsUnit (fixedGradient (i := i.succAbove k) (S := S) j))
    (b : Basis (Fin 3) S (OneForms S)) (hb : ∀ l, b l = KaehlerDifferential.D ℂ S
      (chartPoint (coord (i.succAbove k) (j.succAbove l)))) :
    exteriorDifferentialMap (g.comp (sourceMap i k)) 3 (chartThreeForm i) -
        exteriorDifferentialMap (g.comp (fixedTargetMap i k)) 3 (chartThreeForm (i.succAbove k)) =
      exteriorD2 b (exteriorDifferentialMap g 2 (nativeEdge i k)) := by
  let f := g.comp (sourceMap i k)
  let q := g.comp (fixedTargetMap i k)
  let u : Fin 3 → S := fun l => chartPoint (coord (i.succAbove k) (j.succAbove l))
  have hq : IsUnit (q (CycleQ2LiteralThreefoldResidueFrame.gradient (i.succAbove k) j)) := by
    change IsUnit ((g.comp (fixedTargetMap i k)) _)
    rw [hg]
    exact hj
  rw [← canonical_oriented i a f ha b u hb, ← canonical_oriented _ j q hq b u hb]
  change firstVariation b ((-1 : Jet S)^i.val • volume (sourceLift i k g) f _) - _ = _
  rw [← normalized_volume i k g, nativeEdge_restrict, edgeAt]
  change firstVariation b ((-1 : Jet S)^(i.succAbove k).val • volume (normalizedLift i k g) _ _) -
    firstVariation b ((-1 : Jet S)^(i.succAbove k).val • volume (canonical _ q) q _) = _
  exact oriented_difference_over (M := M) (j := j) (h := hj) (b := b) (hb := hb) q hg _ _ _ _

open CycleQ2LiteralThreefoldDeformedOverlap

private theorem algebraMap_tower {A S : Type} [CommRing A] [CommRing S]
    [Algebra ℂ A] [Algebra ℂ S] (f : A →ₐ[ℂ] S) :
    letI := f.toRingHom.toAlgebra
    IsScalarTower ℂ A S := IsScalarTower.of_algHom f

/-- The coboundary identity on every actual member of the distinguished cover
of every original chart pair, free of frame and localization assumptions. -/
theorem pair_patch (i : Fin 4) (k : Fin 3) (a b : Fin 4) :
    exteriorDifferentialMap ((κ i k a b).comp (sourceMap i k)) 3 (chartThreeForm i) -
        exteriorDifferentialMap ((κ i k a b).comp (fixedTargetMap i k)) 3 (chartThreeForm (i.succAbove k)) =
      exteriorD2 (basisOn i k a b) (exteriorDifferentialMap (κ i k a b) 2 (nativeEdge i k)) := by
  let f := targetMap i k a b
  letI : Algebra (T (i.succAbove k)) (Ring i k a b) := f.toRingHom.toAlgebra
  letI : SMul (T (i.succAbove k)) (Ring i k a b) := f.toRingHom.toAlgebra.toSMul
  letI : Module (T (i.succAbove k)) (Ring i k a b) := f.toRingHom.toAlgebra.toModule
  letI : IsScalarTower ℂ (T (i.succAbove k)) (Ring i k a b) := algebraMap_tower f
  letI : IsLocalization (targetMonoid i k a b) (Ring i k a b) := target_isLocalization i k a b
  exact pair i k (targetMonoid i k a b) (κ i k a b) rfl a b
    (source_unit i k a b) (target_unit i k a b) (basisOn i k a b) (basisOn_apply i k a b)

end CycleQ2LiteralThreefoldDeformedCocycle
end

#print axioms CycleQ2LiteralThreefoldDeformedCocycle.pair_patch

#print axioms CycleQ2LiteralThreefoldDeformedCocycle.familyChartThreeForm_seed

#print axioms CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.familyEdge_seed

/-! Relative Cartan differentiation of the marked residue in an implicit coordinate frame. -/

noncomputable section

namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
section CartanJacobian

variable {K L S : Type} [CommRing K] [CommRing L] [CommRing S] [Algebra K L]

/-- The trace of an ambient tangent field in the three implicit coordinates.
Differentiating its action on the equation leaves the multiplier on the closed chart. -/
theorem correctedTrace (δ : Fin 4 → Derivation K L L) (F H : L) (w : Fin 4 → L)
    (hF : ∑ a, w a * δ a F = H * F)
    (π : L →+* S) (hπ : π F = 0) (j : Fin 4)
    (hess : ∀ a, δ j (δ a F) = δ a (δ j F))
    (h : IsUnit (π (δ j F))) :
    (∑ l : Fin 3, (π (δ (j.succAbove l) (w (j.succAbove l))) -
      (↑h.unit⁻¹ : S) * π (δ (j.succAbove l) F) * π (δ j (w (j.succAbove l))))) -
      (↑h.unit⁻¹ : S) * π (∑ a, w a * δ a (δ j F)) =
    π ((∑ a, δ a (w a)) - H) := by
  let u : S := ↑h.unit⁻¹
  have hu : u * π (δ j F) = 1 := h.val_inv_mul
  have hd := congrArg (fun x => π (δ j x)) hF
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hπ, zero_mul, add_zero,
    Finset.sum_add_distrib, hess] at hd
  have hn : π (∑ a, w a * δ a (δ j F)) + ∑ a, π (δ a F) * π (δ j (w a)) =
      π H * π (δ j F) := by
    simpa only [map_sum, map_mul] using hd
  have huH : u * (π H * π (δ j F)) = π H := by
    rw [mul_left_comm, hu, mul_one]
  have hc := congrArg (u * ·) hn
  rw [mul_add, huH, Finset.mul_sum, Fin.sum_univ_succAbove
    (fun a => u * (π (δ a F) * π (δ j (w a)))) j] at hc
  simp only [← mul_assoc, hu, one_mul] at hc
  change (∑ l : Fin 3, (_ - u * _ * _)) - u * _ = _
  have ds : π (∑ a, δ a (w a)) = π (δ j (w j)) + ∑ l : Fin 3, π (δ (j.succAbove l) (w (j.succAbove l))) := by
    rw [Fin.sum_univ_succAbove (fun a => δ a (w a)) j, map_add, map_sum]
  rw [Finset.sum_sub_distrib, map_sub, ds]
  linear_combination -hc

end CartanJacobian
end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge

namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
open CycleQ2HodgeEulerContraction CycleQ2LiteralThreefoldResidueContraction
open CycleQ2LiteralThreefoldTestEdges

variable {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
variable (b : Module.Basis (Fin 3) S (KaehlerDifferential K S))

abbrev framePartial (a : Fin 3) := (b.coord a).compDer (KaehlerDifferential.D K S)

/-- Relative exterior differentiation of two-forms in a three-dimensional
exact coordinate frame. -/
def frameExteriorD2 (ω : ⋀[S]^2 (KaehlerDifferential K S)) :=
  (∑ l, framePartial b l ((contractionEquiv b).symm ω (b l))) • exteriorPower.ιMulti S 3 b

/-- Differentiate the contraction in free coordinates after solving for the
omitted coordinate. The signs are those of the ordered ambient minors. -/
theorem d_contractedOmitted (e : Fin 4 → KaehlerDifferential K S) (v : Fin 4 → S)
    (j : Fin 4) (hb : ∀ l, b l = e (j.succAbove l)) (c : S) :
    frameExteriorD2 b (c • contractedOmitted e v j) =
      (∑ l, framePartial b l ((c * (-1 : S)^j.val) * v (j.succAbove l))) •
        exteriorPower.ιMulti S 3 b := by
  let V := b.constr S (fun l => v (j.succAbove l))
  have hw : contractedOmitted e v j = (-1 : S)^j.val • contractionEquiv b V := by
    rw [contractionEquiv_apply, interior_wedge]
    simp only [contractedOmitted, ← hb, V, Module.Basis.constr_basis]
    rfl
  rw [frameExteriorD2, hw, ← mul_smul, map_smul, LinearEquiv.symm_apply_apply]
  simp only [LinearMap.smul_apply, V, Module.Basis.constr_basis, smul_eq_mul]

/-- Cartan's formula on a smooth hypersurface pivot. The free-coordinate
partials act on ambient functions by implicit differentiation. -/
theorem d_residue_contraction {L : Type} [CommRing L] [Algebra K L]
    (δ : Fin 4 → Derivation K L L) (F H : L) (w : Fin 4 → L)
    (hF : ∑ a, w a * δ a F = H * F)
    (π : L →+* S) (hπ : π F = 0) (j : Fin 4)
    (hess : ∀ a, δ j (δ a F) = δ a (δ j F)) (h : IsUnit (π (δ j F)))
    (e : Fin 4 → KaehlerDifferential K S) (hb : ∀ l, b l = e (j.succAbove l))
    (hfree : ∀ l z, framePartial b l (π z) =
      π (δ (j.succAbove l) z) - (↑h.unit⁻¹ : S) * π (δ (j.succAbove l) F) * π (δ j z)) :
    frameExteriorD2 b ((↑h.unit⁻¹ : S) • contractedOmitted e (fun a => π (w a)) j) =
      π ((∑ a, δ a (w a)) - H) •
        (((↑h.unit⁻¹ : S) * (-1 : S)^j.val) • exteriorPower.ιMulti S 3 b) := by
  let u : S := ↑h.unit⁻¹
  let g := fun a => π (δ a F)
  let s := (-1 : S)^j.val
  have hu : u * g j = 1 := h.val_inv_mul
  have ht : ∑ a, π (w a) * g a = 0 := by
    simpa only [map_sum, map_mul, hπ, mul_zero, g] using congrArg π hF
  have hn : u * (∑ a : Fin 3, π (w (j.succAbove a)) * g (j.succAbove a)) = -π (w j) := by
    rw [Fin.sum_univ_succAbove (fun a => π (w a) * g a) j] at ht
    rw [eq_neg_of_add_eq_zero_right ht, mul_neg, mul_left_comm, hu, mul_one]
  have hc (l) : framePartial b l u = -(u*u) * framePartial b l (g j) := by
    have hd := congrArg (framePartial b l) hu
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at hd
    linear_combination u * hd - framePartial b l u * hu
  have hvel : ∑ l, π (w (j.succAbove l)) * framePartial b l (g j) =
      π (∑ a, w a * δ a (δ j F)) := by
    simp only [g, hfree, mul_sub, Finset.sum_sub_distrib, map_sum, map_mul]
    rw [Fin.sum_univ_succAbove (fun a => π (w a) * π (δ a (δ j F))) j]
    have hfac (l : Fin 3) :
        π (w (j.succAbove l)) * ((↑h.unit⁻¹ : S) * π (δ (j.succAbove l) F) * π (δ j (δ j F))) =
        u * (π (w (j.succAbove l)) * g (j.succAbove l)) * π (δ j (δ j F)) := by dsimp [u, g]; ring
    simp_rw [hfac]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hn]
    ring
  have hsign (l) : framePartial b l s = 0 := by
    simp [s, Derivation.leibniz_pow]
  have hl (l : Fin 3) : framePartial b l ((u*s) * π (w (j.succAbove l))) =
      u*s * (framePartial b l (π (w (j.succAbove l))) -
        u * (π (w (j.succAbove l)) * framePartial b l (g j))) := by
    rw [Derivation.leibniz, Derivation.leibniz, hsign, hc]
    simp only [smul_eq_mul]
    ring
  have tr := correctedTrace δ F H w hF π hπ j hess h
  rw [d_contractedOmitted b e _ j hb, ← mul_smul]
  apply congrArg (fun c : S => c • exteriorPower.ιMulti S 3 b)
  change (∑ l, framePartial b l ((u*s)*_)) = _ * (u*s)
  simp_rw [hl]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hvel]
  simp_rw [hfree]
  rw [tr, mul_comm]
end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge

namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
open MvPolynomial
section
variable {K L S : Type} [CommRing K] [CommRing L] [CommRing S] [Algebra K L] [Algebra K S]

private theorem implicit_on_localization {P : Type} [CommRing P] [Algebra P L]
    (N : Submonoid P) [IsLocalization N L] (π : L →+* S)
    (A C : Derivation K L L) (D : Derivation K S S) (c : S)
    (hp : ∀ p : P, D (π (algebraMap P L p)) = π (A (algebraMap P L p)) - c * π (C (algebraMap P L p)))
    (z : L) : D (π z) = π (A z) - c * π (C z) := by
  obtain ⟨⟨p,n⟩,hz⟩ := IsLocalization.surj N z
  apply ((IsLocalization.map_units L n).map π).mul_left_cancel
  have hD := congrArg (fun z => D (π z)) hz
  have hA := congrArg (fun z => π (A z)) hz
  have hC := congrArg (fun z => π (C z)) hz
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add] at hD hA hC
  linear_combination hD - hA + c * hC

/-- In the exact frame on a Jacobian open, each free partial acts on
the entire ambient localization by the implicit-function formula. -/
theorem framePartial_ambient {I : Type} [Fintype I] [DecidableEq I] (ix : Fin 4 ≃ I)
    (N : Submonoid (MvPolynomial I K)) [Algebra (MvPolynomial I K) L]
    [IsScalarTower K (MvPolynomial I K) L] [IsLocalization N L]
    (δ : Fin 4 → Derivation K L L) (hδ : ∀ (n : Fin 4) (p : MvPolynomial I K),
      δ n (algebraMap _ L p) = algebraMap _ L (pderiv (ix n) p))
    (π : L →ₐ[K] S) (F : MvPolynomial I K) (hF : π (algebraMap _ L F) = 0)
    (j : Fin 4) (h : IsUnit (π (algebraMap _ L (pderiv (ix j) F))))
    (b : Module.Basis (Fin 3) S (KaehlerDifferential K S))
    (hb : ∀ l, b l = KaehlerDifferential.D K S (π (algebraMap (MvPolynomial I K) L (X (ix (j.succAbove l))))))
    (l : Fin 3) (z : L) :
    framePartial b l (π z) = π (δ (j.succAbove l) z) -
      (↑h.unit⁻¹ : S) * π (algebraMap _ L (pderiv (ix (j.succAbove l)) F)) * π (δ j z) := by
  let f := π.comp (IsScalarTower.toAlgHom K (MvPolynomial I K) L)
  let g := fun n => f (pderiv (ix n) F)
  let D := framePartial b l
  let x := fun n : Fin 4 => f (X (ix n))
  have hu : (↑h.unit⁻¹ : S) * g j = 1 := h.val_inv_mul
  have hfree (k : Fin 3) : D (x (j.succAbove k)) = if k = l then 1 else 0 := by
    change b.coord l (KaehlerDifferential.D K S (π (algebraMap (MvPolynomial I K) L (X (ix (j.succAbove k)))))) = _
    rw [← hb]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  have hchain (p : MvPolynomial I K) : D (f p) = ∑ n : Fin 4, f (pderiv (ix n) p) * D (x n) := by
    rw [CycleQ2PolynomialChainRule.apply f D p]
    exact (Equiv.sum_comp ix (fun a => f (pderiv a p) * D (f (X a)))).symm
  have hsplit (p : MvPolynomial I K) : D (f p) = f (pderiv (ix j) p) * D (x j) +
      f (pderiv (ix (j.succAbove l)) p) := by
    rw [hchain, Fin.sum_univ_succAbove (fun n => f (pderiv (ix n) p) * D (x n)) j]
    simp [hfree, mul_ite]
  have hj : D (x j) = -(↑h.unit⁻¹ : S) * g (j.succAbove l) := by
    have hh := hsplit F
    change f F = 0 at hF
    rw [hF, map_zero] at hh
    change 0 = g j * D (x j) + g (j.succAbove l) at hh
    linear_combination -(↑h.unit⁻¹ : S) * hh - D (x j) * hu
  apply implicit_on_localization N π.toRingHom _ _ D
  intro p
  change D (f p) = π (δ _ (algebraMap _ L p)) - _ * π (δ j (algebraMap _ L p))
  rw [hsplit, hj, hδ, hδ]
  change f _ * (-(↑h.unit⁻¹ : S) * g _) + f _ = f _ - (↑h.unit⁻¹ : S) * g _ * f _
  ring
end
end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge

namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
open CycleQ2LiteralThreefoldTestEdges CycleQ2HodgeEulerContraction
section
variable {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
variable (b : Module.Basis (Fin 3) S (KaehlerDifferential K S))

private theorem frameExteriorD2_sign (t : ℕ) (ω : ⋀[S]^2 (KaehlerDifferential K S)) :
    frameExteriorD2 b ((-1 : S)^t • ω) = (-1 : S)^t • frameExteriorD2 b ω := by
  have hc (l) : framePartial b l ((-1 : S)^t) = 0 := by simp [Derivation.leibniz_pow]
  simp only [frameExteriorD2, map_smul, LinearMap.smul_apply, smul_eq_mul, Derivation.leibniz,
    hc, mul_zero, add_zero, ← Finset.mul_sum, mul_smul]

open MvPolynomial in
/-- On the pivot, differentiating any oriented edge with the marked cofactor
identity gives the corrected ambient divergence times the oriented residue. -/
theorem d_edge_on_pivot {L I : Type} [CommRing L] [Algebra K L] [Fintype I] [DecidableEq I]
    (ix : Fin 4 ≃ I) (N : Submonoid (MvPolynomial I K)) [Algebra (MvPolynomial I K) L]
    [IsScalarTower K (MvPolynomial I K) L] [IsLocalization N L]
    (δ : Fin 4 → Derivation K L L) (hδ : ∀ (n : Fin 4) (p : MvPolynomial I K),
      δ n (algebraMap _ L p) = algebraMap _ L (pderiv (ix n) p))
    (π : L →ₐ[K] S) (F : MvPolynomial I K) (hF : π (algebraMap _ L F) = 0)
    (j : Fin 4) (h : IsUnit (π (algebraMap _ L (pderiv (ix j) F))))
    (e : Fin 4 → KaehlerDifferential K S)
    (he : ∀ n, e n = KaehlerDifferential.D K S (π (algebraMap (MvPolynomial I K) L (X (ix n)))))
    (hb : ∀ l, b l = e (j.succAbove l)) (w : Fin 4 → L) (H : L)
    (ht : ∑ a, w a * δ a (algebraMap _ L F) = H * algebraMap _ L F)
    (t : ℕ) (η : ⋀[S]^2 (KaehlerDifferential K S))
    (hη : π (algebraMap _ L (pderiv (ix j) F)) • η =
      (-1 : S)^t • contractedOmitted e (fun a => π (w a)) j) :
    frameExteriorD2 b η = π ((∑ a, δ a (w a)) - H) •
      ((-1 : S)^t • (((↑h.unit⁻¹ : S) * (-1 : S)^j.val) • exteriorPower.ιMulti S 3 b)) := by
  have hη' : η = (-1 : S)^t • ((↑h.unit⁻¹ : S) • contractedOmitted e (fun a => π (w a)) j) := by
    have h1 := congrArg ((↑h.unit⁻¹ : S) • ·) hη
    rw [← mul_smul, h.val_inv_mul, one_smul, smul_comm] at h1
    exact h1
  have h' : IsUnit (π (δ j (algebraMap _ L F))) := by rw [hδ]; exact h
  have hi : (↑h'.unit⁻¹ : S) = ↑h.unit⁻¹ := by
    have he : h'.unit = h.unit := Units.ext ((h'.unit_spec.trans (congrArg π (hδ j F))).trans h.unit_spec.symm)
    rw [he]
  have Hess (a) : δ j (δ a (algebraMap _ L F)) = δ a (δ j (algebraMap _ L F)) := by
    simp only [hδ, pderiv_comm (ix j) (ix a) F]
  have hf := framePartial_ambient ix N δ hδ π F hF j h b (fun l => (hb l).trans (he _))
  have hd := d_residue_contraction b δ (algebraMap _ L F) H w ht π.toRingHom hF j Hess h' e hb
    (fun l z => by simpa only [RingHom.toFun_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hδ, hi] using hf l z)
  rw [hη', frameExteriorD2_sign, ← hi, smul_comm (π _)]
  exact congrArg ((-1 : S)^t • ·) hd
end
end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge

namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
open CycleQ2GeometricExteriorSheaf CycleQ2LiteralThreefoldTestEdges MvPolynomial

private theorem map_edge_cofactor {A S M T : Type} [CommRing A] [CommRing S] [AddCommGroup M] [AddCommGroup T]
    [Module A M] [Module S T] (φ : A →+* S) (d : M →ₛₗ[φ] T) (g : A) (e : Fin 4 → M)
    (v : Fin 4 → A) (t : ℕ) (j : Fin 4) (η : ⋀[A]^2 M)
    (h : g • η = (-1 : A)^t • contractedOmitted e v j) :
    φ g • exteriorMap φ d 2 η = (-1 : S)^t • contractedOmitted (fun a => d (e a)) (fun a => φ (v a)) j := by
  simpa only [map_smulₛₗ, contractedOmitted, map_pow, map_neg, map_one, map_sum, map_zsmul, exteriorMap_wedge]
    using congrArg (exteriorMap φ d 2) h

theorem differential_of_cofactor {K A S L I : Type} [CommRing K] [CommRing A] [CommRing S]
    [CommRing L] [Algebra K A] [Algebra K S] [Algebra K L] [Fintype I] [DecidableEq I]
    (ix : Fin 4 ≃ I) (N : Submonoid (MvPolynomial I K)) [Algebra (MvPolynomial I K) L]
    [IsScalarTower K (MvPolynomial I K) L] [IsLocalization N L]
    (δ : Fin 4 → Derivation K L L) (hδ : ∀ (n : Fin 4) (p : MvPolynomial I K),
      δ n (algebraMap _ L p) = algebraMap _ L (pderiv (ix n) p))
    (π : L →ₐ[K] S) (x : MvPolynomial I K →ₐ[K] A) (F : MvPolynomial I K) (hx : x F = 0)
    (φ : A →ₐ[K] S) (d : KaehlerDifferential K A →ₛₗ[φ.toRingHom] KaehlerDifferential K S)
    (hd : ∀ a, d (KaehlerDifferential.D K A a) = KaehlerDifferential.D K S (φ a))
    (hπ : ∀ p, π (algebraMap _ L p) = φ (x p)) (j : Fin 4)
    (h : IsUnit (φ (x (pderiv (ix j) F)))) (b : Module.Basis (Fin 3) S (KaehlerDifferential K S))
    (hb : ∀ l, b l = KaehlerDifferential.D K S (φ (x (X (ix (j.succAbove l))))))
    (v : Fin 4 → A) (w : Fin 4 → L) (hw : ∀ a, π (w a) = φ (v a)) (H : L)
    (ht : ∑ a, w a * δ a (algebraMap _ L F) = H * algebraMap _ L F)
    (t : ℕ) (η : ⋀[A]^2 (KaehlerDifferential K A))
    (hη : x (pderiv (ix j) F) • η = (-1 : A)^t • contractedOmitted
      (fun a => KaehlerDifferential.D K A (x (X (ix a)))) v j) :
    frameExteriorD2 b (exteriorMap φ.toRingHom d 2 η) = π ((∑ a, δ a (w a)) - H) •
      ((-1 : S)^t • (((↑h.unit⁻¹ : S) * (-1 : S)^j.val) • exteriorPower.ιMulti S 3 b)) := by
  let e := fun a : Fin 4 => KaehlerDifferential.D K S (φ (x (X (ix a))))
  have hη' := map_edge_cofactor φ.toRingHom d _ _ _ t j η hη
  have he : (fun a => d (KaehlerDifferential.D K A (x (X (ix a))))) = e := funext fun a => hd _
  rw [he] at hη'
  have h' : IsUnit (π (algebraMap _ L (pderiv (ix j) F))) := by rwa [hπ]
  have hi : h'.unit = h.unit := Units.ext ((h'.unit_spec.trans (hπ _)).trans h.unit_spec.symm)
  have ht' := d_edge_on_pivot b ix N δ hδ π F ((hπ F).trans (hx ▸ map_zero φ)) j h' e
    (fun n => by rw [hπ]) hb w H ht t (exteriorMap φ.toRingHom d 2 η) (by
      rw [hπ]
      simpa only [e, hw, hd, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hη')
  rwa [hi] at ht'
end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge

namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
open CycleQ2HodgeEulerContraction CycleQ2ResidueWedgeLinear
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
variable (b : Module.Basis (Fin 3) A (KaehlerDifferential K A))
local notation "d₁" => KaehlerDifferential.D K A
private theorem coord_coordinate (u : Fin 3 → A) (hu : ∀ i, b i = d₁ (u i))
    (i j : Fin 3) :
    framePartial b i (u j) = if j = i then 1 else 0 := by
  change b.coord i (d₁ (u j)) = _
  rw [← hu]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

/-- Mixed partials commute for an exact Kähler basis. -/
theorem partials_commute (u : Fin 3 → A) (hu : ∀ i, b i = d₁ (u i))
    (i j : Fin 3) (f : A) :
    framePartial b i (framePartial b j f) =
      framePartial b j (framePartial b i f) := by
  let D := ⁅framePartial b i, framePartial b j⁆
  have h : D.liftKaehlerDifferential = 0 := by
    apply b.ext
    intro k
    rw [hu, Derivation.liftKaehlerDifferential_comp_D]
    simp only [D, Derivation.commutator_apply, coord_coordinate b u hu, LinearMap.zero_apply]
    split <;> split <;> simp
  apply sub_eq_zero.mp
  change D f = 0
  rw [← Derivation.liftKaehlerDifferential_comp_D D, h]
  rfl

private theorem complementaryCoefficient (v : Fin 2 → KaehlerDifferential K A) (j : Fin 3) :
    (contractionEquiv b).symm (exteriorPower.ιMulti A 2 v) (b j) =
      (-1 : A)^j.val *
        ((Matrix.of fun (k l : Fin 2) => b.coord (j.succAbove l) (v k)).det) := by
  change (b.constr A (fun t => (-1 : A)^t.val *
    (twoBasis b).repr (exteriorPower.ιMulti A 2 v) t)) (b j) = _
  rw [b.constr_basis]
  congr 1
  rw [twoBasis, Module.Basis.repr_reindex_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti]
  apply congrArg Matrix.det
  ext k l
  change b.coord (({j}ᶜ : Finset (Fin 3)).orderEmbOfFin _ l) (v k) = _
  rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb]
  rfl

private theorem scaledCoefficient (f g h : A) (j : Fin 3) :
    (contractionEquiv b).symm (f • exteriorPower.ιMulti A 2 ![d₁ g, d₁ h]) (b j) =
      f * ((-1 : A)^j.val *
        (framePartial b (j.succAbove 0) g * framePartial b (j.succAbove 1) h -
          framePartial b (j.succAbove 1) g * framePartial b (j.succAbove 0) h)) := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, complementaryCoefficient, Matrix.det_fin_two]
  rfl

/-- The chartwise two-form derivative satisfies the exterior derivative
formula on arbitrary multiples of wedges of exact differentials. -/
theorem frameExteriorD2_exact_wedge (u : Fin 3 → A) (hu : ∀ i, b i = d₁ (u i)) (f g h : A) :
    frameExteriorD2 b (f • exteriorPower.ιMulti A 2 ![d₁ g, d₁ h]) =
      exteriorPower.ιMulti A 3 ![d₁ f, d₁ g, d₁ h] := by
  rw [frameExteriorD2, topWedge_eq_det_smul b ![d₁ f, d₁ g, d₁ h]]
  change _ • exteriorPower.ιMulti A 3 b = _ • exteriorPower.ιMulti A 3 b
  congr 1
  simp only [scaledCoefficient, Fin.sum_univ_three, Matrix.det_fin_three,
    Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, show (0 : Fin 3).succAbove 0 = 1 by decide,
    show (0 : Fin 3).succAbove 1 = 2 by decide, show (1 : Fin 3).succAbove 0 = 0 by decide,
    show (1 : Fin 3).succAbove 1 = 2 by decide, show (2 : Fin 3).succAbove 0 = 0 by decide,
    show (2 : Fin 3).succAbove 1 = 1 by decide, Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 by rfl, Fin.isValue,
    pow_zero, pow_one, neg_one_mul, one_mul, neg_one_sq, Derivation.leibniz, map_sub,
    map_neg, smul_eq_mul]
  have hδ (i : Fin 3) (x : A) : b.repr (d₁ x) i = framePartial b i x := rfl
  simp only [hδ, Derivation.map_one_eq_zero, partials_commute b u hu 1 0, partials_commute b u hu 2 0,
    partials_commute b u hu 2 1]
  ring

/-- Exterior differentiation is additive, including over finite sums of generators. -/
def additive : (⋀[A]^2 (KaehlerDifferential K A)) →+ (⋀[A]^3 (KaehlerDifferential K A)) where
  toFun := frameExteriorD2 b
  map_zero' := by simp [frameExteriorD2]
  map_add' α β := by simp [frameExteriorD2, Finset.sum_add_distrib, add_smul]

private theorem exact_generators {N : Type*} [AddCommMonoid N]
    (u : Fin 3 → A) (hu : ∀ i, b i = d₁ (u i)) (F G : (⋀[A]^2 (KaehlerDifferential K A)) →+ N)
    (heq : ∀ f g h : A, F (f • exteriorPower.ιMulti A 2 ![d₁ g, d₁ h]) =
      G (f • exteriorPower.ιMulti A 2 ![d₁ g, d₁ h])) (η : (⋀[A]^2 (KaehlerDifferential K A))) :
    F η = G η := by
  rw [← (twoBasis b).sum_repr η, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.removeNth b = ![d₁ (u (j.succAbove 0)), d₁ (u (j.succAbove 1))] := by
    funext k
    fin_cases k <;> apply hu
  rw [twoBasis_apply, hj]
  apply heq

/-- Exterior differentiation is independent of the chosen exact frame. -/
theorem frameExteriorD2_basis_independent (u : Fin 3 → A) (hu : ∀ i, b i = d₁ (u i))
    (c : Module.Basis (Fin 3) A (KaehlerDifferential K A)) (w : Fin 3 → A) (hw : ∀ i, c i = d₁ (w i))
    (η : (⋀[A]^2 (KaehlerDifferential K A))) : frameExteriorD2 b η = frameExteriorD2 c η := by
  apply exact_generators b u hu (additive b) (additive c) _ η
  intro f g h
  exact (frameExteriorD2_exact_wedge b u hu f g h).trans (frameExteriorD2_exact_wedge c w hw f g h).symm
end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge

namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.JacobianFrame
open Module MvPolynomial
variable {K : Type} [CommRing K] (F : MvPolynomial (Option (Fin 3)) K)
abbrev Q := MvPolynomial (Option (Fin 3)) K ⧸ Ideal.span {F}
abbrev gradient (j : Fin 4) := (Ideal.Quotient.mkₐ K (Ideal.span {F}))
    (pderiv ((_root_.finSuccEquiv 3) j) F)
abbrev Patch (j : Fin 4) := Localization.Away (gradient F j)

private def equationPresentation (j : Fin 4) :
    Algebra.PreSubmersivePresentation K (Q F) (Option (Fin 3)) Unit where
  toPresentation :=
    { toGenerators := Algebra.Generators.naive (I := Ideal.span {F})
      relation := fun _ => F
      span_range_relation_eq_ker := by rw [Algebra.Generators.ker_naive, Set.range_const] }
  map := fun _ => (_root_.finSuccEquiv 3) j
  map_inj := fun _ _ _ => Subsingleton.elim _ _

private theorem equationPresentation_jacobian (j : Fin 4) :
    (equationPresentation F j).jacobian = gradient F j := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
    Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

private def localizedPresentation (j : Fin 4) :
    Algebra.PreSubmersivePresentation K (Patch F j) (Unit ⊕ Option (Fin 3)) (Unit ⊕ Unit) :=
  (Algebra.PreSubmersivePresentation.localizationAway (Patch F j) (gradient F j)).comp
    (equationPresentation F j)

private def smoothPresentation (j : Fin 4) :
    Algebra.SubmersivePresentation K (Patch F j) (Unit ⊕ Option (Fin 3)) (Unit ⊕ Unit) where
  toPreSubmersivePresentation := localizedPresentation F j
  jacobian_isUnit := by
    rw [localizedPresentation, Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      equationPresentation_jacobian, Algebra.PreSubmersivePresentation.localizationAway_jacobian,
      Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Patch F j) _).mul
      (IsLocalization.Away.algebraMap_isUnit (S := Patch F j) _)

private def omitted (j : Fin 4) (k : Fin 3) : Unit ⊕ Option (Fin 3) :=
  Sum.inr ((_root_.finSuccEquiv 3) (j.succAbove k))

private theorem omitted_injective (j : Fin 4) : Function.Injective (omitted j) :=
  Sum.inr_injective.comp ((_root_.finSuccEquiv 3).injective.comp j.succAbove_right_injective)

private theorem complement (j : Fin 4) :
    IsCompl (Set.range (omitted j)) (Set.range (smoothPresentation F j).map) := by
  classical
  have hs : Set.range (smoothPresentation F j).map = {Sum.inl (), Sum.inr ((_root_.finSuccEquiv 3) j)} := by
    ext x
    change (∃ q : Unit ⊕ Unit, Sum.elim (fun _ => Sum.inl ()) (fun _ => Sum.inr ((_root_.finSuccEquiv 3) j)) q = x) ↔ _
    simp [Sum.exists, eq_comm]
  rw [hs]
  apply IsCompl.of_eq
  all_goals
    ext x
    cases x with
    | inl u => simp [omitted]
    | inr a =>
        obtain ⟨n, rfl⟩ := (_root_.finSuccEquiv 3).surjective a
        have h : (∃ k, j.succAbove k = n) ↔ n ≠ j := by
          change n ∈ Set.range j.succAbove ↔ _
          rw [Fin.range_succAbove]
          rfl
        simp [omitted, Set.mem_range, (_root_.finSuccEquiv 3).injective.eq_iff, h, em]

/-- The complementary derivatives of the chosen presentation. -/
def basis (j : Fin 4) :
    Basis (Fin 3) (Patch F j) (KaehlerDifferential K (Patch F j)) :=
  (smoothPresentation F j).basisKaehlerOfIsCompl (omitted_injective j) (complement F j)

theorem basis_apply (j : Fin 4) (k : Fin 3) :
    basis F j k = KaehlerDifferential.D K (Patch F j)
      (algebraMap (Q F) (Patch F j) (Ideal.Quotient.mk _ (X ((_root_.finSuccEquiv 3) (j.succAbove k))))) := by
  rw [basis, Algebra.SubmersivePresentation.basisKaehlerOfIsCompl_apply]
  rfl


section Transfer

variable {K R P S : Type} [CommRing K] [CommRing R] [CommRing P] [CommRing S]
  [Algebra K R] [Algebra K P] [Algebra K S] [Algebra R P] [IsScalarTower K R P]
  (g : R →ₐ[K] S) (m : R) [IsLocalization.Away m P]
  (hM : @Algebra.FormallyEtale R S _ _ g.toRingHom.toAlgebra) (hm : IsUnit (g m))

private def patchMap : P →ₐ[K] S :=
  IsLocalization.Away.liftAlgHom m hm

private def transferBasis (e : Basis (Fin 3) P (KaehlerDifferential K P)) :
    Basis (Fin 3) S (KaehlerDifferential K S) := by
  letI := g.toRingHom.toAlgebra
  letI := (patchMap (P := P) g m hm).toRingHom.toAlgebra
  letI : IsScalarTower K P S := IsScalarTower.of_algHom (patchMap (P := P) g m hm)
  letI : IsScalarTower R P S := IsScalarTower.of_algebraMap_eq fun z =>
    (IsLocalization.Away.lift_eq m hm z).symm
  letI : Algebra.FormallyEtale R S := hM
  letI : Algebra.FormallyEtale R P := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers m)
  letI : Algebra.FormallyEtale P S := Algebra.FormallyEtale.of_restrictScalars (R := R)
  exact (e.baseChange S).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K P S)

private theorem transferBasis_apply (e : Basis (Fin 3) P (KaehlerDifferential K P)) (r : Fin 3)
    (x : R) (he : e r = KaehlerDifferential.D K P (algebraMap R P x)) :
    transferBasis g m hM hm e r = KaehlerDifferential.D K S (g x) := by
  let := (patchMap (P := P) g m hm).toRingHom.toAlgebra
  let : IsScalarTower K P S := IsScalarTower.of_algHom (patchMap (P := P) g m hm)
  simp only [transferBasis, Basis.map_apply, Basis.baseChange_apply, he]
  change KaehlerDifferential.mapBaseChange K P S _ = _
  rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  exact congrArg (KaehlerDifferential.D K S) (IsLocalization.Away.lift_eq m hm x)

end Transfer

/-- On any localization of the target hypersurface at which the chosen
partial is a unit, the other three coordinate differentials form a basis. -/
theorem exists_basis_of_formallyEtale {S : Type} [CommRing S] [Algebra K S] (f : Q F →ₐ[K] S)
    (hf : @Algebra.FormallyEtale (Q F) S _ _ f.toRingHom.toAlgebra)
    (j : Fin 4) (hj : IsUnit (f (gradient F j))) :
    ∃ b : Basis (Fin 3) S (KaehlerDifferential K S), ∀ l,
      b l = KaehlerDifferential.D K S (f (Ideal.Quotient.mk _ (X ((_root_.finSuccEquiv 3) (j.succAbove l))))) :=
  ⟨transferBasis f (gradient F j) hf hj (basis F j),
    fun l => transferBasis_apply _ _ _ _ _ l _ (basis_apply F j l)⟩

theorem exists_basis {S : Type} [CommRing S] [Algebra K S] (f : Q F →ₐ[K] S)
    (M : Submonoid (Q F)) (hf : @IsLocalization (Q F) _ M S _ f.toRingHom.toAlgebra)
    (j : Fin 4) (hj : IsUnit (f (gradient F j))) :
    ∃ b : Basis (Fin 3) S (KaehlerDifferential K S), ∀ l,
      b l = KaehlerDifferential.D K S (f (Ideal.Quotient.mk _ (X ((_root_.finSuccEquiv 3) (j.succAbove l))))) := by
  letI := f.toRingHom.toAlgebra
  letI : IsLocalization M S := hf
  exact exists_basis_of_formallyEtale F f (Algebra.FormallyEtale.of_isLocalization M) j hj
end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.JacobianFrame

namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.JacobianFrame
open Module MvPolynomial
section
variable {K : Type} [CommRing K]
abbrev Pol := MvPolynomial (Option (Fin 3)) K
abbrev Closed (F d : Pol (K := K)) := Localization.Away d ⧸ Ideal.span {algebraMap _ (Localization.Away d) F}
abbrev closedPoint (F d : Pol (K := K)) : Pol (K := K) →+* Closed F d :=
  (Ideal.Quotient.mk _).comp (algebraMap _ (Localization.Away d))

/-- The localized polynomial hypersurface quotient is formally étale over
the underlying hypersurface. -/
theorem closedPresentation (F d : Pol (K := K)) :
    ∃ f : Q F →ₐ[K] Closed F d, @Algebra.FormallyEtale (Q F) _ _ _ f.toRingHom.toAlgebra ∧
      ∀ p, f (Ideal.Quotient.mk _ p) = closedPoint F d p := by
  let I : Ideal (Pol (K := K)) := Ideal.span {F}
  let L := Localization.Away d
  have he : I.map (algebraMap _ L) = Ideal.span {algebraMap _ L F} := by
    rw [show I = Ideal.span {F} from rfl, Ideal.map_span, Set.image_singleton]
  let E := fun J : Ideal L => ∃ f : Q F →ₐ[K] L ⧸ J, @Algebra.FormallyEtale (Q F) (L ⧸ J) _ _ f.toRingHom.toAlgebra ∧
    ∀ (p : Pol (K := K)), f (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk J (algebraMap _ L p)
  change E (Ideal.span {algebraMap _ L F})
  rw [← he]
  dsimp only [E]
  let f : Q F →ₐ[K] L ⧸ I.map (algebraMap _ L) := {
    toRingHom := algebraMap _ _
    commutes' := fun r => congrArg (Ideal.Quotient.mk (I.map (algebraMap _ L)))
      (IsScalarTower.algebraMap_apply K (Pol (K := K)) L r).symm }
  refine ⟨f, ?_, fun _ => rfl⟩
  change @Algebra.FormallyEtale (Q F) (L ⧸ I.map (algebraMap _ L)) _ _ (algebraMap _ _).toAlgebra
  rw [toAlgebra_algebraMap]
  exact Algebra.FormallyEtale.of_isLocalization (Algebra.algebraMapSubmonoid (Q F) (Submonoid.powers d))

/-- Composite of two explicit formally étale coefficient maps. -/
theorem etale_comp {A B S : Type} [CommRing A] [CommRing B] [CommRing S]
    [Algebra K A] [Algebra K B] [Algebra K S] (f : A →ₐ[K] B) (g : B →ₐ[K] S)
    (hf : @Algebra.FormallyEtale A B _ _ f.toRingHom.toAlgebra)
    (hg : @Algebra.FormallyEtale B S _ _ g.toRingHom.toAlgebra) :
    @Algebra.FormallyEtale A S _ _ (g.comp f).toRingHom.toAlgebra := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := (g.comp f).toRingHom.toAlgebra
  letI : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.FormallyEtale A B := hf
  letI : Algebra.FormallyEtale B S := hg
  exact Algebra.FormallyEtale.comp A B S

theorem exists_basis_on_closed {S : Type} [CommRing S] [Algebra K S] (F d : Pol (K := K))
    (g : Closed F d →ₐ[K] S) (hg : @Algebra.FormallyEtale (Closed F d) S _ _ g.toRingHom.toAlgebra)
    (j : Fin 4) (hj : IsUnit (g (closedPoint F d (pderiv ((_root_.finSuccEquiv 3) j) F)))) :
    ∃ b : Basis (Fin 3) S (KaehlerDifferential K S), ∀ l,
      b l = KaehlerDifferential.D K S (g (closedPoint F d (X ((_root_.finSuccEquiv 3) (j.succAbove l))))) := by
  obtain ⟨f, hf, hbase⟩ := closedPresentation F d
  have hunit : IsUnit ((g.comp f) (gradient F j)) := by
    change IsUnit (g (f (Ideal.Quotient.mk _ _)))
    rwa [hbase]
  obtain ⟨b, hb⟩ := exists_basis_of_formallyEtale F (g.comp f) (etale_comp f g hf hg) j hunit
  refine ⟨b, fun l => (hb l).trans ?_⟩
  rw [AlgHom.comp_apply, hbase]
end
end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.JacobianFrame

namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.JacobianFrame
open MvPolynomial
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
variable (p : A) (q : Localization.Away p) (r : Localization.Away q)

abbrev threeRestrictions : A →ₐ[K] Localization.Away r :=
  (IsScalarTower.toAlgHom K (Localization.Away q) (Localization.Away r)).comp
    ((IsScalarTower.toAlgHom K (Localization.Away p) (Localization.Away q)).comp
      (IsScalarTower.toAlgHom K A (Localization.Away p)))

private theorem away_etale (d : A) :
    let f := IsScalarTower.toAlgHom K A (Localization.Away d)
    @Algebra.FormallyEtale A (Localization.Away d) _ _ f.toRingHom.toAlgebra := by
  change @Algebra.FormallyEtale A _ _ _ (algebraMap A (Localization.Away d)).toAlgebra
  rw [toAlgebra_algebraMap]
  exact Algebra.FormallyEtale.of_isLocalization (Submonoid.powers d)

theorem threeRestrictions_etale :
    @Algebra.FormallyEtale A (Localization.Away r) _ _ (threeRestrictions (K := K) p q r).toRingHom.toAlgebra :=
  etale_comp (K := K) (A := A) (B := Localization.Away q) (S := Localization.Away r) _ (IsScalarTower.toAlgHom K (Localization.Away q) (Localization.Away r))
    (etale_comp (K := K) (A := A) (B := Localization.Away p) (S := Localization.Away q) (IsScalarTower.toAlgHom K A (Localization.Away p))
      (IsScalarTower.toAlgHom K (Localization.Away p) (Localization.Away q))
      (away_etale (K := K) p) (away_etale (K := K) q)) (away_etale (K := K) r)
end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.JacobianFrame

end

#print axioms CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.frameExteriorD2_basis_independent
#print axioms CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.differential_of_cofactor
#print axioms CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.JacobianFrame.exists_basis_on_closed

/-! Relative Cartan calculation on the marked common chart. -/
noncomputable section
namespace CycleQ2LiteralThreefoldLiftDifference.CommonChart
open MvPolynomial
open CycleQ2LiteralThreefoldChartLift (Jet)
variable {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
variable (F B d : Poly K) (z : Poly K →ₐ[K] Jet S) (hz : z F = TrivSqZeroExt.inr 1 * z B)
variable (τ : Poly K →ₐ[K] Jet (Target F d)) (hτ : ∀ p, (τ p).fst = targetBase F d p)
variable (hτF : τ F = TrivSqZeroExt.inr 1 * τ B)

include hτ hτF in
theorem chart_gradient_relations :
    let f := fun p => targetMap F B d z hz (targetBase F d p)
    (∑ a, f (pderiv a F) * difference F B d z hz τ (X a) = 0) ∧
    (∑ a, f (pderiv a F) • KaehlerDifferential.D K (Common d z) (f (X a)) = 0) := by
  let Q := Poly K ⧸ Ideal.span {F}
  let q : Poly K →ₐ[K] Q := Ideal.Quotient.mkₐ K _
  let v := tangentPointAlg F B d z hz τ hτ hτF
  let f := (TrivSqZeroExt.fstHom K (Common d z) _).comp v
  let := f.toRingHom.toAlgebra
  let D := tangentDerivation F B d z hz τ hτ hτF
  have hf (p : Poly K) : targetMap F B d z hz (targetBase F d p) = f (q p) :=
    targetMap_base F B d z hz p
  have hq : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  dsimp only
  simp_rw [hf]
  constructor
  · have H := CycleQ2PolynomialChainRule.apply q D F
    change D (q F) = ∑ a, f (q (pderiv a F)) * difference F B d z hz τ (X a) at H
    simpa only [hq, map_zero] using H.symm
  · have H := CycleQ2PolynomialChainRule.apply (f.comp q) (KaehlerDifferential.D K (Common d z)) F
    simpa only [AlgHom.comp_apply, hq, map_zero] using H.symm
end CycleQ2LiteralThreefoldLiftDifference.CommonChart

namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
open CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftTransition
open CycleQ2LiteralThreefoldTestEdges
open CycleQ2LiteralThreefoldResidueMinors
open CycleQ2LiteralThreefoldResidueContraction

/-- Both the coordinate differentials and the coordinate velocities satisfy
the same gradient relation. Inserting the velocities therefore preserves
the residue's four cofactor identities. -/
theorem contracted_gradient {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g c v : Fin 4 → R) (e : Fin 4 → M) (hc : ∑ a, c a * g a = 1)
    (hv : ∑ a, g a * v a = 0) (he : ∑ a, g a • e a = 0) (j : Fin 4) :
    g j • (∑ a, c a • contractedOmitted e v a) = contractedOmitted e v j := by
  let p := fun a : Fin 4 => (v a, e a)
  have hp : ∑ a, g a • p a = 0 := by
    apply Prod.ext
    · simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, p, Prod.fst_zero] using hv
    · simpa only [Prod.snd_sum, Prod.smul_snd, p, Prod.snd_zero] using he
  let I := (exteriorPower.map 2 (LinearMap.snd R R M)).comp (interior 2 (LinearMap.fst R R M))
  have hi (a : Fin 4) : I (signedOmitted R p a) = contractedOmitted e v a := by
    simp only [I, signedOmitted, LinearMap.comp_apply, map_smul, interior_wedge, map_sum,
      map_zsmul, exteriorPower.map_apply_ιMulti]
    rfl
  have hcross (a : Fin 4) : g j • contractedOmitted e v a = g a • contractedOmitted e v j := by
    simpa only [map_smul, hi] using congrArg I (signedOmitted_cross g p hp a j)
  rw [Finset.smul_sum]
  calc
    _ = ∑ a, (c a * g a) • contractedOmitted e v j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [smul_comm (g j), hcross, mul_smul]
    _ = _ := by rw [← Finset.sum_smul, hc, one_smul]

section
open MvPolynomial CommonChart
private theorem map_pairing {T A I : Type} [CommRing T] [CommRing A] [Fintype I]
    (φ : T →+* A) (c g : I → T) (hc : ∑ a, c a * g a = 1) :
    ∑ a, φ (c a) * φ (g a) = 1 := by
  simpa only [map_sum, map_mul, map_one] using congrArg φ hc

theorem common_gradient_edge {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (F B d : CommonChart.Poly K) (z : CommonChart.Poly K →ₐ[K] Jet S) (hz : z F = TrivSqZeroExt.inr 1 * z B)
    (τ : CommonChart.Poly K →ₐ[K] Jet (Target F d)) (hτ : ∀ p, (τ p).fst = targetBase F d p)
    (hτF : τ F = TrivSqZeroExt.inr 1 * τ B)
    (c : Option (Fin 3) → Target F d) (hc : ∑ a, c a * targetBase F d (pderiv a F) = 1)
    (t : ℕ) (j : Fin 4) :
    let ρ := targetMap F B d z hz
    let g := fun a => ρ (targetBase F d (pderiv (coordIndex a) F))
    let e := fun a => KaehlerDifferential.D K (Common d z) (ρ (targetBase F d (X (coordIndex a))))
    let v := fun a => difference F B d z hz τ (X (coordIndex a))
    g j • ((-1 : Common d z)^t • ∑ a, ρ (c (coordIndex a)) • contractedOmitted e v a) =
      (-1 : Common d z)^t • contractedOmitted e v j := by
  obtain ⟨hv, he⟩ := chart_gradient_relations F B d z hz τ hτ hτF
  let ρ := targetMap F B d z hz
  let g := fun a => ρ (targetBase F d (pderiv a F))
  have hsum : ∑ a, targetMap F B d z hz (c a) * targetMap F B d z hz (targetBase F d (pderiv a F)) = 1 :=
    map_pairing ρ c (fun a => targetBase F d (pderiv a F)) hc
  dsimp only
  rw [smul_comm _ ((-1 : Common d z)^t)]
  congr 1
  refine contracted_gradient (g ∘ coordIndex) (fun a => ρ (c (coordIndex a))) _ _ ?_ ?_ ?_ j
  · exact (Equiv.sum_comp coordIndex (fun a => ρ (c a) * g a)).trans hsum
  · exact (Equiv.sum_comp coordIndex (fun a => g a * difference F B d z hz τ (X a))).trans hv
  · exact (Equiv.sum_comp coordIndex (fun a => g a • KaehlerDifferential.D K (Common d z) (ρ (targetBase F d (X a))))).trans he

/-- The distinguished opens on which a gradient is invertible cover the
target after every further overlap restriction. -/
theorem gradient_cover {T A : Type} [CommRing T] [CommRing A] (φ : T →+* A) (c g : Fin 4 → T)
    (hc : ∑ a, c a * g a = 1) (p : PrimeSpectrum A) : ∃ j, φ (g j) ∉ p.asIdeal := by
  by_contra! h
  have he := congrArg φ hc
  simp only [map_sum, map_mul, map_one] at he
  apply p.isPrime.one_notMem
  rw [← he]
  exact p.asIdeal.sum_mem fun a _ => p.asIdeal.mul_mem_left _ (h a)
end

open CycleQ2LiteralThreefoldChartLift.MarkedSpread CycleQ2LiteralThreefoldLiftDifference.MarkedDifference
  CycleQ2IncidenceEtaleParameter
open CycleQ2LiteralThreefoldResidueMinors (coordIndex)
open MvPolynomial

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

/-- A target partial restricted to the actual common moving overlap. -/
abbrev overlapGradient (i : Fin 4) (k : Fin 3) (a : Fin 4) :=
  let t := targetIndex i k
  targetRestriction i k (familyBasePoint t (pderiv (coordIndex a) (familyEquation t)))

theorem familyEdge_gradient (i : Fin 4) (k : Fin 3) (j : Fin 4) :
    let t := targetIndex i k
    let e := fun a : Fin 4 => KaehlerDifferential.D ParameterAlgebra (MarkedDifference.Ring i k)
      (targetRestriction i k (familyBasePoint t (X (coordIndex a))))
    let v := fun a : Fin 4 => MarkedDifference.coefficient i k (X (coordIndex a))
    overlapGradient i k j • familyEdge i k =
      (-1 : MarkedDifference.Ring i k)^t.val • contractedOmitted (R := MarkedDifference.Ring i k) e v j := by
  let t := targetIndex i k
  have hz := CommonChart.deforms_of_coordinates (MarkedOverlap.coordinates i k) (familyEquation t)
      (test t) (MarkedOverlap.coordinates_equation i k)
  exact common_gradient_edge (familyEquation t) (testPolynomial t) (MarkedSpread.denominator t)
    (sourceTaylor i k) hz (familyTaylor t) (fun _ => rfl) (familyTaylor_equation t)
    (familyWeight t) (familyWeight_pairing t) t.val j

/-- The four target pivots cover the entire marked overlap. -/
theorem overlapGradient_cover (i : Fin 4) (k : Fin 3) (p : PrimeSpectrum (MarkedDifference.Ring i k)) :
    ∃ j, overlapGradient i k j ∉ p.asIdeal := by
  let t := targetIndex i k
  apply gradient_cover (targetRestriction i k) (fun a => familyWeight t (coordIndex a))
    (fun a => familyBasePoint t (pderiv (coordIndex a) (familyEquation t)))
  exact (Equiv.sum_comp coordIndex (fun a => familyWeight t a * familyBasePoint t (pderiv a (familyEquation t)))).trans
    (familyWeight_pairing t)

/-- The required denominator is a unit on the specified member of that cover. -/
theorem overlapGradient_unit (i : Fin 4) (k : Fin 3) (j : Fin 4) :
    IsUnit (algebraMap _ (Localization.Away (overlapGradient i k j)) (overlapGradient i k j)) :=
  IsLocalization.Away.algebraMap_isUnit (overlapGradient i k j)

section NativeDerivative
open CycleQ2GeometricExteriorSheaf
open CycleQ2LiteralThreefoldChartVolume.Relative (baseChangeWithD)
open CycleQ2IncidenceDehomogenizedChart (ChartPolynomial)

/-- The differential of the actual moving edge on any target gradient patch,
written as corrected ambient divergence times the oriented residue generator. -/
theorem familyEdge_derivative (i : Fin 4) (k : Fin 3) {L S : Type} [CommRing L] [CommRing S]
    [Algebra ParameterAlgebra L] [Algebra ParameterAlgebra S]
    (N : Submonoid (ChartPolynomial ParameterAlgebra)) [Algebra (ChartPolynomial ParameterAlgebra) L]
    [IsScalarTower ParameterAlgebra (ChartPolynomial ParameterAlgebra) L] [IsLocalization N L]
    (π : L →ₐ[ParameterAlgebra] S) (φ : MarkedDifference.Ring i k →ₐ[ParameterAlgebra] S)
    (hπ : ∀ p, π (algebraMap _ L p) = φ (targetRestriction i k (familyBasePoint (targetIndex i k) p)))
    (j : Fin 4) (h : IsUnit (φ (overlapGradient i k j)))
    (b : Module.Basis (Fin 3) S (KaehlerDifferential ParameterAlgebra S))
    (hb : ∀ l, b l = KaehlerDifferential.D ParameterAlgebra S (φ (targetRestriction i k
      (familyBasePoint (targetIndex i k) (X (coordIndex (j.succAbove l)))))))
    (w : Fin 4 → L) (hw : ∀ a, π (w a) = φ (MarkedDifference.coefficient i k (X (coordIndex a))))
    (H : L) :
    let F := familyEquation (targetIndex i k)
    let δ := fun a => CycleQ2GeometricLocalizedDerivations.localizedBaseDerivation N L (pderiv (coordIndex a))
    let d := baseChangeWithD (AlgHom.id ℂ ParameterAlgebra) φ.toRingHom (fun c => φ.commutes c)
    (∑ a, w a * δ a (algebraMap _ L F) = H * algebraMap _ L F) →
    frameExteriorD2 b (exteriorMap φ.toRingHom d.val 2 (familyEdge i k)) =
      π ((∑ a, δ a (w a)) - H) • ((-1 : S)^(targetIndex i k).val •
        (((↑h.unit⁻¹ : S) * (-1 : S)^j.val) • exteriorPower.ιMulti S 3 b)) := by
  let t := targetIndex i k
  let x := (targetRestrictionAlg i k).comp (familyBasePointAlg t)
  have hx : x (familyEquation t) = 0 := by
    change targetRestriction i k (familyBasePoint t (familyEquation t)) = 0
    rw [familyBasePoint_equation, map_zero]
  dsimp only
  intro ht
  let d := baseChangeWithD (AlgHom.id ℂ ParameterAlgebra) φ.toRingHom (fun c => φ.commutes c)
  exact differential_of_cofactor coordIndex N _
    (fun a p => CycleQ2GeometricLocalizedDerivations.localizedBaseDerivation_algebraMap N L (pderiv (coordIndex a)) p)
    π x (familyEquation t) hx φ d.val d.property hπ j h b hb _ w hw H ht t.val
    (familyEdge i k) (familyEdge_gradient i k j)
end NativeDerivative

namespace GradientPair
open Module
open CycleQ2LiteralThreefoldDeformedTransition.MarkedVolume (familyRetainedBasis)

abbrev sourceGradient (i : Fin 4) (k : Fin 3) (a : Fin 4) :=
  sourceRestrictionAlg i k (familyBasePoint i (pderiv (coordIndex a) (familyEquation i)))

abbrev pivot (i : Fin 4) (k : Fin 3) (a j : Fin 4) :=
  sourceGradient i k a * overlapGradient i k j

abbrev Patch (i : Fin 4) (k : Fin 3) (a j : Fin 4) := Localization.Away (pivot i k a j)

abbrev restrict (i : Fin 4) (k : Fin 3) (a j : Fin 4) :=
  IsScalarTower.toAlgHom ParameterAlgebra (MarkedDifference.Ring i k) (Patch i k a j)

/-- Source and target units on the sixteen distinguished opens of the relative overlap. -/
theorem source_unit (i : Fin 4) (k : Fin 3) (a j : Fin 4) :
    IsUnit (restrict i k a j (sourceGradient i k a)) :=
  IsLocalization.Away.isUnit_of_dvd (S := Patch i k a j) (pivot i k a j) (dvd_mul_right _ _)

theorem target_unit (i : Fin 4) (k : Fin 3) (a j : Fin 4) :
    IsUnit (restrict i k a j (overlapGradient i k j)) :=
  IsLocalization.Away.isUnit_of_dvd (S := Patch i k a j) (pivot i k a j) (dvd_mul_left _ _)

theorem cover (i : Fin 4) (k : Fin 3) (p : PrimeSpectrum (MarkedDifference.Ring i k)) :
    ∃ a j, pivot i k a j ∉ p.asIdeal := by
  obtain ⟨j, hj⟩ := overlapGradient_cover i k p
  have hs := gradient_cover (sourceRestrictionAlg i k).toRingHom (fun a => familyWeight i (coordIndex a))
    (fun a => familyBasePoint i (pderiv (coordIndex a) (familyEquation i)))
    ((Equiv.sum_comp coordIndex (fun n => familyWeight i n * familyBasePoint i (pderiv n (familyEquation i)))).trans
      (familyWeight_pairing i)) p
  obtain ⟨a, ha⟩ := hs
  exact ⟨a, j, fun h => (p.isPrime.mem_or_mem h).elim ha hj⟩

/-- The three indicated functions give a relative cotangent frame. -/
def HasCoordinateBasis (K S : Type) [CommRing K] [CommRing S] [Algebra K S] (x : Fin 3 → S) : Prop :=
  ∃ e : Basis (Fin 3) S (KaehlerDifferential K S), ∀ l, e l = KaehlerDifferential.D K S (x l)

theorem source_basis (i : Fin 4) (k : Fin 3) (a j : Fin 4) :
    HasCoordinateBasis ParameterAlgebra (Patch i k a j) (fun l =>
      restrict i k a j (sourceRestrictionAlg i k (familyBasePoint i (X (coordIndex (a.succAbove l)))))) := by
  let p : FamilyChart i := (familyTaylor i (X (some k))).fst
  let q : Localization.Away p := CommonChart.base (sourceTaylor i k) (MarkedSpread.denominator (targetIndex i k))
  apply JacobianFrame.exists_basis_on_closed (K := ParameterAlgebra) (S := Patch i k a j)
    (familyEquation i) (MarkedSpread.denominator i) (JacobianFrame.threeRestrictions (K := ParameterAlgebra) p q (pivot i k a j))
    (JacobianFrame.threeRestrictions_etale (K := ParameterAlgebra) p q (pivot i k a j)) a
  exact source_unit i k a j


/-- On each actual source/target pivot patch the retained *target* coordinates
give an exact relative Kähler frame. -/
theorem target_basis (i : Fin 4) (k : Fin 3) (a j : Fin 4) :
    ∃ e : Basis (Fin 3) (Patch i k a j) (KaehlerDifferential ParameterAlgebra (Patch i k a j)), ∀ l, e l =
      KaehlerDifferential.D ParameterAlgebra (Patch i k a j) (restrict i k a j
        (targetRestriction i k (familyBasePoint (targetIndex i k) (X (coordIndex (j.succAbove l)))))) := by
  let x : Fin 3 → Patch i k a j := fun l => restrict i k a j
    (sourceRestrictionAlg i k (familyBasePoint i (X (coordIndex (a.succAbove l)))))
  have he : HasCoordinateBasis ParameterAlgebra (Patch i k a j) x := source_basis i k a j
  have hg : IsUnit (restrict i k a j (targetRestrictionAlg i k
    (familyBasePoint (targetIndex i k) (pderiv (coordIndex j) (familyEquation (targetIndex i k)))))) := target_unit i k a j
  exact familyRetainedBasis (S := Patch i k a j) i k (restrict i k a j) a j
    (Classical.choose he) (Classical.choose_spec he) hg
end GradientPair

namespace GradientPair
open Module CycleQ2GeometricExteriorSheaf
open CycleQ2LiteralThreefoldChartVolume.Relative (baseChangeWithD)
open CycleQ2IncidenceDehomogenizedChart (ChartPolynomial)

/-- The Cartan identity on every actual gradient-pair patch. The chosen frame
and the pivot unit are constructed from the marked overlap itself. -/
theorem derivative (i : Fin 4) (k : Fin 3) (a j : Fin 4) {L : Type} [CommRing L]
    [Algebra ParameterAlgebra L] (N : Submonoid (ChartPolynomial ParameterAlgebra))
    [Algebra (ChartPolynomial ParameterAlgebra) L] [IsScalarTower ParameterAlgebra (ChartPolynomial ParameterAlgebra) L]
    [IsLocalization N L] (π : L →ₐ[ParameterAlgebra] Patch i k a j)
    (hπ : ∀ p, π (algebraMap _ L p) = restrict i k a j (targetRestriction i k (familyBasePoint (targetIndex i k) p)))
    (w : Fin 4 → L) (hw : ∀ n, π (w n) = restrict i k a j (MarkedDifference.coefficient i k (X (coordIndex n))))
    (H : L) :
    let t := targetIndex i k
    let φ := restrict i k a j
    let d := baseChangeWithD (AlgHom.id ℂ ParameterAlgebra) φ.toRingHom (fun c => φ.commutes c)
    let δ := fun n => CycleQ2GeometricLocalizedDerivations.localizedBaseDerivation N L (pderiv (coordIndex n))
    (∑ n, w n * δ n (algebraMap _ L (familyEquation t)) = H * algebraMap _ L (familyEquation t)) →
    ∃ b : Basis (Fin 3) (Patch i k a j) (KaehlerDifferential ParameterAlgebra (Patch i k a j)),
      (∀ l, b l = KaehlerDifferential.D ParameterAlgebra (Patch i k a j)
        (φ (targetRestriction i k (familyBasePoint t (X (coordIndex (j.succAbove l))))))) ∧
      frameExteriorD2 b (exteriorMap φ.toRingHom d.val 2 (familyEdge i k)) =
        π ((∑ n, δ n (w n)) - H) • ((-1 : Patch i k a j)^t.val •
          (((↑(target_unit i k a j).unit⁻¹ : Patch i k a j) * (-1 : Patch i k a j)^j.val) • exteriorPower.ιMulti _ 3 b)) := by
  dsimp only
  intro ht
  let hbasis := target_basis i k a j
  let b := Classical.choose hbasis
  have hb := Classical.choose_spec hbasis
  exact ⟨b, hb, familyEdge_derivative i k N π (restrict i k a j) hπ j (target_unit i k a j) b hb w hw H ht⟩
end GradientPair

section Vertices
open CycleQ2LiteralThreefoldDeformedTransition.MarkedVolume
open CycleQ2LiteralThreefoldChartVolume CycleQ2LiteralThreefoldVolumeVariation
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralAbelJacobiEquations
open CycleQ2LiteralThreefoldResidueMinors (signedOmitted)

/-- Coefficient of the volume variation after restricting a single moving chart. -/
abbrev vertexCoefficient {S : Type} [CommRing S] [Algebra ParameterAlgebra S] {m : Fin 4}
    (f : FamilyChart m →ₐ[ParameterAlgebra] S) :=
  f (RelativeTaylor.quotientMap (familyEquation m) (seedF m) (seedWeights m) (familyDivergence m))

private theorem map_oriented_multiple {A B M N : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]
    (ρ : A →+* B) (g : M →ₛₗ[ρ] N) (c : A) (n : ℕ) (v : M) :
    g (c • ((-1 : A)^n • v)) = ρ c • ((-1 : B)^n • g v) := by
  rw [g.map_smulₛₗ, g.map_smulₛₗ, map_pow, map_neg, map_one]

theorem pull_vertex {S : Type} [CommRing S] [Algebra ParameterAlgebra S] {m : Fin 4}
    (f : FamilyChart m →ₐ[ParameterAlgebra] S) :
    pull f 3 (familyChartThreeForm m) = vertexCoefficient f •
      ((-1 : S)^m.val • pull f 3 (familyChartVolume m)) := by
  exact map_oriented_multiple f.toRingHom (pull f 3) _ m.val (familyChartVolume m)

theorem residue_in_frame {S : Type} [CommRing S] [Algebra ParameterAlgebra S] {m : Fin 4}
    (f : FamilyChart m →ₐ[ParameterAlgebra] S) (j : Fin 4)
    (h : IsUnit (f (familyBasePoint m (pderiv (coordIndex j) (familyEquation m)))))
    (b : Module.Basis (Fin 3) S (KaehlerDifferential ParameterAlgebra S))
    (hb : ∀ l, b l = KaehlerDifferential.D ParameterAlgebra S (point f (coordIndex (j.succAbove l)))) :
    pull f 3 (familyChartVolume m) = (((↑h.unit⁻¹ : S) * (-1 : S)^j.val) • exteriorPower.ιMulti S 3 b) := by
  have hv := gradient_pull f j
  rw [eval_point] at hv
  have hi := congrArg ((↑h.unit⁻¹ : S) • ·) hv
  rw [← mul_smul, h.val_inv_mul, one_smul] at hi
  refine hi.trans ?_
  rw [signedOmitted, ← mul_smul]
  congr 2
  exact funext fun l => (hb l).symm

/-- The derivative coefficient in the target frame gives precisely the
difference of the marked source and target vertices after restriction. -/
theorem vertex_difference {S : Type} [CommRing S] [Algebra ParameterAlgebra S]
    (i : Fin 4) (k : Fin 3) (φ : MarkedDifference.Ring i k →ₐ[ParameterAlgebra] S)
    (j : Fin 4) (h : IsUnit (φ (overlapGradient i k j)))
    (b : Module.Basis (Fin 3) S (KaehlerDifferential ParameterAlgebra S))
    (hb : ∀ l, b l = KaehlerDifferential.D ParameterAlgebra S (φ (targetRestriction i k
      (familyBasePoint (targetIndex i k) (X (coordIndex (j.succAbove l)))))))
    (η : ⋀[S]^2 (KaehlerDifferential ParameterAlgebra S))
    (hη : frameExteriorD2 b η =
      (vertexCoefficient (φ.comp (sourceRestrictionAlg i k)) - vertexCoefficient (φ.comp (targetRestrictionAlg i k))) •
        ((-1 : S)^(targetIndex i k).val • (((↑h.unit⁻¹ : S) * (-1 : S)^j.val) • exteriorPower.ιMulti S 3 b))) :
    frameExteriorD2 b η = pull (φ.comp (sourceRestrictionAlg i k)) 3 (familyChartThreeForm i) -
      pull (φ.comp (targetRestrictionAlg i k)) 3 (familyChartThreeForm (targetIndex i k)) := by
  have hor := familyVolume_overlap_map i k φ
  let cs := vertexCoefficient (φ.comp (sourceRestrictionAlg i k))
  let ct := vertexCoefficient (φ.comp (targetRestrictionAlg i k))
  let ω := (-1 : S)^(targetIndex i k).val • pull (φ.comp (targetRestrictionAlg i k)) 3 (familyChartVolume (targetIndex i k))
  have hr := residue_in_frame (φ.comp (targetRestrictionAlg i k)) j h b hb
  calc
    _ = (cs - ct) • ω := hη.trans (congrArg (fun v => (cs - ct) • ((-1 : S)^(targetIndex i k).val • v)) hr.symm)
    _ = cs • ω - ct • ω := sub_smul cs ct ω
    _ = _ := by rw [pull_vertex, pull_vertex, ← hor]
end Vertices

end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
end

#print axioms CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.familyEdge_gradient
#print axioms CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.familyEdge_derivative
#print axioms CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.GradientPair.cover
#print axioms CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.GradientPair.target_basis
#print axioms CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.GradientPair.derivative

noncomputable section
namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.GradientPair
open Module MvPolynomial CycleQ2IncidenceEtaleParameter CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldLiftDifference CycleQ2GeometricExteriorSheaf
open CycleQ2LiteralThreefoldResidueMinors (coordIndex)
open CycleQ2LiteralThreefoldChartVolume.Relative (baseChangeWithD)
open CycleQ2LiteralThreefoldDeformedTransition.MarkedVolume (pull)
open MarkedSpread MarkedDifference
open CycleQ2LiteralThreefoldVolumeVariationRestriction
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

/-- The moving Čech edge differentiates to the source vertex minus the
target vertex on every member of the actual sixteen-open Jacobian cover. -/
theorem pair_patch (i : Fin 4) (k : Fin 3) (a j : Fin 4)
    (b : Basis (Fin 3) (Patch i k a j) (KaehlerDifferential ParameterAlgebra (Patch i k a j)))
    (hb : ∀ l, b l = KaehlerDifferential.D ParameterAlgebra (Patch i k a j)
      (restrict i k a j (targetRestriction i k (familyBasePoint (targetIndex i k) (X (coordIndex (j.succAbove l))))))) :
    let φ := restrict i k a j
    let d := baseChangeWithD (AlgHom.id ℂ ParameterAlgebra) φ.toRingHom (fun c => φ.commutes c)
    frameExteriorD2 b (exteriorMap φ.toRingHom d.val 2 (familyEdge i k)) =
        pull (φ.comp (sourceRestrictionAlg i k)) 3 (familyChartThreeForm i) -
        pull (φ.comp (targetRestrictionAlg i k)) 3 (familyChartThreeForm (targetIndex i k)) := by
  let φ := restrict i k a j
  let π := φ.comp (MarkedAmbient.project i k)
  have hD := familyEdge_derivative i k (MarkedAmbient.N i k) π φ
    (fun p => congrArg φ (MarkedAmbient.project_base i k p)) j (target_unit i k a j) b hb
    (MarkedAmbient.vector i k) (fun n => congrArg φ (MarkedAmbient.project_vector i k n))
    (MarkedAmbient.multiplier i k) (MarkedAmbient.tangent_localized i k)
  have htrace := (congrArg φ (MarkedAmbient.project_corrected_vector i k)).trans
    (map_sub φ _ _)
  change π ((∑ n, MarkedAmbient.targetPartial i k n (MarkedAmbient.vector i k n)) -
          MarkedAmbient.multiplier i k) =
      vertexCoefficient (φ.comp (sourceRestrictionAlg i k)) -
      vertexCoefficient (φ.comp (targetRestrictionAlg i k)) at htrace
  apply vertex_difference i k φ j (target_unit i k a j) b hb
  exact hD.trans (congrArg (fun c : Patch i k a j => c • _) htrace)
end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.GradientPair
end

#print axioms CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge.GradientPair.pair_patch

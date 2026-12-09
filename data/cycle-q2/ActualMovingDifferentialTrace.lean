import Proposal.ActualMovingResidueIso
import Proposal.ActualMovingQuotientTraceLinear
import Proposal.GeometricLiteralMovingCurveDifferentialNonzero

/-!
# The published trace on actual moving curve differentials

Closed pushforward is natural for the original cohomology scalar maps.
The original residue isomorphism respects those maps, so the published
`differentialTrace` is complex-linear and injective. Its already proved
nonzero value on the original contracted class makes that same trace a
linear equivalence with ℂ. This proves the actual moving marked H′¹ has
finite dimension one, without assuming a Serre-duality dimension statement.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2ActualClosedPushforwardCompatibility

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  TopologicalSpace Topology Opposite
open CycleQ2InjectiveCech
open CycleQ2ClosedEmbeddingSheafExact
open CycleQ2ClosedEmbeddingCohomology

local instance (T : TopCat.{0}) : HasExt.{1} (AbSheaf T) := HasExt.standard _
local instance (T : TopCat.{0}) : HasExt.{1} (T.Sheaf AddCommGrpCat.{0}) := HasExt.standard _

private abbrev directSource {X Y : TopCat.{0}} (f : X ⟶ Y) :
    freeOpen (⊤ : Opens Y) ⟶ (push f).obj (freeOpen (⊤ : Opens X)) :=
  (CycleQ2InjectiveCech.freeOpenSections _ ⊤).symm
    (CycleQ2InjectiveCech.freeOpenSections (freeOpen (⊤ : Opens X)) ⊤ (𝟙 _))

/-- Naturality of the unchanged closed-pushforward cohomology equivalence. -/
theorem pushHEquiv_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : IsClosedEmbedding f) {F G : AbSheaf X} (a : F ⟶ G)
    (n : ℕ) (x : F.H' n ⊤) :
    pushHEquiv f hf G n (x.comp (Ext.mk₀ a) (add_zero n)) =
      (pushHEquiv f hf F n x).comp (Ext.mk₀ ((push f).map a)) (add_zero n) := by
  let := push_preservesFiniteColimits f hf
  let := push_preservesInjectiveObjects f
  change (Ext.mk₀ (directSource f)).comp
      ((x.comp (Ext.mk₀ a) (add_zero n)).mapExactFunctor (push f)) (zero_add n) =
    ((Ext.mk₀ (directSource f)).comp (x.mapExactFunctor (push f)) (zero_add n)).comp
      (Ext.mk₀ ((push f).map a)) (add_zero n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

end CycleQ2ActualClosedPushforwardCompatibility

namespace CycleQ2ActualMovingDifferentialTrace

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2SeedProjectiveImageCocycle (Surface)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame
open CycleQ2LiteralMovingResidueCurve
open CycleQ2LiteralMovingResidueExact (residueQuotient)
open CycleQ2LiteralMovingQuotientTrace (residueTrace)
open CycleQ2LiteralMovingCurveDifferentialNonzero
  (differentialTrace curveClass differentialTrace_curveClass_ne_zero)
open CycleQ2ClosedEmbeddingCohomology (pushHEquiv)
open CycleQ2LiteralAbelJacobiSeedLift (SeedMinorCover)
open CycleQ2ActualMovingResidueIso

local instance (T : TopCat.{0}) : HasExt.{1} (T.Sheaf AddCommGrpCat.{0}) := HasExt.standard _
local instance (T : TopCat.{0}) : HasExt.{1}
    (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) := HasExt.standard _

/-- The curve's cohomology action is induced by its own structural coefficients. -/
instance curveCohomologyModule (t : Fin 3 → ℂ) (n : ℕ) (U : (Curve t).Opens) :
    Module ℂ ((curveForms t).H' n U) :=
  CycleQ2GeometricSheafCohomologyScalar.cohomologyModule
    (Curve t).sheaf (curveCoefficient t) (curveDifferentials t) n U

private abbrev pushH (t : Fin 3 → ℂ) (n : ℕ) :=
  pushHEquiv (curveToSurface t).base (curveToSurface t).isClosedEmbedding (curveForms t) n

/-- The same scalar acts after the original exact closed pushforward. -/
theorem pushHEquiv_scalar (t : Fin 3 → ℂ) (n : ℕ) (z : ℂ)
    (x : (curveForms t).H' n ⊤) :
    pushH t n (z • x) =
      (pushH t n x).comp (Ext.mk₀ (curveScalarEnd t z)) (add_zero n) :=
  CycleQ2ActualClosedPushforwardCompatibility.pushHEquiv_naturality
    (curveToSurface t).base (curveToSurface t).isClosedEmbedding
    (CycleQ2GeometricSheafCohomologyScalar.scalarEnd
      (Curve t).sheaf (curveCoefficient t) (curveDifferentials t) z) n x

/-- The exact native comparison occurring inside the published differential trace. -/
def residueComparison (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i) :
    (curveForms t).H' 1 ⊤ →+ (residueQuotient t).H' 1 ⊤ :=
  ((Ext.mk₀ (curveResidue t ht)).postcomp _ (add_zero 1)).comp (pushH t 1).toAddMonoidHom

/-- The comparison is complex-linear for the independently supplied structural actions. -/
theorem residueComparison_smul (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    (z : ℂ) (x : (curveForms t).H' 1 ⊤) :
    residueComparison t ht (z • x) = z • residueComparison t ht x := by
  change (pushH t 1 (z • x)).comp (Ext.mk₀ (curveResidue t ht)) (add_zero 1) =
    ((pushH t 1 x).comp (Ext.mk₀ (curveResidue t ht)) (add_zero 1)).comp
      (Ext.mk₀ (residueScalarEnd t z)) (add_zero 1)
  rw [pushHEquiv_scalar, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    curveResidue_scalar]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

/-- The native comparison is injective because its actual sheaf map is an isomorphism. -/
theorem residueComparison_injective (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    (hs : SeedMinorCover t) : Function.Injective (residueComparison t ht) := by
  let := curveResidue_isIso t ht hs
  let H := ((Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology (show TopCat from Surface)) 1).map
      (curveResidue t ht)).app (op ⊤)
  change Function.Injective (fun x => H (pushH t 1 x))
  exact (ConcreteCategory.bijective_of_isIso H).injective.comp (pushH t 1).injective

/-- The published differential trace, with its proved structural linearity. -/
def differentialTraceLinear (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i) :
    (curveForms t).H' 1 ⊤ →ₗ[ℂ] ℂ :=
  { differentialTrace t ht with
    map_smul' := fun z x => by
      change residueTrace t ht (residueComparison t ht (z • x)) =
        z • residueTrace t ht (residueComparison t ht x)
      rw [residueComparison_smul]
      exact (CycleQ2ActualMovingQuotientTraceLinear.residueTraceLinear t ht).map_smul z _ }

/-- Faithfulness of the original differential trace follows from the proved pole vanishing. -/
theorem differentialTraceLinear_injective (t : Fin 3 → ℂ)
    (ht : ∀ i, ChartRegular t i) (hs : SeedMinorCover t) :
    Function.Injective (differentialTraceLinear t ht) :=
  (CycleQ2ActualMovingQuotientTraceLinear.residueTraceLinear_injective t ht).comp
    (residueComparison_injective t ht hs)

/-- The already known marked trace value supplies a preimage of every scalar. -/
theorem differentialTraceLinear_surjective (t : Fin 3 → ℂ)
    (ht : ∀ i, ChartRegular t i) :
    Function.Surjective (differentialTraceLinear t ht) := by
  intro z
  let a := differentialTrace t ht (curveClass t)
  have ha : a ≠ 0 := differentialTrace_curveClass_ne_zero t ht
  refine ⟨(z / a) • curveClass t, ?_⟩
  rw [map_smul]
  change (z / a) * a = z
  exact div_mul_cancel₀ z ha

/-- The original normalized marked differential trace is an actual linear equivalence. -/
def differentialTraceEquiv (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    (hs : SeedMinorCover t) : (curveForms t).H' 1 ⊤ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (differentialTraceLinear t ht)
    ⟨differentialTraceLinear_injective t ht hs, differentialTraceLinear_surjective t ht⟩

/-- The actual moving curve's marked differential cohomology has dimension one. -/
theorem finite_and_finrank_eq_one (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    (hs : SeedMinorCover t) :
    Module.Finite ℂ ((curveForms t).H' 1 ⊤) ∧
      Module.finrank ℂ ((curveForms t).H' 1 ⊤) = 1 := by
  constructor
  · exact Module.Finite.of_injective (differentialTraceLinear t ht)
      (differentialTraceLinear_injective t ht hs)
  · simpa using (differentialTraceEquiv t ht hs).finrank_eq

end CycleQ2ActualMovingDifferentialTrace
end

#print axioms CycleQ2ActualClosedPushforwardCompatibility.pushHEquiv_naturality
#print axioms CycleQ2ActualMovingDifferentialTrace.differentialTraceEquiv
#print axioms CycleQ2ActualMovingDifferentialTrace.finite_and_finrank_eq_one

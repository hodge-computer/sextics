import Proposal.GeometricLiteralMovingQuotientTrace
import Proposal.GeometricLiteralMovingResidueConnecting
import Proposal.GeometricLiteralMovingChernTrace
import Proposal.ModuleCokernelScalars
import Proposal.PencilMarkedOrbitTranslatedNormal
import Proposal.PencilMarkedPoleSheaf

/-!
# Injectivity of the marked residue trace

The ideal of the moving divisor is the orbit ideal twisted by minus four.
In the canonical cubic frame its pole sheaf therefore occurs in the
degree-seven orbit sequence. Vanishing of first cohomology of the middle
term makes the boundary into surface cohomology injective.

Prepared for fqlx with OpenAI Codex assistance. See solution.md.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2IncidenceMarkedInjectivity

open CategoryTheory CategoryTheory.Abelian Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedSectionSheaf CycleQ2SeedSectionSheafSections CycleQ2SeedSectionSheafTwist
  CycleQ2SeedSectionSheafLocal CycleQ2SeedSectionSheafMono CycleQ2SeedSectionSheafIdealOverlap
  CycleQ2SeedSectionSheafKernel CycleQ2SeedSectionSheafIso CycleQ2SeedSectionDivisorFrames
  CycleQ2SeedSectionAffineInjective CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedPoleSheaf CycleQ2LiteralMovingResidueExact
  CycleQ2LiteralMovingQuotientTrace CycleQ2InjectiveCech

private theorem source_range (A : Chart) :
    LinearMap.range (sourceCoordinate A.i A.V A.within) = ideal A := by
  have he : LinearMap.range (sourceCoordinate A.i A.V A.within) =
      LinearMap.range (idealCoordinate A.i A.V A.within) := by
    apply le_antisymm
    · rintro _ ⟨s, rfl⟩
      exact ⟨(chartProjection A.i).app A.V s, rfl⟩
    · rintro _ ⟨s, rfl⟩
      obtain ⟨y, rfl⟩ := chartProjection_app_surjective A.i A.V A.within s
      exact ⟨y, rfl⟩
  rw [he, idealCoordinate_range_span]
  change _ = (chartFactorData A.i).leftIdeal.map (chartSectionMap A.i A.V A.within)
  rw [CycleQ2SeedProjectiveImageTwist.Regrading.leftIdeal_eq_span,
    Ideal.map_span, ← Set.range_comp]
  rfl

private def sourceEquiv (A : Chart) :
    Γ(twistedIdeal, A.V) ≃ₗ[scalar A] ideal A :=
  (LinearEquiv.ofInjective (sourceCoordinate A.i A.V A.within)
    (sourceCoordinate_injective A.i A.V A.within)).trans (LinearEquiv.ofEq _ _ (source_range A))

variable (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)

private def evalEquiv (V : Surface.Opens) :
    Γ(twistedIdeal, V) ≃ₗ[Γ(Surface, V)] Γ(curveIdeal t, V) :=
  LinearEquiv.ofBijective ((evaluationToCurveIdeal t).val.app (op V)).hom
    ⟨evaluationToCurveIdeal_app_injective t ht V, evaluationToCurveIdeal_app_surjective t ht V⟩

/-- Coordinates on the actual moving ideal, compatible with both restriction
and change of the projective chart. -/
def coordinates : IdealCoordinates (curveIdeal t) where
  atChart A := (evalEquiv t ht A.V).symm.trans (sourceEquiv A)
  restrict {A B} h s := by
    obtain ⟨x, rfl⟩ := (evalEquiv t ht A.V).surjective s
    have hr : moduleRes (curveIdeal t) h (evalEquiv t ht A.V x) =
        evalEquiv t ht B.V (moduleRes twistedIdeal h x) :=
      moduleRes_app (evaluationToCurveIdeal t) h x
    rw [hr]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change Surface.presheaf.map (homOfLE h).op (sourceCoordinate A.i A.V A.within x) =
      (transitionUnit A.i B.i B.V (h.trans A.within) B.within : Γ(Surface,B.V)) ^ 4 *
        sourceCoordinate B.i B.V B.within (moduleRes twistedIdeal h x)
    rw [sourceCoordinate_restrict, sourceCoordinate_transition A.i B.i B.V
      (h.trans A.within) B.within]
    rfl

local instance (X : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

local instance : HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} (show TopCat from Surface)) :=
  HasExt.standard _

include ht in
/-- The degree-seven orbit sequence computes the pole sheaf of this divisor. -/
theorem pole_hOne : Subsingleton ((residueComplex t).X₂.H' 1 ⊤) := by
  let e := (extFunctorObj (freeOpen (⊤ : Surface.Opens)) 1).mapIso (poleIso (coordinates t ht)).symm
  exact ⟨fun a b => e.addCommGroupIsoToAddEquiv.injective
    (CycleQ2PencilMarkedOrbitTranslatedNormal.hOne.elim _ _)⟩

/-- The scalar residue detects every first cohomology class of the moving quotient. -/
theorem residueTrace_injective : Function.Injective (residueTrace t ht) := by
  intro x y h
  obtain ⟨z, hz⟩ := (residueTrace_eq_zero_iff t ht (x - y)).mp (by rw [map_sub, h, sub_self])
  erw [(pole_hOne t ht).elim z 0, Ext.zero_comp] at hz
  exact sub_eq_zero.mp hz.symm

open CycleQ2LocalHomFrame CycleQ2SeedSectionSheafCurveBinding
  CycleQ2SurfaceCechTwoScalar CycleQ2GeometricIntrinsicCartierCohomology
  CycleQ2LiteralCotangentTrace CycleQ2LiteralMovingResidueClass
  CycleQ2LiteralAbelJacobiMovingFaces CycleQ2LiteralMovingResidueConnecting
  CycleQ2LiteralMovingChernTrace
open CycleQ2SurfaceCoordinateFrames (CanonicalForms)

/-- Multiplication on the two module sheaves induces multiplication on
the additive cokernel, and hence on its cohomology. -/
instance quotientModule (n : ℕ) (U : Surface.Opens) :
    Module ℂ ((residueQuotient t).H' n U) :=
  CycleQ2ModuleCokernelScalars.cohomologyModule Surface.sheaf
    (surfaceGlobalCoefficient 57 1) (idealRegularInclusion (curveToSurface t) CanonicalForms) n U

private def boundary : (residueQuotient t).H' 1 ⊤ →+ CanonicalH2 :=
  residueConnecting t ht ⊤

private theorem residueConnecting_smul (c : ℂ) (x : (residueQuotient t).H' 1 ⊤) :
    boundary t ht (c • x) = c • boundary t ht x :=
  openConnecting_naturality (residueShortExact t ht) (residueShortExact t ht)
    (CycleQ2ModuleCokernelScalars.scalarComplexEnd Surface.sheaf
      (surfaceGlobalCoefficient 57 1) (idealRegularInclusion (curveToSurface t) CanonicalForms) c)
    1 ⊤ x

theorem residueTrace_smul (c : ℂ) (x : (residueQuotient t).H' 1 ⊤) :
    residueTrace t ht (c • x) = c • residueTrace t ht x :=
  (congrArg algebraicTrace (residueConnecting_smul t ht c x)).trans
    (algebraicTrace.map_smul c _)

/-- The original Chern-cubic computation gives a generator for the trace line. -/
theorem residueTrace_contracted_ne_zero :
    residueTrace t ht (residueClass t ht pivotOne pivotOne_closed) ≠ 0 := by
  intro he
  exact movingClass_cubic_trace_ne_zero t ht
    ((congrArg algebraicTrace (residueConnecting_contracted t ht)).symm.trans he)

/-- The scalar residue with its structural action of the complex numbers. -/
def traceLinear : (residueQuotient t).H' 1 ⊤ →ₗ[ℂ] ℂ :=
  { residueTrace t ht with map_smul' := residueTrace_smul t ht }

/-- The genuine quotient trace identifies the marked residue space with ℂ. -/
def traceEquiv : (residueQuotient t).H' 1 ⊤ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (traceLinear t ht) ⟨residueTrace_injective t ht, by
    intro c
    let x := residueClass t ht pivotOne pivotOne_closed
    have hx : traceLinear t ht x ≠ 0 := residueTrace_contracted_ne_zero t ht
    exact ⟨(c / traceLinear t ht x) • x, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]⟩⟩

include ht in
theorem quotient_finrank : Module.finrank ℂ ((residueQuotient t).H' 1 ⊤) = 1 :=
  (traceEquiv t ht).finrank_eq.trans (Module.finrank_self ℂ)

end CycleQ2IncidenceMarkedInjectivity
end

#print axioms CycleQ2IncidenceMarkedInjectivity.pole_hOne
#print axioms CycleQ2IncidenceMarkedInjectivity.residueTrace_injective
#print axioms CycleQ2IncidenceMarkedInjectivity.traceEquiv
#print axioms CycleQ2IncidenceMarkedInjectivity.quotient_finrank

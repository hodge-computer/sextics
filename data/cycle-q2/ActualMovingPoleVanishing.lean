import Proposal.GeometricSeedSectionSheafIso
import Proposal.GeometricLiteralMovingResiduePole
import Proposal.PencilMarkedPoleSheaf
import Proposal.PencilMarkedOrbitTranslatedNormal

/-!
# Vanishing for the pole sheaf of the actual moving Cartier curve

The proved original ideal isomorphism transports the negative-fourth orbit
coordinates to the actual moving ideal.  Reading internal Hom in those
coordinates identifies the genuine moving pole sheaf with the existing
degree-seven orbit-divisor sequence.  Its already proved H¹ vanishing then
applies to the moving pole sheaf, without replacing the moving curve.

Development source: compilation and independent kernel replay are pending.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2ActualMovingPoleVanishing

open CategoryTheory Opposite AlgebraicGeometry
open CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedSectionSheaf CycleQ2SeedSectionSheafSections
  CycleQ2SeedSectionSheafMono CycleQ2SeedSectionSheafIdealOverlap
  CycleQ2SeedSectionSheafLocal CycleQ2SeedSectionSheafTwist
  CycleQ2SeedSectionSheafCurveBinding CycleQ2SeedSectionAffineInjective
  CycleQ2SeedSectionSheafKernel CycleQ2SeedSectionSheafIso
  CycleQ2PencilMarkedOrbitDivisorCharts CycleQ2PencilMarkedOrbitOverlapNormal
open CycleQ2PencilMarkedPoleSheaf (IdealCoordinates)
open CycleQ2GeometricModuleLocalIso (addSheaf)
open CycleQ2LiteralMovingResiduePole (PoleForms)

private theorem idealCoordinate_range (A : Chart) :
    LinearMap.range (idealCoordinate A.i A.V A.within) = ideal A := by
  rw [idealCoordinate_range_span]
  change Ideal.span (Set.range (sectionLeft A.i A.V A.within)) =
    (chartFactorData A.i).leftIdeal.map
      (chartSectionMap A.i A.V A.within)
  rw [CycleQ2SeedProjectiveImageTwist.Regrading.leftIdeal_eq_span,
    Ideal.map_span, ← Set.range_comp]
  rfl

/-- The original chart ideal is the actual mapped orbit ideal on every subopen. -/
def idealCoordinatesEquiv (A : Chart) :
    Γ(idealPatch A.i, A.V) ≃ₗ[scalar A] ideal A :=
  (LinearEquiv.ofInjective (idealCoordinate A.i A.V A.within)
    (idealCoordinate_injective A.i A.V A.within)).trans
      (LinearEquiv.ofEq _ _ (idealCoordinate_range A))

/-- Coordinates of the original negative-fourth twisted ideal. -/
def sourceCoordinatesEquiv (A : Chart) :
    Γ(twistedIdeal, A.V) ≃ₗ[scalar A] ideal A :=
  (chartProjectionSectionsEquiv A.i A.V A.within).trans (idealCoordinatesEquiv A)

theorem sourceCoordinatesEquiv_val (A : Chart) (s : Γ(twistedIdeal, A.V)) :
    (sourceCoordinatesEquiv A s : scalar A) = sourceCoordinate A.i A.V A.within s := rfl

variable (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)

/-- The actual evaluation into the moving curve ideal, on arbitrary opens. -/
def sourceToMoving (V : Surface.Opens) :
    Γ(twistedIdeal, V) ≃ₗ[Γ(Surface,V)] Γ(curveIdeal t, V) :=
  LinearEquiv.ofBijective ((evaluationToCurveIdeal t).val.app (op V)).hom
    ⟨evaluationToCurveIdeal_app_injective t ht V,
      evaluationToCurveIdeal_app_surjective t ht V⟩

theorem sourceToMoving_apply (V : Surface.Opens) (s : Γ(twistedIdeal, V)) :
    sourceToMoving t ht V s = (evaluationToCurveIdeal t).app V s := rfl

theorem sourceToMoving_symm_restrict {V W : Surface.Opens} (h : W ≤ V)
    (s : Γ(curveIdeal t, V)) :
    moduleRes twistedIdeal h ((sourceToMoving t ht V).symm s) =
      (sourceToMoving t ht W).symm (moduleRes (curveIdeal t) h s) := by
  apply (sourceToMoving t ht W).injective
  rw [LinearEquiv.apply_symm_apply]
  change (evaluationToCurveIdeal t).app W
    (moduleRes twistedIdeal h ((sourceToMoving t ht V).symm s)) = _
  rw [← moduleRes_app]
  exact congrArg (moduleRes (curveIdeal t) h)
    ((sourceToMoving t ht V).apply_symm_apply s)

/-- The negative-fourth orbit coordinates belong to the actual moving ideal. -/
def movingIdealCoordinates : IdealCoordinates (curveIdeal t) where
  atChart A := (sourceToMoving t ht A.V).symm.trans (sourceCoordinatesEquiv A)
  restrict {A B} h s := by
    apply Subtype.ext
    change resMap A.V h
        (sourceCoordinate A.i A.V A.within ((sourceToMoving t ht A.V).symm s)) =
      coefficient 4 h * sourceCoordinate B.i B.V B.within
        ((sourceToMoving t ht B.V).symm (moduleRes (curveIdeal t) h s))
    rw [sourceCoordinate_restrict, sourceToMoving_symm_restrict]
    exact sourceCoordinate_transition A.i B.i B.V (h.trans A.within) B.within _

/-- The existing orbit-divisor sequence is the genuine moving pole sheaf. -/
def movingPoleIso :
    (CycleQ2PencilMarkedOrbitDivisorSequence.sequence 7).X₂ ≅ addSheaf (PoleForms t) :=
  CycleQ2PencilMarkedPoleSheaf.poleIso (movingIdealCoordinates t ht)

local instance : CategoryTheory.HasExt.{1}
    (CycleQ2GeometricSheafLocalIso.AddSheaf Surface) := CategoryTheory.HasExt.standard _

/-- H¹ of the actual moving pole sheaf vanishes for the original regular vector. -/
theorem movingPole_hOne : Subsingleton ((addSheaf (PoleForms t)).H' 1 ⊤) := by
  let e := (CategoryTheory.Abelian.extFunctorObj
    (CycleQ2InjectiveCech.freeOpen (⊤ : Surface.Opens)) 1).mapIso (movingPoleIso t ht)
  letI := CycleQ2PencilMarkedOrbitTranslatedNormal.hOne
  exact ⟨fun x y => e.addCommGroupIsoToAddEquiv.symm.injective (Subsingleton.elim _ _)⟩

end CycleQ2ActualMovingPoleVanishing
end

#print axioms CycleQ2ActualMovingPoleVanishing.movingIdealCoordinates
#print axioms CycleQ2ActualMovingPoleVanishing.movingPoleIso
#print axioms CycleQ2ActualMovingPoleVanishing.movingPole_hOne

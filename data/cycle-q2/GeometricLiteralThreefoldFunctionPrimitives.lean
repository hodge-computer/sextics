import Proposal.GeometricClosedEmbeddingCohomology
import Proposal.GeometricHodgeTwistTorusChart
import Proposal.GeometricHodgeThreefoldLiteral
import Proposal.GeometricLiteralThreefoldHodgeCech

/-!
# Structure sheaf vanishing and Čech primitives on the fixed threefold

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Structure-sheaf cohomology under a scheme isomorphism

The actual scheme section isomorphisms identify the target structure sheaf
with the direct image of the source structure sheaf. Transporting Ext and
then the terminal-open comparison gives ordinary cohomology in every degree.
-/

noncomputable section
namespace CycleQ2SchemeStructureCohomology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2GeometricProjectiveHOne (structureAdditiveSheaf additiveForget)
open CycleQ2ClosedEmbeddingSheafExact (push)
open CycleQ2ClosedEmbeddingCohomology (pushHEquiv)
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2GeometricSheafCohomologyRestriction (terminalCohomologyEquiv)

local instance (X : TopCat.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _

variable {X Y : Scheme.{0}} (e : X ≅ Y)

def structurePushIso : structureAdditiveSheaf Y ≅
    (push e.hom.base).obj (structureAdditiveSheaf X) := by
  apply ObjectProperty.isoMk _
  refine NatIso.ofComponents (fun U => additiveForget.mapIso (asIso (e.hom.app U.unop))) ?_
  intro U V f
  change additiveForget.map (Y.presheaf.map f) ≫ additiveForget.map (e.hom.app V.unop) =
    additiveForget.map (e.hom.app U.unop) ≫ additiveForget.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg additiveForget.map (e.hom.naturality f)

def openCohomology (n : ℕ) :
    (structureAdditiveSheaf X).H' n ⊤ ≃+ (structureAdditiveSheaf Y).H' n ⊤ :=
  (pushHEquiv e.hom.base e.hom.isClosedEmbedding (structureAdditiveSheaf X) n).trans
    ((((Sheaf.cohomologyPresheafFunctor _ n).mapIso (structurePushIso e).symm).app
      (op ⊤)).addCommGroupIsoToAddEquiv)

def ordinaryCohomology (n : ℕ) :
    (structureAdditiveSheaf X).H n ≃+ (structureAdditiveSheaf Y).H n :=
  (terminalCohomologyEquiv _ (structureAdditiveSheaf X) ⊤ isTerminalTop n).symm.trans
    ((openCohomology e n).trans
      (terminalCohomologyEquiv _ (structureAdditiveSheaf Y) ⊤ isTerminalTop n))

end CycleQ2SchemeStructureCohomology
end

/-!
## Actual structure-sheaf primitives on the monic weighted sextic

The common Laurent coordinates give primitives for actual structure-sheaf
one- and two-cocycles on the four weight-one opens. Affine local vanishing
then identifies both intermediate ordinary cohomology groups as zero.
-/

noncomputable section
namespace CycleQ2HodgeStructureVanishing

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen vertexCoefficient)
open CycleQ2GeometricProjectiveHOne (structureAdditiveSheaf)
open CycleQ2InjectiveCech CycleQ2FiniteInjectiveCech CycleQ2GeometricSheafLocalIso
open CycleQ2HodgeTwistTorusChart (structureLaurentSections)

local instance (X : TopCat.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _

variable {R : Type} [CommRing R] [Nontrivial R] (φ : CoeffRing →+* R)
  (h : IsUnit (φ vertexCoefficient))

abbrev O := structureAdditiveSheaf (threefold φ)
abbrev U := coordinateOpen φ

include h in
/-- An actual one-cocycle on the original four opens has vertex primitives. -/
theorem one_primitive (c : One (O φ) (U φ)) (hc : IsOneCocycle (O φ) (U φ) c) :
    ∃ p : CycleQ2FiniteCechDescent.Zero (O φ) (U φ),
      ∀ i j W hi hj, res (O φ) hj (p j) - res (O φ) hi (p i) =
        edgeValue (O φ) (U φ) c i j W hi hj :=
  CycleQ2HodgeTwistCoordinates.one_primitive (structureLaurentSections φ h) c hc

include h in
/-- An actual two-cocycle has an edge primitive on these same opens. -/
theorem two_primitive (c : Two (O φ) (U φ)) (hc : IsTwoCocycle (O φ) (U φ) c) :
    ∃ b : One (O φ) (U φ), ∀ i j k W hi hj hk,
      boundaryValue (O φ) (U φ) b i j k W hi hj hk =
        faceValue (O φ) (U φ) c i j k W hi hj hk :=
  CycleQ2HodgeTwistCoordinates.two_primitive (structureLaurentSections φ h) c hc

include h in
/-- Both intermediate cohomology groups of the genuine structure sheaf vanish. -/
theorem ordinary_vanishing : Subsingleton ((O φ).H 1) ∧ Subsingleton ((O φ).H 2) := by
  have ha (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S) :
      IsAffineOpen (S.inf (coordinateOpen φ)) := by
    rw [← CycleQ2HodgeTwistFaces.face_inf φ i S hi]
    exact CycleQ2HodgeTwistFaces.face_affine φ i _
  apply CycleQ2HodgeTwistCoordinates.ordinary_vanishing (structureLaurentSections φ h)
    (CycleQ2GeometricHodgeThreefold.coordinateOpens_cover φ h)
  · intro i
    simpa using ha {i} i (by simp)
  · intro i j
    simpa using ha {i,j} i (by simp)
  · intro i
    exact { app := fun V hV => AddEquiv.refl _, naturality := fun _ _ _ => rfl }

end CycleQ2HodgeStructureVanishing
end

/-!
## Vanishing of H-one and H-two of the original threefold's structure sheaf

The full coefficient model is identified with the same fixed incidence
threefold used by the corrected filtered test. Its actual scheme section
maps transport ordinary structure-sheaf cohomology and its vanishing.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldStructureVanishing

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CycleQ2GeometricProjectiveHOne (structureAdditiveSheaf)
open CycleQ2LiteralAmbientSmooth (IncidenceFiber)
open CycleQ2GeometricHodgeThreefoldIncidence (literalEval literalIso literal_vertex_unit)
open CycleQ2SchemeStructureCohomology (ordinaryCohomology)
open CycleQ2InjectiveCech (AbSheaf)

local instance (X : TopCat.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _

/-- Both intermediate groups vanish on the original incidence threefold. -/
theorem ordinary_vanishing :
    Subsingleton ((structureAdditiveSheaf (IncidenceFiber 57)).H 1) ∧
    Subsingleton ((structureAdditiveSheaf (IncidenceFiber 57)).H 2) := by
  obtain ⟨h1,h2⟩ := CycleQ2HodgeStructureVanishing.ordinary_vanishing literalEval literal_vertex_unit
  constructor
  · letI := h1
    exact (ordinaryCohomology literalIso 1).surjective.subsingleton
  · letI := h2
    exact (ordinaryCohomology literalIso 2).surjective.subsingleton

end CycleQ2LiteralThreefoldStructureVanishing
end

/-!
## Function-valued Cech primitives on the original four affine opens

Ordinary H-two vanishing transfers to the terminal-open Ext group. The
checked four-open comparison then lifts each closed four-face cochain to
an actual six-edge primitive on the fixed threefold's original cover.
This removes the function component of a hypothetical unfiltered boundary.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldFunctionPrimitives

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open CycleQ2GeometricProjectiveHOne (structureAdditiveSheaf affineFrameHOne_subsingleton)
open CycleQ2LiteralAmbientCharts (fixedOpen fixedOpen_cover fixedChart)
open CycleQ2LiteralThreefoldHodgeCech (Threefold)
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2GeometricSheafCohomologyRestriction (terminalCohomologyEquiv)

local instance (X : TopCat.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _

abbrev O := structureAdditiveSheaf Threefold

/-- The terminal-open degree-two group is the same zero ordinary group. -/
theorem terminal_two_subsingleton : Subsingleton (O.H' 2 ⊤) := by
  letI := CycleQ2LiteralThreefoldStructureVanishing.ordinary_vanishing.2
  exact (terminalCohomologyEquiv _ O ⊤ isTerminalTop 2).injective.subsingleton

theorem chart_one_subsingleton (i : Fin 4) : Subsingleton (O.H' 1 (fixedOpen i)) :=
  affineFrameHOne_subsingleton (fixedChart i).symm O (Iso.refl _)

/-- Every closed function-valued four-face cochain on the original cover has
an actual primitive on its six original pair intersections. -/
theorem two_primitive (c : CycleQ2CechTwoToDerived.Two O fixedOpen)
    (hc : CycleQ2CechTwoToDerived.d2 O fixedOpen c = 0) :
    ∃ b : CycleQ2CechTwoToDerived.One O fixedOpen,
      CycleQ2CechTwoToDerived.d1 O fixedOpen b = c := by
  letI := terminal_two_subsingleton
  exact CycleQ2CechTwoToDerived.cechTwoClass_eq_zero_implies_boundary fixedOpen
    fixedOpen_cover c hc chart_one_subsingleton (Subsingleton.elim _ _)

end CycleQ2LiteralThreefoldFunctionPrimitives
end

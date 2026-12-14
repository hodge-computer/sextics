import Proposal.GeometricLiteralCanonicalH2Surjective
import Proposal.GeometricIncidenceFirstOrderCanonicalH2
import Proposal.GeometricCanonicalResidueNonzero
import Proposal.GeometricCartierOrbitCompatibility
import Proposal.GeometricLiteralOrbitChern
import Proposal.GeometricFiniteCechOrbitPullback
import Proposal.GeometricLiteralOrbitCoordinate
import Proposal.GeometricLiteralCotangentTrace
import Proposal.GeometricAutomorphismCohomology
import Proposal.GeometricCotangentPairAction
import Proposal.GeometricLiteralCotangentShortExact
import Proposal.GeometricLiteralOrbitBoundary
import Proposal.GeometricLiteralOrbitCoordinateClassAction

/-!
# The cubic pairing of the three translated Chern classes

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Coordinate representative of the actual Chern boundary

Affine H¹ and H² vanishing on the coordinate cover gives a homogeneous
representative for every structure-sheaf degree-two class.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace CycleQ2LiteralOrbitTrace

open CycleQ2GeometricHomogeneousWeight
open CategoryTheory TopologicalSpace
  CycleQ2ThreeOpenH2Naturality CycleQ2GeometricProjectiveHOne
  CycleQ2ProjectiveCoordinateH2 CycleQ2ProjectiveCoordinateCohomology
  CycleQ2CanonicalCoordinateH2

local instance schemeSheavesHasExt (S : AlgebraicGeometry.Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) := HasExt.standard _

/-- The two coordinate-cover boundaries applied to a homogeneous fraction. -/
def structureCoordinateClass : HomogeneousCoordinateTop 57 →+
    (structureAdditiveSheaf CycleQ2CanonicalCoordinateH2.Surface).H' 2 ⊤ :=
  (connectingAtTop (structureAdditiveSheaf CycleQ2CanonicalCoordinateH2.Surface)
    (CycleQ2CanonicalCoordinateH2.CoordinateOpen 0) (CycleQ2CanonicalCoordinateH2.CoordinateOpen 1)
    (CycleQ2CanonicalCoordinateH2.CoordinateOpen 2) CycleQ2CanonicalCoordinateH2.coordinateCover).comp
    (tripleSections 57 1).toRingHom.toAddMonoidHom

/-- The affineness of the three charts and their pair intersections gives
a homogeneous representative for each degree-two class. -/
theorem structureCoordinateClass_surjective : Function.Surjective structureCoordinateClass := by
  let F := structureAdditiveSheaf Surface
  have h2 (i : Fin 3) : Subsingleton (F.H' 2 (CoordinateOpen i)) :=
    affineFrameHTwo_subsingleton (coordinateOpenChart 57 1 i) F (CategoryTheory.Iso.refl _)
      (CycleQ2GeometricAffineHTwo.affine_H_two_subsingleton _)
  have h1 (i j : Fin 3) : Subsingleton (F.H' 1 (CoordinateOpen i ⊓ CoordinateOpen j)) := by
    rw [← coordinateIntersection_pair 57 1 i j]
    exact coordinateIntersection_H_one_subsingleton 57 1 {i,j} (by simp)
  let := h2 0
  let := h2 1
  let := h2 2
  let := h1 0 1
  let := h1 0 2
  let := h1 1 2
  exact (CycleQ2ThreeOpenH2Surjectivity.connectingAtTop_surjective F
    (CoordinateOpen 0) (CoordinateOpen 1) (CoordinateOpen 2) coordinateCover).comp
      (tripleSections 57 1).surjective

end CycleQ2LiteralOrbitTrace
end

end

/-!
## Trace of the cyclic action on the retained cubic pairing

On the coordinate triple overlap, the inverse-character sum of the three
actual localized substitutions is three times the character-one component.
The incidence cubic has character zero. The coefficient defining the
canonical trace has character one. These facts determine the scalar on
the genuine canonical triple sections arising from the cubic map.
-/

noncomputable section

namespace CycleQ2LiteralOrbitTrace

open MvPolynomial CycleQ2GeometricCoordinateCharacter CycleQ2GeometricSurfaceCoordinates
  CycleQ2GeometricLaurentTop CycleQ2GeometricHomogeneousWeight
  CycleQ2OrbitTraceBridge CycleQ2SeedCyclicAction CycleQ2CoordinateCechTrace
  CycleQ2GeometricCartierNormalLift CycleQ2GeometricSeedNormalIdeals
  CycleQ2IncidenceNormalForm CycleQ2IncidenceFirstOrderTrace
  CycleQ2IncidenceFirstOrderCanonicalH2 CycleQ2CanonicalCoordinateH2
  CycleQ2CanonicalCoordinateCoefficients CycleQ2CanonicalResidueNonzero

private theorem twistedProject (ζ : ℂ) (hζ : ζ ^ 3 = 1)
    (r : ℂ) (χ : ZMod 3) (q : CoordinateLocal r 1 Finset.univ) :
    coordinateProject r Finset.univ χ (coordinateTwistedOrbit ζ hζ r q) =
      (1 + ζ ^ 2 * ζ ^ χ.val + ζ * (ζ ^ χ.val * ζ ^ χ.val)) •
        coordinateProject r Finset.univ χ q := by
  rw [coordinateProject_twistedOrbit, coordinateTwistedOrbit_eq_twistedLinear]
  simp only [twistedOrbit, coordinateLinearAction_project, map_smul,
    add_smul, one_smul, smul_smul]

/-- The equality holds for the entire localized fraction of the original
representative, before applying any trace or taking any cohomology class. -/
theorem twistedOrbit_eq_three_project (ζ : ℂ) (hζ : ζ ^ 3 = 1)
    (hprim : ζ ^ 2 + ζ + 1 = 0) (r : ℂ) (q : CoordinateLocal r 1 Finset.univ) :
    coordinateTwistedOrbit ζ hζ r q = (3 : ℕ) • coordinateProject r Finset.univ 1 q := by
  conv_lhs => rw [← coordinateProject_total r Finset.univ (coordinateTwistedOrbit ζ hζ r q)]
  change (∑ χ : Fin 3, coordinateProject r Finset.univ χ (coordinateTwistedOrbit ζ hζ r q)) = _
  rw [Fin.sum_univ_three]
  change coordinateProject r Finset.univ 0 (coordinateTwistedOrbit ζ hζ r q) +
    coordinateProject r Finset.univ 1 (coordinateTwistedOrbit ζ hζ r q) +
    coordinateProject r Finset.univ 2 (coordinateTwistedOrbit ζ hζ r q) = _
  rw [twistedProject ζ hζ r 0 q,
    coordinateProject_one_twistedOrbit ζ hζ r q, twistedProject ζ hζ r 2 q]
  have h0 : (1 : ℂ) + ζ ^ 2 * ζ ^ (0 : ZMod 3).val +
      ζ * (ζ ^ (0 : ZMod 3).val * ζ ^ (0 : ZMod 3).val) = 0 := by
    change 1 + ζ ^ 2 * ζ ^ 0 + ζ * (ζ ^ 0 * ζ ^ 0) = 0
    linear_combination hprim
  have h2 : (1 : ℂ) + ζ ^ 2 * ζ ^ (2 : ZMod 3).val +
      ζ * (ζ ^ (2 : ZMod 3).val * ζ ^ (2 : ZMod 3).val) = 0 := by
    change 1 + ζ ^ 2 * ζ ^ 2 + ζ * (ζ ^ 2 * ζ ^ 2) = 0
    linear_combination hprim + (ζ + ζ ^ 2) * hζ
  simp only [h0, h2, zero_smul, zero_add, add_zero]

theorem firstOrderCubic_character :
    firstOrderWeightedCubic.val.IsWeightedHomogeneous characterWeight 0 := by
  intro e he
  have h := fullInvariantPolynomial_homogeneous 3
    (fun j => firstOrderDirection (Sum.inl j)) he
  rw [fullGrading_weight] at h
  rw [← characterExponent_cast]
  exact congrArg Prod.snd h

private theorem fixedCoefficient_project (r : ℂ) (q : CoordinateLocal r 1 Finset.univ) :
    localCoefficient r Finset.univ (2,2) (fun _ => -1) (coordinateProject r Finset.univ 1 q) =
    localCoefficient r Finset.univ (2,2) (fun _ => -1) q := by
  change (coordinateLaurent r _ (coordinateProject r _ 1 q) _).coeff _ = _
  rw [coordinateProject_coordinates, characterPart_coeff, if_pos (by decide)]
  rfl

private theorem project_cubic (q : CoordinateLocal 57 1 Finset.univ) :
    coordinateProject 57 Finset.univ 1 (surfaceQuotient 57 1 firstOrderWeightedCubic.val • q) =
      surfaceQuotient 57 1 firstOrderWeightedCubic.val • coordinateProject 57 Finset.univ 1 q := by
  have hsmul (u : CoordinateLocal 57 1 Finset.univ) :
      surfaceQuotient 57 1 firstOrderWeightedCubic.val • u =
        algebraMap (SurfaceRing 57 1) (CoordinateLocal 57 1 Finset.univ)
          (quotientMap 57 1 firstOrderWeightedCubic.val) * u :=
    Algebra.smul_def (surfaceQuotient 57 1 firstOrderWeightedCubic.val) u
  rw [hsmul q, hsmul (coordinateProject 57 Finset.univ 1 q)]
  exact coordinateProject_mul_invariant 57 q firstOrderWeightedCubic.val 1 firstOrderCubic_character

/-- The squared normal character from the deformation cancels the
character of the trace coordinate, already before multiplying the
projected section by the incidence cubic. -/
theorem project_normalAction (z : ℂ) (hz : z^3 = 1)
    (q : CoordinateLocal 57 1 Finset.univ) :
    coordinateProject 57 Finset.univ 1 (z^2 • coordinateLinearAction z hz 57 q) =
      coordinateProject 57 Finset.univ 1 q := by
  rw [coordinateProject_complex_smul, coordinateProject_action_eigen, smul_smul]
  change (z ^ 2 * z ^ 1) • _ = _
  rw [pow_one, ← pow_succ, hz, one_smul]

theorem normalAction_cubic_trace (z : ℂ) (hz : z^3 = 1)
    (q t : HomogeneousCoordinateTop 57)
    (ht : t.val = z^2 • coordinateLinearAction z hz 57 q.val) :
    canonicalSectionTrace (cubicTripleSection firstOrderWeightedCubic t) =
      canonicalSectionTrace (cubicTripleSection firstOrderWeightedCubic q) := by
  let L := localCoefficient 57 Finset.univ (2,2) (fun _ => -1)
  let p := surfaceQuotient 57 1 firstOrderWeightedCubic.val
  change L (canonicalCoefficient _) = L (canonicalCoefficient _)
  rw [canonicalCoefficient_cubicTripleSection, canonicalCoefficient_cubicTripleSection]
  calc
    L (p • t.val) = L (coordinateProject 57 Finset.univ 1 (p • t.val)) :=
      (fixedCoefficient_project 57 _).symm
    _ = L (coordinateProject 57 Finset.univ 1 (p • q.val)) := by
      dsimp only [p]
      rw [project_cubic, project_cubic, ht, project_normalAction]
    _ = L (p • q.val) := fixedCoefficient_project 57 _

/-- A genuine homogeneous triple section representing the full twisted orbit. -/
def orbitSection (q : HomogeneousCoordinateTop 57) : HomogeneousCoordinateTop 57 :=
  (3 : ℕ) • homogeneousProject 57 1 q

theorem orbitSection_val (ζ : ℂ) (hζ : ζ ^ 3 = 1)
    (hprim : ζ ^ 2 + ζ + 1 = 0) (q : HomogeneousCoordinateTop 57) :
    (orbitSection q).val = coordinateTwistedOrbit ζ hζ 57 q.val := by
  rw [orbitSection, HomogeneousLocalization.val_nsmul, homogeneousProject_val,
    twistedOrbit_eq_three_project ζ hζ hprim]

/-- The fixed canonical trace on triple sections determines the factor
three for the original, unprojected cubic pairing. -/
theorem orbitSection_cubic_trace (q : HomogeneousCoordinateTop 57) :
    canonicalSectionTrace (cubicTripleSection firstOrderWeightedCubic (orbitSection q)) =
      (3 : ℕ) • canonicalSectionTrace (cubicTripleSection firstOrderWeightedCubic q) := by
  change localCoefficient 57 Finset.univ (2,2) (fun _ => -1)
    (canonicalCoefficient (cubicTripleSection firstOrderWeightedCubic (orbitSection q))) =
    (3 : ℕ) • localCoefficient 57 Finset.univ (2,2) (fun _ => -1)
      (canonicalCoefficient (cubicTripleSection firstOrderWeightedCubic q))
  rw [canonicalCoefficient_cubicTripleSection, canonicalCoefficient_cubicTripleSection,
    orbitSection, HomogeneousLocalization.val_nsmul, homogeneousProject_val]
  have hlinearity (a : SurfaceRing 57 1) (b : CoordinateLocal 57 1 Finset.univ) :
      a • ((3 : ℕ) • b) = (3 : ℕ) • (a • b) := by
    simp only [three_nsmul, Algebra.smul_def a, mul_add]
  rw [hlinearity, map_nsmul, ← project_cubic, fixedCoefficient_project]

end CycleQ2LiteralOrbitTrace
end

/-!
## Pullback of the literal degree-one Chern class

The adjoint on the original differential sheaf sends the original Cartier
cocycle to the cocycle of the pulled back curve, with sections on the actual
inverse images of all its open intersections.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralOrbitChernPullback

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricSchemeDifferentialMap
  CycleQ2LiteralNativeDifferentialSections CycleQ2LiteralNativeChernCocycle
  CycleQ2LiteralNativeGaugeSections CycleQ2LiteralOrbitChern
  CycleQ2FiniteCechHOne
open CycleQ2FiniteCechOrbitPullback (push pullOne pullOne_closed cover_top)

variable (f : Surface ⟶ Surface) (hc : ∀ (U : Surface.Opens) (c : ℂ),
    f.app U (coefficientOn Surface.sheaf globalCoefficient U c) =
      coefficientOn Surface.sheaf globalCoefficient (f ⁻¹ᵁ U) c)

def differentialAddMap : differentialAddSheaf ⟶ push f.base differentialAddSheaf :=
  (SheafOfModules.toSheaf Surface.ringCatSheaf).map
    (schemeDifferentialMap f globalCoefficient globalCoefficient hc)

theorem pullOne_chern :
    pullOne f.base (differentialAddMap f hc) cover chernOne =
      translatedOne f (translatedCover f) id (fun _ => le_rfl) := by
  funext u v
  exact (translatedOne_eq_differentialMap f hc u v).symm

theorem pullOne_translated (g : Surface ⟶ Surface) :
    pullOne f.base (differentialAddMap f hc) (translatedCover g)
      (translatedOne g (translatedCover g) id (fun _ => le_rfl)) =
        translatedOne (f ≫ g) (translatedCover (f ≫ g)) id (fun _ => le_rfl) := by
  funext u v
  exact (translatedOne_comp g f hc u v).symm

local instance schemeSheavesHasExt (X : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

theorem class_pullOne_chern :
    cechOneClass _ (cover_top f.base cover cover_covers)
      (pullOne f.base (differentialAddMap f hc) cover chernOne)
      (pullOne_closed f.base _ _ _ chernOne_closed) = translatedClass f := by
  unfold translatedClass
  congr 1
  exact pullOne_chern f hc

theorem class_pullOne_translated (g : Surface ⟶ Surface) :
    cechOneClass _ (cover_top f.base (translatedCover g) (translatedCover_top g))
      (pullOne f.base (differentialAddMap f hc) (translatedCover g)
        (translatedOne g (translatedCover g) id (fun _ => le_rfl)))
      (pullOne_closed f.base _ _ _ (translatedOne_closed g _ id (fun _ => le_rfl))) =
        translatedClass (f ≫ g) := by
  unfold translatedClass
  congr 1
  exact pullOne_translated f hc g

end CycleQ2LiteralOrbitChernPullback

end

end

/-!
## The derived residue of the coordinate orbit

The actual projective pullbacks on the stable coordinate triple represent
the full twisted orbit. The normalized global residue therefore evaluates
the retained cubic on this orbit to three times its original value.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace CycleQ2LiteralOrbitCoordinateResidue

open CategoryTheory TopologicalSpace AlgebraicGeometry
  CycleQ2GeometricHomogeneousWeight CycleQ2CanonicalCoordinateH2
  CycleQ2CanonicalResidueNonzero CycleQ2CanonicalCubicDiagram
  CycleQ2IncidenceFirstOrderCanonicalH2 CycleQ2LiteralCotangentTrace
  CycleQ2LiteralOrbitTrace CycleQ2LiteralOrbitCoordinate

theorem trace_coordinate (q : HomogeneousCoordinateTop 57) :
    algebraicTrace (cubicH2 firstOrderWeightedCubic (structureCoordinateClass q)) =
      canonicalSectionTrace (cubicTripleSection firstOrderWeightedCubic q) :=
  (congrArg algebraicTrace (cubicH2_coordinateConnecting firstOrderWeightedCubic q)).trans
    (algebraicTrace_eq _)

theorem weightedTriple_cubic_trace (z : ℂ) (hz : z^3 = 1)
    (hprim : z^2 + z + 1 = 0) (q : HomogeneousCoordinateTop 57) :
    algebraicTrace (cubicH2 firstOrderWeightedCubic (structureCoordinateClass (weightedTriple z hz q))) =
    (3 : ℕ) • algebraicTrace (cubicH2 firstOrderWeightedCubic (structureCoordinateClass q)) := by
  have hw : CycleQ2LiteralOrbitCoordinate.weightedTriple z hz q = orbitSection q :=
    HomogeneousLocalization.val_injective _
      ((CycleQ2LiteralOrbitCoordinate.weightedTriple_val z hz q).trans (orbitSection_val z hz hprim q).symm)
  rw [hw, trace_coordinate, trace_coordinate]
  exact orbitSection_cubic_trace q

end CycleQ2LiteralOrbitCoordinateResidue
end

end

/-!
## The automorphism action on the actual derived Chern classes

Exact functorial transport on Ext sends the original Cartier class to the
first translated class. A second application sends it to the class of the
square of the same literal projective automorphism.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralOrbitDerivedPullback

open CategoryTheory AlgebraicGeometry TopologicalSpace
  CycleQ2GeometricDifferentialSheaf CycleQ2LiteralNativeDifferentialSections
  CycleQ2LiteralNativeChernCocycle CycleQ2LiteralNativeGaugeSections
  CycleQ2LiteralSheafOneClasses CycleQ2LiteralOrbitAction CycleQ2LiteralOrbitChern
  CycleQ2LiteralOrbitChernPullback CycleQ2LiteralOrbitBoundary
  CycleQ2AutomorphismCohomology

local instance schemeSheavesHasExt (X : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

variable (z : ℂ) (hz : z ^ 3 = 1)

private abbrev e := closedProjectiveAction z hz

private abbrev pullMap := differentialAddMap (e z hz).hom
  (coefficient_of_overComplex (e z hz).hom _ (surfaceAction_overComplex z hz))

/-- Pullback on H¹ by the literal projective scheme automorphism and its
canonical sheaf differential. -/
def chernPull : differentialAddSheaf.H' 1 ⊤ →+ differentialAddSheaf.H' 1 ⊤ :=
  pullH (Scheme.forgetToTop.mapIso (e z hz)) (pullMap z hz) 1

theorem chernPull_original :
    chernPull z hz chernDerivedClass = translatedClass (e z hz).hom := by
  unfold chernPull chernDerivedClass
  exact (pullH_cechOneClass (Scheme.forgetToTop.mapIso (e z hz)) cover cover_covers
    (translatedCover_top (e z hz).hom) (pullMap z hz) chernOne chernOne_closed).trans
      (class_pullOne_chern (e z hz).hom (coefficient_of_overComplex (e z hz).hom _ (surfaceAction_overComplex z hz)))

theorem chernPull_translated (f : Surface ⟶ Surface) :
    chernPull z hz (translatedClass f) = translatedClass ((e z hz).hom ≫ f) := by
  unfold chernPull
  change pullH _ _ 1 (CycleQ2FiniteCechHOne.cechOneClass (translatedCover f)
    (translatedCover_top f) (translatedOne f _ id _) _) = _
  exact (pullH_cechOneClass (Scheme.forgetToTop.mapIso (e z hz)) (translatedCover f)
    (translatedCover_top f) (translatedCover_top ((e z hz).hom ≫ f)) (pullMap z hz)
    (translatedOne f _ id (fun _ => le_rfl)) (translatedOne_closed f _ id (fun _ => le_rfl))).trans
      (class_pullOne_translated (e z hz).hom (coefficient_of_overComplex (e z hz).hom _ (surfaceAction_overComplex z hz)) f)

theorem orbitDerivedClass_eq_derived_orbit :
    orbitDerivedClass z hz =
      chernDerivedClass + chernPull z hz chernDerivedClass +
        chernPull z hz (chernPull z hz chernDerivedClass) := by
  rw [chernPull_original, chernPull_translated, orbitDerivedClass_eq_sum]

end CycleQ2LiteralOrbitDerivedPullback

end

end

/-!
## Naturality of the original Chern connecting map under the projective action

The literal projective automorphism acts on the cotangent short exact sequence.
Its effect on the connecting class uses its induced map on the normal term.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralOrbitConnectingAction

open CategoryTheory AlgebraicGeometry TopologicalSpace
  CycleQ2LiteralCotangentShortExact CycleQ2LiteralOrbitAction
  CycleQ2LiteralOrbitBoundary CycleQ2LiteralOrbitDerivedPullback
  CycleQ2AutomorphismCohomology CycleQ2AutomorphismGlobalSections

local instance additiveHasExt : HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0}
    (CycleQ2LiteralProjectiveCotangent.ClosedSurface : TopCat)) := HasExt.standard _
local instance schemeSheavesHasExt (S : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) := HasExt.standard _

local instance topHasExt (X : TopCat.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf X) := HasExt.standard _

private theorem pull_connecting_of_components {X : TopCat.{0}} (h : X ≅ X)
    (S : ShortComplex (CycleQ2InjectiveCech.AbSheaf X)) (hS : S.ShortExact)
    (a : S.X₁ ⟶ (pushFunctor h).obj S.X₁)
    (b : S.X₂ ⟶ (pushFunctor h).obj S.X₂)
    (c : S.X₃ ⟶ (pushFunctor h).obj S.X₃)
    (h₁ : S.f ≫ b = a ≫ (pushFunctor h).map S.f)
    (h₂ : S.g ≫ c = b ≫ (pushFunctor h).map S.g)
    (x : S.X₃.H' 1 ⊤) :
    (pullH h c 1 x).comp hS.extClass rfl = pullH h a 2 (x.comp hS.extClass rfl) := by
  let m : S ⟶ S.map (pushFunctor h) := ⟨a,b,c,h₁.symm,h₂.symm⟩
  exact pullH_connecting h hS hS m 1 x

variable (z : ℂ) (hz : z ^ 3 = 1)

private abbrev e := Scheme.forgetToTop.mapIso (closedProjectiveAction z hz)

def boundaryPull : cotangentAdditiveComplex.X₁.H' 2 ⊤ →+ cotangentAdditiveComplex.X₁.H' 2 ⊤ :=
  pullH (e z hz) (additiveNormal z hz) 2

theorem chernPull_connecting (x : cotangentAdditiveComplex.X₃.H' 1 ⊤) :
    (chernPull z hz x).comp cotangentAdditiveShortExact.extClass rfl =
      boundaryPull z hz (x.comp cotangentAdditiveShortExact.extClass rfl) :=
  pull_connecting_of_components (e z hz) cotangentAdditiveComplex cotangentAdditiveShortExact
    (additiveNormal z hz) (additiveMiddle z hz) (additiveDifferential z hz)
    (additive_inclusion_comm z hz) (additive_reduction_comm z hz) x

end CycleQ2LiteralOrbitConnectingAction
end

end

/-!
## The cubic pairing of the three translated Chern classes

The cotangent extension intertwines pullback of the Cartier Chern class
with the action on its normal boundary. On the stable coordinate cover the
normal action is the squared character times the projective pullback.
The resulting cubic pairing is three times the original nonzero pairing.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralOrbitChernResidue

open CategoryTheory CategoryTheory.Abelian TopologicalSpace AlgebraicGeometry
  CycleQ2GeometricHomogeneousWeight CycleQ2CanonicalCoordinateH2
  CycleQ2CanonicalResidueNonzero CycleQ2CanonicalCubicDiagram
  CycleQ2IncidenceFirstOrderCanonicalH2 CycleQ2LiteralCotangentTrace
  CycleQ2LiteralCotangentShortExact CycleQ2LiteralSheafOneClasses
  CycleQ2LiteralOrbitAction CycleQ2LiteralOrbitBoundary
  CycleQ2LiteralOrbitChern CycleQ2LiteralOrbitDerivedPullback
  CycleQ2LiteralOrbitCoordinateClass CycleQ2LiteralOrbitTrace
  CycleQ2AutomorphismCohomology CycleQ2AutomorphismGlobalSections

local instance additiveHasExt : HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0}
    (CycleQ2LiteralProjectiveCotangent.ClosedSurface : TopCat)) := HasExt.standard _

local instance schemeSheavesHasExt (S : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) := HasExt.standard _

private theorem connecting_orbit {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (D : V →+ W) (x y : V) (P : V →+ V) (N : W →+ W)
    (q w : W) (hy : y = x + P x + P (P x)) (hP : ∀ u, D (P u) = N (D u))
    (hq : q = D x) (hw : q + N q + N (N q) = w) : D y = w := by
  rw [hy]
  simpa only [map_add, hP, ← hq] using hw

private def delta : cotangentAdditiveComplex.X₃.H' 1 ⊤ →+ cotangentAdditiveComplex.X₁.H' 2 ⊤ :=
  CycleQ2GeometricIntrinsicCartierCohomology.openConnecting cotangentAdditiveShortExact 1 ⊤

variable (z : ℂ) (hz : z ^ 3 = 1)

private theorem transfer_orbit {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (f f' : W →+ V) (n n' : V →+ V) (hf : f = f') (hn : n = n') (q w : W)
    (h : f q + n (f q) + n (n (f q)) = f w) :
    f' q + n' (f' q) + n' (n' (f' q)) = f' w := by
  subst f' n'
  exact h

private theorem structureMap_eq :
    CycleQ2LiteralOrbitCoordinateClass.coordinateStructureClass 57 = structureCoordinateClass := rfl

private theorem normalMap_eq :
    normalPullH2 z hz = CycleQ2LiteralOrbitConnectingAction.boundaryPull z hz := rfl

private def normalOrbitProof (q : HomogeneousCoordinateTop 57) :=
  transfer_orbit _ _ _ _ structureMap_eq (normalMap_eq z hz) q
    (CycleQ2LiteralOrbitCoordinate.weightedTriple z hz q) (normalPull_coordinate_orbit z hz q)

private theorem delta_pull (u : cotangentAdditiveComplex.X₃.H' 1 ⊤) :
    delta (chernPull z hz u) = CycleQ2LiteralOrbitConnectingAction.boundaryPull z hz (delta u) :=
  CycleQ2LiteralOrbitConnectingAction.chernPull_connecting z hz u

private def orbitCoordinateProof (q : HomogeneousCoordinateTop 57)
    (hq : structureCoordinateClass q = chernDerivedClass.comp cotangentAdditiveShortExact.extClass rfl) :=
  connecting_orbit delta chernDerivedClass (orbitDerivedClass z hz)
    (chernPull z hz) (CycleQ2LiteralOrbitConnectingAction.boundaryPull z hz)
    (structureCoordinateClass q) (structureCoordinateClass (CycleQ2LiteralOrbitCoordinate.weightedTriple z hz q))
    (orbitDerivedClass_eq_derived_orbit z hz) (delta_pull z hz)
    hq (normalOrbitProof z hz q)

/-- The actual boundary of the three translated Chern classes is the
class of their weighted triple section. -/
theorem orbitDerivedClass_connecting_coordinate (q : HomogeneousCoordinateTop 57)
    (hq : structureCoordinateClass q = chernDerivedClass.comp cotangentAdditiveShortExact.extClass rfl) :
    type_of% (orbitCoordinateProof z hz q hq) := orbitCoordinateProof z hz q hq

/-- The retained cubic evaluates the literal orbit product to three times
the residue of the single-curve Chern class. -/
theorem orbitDerivedClass_cubic_trace (hprim : z^2 + z + 1 = 0) :
    algebraicTrace (cubicH2 firstOrderWeightedCubic
      ((orbitDerivedClass z hz).comp cotangentAdditiveShortExact.extClass rfl)) =
    (3 : ℕ) • algebraicTrace (cubicH2 firstOrderWeightedCubic
      (chernDerivedClass.comp cotangentAdditiveShortExact.extClass rfl)) := by
  obtain ⟨q,hq⟩ := structureCoordinateClass_surjective (chernDerivedClass.comp cotangentAdditiveShortExact.extClass rfl)
  change algebraicTrace (cubicH2 firstOrderWeightedCubic (delta (orbitDerivedClass z hz))) = _
  rw [orbitDerivedClass_connecting_coordinate z hz q hq, ← hq]
  exact CycleQ2LiteralOrbitCoordinateResidue.weightedTriple_cubic_trace z hz hprim q

theorem orbitDerivedClass_cubic_trace_ne_zero (hprim : z^2 + z + 1 = 0) :
    algebraicTrace (cubicH2 firstOrderWeightedCubic
      ((orbitDerivedClass z hz).comp cotangentAdditiveShortExact.extClass rfl)) ≠ 0 := by
  rw [orbitDerivedClass_cubic_trace z hz hprim, nsmul_eq_mul]
  exact mul_ne_zero (by norm_num) chernCubic_trace_ne_zero

theorem orbitDerivedClass_cubicH2 (hprim : z^2 + z + 1 = 0) :
    cubicH2 firstOrderWeightedCubic ((orbitDerivedClass z hz).comp cotangentAdditiveShortExact.extClass rfl) =
    (3 : ℕ) • cubicH2 firstOrderWeightedCubic
      (chernDerivedClass.comp cotangentAdditiveShortExact.extClass rfl) := by
  apply algebraicTrace_injective
  rw [map_nsmul]
  exact orbitDerivedClass_cubic_trace z hz hprim

end CycleQ2LiteralOrbitChernResidue
end

end

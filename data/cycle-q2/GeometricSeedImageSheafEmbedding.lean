import Proposal.GeometricSeedImageLocalizedModules
import Mathlib.Algebra.Module.FinitePresentation
import Proposal.GeometricSeedProjectiveImageRestriction
import Proposal.GeometricSeedImageTwistedDuality
import Mathlib.RingTheory.Localization.Basic
import Proposal.GeometricSeedImageDualSheafInputs
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Gluing the dual ideal description of the seed matrix image

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Localization of the literal image-to-ideal-dual isomorphism

The Hom-localization map below takes values in the dual of the actual
extended ideal, over the actual localized coefficient ring. Agreement
on original ideal elements identifies its image-duality value as an
entire functional. Finite presentation of the original ideal then makes
this Hom map a module localization.

Localizing the original image-dual equivalence gives exactly the literal
linkage equivalence over the localized ring, on every localized image
vector. The generic finite-presentation hypothesis must be discharged
when applying this component to the projective chart modules.

Prepared for fqlx with OpenAI ChatGPT assistance. The geometric route
and remaining certificate obligation are credited in solution.md.
-/

noncomputable section

namespace CycleQ2SeedImageLocalizedDuality

open CycleQ2SegreFactorSequence CycleQ2SeedProjectiveImageTwist
  CycleQ2SeedImageLocalization CycleQ2SeedImageLocalizedModules

variable {A : Type*} [CommRing A]
variable (F : FactorData A) (S : Submonoid A)
variable (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B]

abbrev LocalizedDual := (localizedFactorData F S B).leftIdeal →ₗ[B] B

/-- The extension of the original functional to the actual extended ideal. -/
def dualLocalizationMap :
    (F.leftIdeal →ₗ[A] A) →ₗ[A] LocalizedDual F S B :=
  IsLocalizedModule.mapExtendScalars S
    (extendedIdealMap S B F.leftIdeal) (Algebra.linearMap A B) B

theorem dualLocalizationMap_apply (φ : F.leftIdeal →ₗ[A] A) (x : F.leftIdeal) :
    dualLocalizationMap F S B φ (extendedIdealMap S B F.leftIdeal x) =
      algebraMap A B (φ x) := by
  change IsLocalizedModule.map S
      (extendedIdealMap S B F.leftIdeal) (Algebra.linearMap A B) φ
      (extendedIdealMap S B F.leftIdeal x) = _
  exact IsLocalizedModule.map_apply S _ _ φ x

/-- Evaluation uses the existing literal extension of the ideal element. -/
theorem dualLocalizationMap_original (φ : F.leftIdeal →ₗ[A] A) (x : F.leftIdeal) :
    dualLocalizationMap F S B φ (localizedLeft F S B x) = algebraMap A B (φ x) := by
  rw [← extendedLeftMap_eq_localizedLeft F S B x]
  exact dualLocalizationMap_apply F S B φ x

/-- Equality on the original ideal determines the entire extended functional.
This step does not require finite presentation. -/
theorem dualLocalizationMap_imageDual (z : Regrading.Image F) :
    dualLocalizationMap F S B (Regrading.imageDual F z) =
      Regrading.imageDual (localizedFactorData F S B)
        (imageLocalizationMap F S B z) := by
  rw [imageLocalizationMap_eq_localizedImage]
  refine imageDual_baseChange_unique F (algebraMap A B)
    (localization_linkage_regular F S B) z _ ?_
  intro x
  exact dualLocalizationMap_original F S B (Regrading.imageDual F z) x

section FinitePresentation

variable [Module.FinitePresentation A F.leftIdeal]

instance dualLocalizationMap_isLocalized :
    IsLocalizedModule S (dualLocalizationMap F S B) := by
  unfold dualLocalizationMap
  infer_instance

/-- Canonical localization of the original dual is the actual extended dual.
This equivalence is stated over the original coefficient ring. -/
def dualCanonicalEquiv :
    LocalizedModule S (F.leftIdeal →ₗ[A] A) ≃ₗ[A] LocalizedDual F S B :=
  IsLocalizedModule.linearEquiv S
    (LocalizedModule.mkLinearMap S (F.leftIdeal →ₗ[A] A)) (dualLocalizationMap F S B)

theorem dualCanonicalEquiv_original (φ : F.leftIdeal →ₗ[A] A) :
    dualCanonicalEquiv F S B (LocalizedModule.mkLinearMap S (F.leftIdeal →ₗ[A] A) φ) =
      dualLocalizationMap F S B φ :=
  IsLocalizedModule.linearEquiv_apply S _ _ φ

/-- Localizing the original equivalence gives an equivalence linear over B. -/
def localizedImageDualEquiv :
    Regrading.Image (localizedFactorData F S B) ≃ₗ[B] LocalizedDual F S B :=
  IsLocalizedModule.mapEquiv S (imageLocalizationMap F S B)
    (dualLocalizationMap F S B) B (Regrading.imageDual F)

/-- The localized original equivalence agrees on every localized vector
with the literal linkage comparison of the transported factor data. -/
theorem localizedImageDualEquiv_toLinearMap :
    (localizedImageDualEquiv F S B).toLinearMap =
      (Regrading.imageDual (localizedFactorData F S B)).toLinearMap := by
  apply LinearMap.restrictScalars_injective A
  apply IsLocalizedModule.linearMap_ext S
    (imageLocalizationMap F S B) (dualLocalizationMap F S B)
  apply LinearMap.ext
  intro z
  change IsLocalizedModule.map S (imageLocalizationMap F S B)
      (dualLocalizationMap F S B) (Regrading.imageDual F).toLinearMap
      (imageLocalizationMap F S B z) =
    Regrading.imageDual (localizedFactorData F S B) (imageLocalizationMap F S B z)
  rw [IsLocalizedModule.map_apply]
  exact dualLocalizationMap_imageDual F S B z

theorem localizedImageDualEquiv_eq :
    localizedImageDualEquiv F S B = Regrading.imageDual (localizedFactorData F S B) := by
  apply LinearEquiv.ext
  intro z
  exact LinearMap.congr_fun (localizedImageDualEquiv_toLinearMap F S B) z

end FinitePresentation

end CycleQ2SeedImageLocalizedDuality
end

/-!
## The degree-four comparison square on actual projective overlaps

The two presentations are the actual `leftData` and `rightData` in the
section ring of the original projective intersection. Their matrix and
ideal-generator rescalings are discharged by the actual section identities.
The resulting comparison is an equality of functionals on the entire
overlap ideal, for every overlap image vector.

The last theorem also binds this equality to the original affine-chart
duality under its actual restriction map. No coefficient-map, regularity,
or rescaling premise remains in these specialized endpoints.

The identification with restricted associated-module/internal-Hom sheaves,
and subsequent global gluing, remain separate. Prepared for fqlx with OpenAI
ChatGPT assistance; the geometric route is credited in solution.md.
-/

noncomputable section

namespace CycleQ2SeedProjectiveImageCompatibility

open AlgebraicGeometry
open CycleQ2SurfaceCoordinateSections CycleQ2SeedProjectiveImageChart
  CycleQ2SeedProjectiveImageTwist CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedProjectiveImageRestriction

def ratioUnit (i j : Fin 3) : Γ(Surface, OverlapOpen i j)ˣ :=
  transitionUnit i j (OverlapOpen i j)
    (pair_le_left 57 1 i.succ j.succ) (pair_le_right 57 1 i.succ j.succ)

theorem data_matrix_change (i j : Fin 3) :
    (rightData i j).matrix =
      (ratioUnit i j : Γ(Surface, OverlapOpen i j)) ^ 14 • (leftData i j).matrix :=
  sectionMatrix_change i j (OverlapOpen i j)
    (pair_le_left 57 1 i.succ j.succ) (pair_le_right 57 1 i.succ j.succ)

theorem data_left_change (i j : Fin 3) (a : Fin 3) :
    (rightData i j).left a =
      (ratioUnit i j : Γ(Surface, OverlapOpen i j)) ^ 10 * (leftData i j).left a :=
  congrFun (sectionLeft_change i j (OverlapOpen i j)
    (pair_le_left 57 1 i.succ j.succ) (pair_le_right 57 1 i.succ j.succ)) a

/-- The two actual extended orbit ideals coincide as ideals of sections. -/
theorem orbitIdeals_eq (i j : Fin 3) :
    (leftData i j).leftIdeal = (rightData i j).leftIdeal :=
  CycleQ2SeedImageTwistedDuality.leftIdeal_eq
    (leftData i j) (rightData i j) (ratioUnit i j) (data_left_change i j)

def idealIdentification (i j : Fin 3) :
    (leftData i j).leftIdeal ≃ₗ[Γ(Surface, OverlapOpen i j)] (rightData i j).leftIdeal :=
  CycleQ2SeedImageTwistedDuality.idealEquiv
    (leftData i j) (rightData i j) (ratioUnit i j) (data_left_change i j)

theorem idealIdentification_val (i j : Fin 3) (x : (leftData i j).leftIdeal) :
    (idealIdentification i j x : Γ(Surface, OverlapOpen i j)) = x.val :=
  CycleQ2SeedImageTwistedDuality.idealEquiv_val
    (leftData i j) (rightData i j) (ratioUnit i j) (data_left_change i j) x

def imageTransition (i j : Fin 3) :
    Regrading.Image (leftData i j) ≃ₗ[Γ(Surface, OverlapOpen i j)]
      Regrading.Image (rightData i j) :=
  CycleQ2SeedImageTwistedDuality.imageTransition
    (leftData i j) (rightData i j) (ratioUnit i j) (data_matrix_change i j)

theorem imageTransition_val (i j : Fin 3) (z : Regrading.Image (leftData i j)) :
    (imageTransition i j z).val =
      (ratioUnit i j : Γ(Surface, OverlapOpen i j)) ^ 14 • z.val := rfl

/-- The degree-four square holds for every actual overlap image vector,
as equality of linear functionals on the whole extended orbit ideal. -/
theorem imageDual_compatibility (i j : Fin 3) (z : Regrading.Image (leftData i j)) :
    Regrading.imageDual (rightData i j) (imageTransition i j z) =
      (ratioUnit i j : Γ(Surface, OverlapOpen i j)) ^ 4 •
        ((Regrading.imageDual (leftData i j) z).comp (idealIdentification i j).symm.toLinearMap) :=
  CycleQ2SeedImageTwistedDuality.imageDual_transition
    (leftData i j) (rightData i j) (ratioUnit i j)
    (data_matrix_change i j) (data_left_change i j) z

theorem imageDual_compatibility_apply (i j : Fin 3)
    (z : Regrading.Image (leftData i j)) (x : (rightData i j).leftIdeal) :
    Regrading.imageDual (rightData i j) (imageTransition i j z) x =
      (ratioUnit i j : Γ(Surface, OverlapOpen i j)) ^ 4 *
        Regrading.imageDual (leftData i j) z ((idealIdentification i j).symm x) :=
  CycleQ2SeedImageTwistedDuality.imageDual_transition_apply
    (leftData i j) (rightData i j) (ratioUnit i j)
    (data_matrix_change i j) (data_left_change i j) z x

/-- The overlap square restricts the original affine comparison, with
the same ideal element and the positive degree-four multiplier. -/
theorem imageDual_compatibility_original (i j : Fin 3)
    (z : ImageModule i) (x : OrbitIdeal i) :
    Regrading.imageDual (rightData i j)
        (imageTransition i j (leftImageRestriction i j z))
        (idealIdentification i j
          (mappedLeft (chartFactorData i) _ (leftSection_linkage_regular i j) x)) =
      (ratioUnit i j : Γ(Surface, OverlapOpen i j)) ^ 4 *
        chartSectionMap i (OverlapOpen i j) (pair_le_left 57 1 i.succ j.succ)
          (imageDualEquiv i z x) := by
  rw [imageDual_compatibility_apply, LinearEquiv.symm_apply_apply, left_imageDual_restriction]

end CycleQ2SeedProjectiveImageCompatibility
end

/-!
## Localization of the actual projective overlap section rings

The actual map from the dehomogenized chart `AffineRing i` to sections on
the projective intersection is localization at the normalized coordinate
`Xj / Xi`. This transports the established homogeneous-coordinate
localization through the chart equivalence and the actual section-ring
equivalence. Both algebra structures are tied to the existing maps.

The two section algebras below are explicit definitions, not competing
global instances. No regularity or distinctness hypothesis is required
for the coordinate being inverted. Module and internal-Hom comparisons
are separate from this ring-localization statement.
-/

noncomputable section

namespace CycleQ2SeedProjectiveOverlapLocalization

open AlgebraicGeometry MvPolynomial
open CycleQ2SeedTrace CycleQ2CartierSurfaceGrading CycleQ2CartierProjectiveCover
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2GeometricSurfaceOverlap
  CycleQ2SurfaceCoordinateSections CycleQ2SeedProjectiveImageChart
  CycleQ2SeedProjectiveImageCocycle CycleQ2SeedProjectiveImageRestriction
  CycleQ2GeometricSeedNormalIdeals

/-- The equation cutting out the complementary chart divisor on chart `i`. -/
def overlapCoordinate (i j : Fin 3) : AffineRing i :=
  affinePolynomial i (X j.succ.castSucc)

theorem coordinateChartEquiv_overlapCoordinate (i j : Fin 3) :
    coordinateChartEquiv 57 1 i.succ
        (coordinateRatio 57 1 i.succ j.succ.castSucc) =
      overlapCoordinate i j := by
  rw [coordinateRatio, coordinateChartEquiv_homogeneousFraction]
  rfl

/-- Transport localization from the homogeneous chart to its actual
dehomogenized chart ring, retaining the exact coefficient map. -/
theorem coefficient_isLocalization (i j : Fin 3) (x : SurfaceRing 57 1)
    (hx : x = coordinateDen 57 1 i.succ * coordinateDen 57 1 j.succ) :
    letI := (coefficient i j x hx).toAlgebra
    IsLocalization.Away (overlapCoordinate i j)
      (HomogeneousLocalization.Away (surfaceGrade 57 1) x) := by
  letI := (coordinateRestriction 57 1 i.succ j.succ x hx).toAlgebra
  letI := coordinateRestriction_isLocalization 57 1 i.succ j.succ x hx
  letI := (coefficient i j x hx).toAlgebra
  apply IsLocalization.of_ringEquiv_left
    (M₁ := Submonoid.powers (coordinateRatio 57 1 i.succ j.succ.castSucc))
    (M₂ := Submonoid.powers (overlapCoordinate i j))
    (coordinateChartEquiv 57 1 i.succ).symm
  · rw [Submonoid.map_powers]
    apply congrArg Submonoid.powers
    rw [← coordinateChartEquiv_overlapCoordinate, RingEquiv.symm_apply_apply]
  · intro a
    rfl

def leftSectionAlgebra (i j : Fin 3) :
    Algebra (AffineRing i) Γ(Surface, OverlapOpen i j) :=
  (chartSectionMap i (OverlapOpen i j) (pair_le_left 57 1 i.succ j.succ)).toAlgebra

def rightSectionAlgebra (i j : Fin 3) :
    Algebra (AffineRing j) Γ(Surface, OverlapOpen i j) :=
  (chartSectionMap j (OverlapOpen i j) (pair_le_right 57 1 i.succ j.succ)).toAlgebra

/-- The existing section-ring equivalence respects the exact left chart map. -/
def leftSectionsAlgEquiv (i j : Fin 3) :
    letI := (leftCoefficient i j).toAlgebra
    letI := leftSectionAlgebra i j
    OverlapRing i j ≃ₐ[AffineRing i] Γ(Surface, OverlapOpen i j) := by
  letI := (leftCoefficient i j).toAlgebra
  letI := leftSectionAlgebra i j
  exact { sectionsEquiv i j with
    commutes' := fun a => leftCoefficient_toSections i j a }

/-- The existing section-ring equivalence respects the exact right chart map. -/
def rightSectionsAlgEquiv (i j : Fin 3) :
    letI := (rightCoefficient i j).toAlgebra
    letI := rightSectionAlgebra i j
    OverlapRing i j ≃ₐ[AffineRing j] Γ(Surface, OverlapOpen i j) := by
  letI := (rightCoefficient i j).toAlgebra
  letI := rightSectionAlgebra i j
  exact { sectionsEquiv i j with
    commutes' := fun a => rightCoefficient_toSections i j a }

/-- The actual left structure-sheaf map is localization at `Xj / Xi`. -/
theorem leftSection_isLocalization (i j : Fin 3) :
    letI := leftSectionAlgebra i j
    IsLocalization.Away (overlapCoordinate i j) Γ(Surface, OverlapOpen i j) := by
  letI := (leftCoefficient i j).toAlgebra
  letI := coefficient_isLocalization i j (pairDen 57 1 i.succ j.succ) rfl
  letI := leftSectionAlgebra i j
  exact IsLocalization.isLocalization_of_algEquiv
    (Submonoid.powers (overlapCoordinate i j)) (leftSectionsAlgEquiv i j)

/-- The actual right structure-sheaf map is localization at `Xi / Xj`. -/
theorem rightSection_isLocalization (i j : Fin 3) :
    letI := rightSectionAlgebra i j
    IsLocalization.Away (overlapCoordinate j i) Γ(Surface, OverlapOpen i j) := by
  letI := (rightCoefficient i j).toAlgebra
  letI := coefficient_isLocalization j i (pairDen 57 1 i.succ j.succ) (mul_comm _ _)
  letI := rightSectionAlgebra i j
  exact IsLocalization.isLocalization_of_algEquiv
    (Submonoid.powers (overlapCoordinate j i)) (rightSectionsAlgEquiv i j)

end CycleQ2SeedProjectiveOverlapLocalization
end

/-!
## The original chart modules localized onto the actual projective overlap

The canonical localized orbit ideal and matrix image are identified with
the literal `leftData` and `rightData` modules in the actual overlap
section ring. Each equivalence agrees on original elements with the
existing ideal or coordinatewise image restriction.

The scalar ring of each displayed equivalence is its original affine
chart ring. The coefficient localization and linkage regularity are
discharged by the established projective restriction theorems, rather
than supplied as new assumptions. Comparison with the native associated
sheaf and internal Hom remains a separate step.

Prepared for fqlx with OpenAI ChatGPT assistance. The geometric route and
remaining protected certificate obligation are recorded in solution.md.
-/

noncomputable section

namespace CycleQ2SeedProjectiveLocalizedModules

open AlgebraicGeometry
open CycleQ2SurfaceCoordinateSections CycleQ2SeedProjectiveImageChart
  CycleQ2SeedProjectiveImageTwist CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedProjectiveImageRestriction CycleQ2SeedProjectiveOverlapLocalization
  CycleQ2SeedImageLocalizedModules

abbrev overlapPowers (i j : Fin 3) : Submonoid (AffineRing i) :=
  Submonoid.powers (overlapCoordinate i j)

/-- The canonical localized left-chart ideal is the actual left overlap ideal. -/
def leftIdealCanonicalEquiv (i j : Fin 3) :
    letI := leftSectionAlgebra i j
    LocalizedModule (overlapPowers i j) (OrbitIdeal i) ≃ₗ[AffineRing i]
      (leftData i j).leftIdeal := by
  letI := leftSectionAlgebra i j
  letI := leftSection_isLocalization i j
  exact extendedIdealCanonicalEquiv (overlapPowers i j)
    Γ(Surface, OverlapOpen i j) (OrbitIdeal i)

/-- The canonical localized right-chart ideal is the actual right overlap ideal. -/
def rightIdealCanonicalEquiv (i j : Fin 3) :
    letI := rightSectionAlgebra i j
    LocalizedModule (overlapPowers j i) (OrbitIdeal j) ≃ₗ[AffineRing j]
      (rightData i j).leftIdeal := by
  letI := rightSectionAlgebra i j
  letI := rightSection_isLocalization i j
  exact extendedIdealCanonicalEquiv (overlapPowers j i)
    Γ(Surface, OverlapOpen i j) (OrbitIdeal j)

theorem leftIdealCanonicalEquiv_original (i j : Fin 3) (x : OrbitIdeal i) :
    letI := leftSectionAlgebra i j
    leftIdealCanonicalEquiv i j
        (LocalizedModule.mkLinearMap (overlapPowers i j) (OrbitIdeal i) x) =
      mappedLeft (chartFactorData i)
        (chartSectionMap i (OverlapOpen i j) (pair_le_left 57 1 i.succ j.succ))
        (leftSection_linkage_regular i j) x := by
  letI := leftSectionAlgebra i j
  letI := leftSection_isLocalization i j
  exact (extendedIdealCanonicalEquiv_original (overlapPowers i j)
    Γ(Surface, OverlapOpen i j) (OrbitIdeal i) x).trans
      (extendedLeftMap_eq_localizedLeft (chartFactorData i) (overlapPowers i j)
        Γ(Surface, OverlapOpen i j) x)

theorem rightIdealCanonicalEquiv_original (i j : Fin 3) (x : OrbitIdeal j) :
    letI := rightSectionAlgebra i j
    rightIdealCanonicalEquiv i j
        (LocalizedModule.mkLinearMap (overlapPowers j i) (OrbitIdeal j) x) =
      mappedLeft (chartFactorData j)
        (chartSectionMap j (OverlapOpen i j) (pair_le_right 57 1 i.succ j.succ))
        (rightSection_linkage_regular i j) x := by
  letI := rightSectionAlgebra i j
  letI := rightSection_isLocalization i j
  exact (extendedIdealCanonicalEquiv_original (overlapPowers j i)
    Γ(Surface, OverlapOpen i j) (OrbitIdeal j) x).trans
      (extendedLeftMap_eq_localizedLeft (chartFactorData j) (overlapPowers j i)
        Γ(Surface, OverlapOpen i j) x)

/-- The canonical localized left-chart image is the actual left overlap image. -/
def leftImageCanonicalEquiv (i j : Fin 3) :
    letI := leftSectionAlgebra i j
    LocalizedModule (overlapPowers i j) (ImageModule i) ≃ₗ[AffineRing i]
      Regrading.Image (leftData i j) := by
  letI := leftSectionAlgebra i j
  letI := leftSection_isLocalization i j
  exact imageCanonicalEquiv (chartFactorData i) (overlapPowers i j)
    Γ(Surface, OverlapOpen i j)

/-- The canonical localized right-chart image is the actual right overlap image. -/
def rightImageCanonicalEquiv (i j : Fin 3) :
    letI := rightSectionAlgebra i j
    LocalizedModule (overlapPowers j i) (ImageModule j) ≃ₗ[AffineRing j]
      Regrading.Image (rightData i j) := by
  letI := rightSectionAlgebra i j
  letI := rightSection_isLocalization i j
  exact imageCanonicalEquiv (chartFactorData j) (overlapPowers j i)
    Γ(Surface, OverlapOpen i j)

theorem leftImageCanonicalEquiv_original (i j : Fin 3) (z : ImageModule i) :
    letI := leftSectionAlgebra i j
    leftImageCanonicalEquiv i j
        (LocalizedModule.mkLinearMap (overlapPowers i j) (ImageModule i) z) =
      leftImageRestriction i j z := by
  letI := leftSectionAlgebra i j
  letI := leftSection_isLocalization i j
  exact imageCanonicalEquiv_original (chartFactorData i) (overlapPowers i j)
    Γ(Surface, OverlapOpen i j) z

theorem rightImageCanonicalEquiv_original (i j : Fin 3) (z : ImageModule j) :
    letI := rightSectionAlgebra i j
    rightImageCanonicalEquiv i j
        (LocalizedModule.mkLinearMap (overlapPowers j i) (ImageModule j) z) =
      rightImageRestriction i j z := by
  letI := rightSectionAlgebra i j
  letI := rightSection_isLocalization i j
  exact imageCanonicalEquiv_original (chartFactorData j) (overlapPowers j i)
    Γ(Surface, OverlapOpen i j) z

end CycleQ2SeedProjectiveLocalizedModules
end

/-!
## Canonical Hom localization and the actual degree-four overlap square

The finite presentation of the original chart ideal discharges the Hom
localization condition. Its canonical localized dual is thereby identified
with the dual of the actual overlap ideal. Evaluation on original elements
uses the same actual coefficient and ideal maps as the earlier comparison.

The localization of each original image-dual equivalence is exactly the
literal equivalence on the actual overlap. Consequently the degree-four
square holds for these localized original equivalences on every overlap
image vector, as equality of whole ideal functionals.

These are module comparisons. Identification with native associated-sheaf
sections, the global internal Hom, and sheaf gluing are further obligations.
Prepared for fqlx with OpenAI ChatGPT assistance; see solution.md for
attribution of the geometric route and the protected certificate gap.
-/

noncomputable section

namespace CycleQ2SeedProjectiveLocalizedDuality

open AlgebraicGeometry
open CycleQ2SurfaceCoordinateSections CycleQ2SeedProjectiveImageChart
  CycleQ2SeedProjectiveImageTwist CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedProjectiveImageRestriction CycleQ2SeedProjectiveOverlapLocalization
  CycleQ2SeedProjectiveLocalizedModules CycleQ2SeedProjectiveImageCompatibility
  CycleQ2SeedImageLocalization CycleQ2SeedImageLocalizedDuality
  CycleQ2SeedImageDualSheafInputs

abbrev OverlapSections (i j : Fin 3) := Γ(Surface, OverlapOpen i j)
abbrev LeftOverlapDual (i j : Fin 3) :=
  (leftData i j).leftIdeal →ₗ[OverlapSections i j] OverlapSections i j
abbrev RightOverlapDual (i j : Fin 3) :=
  (rightData i j).leftIdeal →ₗ[OverlapSections i j] OverlapSections i j

/-- The finite-presentation condition is discharged for the actual left ideal. -/
def leftDualCanonicalEquiv (i j : Fin 3) :
    letI := leftSectionAlgebra i j
    LocalizedModule (overlapPowers i j) (OrbitDual i) ≃ₗ[AffineRing i]
      LeftOverlapDual i j := by
  letI := leftSectionAlgebra i j
  letI := leftSection_isLocalization i j
  exact dualCanonicalEquiv (chartFactorData i) (overlapPowers i j)
    (OverlapSections i j)

/-- The right chart uses its own original scalar ring and localizing coordinate. -/
def rightDualCanonicalEquiv (i j : Fin 3) :
    letI := rightSectionAlgebra i j
    LocalizedModule (overlapPowers j i) (OrbitDual j) ≃ₗ[AffineRing j]
      RightOverlapDual i j := by
  letI := rightSectionAlgebra i j
  letI := rightSection_isLocalization i j
  exact dualCanonicalEquiv (chartFactorData j) (overlapPowers j i)
    (OverlapSections i j)

theorem leftDualCanonicalEquiv_original (i j : Fin 3)
    (φ : OrbitDual i) (x : OrbitIdeal i) :
    letI := leftSectionAlgebra i j
    leftDualCanonicalEquiv i j
        (LocalizedModule.mkLinearMap (overlapPowers i j) (OrbitDual i) φ)
        (leftIdealCanonicalEquiv i j
          (LocalizedModule.mkLinearMap (overlapPowers i j) (OrbitIdeal i) x)) =
      chartSectionMap i (OverlapOpen i j) (pair_le_left 57 1 i.succ j.succ) (φ x) := by
  letI := leftSectionAlgebra i j
  letI := leftSection_isLocalization i j
  rw [leftIdealCanonicalEquiv_original]
  change dualCanonicalEquiv (chartFactorData i) (overlapPowers i j)
      (OverlapSections i j)
      (LocalizedModule.mkLinearMap (overlapPowers i j) (OrbitDual i) φ)
      (localizedLeft (chartFactorData i) (overlapPowers i j) (OverlapSections i j) x) = _
  rw [dualCanonicalEquiv_original]
  exact dualLocalizationMap_original (chartFactorData i) (overlapPowers i j)
    (OverlapSections i j) φ x

theorem rightDualCanonicalEquiv_original (i j : Fin 3)
    (φ : OrbitDual j) (x : OrbitIdeal j) :
    letI := rightSectionAlgebra i j
    rightDualCanonicalEquiv i j
        (LocalizedModule.mkLinearMap (overlapPowers j i) (OrbitDual j) φ)
        (rightIdealCanonicalEquiv i j
          (LocalizedModule.mkLinearMap (overlapPowers j i) (OrbitIdeal j) x)) =
      chartSectionMap j (OverlapOpen i j) (pair_le_right 57 1 i.succ j.succ) (φ x) := by
  letI := rightSectionAlgebra i j
  letI := rightSection_isLocalization i j
  rw [rightIdealCanonicalEquiv_original]
  change dualCanonicalEquiv (chartFactorData j) (overlapPowers j i)
      (OverlapSections i j)
      (LocalizedModule.mkLinearMap (overlapPowers j i) (OrbitDual j) φ)
      (localizedLeft (chartFactorData j) (overlapPowers j i) (OverlapSections i j) x) = _
  rw [dualCanonicalEquiv_original]
  exact dualLocalizationMap_original (chartFactorData j) (overlapPowers j i)
    (OverlapSections i j) φ x

/-- Localize the original left-chart equivalence over the actual overlap ring. -/
def leftLocalizedImageDualEquiv (i j : Fin 3) :
    Regrading.Image (leftData i j) ≃ₗ[OverlapSections i j] LeftOverlapDual i j := by
  letI := leftSectionAlgebra i j
  letI := leftSection_isLocalization i j
  exact localizedImageDualEquiv (chartFactorData i) (overlapPowers i j)
    (OverlapSections i j)

/-- Localize the original right-chart equivalence over the same overlap ring. -/
def rightLocalizedImageDualEquiv (i j : Fin 3) :
    Regrading.Image (rightData i j) ≃ₗ[OverlapSections i j] RightOverlapDual i j := by
  letI := rightSectionAlgebra i j
  letI := rightSection_isLocalization i j
  exact localizedImageDualEquiv (chartFactorData j) (overlapPowers j i)
    (OverlapSections i j)

theorem leftLocalizedImageDualEquiv_eq (i j : Fin 3) :
    leftLocalizedImageDualEquiv i j = Regrading.imageDual (leftData i j) := by
  letI := leftSectionAlgebra i j
  letI := leftSection_isLocalization i j
  exact localizedImageDualEquiv_eq (chartFactorData i) (overlapPowers i j)
    (OverlapSections i j)

theorem rightLocalizedImageDualEquiv_eq (i j : Fin 3) :
    rightLocalizedImageDualEquiv i j = Regrading.imageDual (rightData i j) := by
  letI := rightSectionAlgebra i j
  letI := rightSection_isLocalization i j
  exact localizedImageDualEquiv_eq (chartFactorData j) (overlapPowers j i)
    (OverlapSections i j)

/-- The degree-four square is a square of localized original equivalences,
on every overlap vector and as equality on the entire overlap ideal. -/
theorem localizedImageDual_compatibility (i j : Fin 3)
    (z : Regrading.Image (leftData i j)) :
    rightLocalizedImageDualEquiv i j (imageTransition i j z) =
      (ratioUnit i j : OverlapSections i j) ^ 4 •
        ((leftLocalizedImageDualEquiv i j z).comp
          (idealIdentification i j).symm.toLinearMap) := by
  rw [leftLocalizedImageDualEquiv_eq, rightLocalizedImageDualEquiv_eq]
  exact imageDual_compatibility i j z

end CycleQ2SeedProjectiveLocalizedDuality
end

/-!
## The actual overlap transition on both module models

The dual transition is precomposition with the identity-valued ideal
identification, followed by multiplication by the positive fourth power
of the original coordinate ratio. It is an equivalence on the entire
ideal-dual module. The existing image transition and image-dual maps
therefore form a square of module isomorphisms, and applying the native
associated-sheaf functor gives the same square of sheaf isomorphisms.

These sheaves are the literal overlap module models on the spectrum of
the actual overlap section ring. Binding them to the original restricted
projective sheaves and proving triple-overlap descent are further steps.
-/

noncomputable section

namespace CycleQ2SeedOverlapTransitionModels

open CategoryTheory AlgebraicGeometry
open CycleQ2SeedProjectiveImageTwist CycleQ2SeedProjectiveImageRestriction
  CycleQ2SeedProjectiveImageCompatibility CycleQ2SeedProjectiveLocalizedDuality

/-- The dual of the actual identity-valued identification of overlap ideals. -/
def dualIdealIdentification (i j : Fin 3) :
    LeftOverlapDual i j ≃ₗ[OverlapSections i j] RightOverlapDual i j :=
  (idealIdentification i j).arrowCongr
    (LinearEquiv.refl (OverlapSections i j) (OverlapSections i j))

/-- The dual transition retains the positive degree-four multiplier. -/
def dualTransition (i j : Fin 3) :
    LeftOverlapDual i j ≃ₗ[OverlapSections i j] RightOverlapDual i j :=
  (dualIdealIdentification i j).trans (LinearEquiv.smulOfUnit (ratioUnit i j ^ 4))

theorem dualTransition_apply (i j : Fin 3) (φ : LeftOverlapDual i j) :
    dualTransition i j φ =
      (ratioUnit i j : OverlapSections i j) ^ 4 •
        φ.comp (idealIdentification i j).symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  simp only [dualTransition, dualIdealIdentification, LinearEquiv.trans_apply,
    LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply,
    LinearMap.smul_apply, LinearMap.comp_apply]
  rfl

/-- The established pointwise square is an equality of module morphisms. -/
theorem moduleTransition_square (i j : Fin 3) :
    (imageTransition i j).toModuleIso.hom ≫
        (Regrading.imageDual (rightData i j)).toModuleIso.hom =
      (Regrading.imageDual (leftData i j)).toModuleIso.hom ≫
        (dualTransition i j).toModuleIso.hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change Regrading.imageDual (rightData i j) (imageTransition i j z) =
    dualTransition i j (Regrading.imageDual (leftData i j) z)
  rw [dualTransition_apply]
  exact imageDual_compatibility i j z

abbrev leftImageModelSheaf (i j : Fin 3) :=
  tilde (ModuleCat.of (OverlapSections i j) (Regrading.Image (leftData i j)))

abbrev rightImageModelSheaf (i j : Fin 3) :=
  tilde (ModuleCat.of (OverlapSections i j) (Regrading.Image (rightData i j)))

abbrev leftDualModelSheaf (i j : Fin 3) :=
  tilde (ModuleCat.of (OverlapSections i j) (LeftOverlapDual i j))

abbrev rightDualModelSheaf (i j : Fin 3) :=
  tilde (ModuleCat.of (OverlapSections i j) (RightOverlapDual i j))

def modelImageTransition (i j : Fin 3) :
    leftImageModelSheaf i j ≅ rightImageModelSheaf i j :=
  (tilde.functor (CommRingCat.of (OverlapSections i j))).mapIso
    (imageTransition i j).toModuleIso

def modelDualTransition (i j : Fin 3) :
    leftDualModelSheaf i j ≅ rightDualModelSheaf i j :=
  (tilde.functor (CommRingCat.of (OverlapSections i j))).mapIso
    (dualTransition i j).toModuleIso

def leftModelDuality (i j : Fin 3) :
    leftImageModelSheaf i j ≅ leftDualModelSheaf i j :=
  (tilde.functor (CommRingCat.of (OverlapSections i j))).mapIso
    (Regrading.imageDual (leftData i j)).toModuleIso

def rightModelDuality (i j : Fin 3) :
    rightImageModelSheaf i j ≅ rightDualModelSheaf i j :=
  (tilde.functor (CommRingCat.of (OverlapSections i j))).mapIso
    (Regrading.imageDual (rightData i j)).toModuleIso

/-- The native associated-sheaf functor preserves the actual overlap square. -/
theorem modelTransition_square (i j : Fin 3) :
    (modelImageTransition i j).hom ≫ (rightModelDuality i j).hom =
      (leftModelDuality i j).hom ≫ (modelDualTransition i j).hom := by
  change (tilde.functor (CommRingCat.of (OverlapSections i j))).map _ ≫
      (tilde.functor (CommRingCat.of (OverlapSections i j))).map _ =
    (tilde.functor (CommRingCat.of (OverlapSections i j))).map _ ≫
      (tilde.functor (CommRingCat.of (OverlapSections i j))).map _
  rw [← Functor.map_comp, ← Functor.map_comp, moduleTransition_square]

end CycleQ2SeedOverlapTransitionModels
end

/-!
## The actual matrix-image embeddings on the overlap models

An injective module map induces an injective map on every section module
of its associated sheaf: the proof uses injectivity after localization at
each prime. Applying this to the actual range-submodule inclusion embeds
the seed image sheaf into the associated rank-three module sheaf.

The overlap image transition intertwines these literal embeddings with
multiplication by the positive fourteenth power of the coordinate ratio.
The original matrix still factors through the same range inclusion.
Identification with a common global free sheaf and triple-overlap descent
are subsequent steps.
-/

noncomputable section

universe u

namespace CycleQ2SeedImageSheafEmbedding

open CategoryTheory AlgebraicGeometry
open CycleQ2SegreFactorSequence CycleQ2SeedProjectiveImageTwist

section Tilde

variable {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}

/-- Injectivity of a module map survives on every associated-sheaf section. -/
theorem tilde_map_app_injective (f : M ⟶ N) (hf : Function.Injective f.hom)
    (U : (Spec R).Opens) : Function.Injective ((tilde.map f).app U) := by
  intro s t hst
  apply Subtype.ext
  funext x
  apply IsLocalizedModule.map_injective x.1.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap x.1.asIdeal.primeCompl M)
    (LocalizedModule.mkLinearMap x.1.asIdeal.primeCompl N) f.hom hf
  exact congrArg (fun z : Γ(tilde N, U) => z.1 x) hst

/-- This monomorphism proof uses componentwise injectivity directly. -/
theorem tilde_map_mono (f : M ⟶ N) (hf : Function.Injective f.hom) :
    Mono (tilde.map f) where
  right_cancellation {P} g h H := by
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    apply tilde_map_app_injective f hf U
    exact congrArg (fun k : P ⟶ tilde N => k.app U s) H

end Tilde

section Image

variable {R : Type u} [CommRing R]

abbrev rankThreeSheaf (R : Type u) [CommRing R] :=
  tilde (R := CommRingCat.of R) (ModuleCat.of R (Fin 3 → R))

/-- The inclusion is the literal subtype map of the original matrix range. -/
def imageInclusion (F : FactorData R) :
    ModuleCat.of R (Regrading.Image F) ⟶ ModuleCat.of R (Fin 3 → R) :=
  ModuleCat.ofHom (Regrading.Image F).subtype

/-- The original matrix, with only its codomain restricted to its range. -/
def matrixToImage (F : FactorData R) :
    ModuleCat.of R (Fin 3 → R) ⟶ ModuleCat.of R (Regrading.Image F) :=
  ModuleCat.ofHom F.matrix.mulVecLin.rangeRestrict

theorem matrixToImage_inclusion (F : FactorData R) :
    matrixToImage F ≫ imageInclusion F = ModuleCat.ofHom F.matrix.mulVecLin := rfl

/-- Associated-sheaf embedding of the actual matrix-image module. -/
def imageEmbedding (F : FactorData R) :
    tilde (R := CommRingCat.of R) (ModuleCat.of R (Regrading.Image F)) ⟶
      rankThreeSheaf R :=
  tilde.map (imageInclusion F)

theorem imageEmbedding_app_injective (F : FactorData R)
    (U : (Spec (CommRingCat.of R)).Opens) :
    Function.Injective ((imageEmbedding F).app U) :=
  tilde_map_app_injective (R := CommRingCat.of R)
    (M := ModuleCat.of R (Regrading.Image F)) (N := ModuleCat.of R (Fin 3 → R))
    (imageInclusion F) (fun _ _ h => Subtype.ext h) U

instance imageEmbedding_mono (F : FactorData R) : Mono (imageEmbedding F) :=
  tilde_map_mono (R := CommRingCat.of R)
    (M := ModuleCat.of R (Regrading.Image F)) (N := ModuleCat.of R (Fin 3 → R))
    (imageInclusion F) (fun _ _ h => Subtype.ext h)

theorem matrixToImage_embedding (F : FactorData R) :
    tilde.map (matrixToImage F) ≫ imageEmbedding F =
      tilde.map (ModuleCat.ofHom F.matrix.mulVecLin) := by
  rw [imageEmbedding, ← tilde.map_comp, matrixToImage_inclusion]

/-- The ambient scalar map retains the prescribed degree fourteen. -/
def scalar14Map (t : Rˣ) :
    ModuleCat.of R (Fin 3 → R) ⟶ ModuleCat.of R (Fin 3 → R) :=
  ModuleCat.ofHom ((t : R) ^ 14 • (LinearMap.id : (Fin 3 → R) →ₗ[R] (Fin 3 → R)))

def scalar14SheafMap (t : Rˣ) : rankThreeSheaf R ⟶ rankThreeSheaf R :=
  tilde.map (scalar14Map t)

theorem imageTransition_inclusion (F G : FactorData R) (t : Rˣ)
    (hM : G.matrix = (t : R) ^ 14 • F.matrix) :
    (CycleQ2SeedImageTwistedDuality.imageTransition F G t hM).toModuleIso.hom ≫
        imageInclusion G = imageInclusion F ≫ scalar14Map t := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext
    (CycleQ2SeedImageTwistedDuality.imageTransition_val F G t hM)

/-- Applying the associated-sheaf functor preserves the literal inclusion square. -/
theorem imageTransition_embedding (F G : FactorData R) (t : Rˣ)
    (hM : G.matrix = (t : R) ^ 14 • F.matrix) :
    tilde.map
        (CycleQ2SeedImageTwistedDuality.imageTransition F G t hM).toModuleIso.hom ≫
        imageEmbedding G = imageEmbedding F ≫ scalar14SheafMap t := by
  rw [imageEmbedding, imageEmbedding, scalar14SheafMap,
    ← tilde.map_comp, ← tilde.map_comp, imageTransition_inclusion]

end Image

section ActualOverlap

open CycleQ2SeedProjectiveImageRestriction CycleQ2SeedProjectiveImageCompatibility
  CycleQ2SeedProjectiveLocalizedDuality CycleQ2SeedOverlapTransitionModels

def leftModelEmbedding (i j : Fin 3) :
    leftImageModelSheaf i j ⟶ rankThreeSheaf (OverlapSections i j) :=
  imageEmbedding (leftData i j)

def rightModelEmbedding (i j : Fin 3) :
    rightImageModelSheaf i j ⟶ rankThreeSheaf (OverlapSections i j) :=
  imageEmbedding (rightData i j)

instance leftModelEmbedding_mono (i j : Fin 3) : Mono (leftModelEmbedding i j) :=
  imageEmbedding_mono (leftData i j)

instance rightModelEmbedding_mono (i j : Fin 3) : Mono (rightModelEmbedding i j) :=
  imageEmbedding_mono (rightData i j)

/-- The actual pair-overlap transition satisfies the prescribed ambient square. -/
theorem overlapModel_embedding (i j : Fin 3) :
    (modelImageTransition i j).hom ≫ rightModelEmbedding i j =
      leftModelEmbedding i j ≫ scalar14SheafMap (ratioUnit i j) :=
  imageTransition_embedding (leftData i j) (rightData i j) (ratioUnit i j)
    (data_matrix_change i j)

end ActualOverlap

end CycleQ2SeedImageSheafEmbedding
end
